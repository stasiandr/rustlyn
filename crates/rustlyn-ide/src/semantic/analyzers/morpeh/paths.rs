//! Paths through a body, statement by statement, over the syntax: what
//! holds at each point on every path that gets there (or on some path).
//!
//! A [`Rule`] says what each expression adds to or takes from the facts, and
//! what a condition being true or false tells; the walker carries the facts
//! through blocks, branches, loops and `switch`, joins them where paths meet,
//! and tells the rule each place the body is left. A path that cannot go on
//! (`continue`, `return`, `throw`) adds nothing where the others meet.
//!
//! What the walker does not follow it gives up on, and says so: `goto`, a
//! label, `try` with `finally`. A rule then says nothing about the body.
//! Lambdas, anonymous methods and local functions run when they are called:
//! the walker does not go into them.

use std::collections::{BTreeSet, HashMap};

use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

/// What holds at a point.
pub(super) type Facts = BTreeSet<String>;

/// How paths that meet combine their facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Join {
    /// What holds on every path (a check made before).
    All,
    /// What holds on some path (a change that may have happened).
    Any,
}

/// How the body (or the iteration the walk is of) is left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Exit {
    Continue,
    Break,
    Return,
    Throw,
    /// The end of the body, reached.
    End,
}

pub(super) trait Rule {
    fn join(&self) -> Join;

    /// `node` has been evaluated, its parts first. Also called for an
    /// expression statement, a local declaration and `yield return` once
    /// they are done.
    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts);

    /// `condition` is `value`. The walker takes `!`, `&&`, `||`,
    /// parentheses, `== true` and a local given a condition once apart; what
    /// reaches the rule is the rest.
    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts);

    /// The body of a loop inside the walk is entered.
    fn enter_loop(&mut self, _statement: &SyntaxNode, _facts: &mut Facts) {}

    /// The walk is left: `at` is the statement, or the root for the end.
    fn exit(&mut self, _how: Exit, _at: &SyntaxNode, _facts: &Facts) {}
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Loop,
    Switch,
}

struct Walker<'r, R: Rule> {
    rule: &'r mut R,
    how: Join,
    /// Loops and switches the walk is inside, with the facts of each
    /// `break` and `continue` that goes to them.
    targets: Vec<(Target, Vec<Facts>, Vec<Facts>)>,
    /// `bool ready = condition;` locals given a condition once.
    aliases: HashMap<String, SyntaxNode>,
    gave_up: bool,
}

/// Walks `root` (a block, a statement, an expression body or an expression)
/// from `entry`. False when it met something it does not follow: what the
/// rule saw is then not to be trusted.
pub(super) fn walk<R: Rule>(rule: &mut R, root: &SyntaxNode, entry: Facts) -> bool {
    let how = rule.join();
    let mut walker = Walker {
        rule,
        how,
        targets: Vec::new(),
        aliases: aliases(root),
        gave_up: false,
    };
    let end = if is_statement(root.kind()) {
        walker.statement(root, entry)
    } else {
        let mut facts = entry;
        let expression = if root.kind() == K::ArrowExpressionClause {
            root.children().next()
        } else {
            Some(root.clone())
        };
        if let Some(expression) = expression {
            walker.expression(&expression, &mut facts);
        }
        Some(facts)
    };
    if let Some(end) = end
        && !walker.gave_up
    {
        walker.rule.exit(Exit::End, root, &end);
    }
    !walker.gave_up
}

/// The locals of `root` declared `bool name = condition;` and never assigned
/// again.
fn aliases(root: &SyntaxNode) -> HashMap<String, SyntaxNode> {
    let mut found = HashMap::new();
    let mut assigned = Vec::new();
    for node in root.descendants() {
        match node.kind() {
            K::VariableDeclarator => {
                if let Some(name) = node.child_token_of_kind(K::IdentifierToken)
                    && let Some(value) = node
                        .child_of_kind(K::EqualsValueClause)
                        .and_then(|clause| clause.children().last())
                    && is_condition(&value)
                {
                    found.insert(name.value_text().to_string(), value);
                }
            }
            kind if is_assignment(kind) => {
                if let Some(left) = node.children().next()
                    && left.kind() == K::IdentifierName
                {
                    assigned.push(left.text());
                }
            }
            K::Argument => {
                if node
                    .child_tokens()
                    .any(|token| matches!(token.kind(), K::OutKeyword | K::RefKeyword))
                    && let Some(value) = node.children().last()
                    && value.kind() == K::IdentifierName
                {
                    assigned.push(value.text());
                }
            }
            _ => {}
        }
    }
    for name in assigned {
        found.remove(&name);
    }
    found
}

fn is_condition(node: &SyntaxNode) -> bool {
    matches!(
        node.kind(),
        K::LogicalNotExpression
            | K::LogicalAndExpression
            | K::LogicalOrExpression
            | K::InvocationExpression
            | K::ParenthesizedExpression
            | K::EqualsExpression
            | K::NotEqualsExpression
    )
}

pub(super) fn is_assignment(kind: K) -> bool {
    matches!(
        kind,
        K::SimpleAssignmentExpression
            | K::AddAssignmentExpression
            | K::SubtractAssignmentExpression
            | K::MultiplyAssignmentExpression
            | K::DivideAssignmentExpression
            | K::ModuloAssignmentExpression
            | K::AndAssignmentExpression
            | K::OrAssignmentExpression
            | K::ExclusiveOrAssignmentExpression
            | K::LeftShiftAssignmentExpression
            | K::RightShiftAssignmentExpression
            | K::UnsignedRightShiftAssignmentExpression
            | K::CoalesceAssignmentExpression
    )
}

fn is_statement(kind: K) -> bool {
    matches!(
        kind,
        K::Block
            | K::ExpressionStatement
            | K::LocalDeclarationStatement
            | K::IfStatement
            | K::ReturnStatement
            | K::ThrowStatement
            | K::ContinueStatement
            | K::BreakStatement
            | K::YieldReturnStatement
            | K::YieldBreakStatement
            | K::WhileStatement
            | K::DoStatement
            | K::ForStatement
            | K::ForEachStatement
            | K::ForEachVariableStatement
            | K::SwitchStatement
            | K::TryStatement
            | K::UsingStatement
            | K::LockStatement
            | K::CheckedStatement
            | K::UnsafeStatement
            | K::FixedStatement
            | K::EmptyStatement
            | K::LocalFunctionStatement
            | K::LabeledStatement
            | K::GotoStatement
            | K::GotoCaseStatement
            | K::GotoDefaultStatement
    )
}

/// Whether `node` is code that runs when it is called, not where it is.
pub(super) fn is_deferred(kind: K) -> bool {
    matches!(
        kind,
        K::ParenthesizedLambdaExpression
            | K::SimpleLambdaExpression
            | K::AnonymousMethodExpression
            | K::LocalFunctionStatement
    )
}

impl<R: Rule> Walker<'_, R> {
    fn join(&self, one: Option<Facts>, two: Option<Facts>) -> Option<Facts> {
        match (one, two) {
            (None, other) | (other, None) => other,
            (Some(one), Some(two)) => Some(match self.how {
                Join::All => one.intersection(&two).cloned().collect(),
                Join::Any => one.union(&two).cloned().collect(),
            }),
        }
    }

    fn join_all(&self, states: impl IntoIterator<Item = Option<Facts>>) -> Option<Facts> {
        let mut joined = None;
        for state in states {
            joined = self.join(joined, state);
        }
        joined
    }

    /// The facts after `statement`, or `None` when it does not go on.
    fn statement(&mut self, statement: &SyntaxNode, facts: Facts) -> Option<Facts> {
        if self.gave_up {
            return None;
        }
        let parts: Vec<SyntaxNode> = statement.children().collect();
        match statement.kind() {
            K::Block | K::CheckedStatement | K::UnsafeStatement => {
                let mut facts = Some(facts);
                for child in parts.iter().filter(|child| is_statement(child.kind())) {
                    facts = self.statement(child, facts?);
                }
                facts
            }
            K::ExpressionStatement | K::LocalDeclarationStatement | K::YieldReturnStatement => {
                let mut facts = facts;
                for part in &parts {
                    self.expression(part, &mut facts);
                }
                self.rule.after(statement, &mut facts);
                Some(facts)
            }
            K::EmptyStatement | K::LocalFunctionStatement => Some(facts),
            K::IfStatement => {
                let [condition, then, rest @ ..] = parts.as_slice() else {
                    self.gave_up = true;
                    return None;
                };
                let mut facts = facts;
                self.expression(condition, &mut facts);
                let mut yes = facts.clone();
                self.assume(condition, true, &mut yes);
                let mut no = facts;
                self.assume(condition, false, &mut no);
                let yes = self.statement(then, yes);
                let no = match rest.iter().find(|part| part.kind() == K::ElseClause) {
                    Some(clause) => match clause.children().next() {
                        Some(otherwise) => self.statement(&otherwise, no),
                        None => Some(no),
                    },
                    None => Some(no),
                };
                self.join(yes, no)
            }
            K::ReturnStatement | K::YieldBreakStatement | K::ThrowStatement => {
                let mut facts = facts;
                for part in &parts {
                    self.expression(part, &mut facts);
                }
                let how = if statement.kind() == K::ThrowStatement {
                    Exit::Throw
                } else {
                    Exit::Return
                };
                self.rule.exit(how, statement, &facts);
                None
            }
            K::ContinueStatement => {
                match self
                    .targets
                    .iter_mut()
                    .rev()
                    .find(|(target, ..)| *target == Target::Loop)
                {
                    Some((_, _, continues)) => continues.push(facts),
                    None => self.rule.exit(Exit::Continue, statement, &facts),
                }
                None
            }
            K::BreakStatement => {
                match self.targets.last_mut() {
                    Some((_, breaks, _)) => breaks.push(facts),
                    None => self.rule.exit(Exit::Break, statement, &facts),
                }
                None
            }
            K::WhileStatement => {
                let [condition, body] = parts.as_slice() else {
                    self.gave_up = true;
                    return None;
                };
                self.looped(statement, facts, Some(condition), &[], body, true)
            }
            K::DoStatement => {
                let [body, condition] = parts.as_slice() else {
                    self.gave_up = true;
                    return None;
                };
                self.looped(statement, facts, Some(condition), &[], body, false)
            }
            K::ForStatement => self.for_statement(statement, facts),
            K::ForEachStatement | K::ForEachVariableStatement => {
                let Some(body) = parts.last() else {
                    self.gave_up = true;
                    return None;
                };
                let mut facts = facts;
                // What is walked: the node after `in`.
                let mut seen_in = false;
                for element in statement.children_with_tokens() {
                    if let Some(token) = element.clone().into_token()
                        && token.kind() == K::InKeyword
                    {
                        seen_in = true;
                    }
                    if seen_in && let Some(node) = element.into_node() {
                        if &node != body {
                            self.expression(&node, &mut facts);
                        }
                        break;
                    }
                }
                self.looped(statement, facts, None, &[], body, true)
            }
            K::SwitchStatement => self.switch(statement, facts),
            K::TryStatement => {
                if statement.child_of_kind(K::FinallyClause).is_some() {
                    self.gave_up = true;
                    return None;
                }
                let Some(block) = statement.child_of_kind(K::Block) else {
                    self.gave_up = true;
                    return None;
                };
                let tried = self.statement(&block, facts.clone());
                // A catch is entered from anywhere in the try: what held
                // before it and at its end, joined.
                let caught = self.join(Some(facts), tried.clone());
                let mut ends = vec![tried];
                for clause in parts.iter().filter(|part| part.kind() == K::CatchClause) {
                    let Some(entry) = caught.clone() else { break };
                    match clause.child_of_kind(K::Block) {
                        Some(block) => ends.push(self.statement(&block, entry)),
                        None => ends.push(Some(entry)),
                    }
                }
                self.join_all(ends)
            }
            K::UsingStatement | K::LockStatement | K::FixedStatement => {
                let mut facts = facts;
                let Some(body) = parts.last() else {
                    return Some(facts);
                };
                for part in &parts[..parts.len() - 1] {
                    self.expression(part, &mut facts);
                }
                if is_statement(body.kind()) {
                    self.statement(body, facts)
                } else {
                    self.expression(body, &mut facts);
                    Some(facts)
                }
            }
            _ => {
                // `goto`, labels and anything not known.
                self.gave_up = true;
                None
            }
        }
    }

    fn for_statement(&mut self, statement: &SyntaxNode, facts: Facts) -> Option<Facts> {
        // `for (declaration; condition; incrementors) body`: the parts are
        // told apart by the semicolons between them.
        let Some(body) = statement.children().last() else {
            self.gave_up = true;
            return None;
        };
        let semicolons: Vec<u32> = statement
            .child_tokens()
            .filter(|token| token.kind() == K::SemicolonToken)
            .map(|token| token.span().start())
            .collect();
        let [first, second] = semicolons.as_slice() else {
            self.gave_up = true;
            return None;
        };
        let mut initial = Vec::new();
        let mut condition = None;
        let mut steps = Vec::new();
        for node in statement.children().filter(|node| *node != body) {
            let at = node.span().start();
            if at < *first {
                initial.push(node);
            } else if at < *second {
                condition = Some(node);
            } else {
                steps.push(node);
            }
        }
        let mut facts = facts;
        for node in &initial {
            self.expression(node, &mut facts);
        }
        self.looped(statement, facts, condition.as_ref(), &steps, &body, true)
    }

    /// A loop: the body walked from what holds on entering it, then again
    /// from what holds when it comes round, when that is different.
    fn looped(
        &mut self,
        statement: &SyntaxNode,
        entry: Facts,
        condition: Option<&SyntaxNode>,
        steps: &[SyntaxNode],
        body: &SyntaxNode,
        test_first: bool,
    ) -> Option<Facts> {
        let infinite = condition.is_none_or(|it| it.kind() == K::TrueLiteralExpression)
            && statement.kind() != K::ForEachStatement
            && statement.kind() != K::ForEachVariableStatement;
        let mut start = entry.clone();
        let mut after = None;
        for _ in 0..2 {
            let mut facts = start.clone();
            let mut out = None;
            if test_first {
                if let Some(condition) = condition {
                    self.expression(condition, &mut facts);
                    let mut no = facts.clone();
                    self.assume(condition, false, &mut no);
                    if !infinite {
                        out = Some(no);
                    }
                    self.assume(condition, true, &mut facts);
                } else if !infinite {
                    // `foreach`: no iteration at all.
                    out = Some(facts.clone());
                }
            }
            self.rule.enter_loop(statement, &mut facts);
            self.targets.push((Target::Loop, Vec::new(), Vec::new()));
            let end = self.statement(body, facts);
            let (_, breaks, continues) =
                self.targets
                    .pop()
                    .unwrap_or((Target::Loop, Vec::new(), Vec::new()));
            let mut round =
                self.join_all(std::iter::once(end).chain(continues.into_iter().map(Some)));
            if let Some(facts) = round.as_mut() {
                for step in steps {
                    self.expression(step, facts);
                }
            }
            if !test_first && let (Some(condition), Some(facts)) = (condition, round.as_mut()) {
                self.expression(condition, facts);
                let mut no = facts.clone();
                self.assume(condition, false, &mut no);
                if !infinite {
                    out = Some(no);
                }
                self.assume(condition, true, facts);
            }
            after = self.join_all(std::iter::once(out).chain(breaks.into_iter().map(Some)));
            let next = self
                .join(Some(entry.clone()), round)
                .unwrap_or_else(|| entry.clone());
            if next == start || self.gave_up {
                break;
            }
            start = next;
        }
        after
    }

    fn switch(&mut self, statement: &SyntaxNode, facts: Facts) -> Option<Facts> {
        let mut facts = facts;
        let mut sections = Vec::new();
        for part in statement.children() {
            if part.kind() == K::SwitchSection {
                sections.push(part);
            } else {
                self.expression(&part, &mut facts);
            }
        }
        let mut has_default = false;
        let mut ends = Vec::new();
        self.targets.push((Target::Switch, Vec::new(), Vec::new()));
        for section in &sections {
            let mut state = Some(facts.clone());
            for part in section.children() {
                match part.kind() {
                    K::DefaultSwitchLabel => has_default = true,
                    K::CaseSwitchLabel | K::CasePatternSwitchLabel => {}
                    kind if is_statement(kind) => {
                        let Some(current) = state else { break };
                        state = self.statement(&part, current);
                    }
                    _ => {}
                }
            }
            ends.push(state);
        }
        let (_, breaks, continues) =
            self.targets
                .pop()
                .unwrap_or((Target::Switch, Vec::new(), Vec::new()));
        debug_assert!(continues.is_empty());
        if !has_default {
            ends.push(Some(facts));
        }
        self.join_all(ends.into_iter().chain(breaks.into_iter().map(Some)))
    }

    /// Walks an expression in the order it runs, parts first.
    fn expression(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        if self.gave_up {
            return;
        }
        if is_deferred(node.kind()) {
            self.rule.after(node, facts);
            return;
        }
        let parts: Vec<SyntaxNode> = node.children().collect();
        match node.kind() {
            K::LogicalAndExpression | K::LogicalOrExpression if parts.len() == 2 => {
                let and = node.kind() == K::LogicalAndExpression;
                self.expression(&parts[0], facts);
                let mut right = facts.clone();
                self.assume(&parts[0], and, &mut right);
                self.expression(&parts[1], &mut right);
                let mut skipped = facts.clone();
                self.assume(&parts[0], !and, &mut skipped);
                *facts = self.join(Some(skipped), Some(right)).unwrap_or_default();
            }
            K::ConditionalExpression if parts.len() == 3 => {
                self.expression(&parts[0], facts);
                let mut yes = facts.clone();
                self.assume(&parts[0], true, &mut yes);
                self.expression(&parts[1], &mut yes);
                let mut no = facts.clone();
                self.assume(&parts[0], false, &mut no);
                self.expression(&parts[2], &mut no);
                *facts = self.join(Some(yes), Some(no)).unwrap_or_default();
            }
            K::CoalesceExpression
            | K::ConditionalAccessExpression
            | K::CoalesceAssignmentExpression
                if parts.len() == 2 =>
            {
                self.expression(&parts[0], facts);
                let mut maybe = facts.clone();
                self.expression(&parts[1], &mut maybe);
                *facts = self
                    .join(Some(facts.clone()), Some(maybe))
                    .unwrap_or_default();
            }
            K::SwitchExpression => {
                let mut arms = Vec::new();
                for part in &parts {
                    if part.kind() == K::SwitchExpressionArm {
                        let mut arm = facts.clone();
                        for piece in part.children() {
                            self.expression(&piece, &mut arm);
                        }
                        arms.push(Some(arm));
                    } else {
                        self.expression(part, facts);
                    }
                }
                if !arms.is_empty() {
                    *facts = self.join_all(arms).unwrap_or_default();
                }
            }
            _ => {
                for part in &parts {
                    self.expression(part, facts);
                }
            }
        }
        self.rule.after(node, facts);
    }

    /// What `condition` being `value` tells, taken apart.
    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts) {
        let parts: Vec<SyntaxNode> = condition.children().collect();
        match condition.kind() {
            K::ParenthesizedExpression => {
                if let Some(inner) = parts.first() {
                    self.assume(inner, value, facts);
                }
            }
            K::LogicalNotExpression => {
                if let Some(inner) = parts.first() {
                    self.assume(inner, !value, facts);
                }
            }
            K::LogicalAndExpression if value => {
                for part in &parts {
                    self.assume(part, true, facts);
                }
            }
            K::LogicalOrExpression if !value => {
                for part in &parts {
                    self.assume(part, false, facts);
                }
            }
            K::LogicalAndExpression | K::LogicalOrExpression => {}
            K::EqualsExpression | K::NotEqualsExpression
                if parts.len() == 2
                    && parts.iter().any(|part| {
                        matches!(
                            part.kind(),
                            K::TrueLiteralExpression | K::FalseLiteralExpression
                        )
                    }) =>
            {
                let (other, literal) = match (parts[0].kind(), parts[1].kind()) {
                    (_, K::TrueLiteralExpression) => (&parts[0], true),
                    (_, K::FalseLiteralExpression) => (&parts[0], false),
                    (K::TrueLiteralExpression, _) => (&parts[1], true),
                    _ => (&parts[1], false),
                };
                let same = literal == (condition.kind() == K::EqualsExpression);
                self.assume(other, if same { value } else { !value }, facts);
            }
            K::IdentifierName => {
                if let Some(given) = self.aliases.get(&condition.text()).cloned() {
                    self.assume(&given, value, facts);
                }
                self.rule.assume(condition, value, facts);
            }
            _ => self.rule.assume(condition, value, facts),
        }
    }
}

/// What `condition` being `value` tells the rule, taken apart as the walker
/// takes a condition apart.
pub(super) fn assume<R: Rule>(
    rule: &mut R,
    condition: &SyntaxNode,
    value: bool,
    facts: &mut Facts,
) {
    let how = rule.join();
    let mut walker = Walker {
        rule,
        how,
        targets: Vec::new(),
        aliases: HashMap::new(),
        gave_up: false,
    };
    walker.assume(condition, value, facts);
}
