//! What is done with a component's value.
//!
//! * RLN2012: `var x = stash.Get(e)` takes a copy where `ref var x = ref
//!   stash.Get(e)` reads the same value in place. Only when the copy is
//!   never written, nothing in between could change the component (no
//!   call that may reach the stash), and a `ref` local is allowed there:
//!   not in an `async` method or an iterator, not captured by a lambda or a
//!   local function.
//! * RLN2013: in an `async` method, where a `ref` local is not allowed, a
//!   copy whose fields are written and that a path leaves without
//!   `stash.Set(e, x)` after the last write: the change is lost. A copy
//!   handed anywhere else is not judged.
//! * RLN2014: `stash.Add(e)` (which throws when the entity has the
//!   component) on an entity of a filter, or a local given `filter.First()`,
//!   where nothing before makes sure it has not: a filter `Without<>` it, a
//!   `Has` found false, a `Remove` of it, on every path.
//! * RLN2015: `stash.Get(e)` after `stash.Set(e, …)` of the same stash and
//!   entity, on every path, with `e` not given another value between.
//! * RLN2016: `stash.Set(e, new X { A = … })` whose initializer leaves out
//!   instance fields of `X`: `Set` replaces the whole value, and those
//!   become default. Only for a type declared in the source whose fields
//!   have no initializers and that has no instance properties.
//! * RLN2017: `stash.Set(e, new X { A = stash.Get(e).A, … })`, or from a
//!   local given `stash.Get(e)`: the value is rebuilt from the one there.
//! * RLN2018: `stash.Set(e, default)`, `new X()`, `new X { }` or `new()`,
//!   where the stash has `Set(e)`: it sets the default itself. Not for a
//!   type with a parameterless constructor or field initializers of its
//!   own.

use std::collections::HashSet;

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::{Modifiers, SymbolId, SymbolKind, Type, is_body_owner};
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::loops::leaves_stashes_alone;
use super::paths::{self, Exit, Facts, Join, Rule, is_assignment, is_deferred};
use super::{
    AnalyzerDiagnostic, Checker, Component, assigned_in, bodies, called_on, field_name,
    initializer, is_plain_argument, iteration, member_call, unparenthesized, values_of,
};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    let text = root.text();
    if !(text.contains("Get(") || text.contains("Set(") || text.contains("Add(")) {
        return;
    }
    let declarations: Vec<SyntaxNode> = root
        .descendants()
        .filter(|node| node.kind() == K::LocalDeclarationStatement)
        .collect();
    for statement in &declarations {
        if let Some(copy) = copy_of(checker, statement) {
            copies(checker, &copy);
        }
    }
    for statement in root.descendants() {
        match statement.kind() {
            K::ForEachStatement => adds_in_loop(checker, &statement),
            K::LocalDeclarationStatement => adds_after_first(checker, &statement),
            K::InvocationExpression => sets(checker, &statement),
            _ => {}
        }
    }
    for (_, body) in bodies(root) {
        let mut rule = SetGet {
            checker,
            found: Vec::new(),
        };
        if paths::walk(&mut rule, &body, Facts::new()) {
            let found = std::mem::take(&mut rule.found);
            for (span, message) in found {
                checker.found.push(AnalyzerDiagnostic::new(
                    "RLN2015",
                    Severity::Info,
                    span,
                    message,
                ));
            }
        }
    }
}

/// `var x = stash.Get(e);`: a copy of a component.
struct Copy {
    name: String,
    call: SyntaxNode,
    stash: String,
    entity: String,
    component: Component,
    statement: SyntaxNode,
    /// The method, local function or lambda it is declared in.
    owner: SyntaxNode,
}

fn copy_of(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) -> Option<Copy> {
    if statement
        .child_tokens()
        .any(|token| matches!(token.kind(), K::UsingKeyword | K::ConstKeyword))
    {
        return None;
    }
    let declaration = statement.child_of_kind(K::VariableDeclaration)?;
    let ty = declaration.children().next()?;
    if ty.kind() == K::RefType {
        return None;
    }
    let declarators: Vec<SyntaxNode> = declaration
        .children()
        .filter(|child| child.kind() == K::VariableDeclarator)
        .collect();
    let [declarator] = declarators.as_slice() else {
        return None;
    };
    let name = declarator
        .child_token_of_kind(K::IdentifierToken)?
        .value_text()
        .to_string();
    let call = unparenthesized(&initializer(declarator)?);
    let (target, method, arguments) = member_call(&call)?;
    if method.kind() != K::IdentifierName || method.text() != "Get" {
        return None;
    }
    let [argument] = arguments.as_slice() else {
        return None;
    };
    let entity = argument.children().last()?;
    if entity.kind() != K::IdentifierName || !is_plain_argument(argument, &entity.text()) {
        return None;
    }
    let stash = field_name(&target)?;
    let component = checker.stash_component(&target)?;
    // `object o = stash.Get(e)` converts: only a local of the component's
    // own type can be a `ref` to it.
    if !(ty.kind() == K::IdentifierName && ty.text() == "var")
        && !checker.component_of_syntax(&ty).same(&component)
    {
        return None;
    }
    let owner = statement
        .ancestors()
        .find(|node| is_body_owner(node.kind()) || is_deferred(node.kind()))?;
    Some(Copy {
        name,
        call,
        stash,
        entity: entity.text(),
        component,
        statement: statement.clone(),
        owner,
    })
}

/// Whether the method (or lambda, or local function) is `async`.
fn is_async(owner: &SyntaxNode) -> bool {
    owner
        .child_tokens()
        .any(|token| token.kind() == K::AsyncKeyword)
}

/// Whether the body is an iterator: a `yield` of its own.
fn is_iterator(owner: &SyntaxNode) -> bool {
    owner.descendants().any(|node| {
        matches!(
            node.kind(),
            K::YieldReturnStatement | K::YieldBreakStatement
        ) && node
            .ancestors()
            .find(|ancestor| is_body_owner(ancestor.kind()) || is_deferred(ancestor.kind()))
            .as_ref()
            == Some(owner)
    })
}

/// The uses of the copy after its declaration, in its owner.
fn uses(copy: &Copy) -> Vec<SyntaxNode> {
    let after = copy.statement.span().end();
    copy.owner
        .descendants()
        .filter(|node| {
            node.kind() == K::IdentifierName
                && node.span().start() >= after
                && node.text() == copy.name
        })
        .collect()
}

/// How a use of a local touches it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    /// Its value, or a field of it, read.
    Read,
    /// A field of it written: `x.A = 1`, `x.A++`.
    FieldWrite,
    /// Anything else: assigned whole, passed by `ref`, a method called on
    /// it, handed or stored somewhere.
    Other,
}

fn touch(name_use: &SyntaxNode) -> Touch {
    let mut node = name_use.clone();
    while let Some(parent) = node.parent()
        && parent.kind() == K::SimpleMemberAccessExpression
        && parent.children().next().as_ref() == Some(&node)
    {
        node = parent.clone();
    }
    let whole = node == *name_use;
    let Some(parent) = node.parent().cloned() else {
        return Touch::Read;
    };
    let kind = parent.kind();
    if is_assignment(kind) && parent.children().next().as_ref() == Some(&node) {
        return if whole { Touch::Other } else { Touch::FieldWrite };
    }
    match kind {
        K::PreIncrementExpression
        | K::PreDecrementExpression
        | K::PostIncrementExpression
        | K::PostDecrementExpression => {
            if whole {
                Touch::Other
            } else {
                Touch::FieldWrite
            }
        }
        K::RefExpression | K::AddressOfExpression => Touch::Other,
        K::Argument
            if parent
                .child_tokens()
                .any(|token| matches!(token.kind(), K::RefKeyword | K::OutKeyword)) =>
        {
            Touch::Other
        }
        K::InvocationExpression if parent.children().next().as_ref() == Some(&node) => {
            Touch::Other
        }
        _ => Touch::Read,
    }
}

/// RLN2012 and RLN2013 for one copy.
fn copies(checker: &mut Checker<'_, '_, '_>, copy: &Copy) {
    let uses = uses(copy);
    if uses.is_empty()
        || uses
            .iter()
            .any(|it| it.ancestors().take_while(|node| node != &copy.owner).any(|node| is_deferred(node.kind())))
    {
        return;
    }
    if is_async(&copy.owner) {
        lost_writes(checker, copy, &uses);
        return;
    }
    if is_iterator(&copy.owner) || uses.iter().any(|it| touch(it) != Touch::Read) {
        return;
    }
    // A copy taken before a structural change of the stash, or the end of
    // an entity, is what keeps the value: a ref would not.
    let from = copy.statement.span().end();
    let later: Vec<SyntaxNode> = copy
        .owner
        .descendants()
        .filter(|node| node.kind() == K::InvocationExpression && node.span().start() >= from)
        .collect();
    for call in &later {
        if let Some((_, component)) =
            checker.stash_op(call, &["Remove", "RemoveAll", "Set", "Add", "Migrate"])
            && component.same(&copy.component)
        {
            return;
        }
        if member_call(call).is_some_and(|(_, name, _)| {
            matches!(
                name.text().as_str(),
                "RemoveEntity" | "Dispose" | "Destroy" | "DestroyEntity"
            )
        }) {
            return;
        }
    }
    // Between the copy and its last use, nothing may change the component.
    let last = uses.iter().map(|it| it.span().end()).max().unwrap_or(0);
    let calls: Vec<SyntaxNode> = copy
        .owner
        .descendants()
        .filter(|node| {
            node.kind() == K::InvocationExpression
                && node.span().start() >= from
                && node.span().start() < last
        })
        .collect();
    for call in &calls {
        if let Some((_, component)) = checker.stash_op(call, &["Get"])
            && component.same(&copy.component)
        {
            return;
        }
        if !leaves_stashes_alone(checker, call) {
            return;
        }
    }
    let (name, stash, entity) = (&copy.name, &copy.stash, &copy.entity);
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2012",
        Severity::Info,
        copy.call.span(),
        format!(
            "'{name}' is a copy of the component: take it by reference, ref var {name} = ref {stash}.Get({entity})"
        ),
    ));
}

/// RLN2013: a copy in an `async` method written and not set back.
fn lost_writes(checker: &mut Checker<'_, '_, '_>, copy: &Copy, uses: &[SyntaxNode]) {
    let mut written = false;
    for it in uses {
        match touch(it) {
            Touch::FieldWrite => written = true,
            Touch::Read => {
                // A read of the whole value is fine only as what `Set`
                // stores; elsewhere it may be kept or handed on.
                let whole_read = !it
                    .parent()
                    .is_some_and(|parent| parent.kind() == K::SimpleMemberAccessExpression);
                if whole_read && set_back(checker, it).is_none() {
                    return;
                }
            }
            Touch::Other => return,
        }
    }
    if !written {
        return;
    }
    let Some(body) = copy
        .owner
        .children()
        .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause))
        .or_else(|| copy.owner.children().last())
    else {
        return;
    };
    let mut rule = Lost {
        checker,
        name: copy.name.clone(),
        lost: false,
    };
    if !paths::walk(&mut rule, &body, Facts::new()) || !rule.lost {
        return;
    }
    let (name, stash, entity, label) = (&copy.name, &copy.stash, &copy.entity, &copy.component.label);
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2013",
        Severity::Info,
        copy.call.span(),
        format!(
            "'{name}' is a copy of '{label}' whose fields are written, and a path ends without setting it back: call {stash}.Set({entity}, {name}) after the last change"
        ),
    ));
}

/// The call `stash.Set(e, x)` a use of `x` is the value of.
fn set_back(checker: &mut Checker<'_, '_, '_>, name_use: &SyntaxNode) -> Option<SyntaxNode> {
    let argument = name_use.parent()?;
    if argument.kind() != K::Argument || !is_plain_argument(argument, &name_use.text()) {
        return None;
    }
    let call = argument.parent()?.parent()?.clone();
    let (target, method, arguments) = member_call(&call)?;
    (method.text() == "Set"
        && arguments.len() == 2
        && arguments[1] == *argument
        && checker.is_stash(&target))
    .then_some(call)
}

struct Lost<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    name: String,
    lost: bool,
}

impl Rule for Lost<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::Any
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        if node.kind() == K::IdentifierName && node.text() == self.name {
            match touch(node) {
                Touch::FieldWrite => {
                    facts.insert("dirty".to_string());
                }
                Touch::Read => {
                    if set_back(self.checker, node).is_some() {
                        facts.remove("dirty");
                    }
                }
                Touch::Other => {}
            }
        }
    }

    fn assume(&mut self, _: &SyntaxNode, _: bool, _: &mut Facts) {}

    fn exit(&mut self, how: Exit, _: &SyntaxNode, facts: &Facts) {
        if matches!(how, Exit::Return | Exit::End) && facts.contains("dirty") {
            self.lost = true;
        }
    }
}

/// RLN2014 in a loop over a filter.
fn adds_in_loop(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) {
    let Some((entity, collection, body)) = iteration(statement) else {
        return;
    };
    let Some((_, shape)) = checker.any_filter(&collection) else {
        return;
    };
    let mut entry = Facts::new();
    for component in shape.iter().flat_map(|shape| shape.without.iter()) {
        entry.insert(absent(component));
    }
    adds(checker, &entity, &body, entry);
}

/// RLN2014 after `var p = filter.First();`.
fn adds_after_first(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) {
    let Some(declarator) = statement
        .child_of_kind(K::VariableDeclaration)
        .and_then(|declaration| declaration.child_of_kind(K::VariableDeclarator))
    else {
        return;
    };
    let Some(value) = initializer(&declarator) else {
        return;
    };
    let Some(collection) = called_on(&value, "First") else {
        return;
    };
    let Some(name) = declarator
        .child_token_of_kind(K::IdentifierToken)
        .map(|token| token.value_text().to_string())
    else {
        return;
    };
    let Some(block) = statement.parent().cloned() else {
        return;
    };
    if block.kind() != K::Block || assigned_in(&block, &name) {
        return;
    }
    let Some((_, shape)) = checker.any_filter(&collection) else {
        return;
    };
    let mut entry = Facts::new();
    for component in shape.iter().flat_map(|shape| shape.without.iter()) {
        entry.insert(absent(component));
    }
    adds(checker, &name, &block, entry);
}

fn absent(component: &Component) -> String {
    format!("no:{}", component.label)
}

fn adds(checker: &mut Checker<'_, '_, '_>, entity: &str, root: &SyntaxNode, entry: Facts) {
    let mut rule = Adds {
        checker,
        entity: entity.to_string(),
        found: Vec::new(),
    };
    if !paths::walk(&mut rule, root, entry) {
        return;
    }
    let found = std::mem::take(&mut rule.found);
    for (span, label) in found {
        checker.found.push(AnalyzerDiagnostic::new(
            "RLN2014",
            Severity::Info,
            span,
            format!(
                "Add throws when '{entity}' already has '{label}', and nothing before makes sure it has not: use Set on an entity that exists"
            ),
        ));
    }
}

struct Adds<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    entity: String,
    found: Vec<(TextSpan, String)>,
}

impl Rule for Adds<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        if node.kind() != K::InvocationExpression {
            return;
        }
        let entity = self.entity.clone();
        if let Some((_, name, arguments)) = member_call(node)
            && name.kind() == K::IdentifierName
            && name.text() == "Add"
            && let Some(component) = self.checker.stash_call(node, &entity, &["Add"])
        {
            // `Add(e, out var exists)` does not throw.
            let throws = match arguments.as_slice() {
                [_] => true,
                [_, value] => value.child_tokens().next().is_none(),
                _ => false,
            };
            let key = absent(&component);
            if throws && !facts.contains(&key) {
                let span = node.span();
                if !self.found.iter().any(|(at, _)| *at == span) {
                    self.found.push((span, component.label.clone()));
                }
            }
            facts.remove(&key);
            return;
        }
        if let Some(component) = self.checker.stash_call(node, &entity, &["Remove"]) {
            facts.insert(absent(&component));
        }
        if let Some(component) = self.checker.stash_call(node, &entity, &["Set"]) {
            facts.remove(&absent(&component));
        }
        for component in self.checker.helper_does(node, &entity, &["Remove"]) {
            facts.insert(absent(&component));
        }
        for component in self.checker.helper_does(node, &entity, &["Set", "Add"]) {
            facts.remove(&absent(&component));
        }
    }

    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts) {
        let entity = self.entity.clone();
        if let Some(component) = self.checker.stash_call(condition, &entity, &["Has"]) {
            if value {
                facts.remove(&absent(&component));
            } else {
                facts.insert(absent(&component));
            }
        }
    }
}

/// RLN2015: `Get` after `Set` of the same stash and entity.
struct SetGet<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    found: Vec<(TextSpan, String)>,
}

fn forget_entity(facts: &mut Facts, entity: &str) {
    let suffix = format!("|{entity}");
    facts.retain(|fact| !fact.ends_with(&suffix));
}

impl Rule for SetGet<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        let kind = node.kind();
        if is_assignment(kind) {
            if let Some(left) = node.children().next()
                && left.kind() == K::IdentifierName
            {
                forget_entity(facts, &left.text());
            }
            return;
        }
        if kind == K::Argument
            && node
                .child_tokens()
                .any(|token| matches!(token.kind(), K::OutKeyword | K::RefKeyword))
        {
            if let Some(value) = node.children().last() {
                let name = value
                    .descendant_tokens()
                    .filter(|token| token.kind() == K::IdentifierToken)
                    .last()
                    .map(|token| token.value_text().to_string());
                if let Some(name) = name {
                    forget_entity(facts, &name);
                }
            }
            return;
        }
        if kind == K::VariableDeclarator {
            if let Some(token) = node.child_token_of_kind(K::IdentifierToken) {
                forget_entity(facts, token.value_text());
            }
            return;
        }
        if kind != K::InvocationExpression || facts.len() > 64 {
            return;
        }
        let Some((target, name, arguments)) = member_call(node) else {
            return;
        };
        let Some(stash) = field_name(&target) else {
            return;
        };
        let method = name.text();
        if !matches!(method.as_str(), "Set" | "Get" | "Remove" | "RemoveAll") {
            return;
        }
        if !self.checker.is_stash(&target) {
            return;
        }
        let entity = arguments
            .first()
            .and_then(|argument| argument.children().last())
            .filter(|value| {
                value.kind() == K::IdentifierName
                    && arguments
                        .first()
                        .is_some_and(|argument| is_plain_argument(argument, &value.text()))
            })
            .map(|value| value.text());
        match (method.as_str(), arguments.len(), entity) {
            ("Set", 2, Some(entity)) => {
                facts.insert(format!("{stash}|{entity}"));
            }
            ("Get", 1, Some(entity)) => {
                if facts.contains(&format!("{stash}|{entity}")) {
                    let label = self
                        .checker
                        .stash_component(&target)
                        .map_or_else(|| "the component".to_string(), |it| format!("'{}'", it.label));
                    self.found.push((
                        node.span(),
                        format!(
                            "Get reads back the {label} Set has just given '{entity}': on a new entity take ref var value = ref {stash}.Add({entity}) and fill it, on an existing one set the full value"
                        ),
                    ));
                }
            }
            ("Remove" | "RemoveAll", ..) => {
                let prefix = format!("{stash}|");
                facts.retain(|fact| !fact.starts_with(&prefix));
            }
            _ => {}
        }
    }

    fn assume(&mut self, _: &SyntaxNode, _: bool, _: &mut Facts) {}

    fn enter_loop(&mut self, statement: &SyntaxNode, facts: &mut Facts) {
        if let Some(token) = statement.child_token_of_kind(K::IdentifierToken)
            && matches!(statement.kind(), K::ForEachStatement)
        {
            forget_entity(facts, token.value_text());
        }
    }
}

/// RLN2016, RLN2017 and RLN2018 on `stash.Set(e, value)`.
fn sets(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) {
    let Some((target, method, arguments)) = member_call(call) else {
        return;
    };
    if method.kind() != K::IdentifierName || method.text() != "Set" {
        return;
    }
    let [first, second] = arguments.as_slice() else {
        return;
    };
    let Some(entity) = first.children().last().filter(|value| value.kind() == K::IdentifierName)
    else {
        return;
    };
    let entity = entity.text();
    if !is_plain_argument(first, &entity) || second.child_tokens().next().is_some() {
        return;
    }
    let Some(stash) = field_name(&target) else {
        return;
    };
    let Some(component) = checker.stash_component(&target) else {
        return;
    };
    let Some(value) = second.children().last().map(|value| unparenthesized(&value)) else {
        return;
    };
    let label = component.label.clone();
    match value.kind() {
        K::DefaultLiteralExpression | K::DefaultExpression => {
            if has_plain_set(checker, &target) {
                report_default(checker, &value, &stash, &entity, &label);
            }
        }
        K::ObjectCreationExpression | K::ImplicitObjectCreationExpression => {
            if value
                .child_of_kind(K::ArgumentList)
                .is_some_and(|list| list.children().any(|child| child.kind() == K::Argument))
            {
                return;
            }
            let entries: Vec<SyntaxNode> = value
                .child_of_kind(K::ObjectInitializerExpression)
                .map(|list| list.children().collect())
                .unwrap_or_default();
            let Type::Named { symbol, .. } = checker.view.type_of(&value) else {
                return;
            };
            let Some(declarations) = declarations_of(checker, symbol) else {
                return;
            };
            if entries.is_empty() {
                if has_plain_set(checker, &target) && is_plain_default(&declarations) {
                    report_default(checker, &value, &stash, &entity, &label);
                }
                return;
            }
            rebuilt(checker, &value, &entries, &stash, &entity, &label);
            missing_fields(checker, &value, &entries, symbol, &declarations, &stash, &entity, &label);
        }
        _ => {}
    }
}

fn report_default(
    checker: &mut Checker<'_, '_, '_>,
    value: &SyntaxNode,
    stash: &str,
    entity: &str,
    label: &str,
) {
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2018",
        Severity::Info,
        value.span(),
        format!("the value is the default of '{label}': call {stash}.Set({entity}) instead"),
    ));
}

/// Whether the stash has `Set(entity)`, which sets the default.
fn has_plain_set(checker: &mut Checker<'_, '_, '_>, target: &SyntaxNode) -> bool {
    let Type::Named { symbol, .. } = checker.view.type_of(target) else {
        return false;
    };
    let symbols = checker.view.compilation().symbols();
    symbols.get(symbol).members.iter().any(|member| {
        let member = symbols.get(*member);
        member.name == "Set"
            && member
                .as_method()
                .is_some_and(|method| method.parameters.len() == 1)
    })
}

/// The declarations of a type in the program's source; `None` for a type
/// that has none.
fn declarations_of(checker: &mut Checker<'_, '_, '_>, symbol: SymbolId) -> Option<Vec<SyntaxNode>> {
    let semantic = checker.view.semantic;
    let compilation = checker.view.compilation();
    let mut found = Vec::new();
    for location in &compilation.symbols().get(symbol).locations {
        if !semantic.paths.contains_key(&location.tree) {
            return None;
        }
        let root = compilation.trees().get(location.tree)?.root();
        let token = root.find_token(location.span.start())?;
        let declaration = std::iter::once(token.parent().clone())
            .chain(token.parent().ancestors())
            .find(|node| {
            matches!(
                node.kind(),
                K::StructDeclaration
                    | K::ClassDeclaration
                    | K::RecordDeclaration
                    | K::RecordStructDeclaration
            )
        })?;
        found.push(declaration.clone());
    }
    (!found.is_empty()).then_some(found)
}

/// Whether `new T()` of a type is its default: no parameterless
/// constructor and no field initializer of its own.
fn is_plain_default(declarations: &[SyntaxNode]) -> bool {
    declarations.iter().all(|declaration| {
        declaration.kind() == K::StructDeclaration
            && !declaration.children().any(|member| match member.kind() {
                K::ConstructorDeclaration => member
                    .child_of_kind(K::ParameterList)
                    .is_some_and(|list| list.children().next().is_none()),
                K::FieldDeclaration | K::PropertyDeclaration => {
                    !member.child_tokens().any(|token| {
                        matches!(token.kind(), K::StaticKeyword | K::ConstKeyword)
                    }) && member
                        .descendants()
                        .any(|node| node.kind() == K::EqualsValueClause)
                }
                _ => false,
            })
    })
}

/// RLN2016.
#[allow(clippy::too_many_arguments)]
fn missing_fields(
    checker: &mut Checker<'_, '_, '_>,
    value: &SyntaxNode,
    entries: &[SyntaxNode],
    symbol: SymbolId,
    declarations: &[SyntaxNode],
    stash: &str,
    entity: &str,
    label: &str,
) {
    if !is_plain_default(declarations) {
        return;
    }
    let mut named = HashSet::new();
    for entry in entries {
        let parts: Vec<SyntaxNode> = entry.children().collect();
        match parts.as_slice() {
            [left, _]
                if entry.kind() == K::SimpleAssignmentExpression
                    && left.kind() == K::IdentifierName =>
            {
                named.insert(left.text());
            }
            _ => return,
        }
    }
    let symbols = checker.view.compilation().symbols();
    let mut missing = Vec::new();
    for member in &symbols.get(symbol).members {
        let member = symbols.get(*member);
        let instance = !member.modifiers.contains(Modifiers::STATIC)
            && !member.modifiers.contains(Modifiers::CONST);
        match member.kind {
            SymbolKind::Property if instance => return,
            SymbolKind::Field
                if instance
                    && !member.modifiers.contains(Modifiers::READONLY)
                    && !named.contains(&member.name) =>
            {
                missing.push(format!("'{}'", member.name));
            }
            _ => {}
        }
    }
    if missing.is_empty() {
        return;
    }
    let (fields, verb) = if missing.len() == 1 {
        ("field", "becomes")
    } else {
        ("fields", "become")
    };
    let missing = missing.join(", ");
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2016",
        Severity::Info,
        value.span(),
        format!(
            "Set replaces the whole '{label}': the {fields} {missing} not named here {verb} default; name them, or change only what changes through ref {stash}.Get({entity})"
        ),
    ));
}

/// RLN2017.
fn rebuilt(
    checker: &mut Checker<'_, '_, '_>,
    value: &SyntaxNode,
    entries: &[SyntaxNode],
    stash: &str,
    entity: &str,
    label: &str,
) {
    let reads_back = |node: &SyntaxNode| -> bool {
        let node = unparenthesized(node);
        let node = if node.kind() == K::RefExpression {
            node.children().next().map(|inner| unparenthesized(&inner)).unwrap_or(node)
        } else {
            node
        };
        member_call(&node).is_some_and(|(target, name, arguments)| {
            name.text() == "Get"
                && field_name(&target).as_deref() == Some(stash)
                && matches!(arguments.as_slice(), [only] if is_plain_argument(only, entity))
        })
    };
    let owner = value
        .ancestors()
        .find(|node| is_body_owner(node.kind()) || is_deferred(node.kind()));
    let found = entries
        .iter()
        .filter_map(|entry| entry.children().nth(1))
        .flat_map(|right| right.descendants().collect::<Vec<_>>())
        .any(|node| {
            if reads_back(&node) {
                return true;
            }
            if node.kind() != K::IdentifierName || node.text() == entity {
                return false;
            }
            let Some(owner) = &owner else {
                return false;
            };
            matches!(values_of(owner, &node.text(), false).as_slice(), [given] if reads_back(given))
        });
    if !found {
        return;
    }
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2017",
        Severity::Info,
        value.span(),
        format!(
            "the new '{label}' is built from the one '{entity}' already has: change its fields through ref {stash}.Get({entity}) instead of Set"
        ),
    ));
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILTER, system};

    fn values(id: &str, body: &str) -> Vec<String> {
        system(id, "", &format!("{FILTER}{body}"))
    }

    #[test]
    fn a_copy_where_a_ref_does() {
        assert_eq!(
            values(
                "RLN2012",
                "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); if (h.Value > 0) { } } }"
            ),
            ["_health.Get(e)"]
        );
        let kept = [
            // Written: the copy is meant.
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); h.Value++; } }",
            // Captured by a lambda.
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); System.Func<int> f = () => h.Value; } }",
            // The component may change before the copy is read.
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); Hit(e); if (h.Value > 0) { } } }\n  void Hit(Entity e) { _health.Get(e).Value--; }",
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); _health.Get(e).Value = 0; if (h.Value > 0) { } } }",
            // A ref local.
            "  void OnUpdate() { foreach (var e in _filter) { ref var h = ref _health.Get(e); if (h.Value > 0) { } } }",
            // An async method.
            "  async System.Threading.Tasks.Task Later(Entity e) { var h = _health.Get(e); if (h.Value > 0) { } }",
            // Kept across a structural change of its stash.
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); _health.Remove(e); Use(h); } }\n  static void Use(Health h) { }",
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); var v = h.Value; _health.Remove(e); } }",
            "  void OnUpdate() { foreach (var e in _filter) { var h = _health.Get(e); World.RemoveEntity(e); if (h.Value > 0) { } } }",
            // A conversion.
            "  void OnUpdate() { foreach (var e in _filter) { IComponent h = _health.Get(e); if (h != null) { } } }",
        ];
        for body in kept {
            assert!(values("RLN2012", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn a_copy_written_in_an_async_method() {
        assert_eq!(
            values(
                "RLN2013",
                "  async System.Threading.Tasks.Task Later(Entity e, bool b) { var h = _health.Get(e); h.Value++; if (b) return; _health.Set(e, h); }"
            ),
            ["_health.Get(e)"]
        );
        let kept = [
            "  async System.Threading.Tasks.Task Later(Entity e) { var h = _health.Get(e); h.Value++; _health.Set(e, h); }",
            // Only read.
            "  async System.Threading.Tasks.Task Later(Entity e) { var h = _health.Get(e); if (h.Value > 0) { } }",
            // Handed on: who knows.
            "  async System.Threading.Tasks.Task Later(Entity e) { var h = _health.Get(e); h.Value++; Keep(h); }\n  void Keep(Health h) { }",
            // Not async: no copy needed at all (RLN2012's business).
            "  void Now(Entity e) { var h = _health.Get(e); h.Value++; }",
        ];
        for body in kept {
            assert!(values("RLN2013", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn add_on_an_entity_that_may_have_it() {
        assert_eq!(
            values(
                "RLN2014",
                "  void OnUpdate() { foreach (var e in _filter) { _armor.Add(e); } }"
            ),
            ["_armor.Add(e)"]
        );
        assert_eq!(
            values(
                "RLN2014",
                "  void OnUpdate() { var p = _filter.First(); _armor.Add(p) = new Armor(); }"
            ),
            ["_armor.Add(p)"]
        );
        let kept = [
            "  void OnUpdate() { foreach (var e in _filter) { if (_armor.Has(e)) continue; _armor.Add(e); } }",
            "  void OnUpdate() { foreach (var e in _filter) { if (!_armor.Has(e)) { _armor.Add(e).Value = 1; } } }",
            "  void OnUpdate() { foreach (var e in _filter) { _armor.Remove(e); _armor.Add(e); } }",
            "  void OnUpdate() { foreach (var e in _filter) { _armor.Add(e, out var had); } }",
            // A new entity.
            "  void OnUpdate() { var e = World.CreateEntity(); _armor.Add(e); }",
        ];
        for body in kept {
            assert!(values("RLN2014", body).is_empty(), "{body}");
        }
        // The filter excludes it.
        let body = "  private Filter _bare;\n  void OnAwake() { _bare = World.Filter.With<Health>().Without<Armor>().Build(); }\n  void OnUpdate() { foreach (var e in _bare) { _armor.Add(e); } }";
        assert!(system("RLN2014", "", body).is_empty());
    }

    #[test]
    fn get_right_after_set() {
        assert_eq!(
            values(
                "RLN2015",
                "  void OnUpdate() { foreach (var e in _filter) { _armor.Set(e, new Armor { Value = 1 }); ref var a = ref _armor.Get(e); a.Value++; } }"
            ),
            ["_armor.Get(e)"]
        );
        let kept = [
            // Set on one path only: the usual "make sure it is there".
            "  void OnUpdate() { foreach (var e in _filter) { if (!_armor.Has(e)) _armor.Set(e, new Armor { Value = 1 }); _armor.Get(e).Value++; } }",
            // Another entity.
            "  void OnUpdate(Entity o) { foreach (var e in _filter) { _armor.Set(e, new Armor { Value = 1 }); _armor.Get(o).Value++; } }",
            // The entity given another value between.
            "  void OnUpdate(Entity e) { _armor.Set(e, new Armor { Value = 1 }); e = World.CreateEntity(); _armor.Get(e).Value++; }",
            // Removed between.
            "  void OnUpdate(Entity e) { _armor.Set(e, new Armor { Value = 1 }); _armor.Remove(e); _armor.Get(e); }",
        ];
        for body in kept {
            assert!(values("RLN2015", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn set_of_a_value_that_leaves_fields_out() {
        let fields = "  public struct Pair : IComponent { public int A; public int B; public static int Count; public const int Max = 2; }\n  private Stash<Pair> _pair;\n";
        assert_eq!(
            values(
                "RLN2016",
                &format!("{fields}  void Run(Entity e) {{ _pair.Set(e, new Pair {{ A = 1 }}); }}")
            ),
            ["new Pair { A = 1 }"]
        );
        let kept = [
            format!("{fields}  void Run(Entity e) {{ _pair.Set(e, new Pair {{ A = 1, B = 2 }}); }}"),
            // A constructor with arguments.
            "  public struct Two : IComponent { public int A; public int B; public Two(int a) { A = a; B = 0; } }\n  private Stash<Two> _two;\n  void Run(Entity e) { _two.Set(e, new Two(1) { A = 2 }); }".to_string(),
            // A property may be what is backed.
            "  public struct Prop : IComponent { public int A; public int B { get; set; } }\n  private Stash<Prop> _prop;\n  void Run(Entity e) { _prop.Set(e, new Prop { A = 1 }); }".to_string(),
        ];
        for body in &kept {
            assert!(values("RLN2016", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn set_of_a_value_built_from_the_one_there() {
        let fields = "  public struct Pair : IComponent { public int A; public int B; }\n  private Stash<Pair> _pair;\n";
        assert_eq!(
            values(
                "RLN2017",
                &format!(
                    "{fields}  void Run(Entity e) {{ _pair.Set(e, new Pair {{ A = _pair.Get(e).A + 1, B = 2 }}); }}"
                )
            ),
            ["new Pair { A = _pair.Get(e).A + 1, B = 2 }"]
        );
        assert_eq!(
            values(
                "RLN2017",
                &format!(
                    "{fields}  void Run(Entity e) {{ ref var p = ref _pair.Get(e); _pair.Set(e, new Pair {{ A = p.A + 1, B = p.B }}); }}"
                )
            ),
            ["new Pair { A = p.A + 1, B = p.B }"]
        );
        let kept = [
            format!(
                "{fields}  void Run(Entity e, Entity o) {{ _pair.Set(e, new Pair {{ A = _pair.Get(o).A, B = 2 }}); }}"
            ),
            format!("{fields}  void Run(Entity e, int a) {{ _pair.Set(e, new Pair {{ A = a, B = 2 }}); }}"),
        ];
        for body in &kept {
            assert!(values("RLN2017", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn set_of_a_default_value() {
        let bodies = [
            ("  void Run(Entity e) { _dead.Set(e, default); }", "default"),
            ("  void Run(Entity e) { _dead.Set(e, new Dead()); }", "new Dead()"),
            ("  void Run(Entity e) { _dead.Set(e, new Dead { }); }", "new Dead { }"),
            ("  void Run(Entity e) { _armor.Set(e, new()); }", "new()"),
        ];
        for (body, expected) in bodies {
            let body = format!("  private Stash<Dead> _dead;\n{body}");
            assert_eq!(values("RLN2018", &body), [expected], "{body}");
        }
        let kept = [
            "  void Run(Entity e) { _armor.Set(e, new Armor { Value = 1 }); }",
            "  void Run(Entity e) { _armor.Set(e, new Armor()); _armor.Set(e); }\n  public struct Made : IComponent { public int A; public Made() { A = 1; } }\n  private Stash<Made> _made;\n  void Make(Entity e) { _made.Set(e, new Made()); }",
        ];
        for body in kept {
            let found = values("RLN2018", body);
            assert!(found.iter().all(|it| it == "new Armor()"), "{body}: {found:?}");
        }
    }
}
