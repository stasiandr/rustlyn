//! RLN2005: an entity that may have been destroyed, used with a stash.
//!
//! A stash's `Get`, `Has`, `Set`, `Add` and `Remove` throw on an entity
//! that has been destroyed. The entity a filter yields this tick is alive;
//! one kept somewhere is not known to be: read from a field (of the
//! system, or of a component: `link.Owner`), captured by a callback that
//! runs later, or held across an `await` (or a coroutine's `yield return`).
//! Such an entity has to be checked with `World.IsDisposed(entity)` (or
//! `entity.IsDisposed()`, `World.Has(entity)`) on the way to the stash
//! call. A stash's own `Has` is no check (it throws too), and neither is a
//! comparison with `default`.
//!
//! What counts as a check is a condition on the path, as RLN2001 takes
//! them; a call of a method the entity is handed to inside a condition
//! (`if (!IsAlive(_target)) return;`) counts as one either way. A callback
//! is a lambda subscribed with `+=`, stored in a field or property, or
//! handed to a method named `On…`, `AddListener`, `Subscribe` or
//! `ContinueWith`; a lambda handed elsewhere (a LINQ query) may run at once
//! and is not judged.

use std::collections::{HashMap, HashSet};

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::SymbolKind;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::super::super::Resolved;
use super::paths::{self, Facts, Join, Rule};
use super::{AnalyzerDiagnostic, Checker, bodies, member_call, syntax_label, unparenthesized};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    for (owner, body) in bodies(root) {
        let lambda = matches!(
            owner.kind(),
            K::ParenthesizedLambdaExpression
                | K::SimpleLambdaExpression
                | K::AnonymousMethodExpression
        );
        if lambda && !is_callback(&owner) {
            continue;
        }
        let mut rule = Liveness {
            checker,
            owner: owner.clone(),
            lambda,
            tracked: HashSet::new(),
            why: HashMap::new(),
            found: Vec::new(),
        };
        let mut entry = Facts::new();
        for parameter in parameters(&owner) {
            entry.insert(alive(&parameter));
            rule.tracked.insert(parameter);
        }
        if !paths::walk(&mut rule, &body, entry) {
            continue;
        }
        let found = std::mem::take(&mut rule.found);
        for (span, message) in found {
            checker.found.push(AnalyzerDiagnostic::new(
                "RLN2005",
                Severity::Warning,
                span,
                message,
            ));
        }
    }
}

/// The names of the `Entity` parameters of a method or a lambda.
fn parameters(owner: &SyntaxNode) -> Vec<String> {
    let mut found = Vec::new();
    let list: Vec<SyntaxNode> = match owner.kind() {
        K::SimpleLambdaExpression => owner
            .children()
            .filter(|child| child.kind() == K::Parameter)
            .collect(),
        _ => owner
            .child_of_kind(K::ParameterList)
            .map(|list| {
                list.children()
                    .filter(|child| child.kind() == K::Parameter)
                    .collect()
            })
            .unwrap_or_default(),
    };
    for parameter in list {
        let typed = parameter
            .children()
            .find(|child| child.kind() != K::AttributeList);
        // A lambda's parameter without a type is the delegate's: it is
        // what the caller hands in now.
        if typed.is_none_or(|ty| syntax_label(&ty) == "Entity")
            && let Some(name) = parameter.child_token_of_kind(K::IdentifierToken)
        {
            found.push(name.value_text().to_string());
        }
    }
    found
}

/// Whether a lambda runs later than where it is written: subscribed,
/// stored, or handed to a method that calls back.
fn is_callback(lambda: &SyntaxNode) -> bool {
    let Some(parent) = lambda.parent() else {
        return false;
    };
    match parent.kind() {
        K::AddAssignmentExpression | K::SimpleAssignmentExpression => {
            parent.children().last().as_ref() == Some(lambda)
        }
        K::Argument => {
            let Some(call) = parent.parent().and_then(|list| list.parent()) else {
                return false;
            };
            if call.kind() != K::InvocationExpression {
                return false;
            }
            let Some(callee) = call.children().next() else {
                return false;
            };
            let name = match callee.kind() {
                K::SimpleMemberAccessExpression => callee.children().last(),
                K::IdentifierName | K::GenericName => Some(callee),
                _ => None,
            };
            let Some(name) = name.and_then(|name| name.first_token()) else {
                return false;
            };
            let name = name.value_text();
            (name.starts_with("On") && name.chars().nth(2).is_some_and(char::is_uppercase))
                || matches!(name, "AddListener" | "Subscribe" | "ContinueWith")
        }
        _ => false,
    }
}

fn alive(key: &str) -> String {
    format!("alive:{key}")
}

/// How an entity is named where it is used.
enum Key {
    /// A local or a parameter.
    Local(String),
    /// A field or property, of the type or of a component: by its text.
    Stored(String),
}

struct Liveness<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    owner: SyntaxNode,
    lambda: bool,
    /// Locals and parameters holding an entity whose origin is known.
    tracked: HashSet<String>,
    /// Why a name is not known to be alive, for the message.
    why: HashMap<String, String>,
    found: Vec<(TextSpan, String)>,
}

impl Liveness<'_, '_, '_, '_> {
    fn key(&mut self, node: &SyntaxNode) -> Option<Key> {
        let node = unparenthesized(node);
        match node.kind() {
            K::IdentifierName => {
                let token = node.first_token()?;
                match self.checker.view.resolve(&token)? {
                    Resolved::Local { span, .. } => {
                        let name = node.text();
                        // A local of the code around a callback.
                        if self.lambda
                            && !self.owner.span().contains_span(span)
                            && !self.tracked.contains(&name)
                            && self.is_entity(&node)
                        {
                            self.tracked.insert(name.clone());
                            self.why.insert(
                                name.clone(),
                                "it is captured by a callback that runs later".to_string(),
                            );
                        }
                        Some(Key::Local(name))
                    }
                    Resolved::Symbol(symbol) => {
                        let kind = self.checker.view.compilation().symbols().get(symbol).kind;
                        match kind {
                            SymbolKind::Parameter | SymbolKind::Local => {
                                Some(Key::Local(node.text()))
                            }
                            SymbolKind::Field | SymbolKind::Property => {
                                (!self.is_aspect_member(symbol) && self.is_entity(&node))
                                    .then(|| Key::Stored(node.text()))
                            }
                            _ => None,
                        }
                    }
                }
            }
            K::SimpleMemberAccessExpression => {
                let name = node.children().last()?;
                let token = name.first_token()?;
                let Resolved::Symbol(symbol) = self.checker.view.resolve(&token)? else {
                    return None;
                };
                let kind = self.checker.view.compilation().symbols().get(symbol).kind;
                if !matches!(kind, SymbolKind::Field | SymbolKind::Property)
                    || self.handed_in(&node)
                    || self.is_aspect_member(symbol)
                    || !self.is_entity(&node)
                {
                    return None;
                }
                let text: String = node.text().chars().filter(|c| !c.is_whitespace()).collect();
                Some(Key::Stored(
                    text.strip_prefix("this.")
                        .map_or(text.clone(), str::to_string),
                ))
            }
            _ => None,
        }
    }

    /// Whether a member is the `Entity` of a Morpeh aspect (a type that
    /// implements `IAspect`): the entity the aspect was made for now.
    fn is_aspect_member(&self, member: rustlyn_semantics::SymbolId) -> bool {
        let semantic = self.checker.view.semantic;
        let symbols = semantic.compilation.symbols();
        let Some(container) = symbols.get(member).container else {
            return false;
        };
        symbols.get(container).locations.iter().any(|location| {
            semantic
                .compilation
                .trees()
                .get(location.tree)
                .and_then(|tree| tree.root().find_token(location.span.start()))
                .and_then(|token| {
                    std::iter::once(token.parent().clone())
                        .chain(token.parent().ancestors())
                        .find(|node| {
                            matches!(
                                node.kind(),
                                K::StructDeclaration
                                    | K::ClassDeclaration
                                    | K::RecordStructDeclaration
                            )
                        })
                        .and_then(|declaration| declaration.child_of_kind(K::BaseList))
                })
                .is_some_and(|bases| bases.text().contains("IAspect"))
        })
    }

    /// Whether a member access starts at a parameter (`aspect.Entity` of
    /// what the caller handed in, whose origin is the caller's), or at a
    /// local given the result of a call that is not a stash's (`result.Player`
    /// of what a query found now).
    fn handed_in(&mut self, access: &SyntaxNode) -> bool {
        let mut root = access.clone();
        while matches!(
            root.kind(),
            K::SimpleMemberAccessExpression | K::ParenthesizedExpression
        ) {
            let Some(inner) = root.children().next() else {
                return false;
            };
            root = inner;
        }
        if root.kind() != K::IdentifierName {
            return false;
        }
        let Some(token) = root.first_token() else {
            return false;
        };
        match self.checker.view.resolve(&token) {
            Some(Resolved::Symbol(symbol)) => {
                self.checker.view.compilation().symbols().get(symbol).kind == SymbolKind::Parameter
            }
            Some(Resolved::Local { span, .. }) => {
                let Some(token) = self.checker.view.root.find_token(span.start()) else {
                    return false;
                };
                let declaration = token.parent().clone();
                match declaration.kind() {
                    K::Parameter => true,
                    K::VariableDeclarator => {
                        let Some(value) = super::initializer(&declaration) else {
                            return false;
                        };
                        let call = unparenthesized(&value);
                        let call = if call.kind() == K::RefExpression {
                            call.children()
                                .next()
                                .map_or(call, |inner| unparenthesized(&inner))
                        } else {
                            call
                        };
                        call.kind() == K::InvocationExpression
                            && !member_call(&call).is_some_and(|(target, name, _)| {
                                name.text() == "Get" && self.checker.is_stash(&target)
                            })
                    }
                    _ => false,
                }
            }
            None => false,
        }
    }

    /// A liveness check of an entity as a value: `World.IsDisposed(x)`,
    /// `x.IsDisposed()`, maybe negated. The key and whether it is true when
    /// the entity is alive.
    fn liveness_check(&mut self, node: &SyntaxNode) -> Option<(String, bool)> {
        let node = unparenthesized(node);
        if node.kind() == K::LogicalNotExpression {
            let (key, alive) = self.liveness_check(&node.children().next()?)?;
            return Some((key, !alive));
        }
        let (target, name, arguments) = member_call(&node)?;
        if !matches!(name.text().as_str(), "IsDisposed" | "IsNullOrDisposed") {
            return None;
        }
        let checked = match arguments.as_slice() {
            [entity] => entity.children().last()?,
            [] => target,
            _ => return None,
        };
        match self.key(&checked)? {
            Key::Local(key) | Key::Stored(key) => Some((key, false)),
        }
    }

    fn is_entity(&mut self, node: &SyntaxNode) -> bool {
        self.checker.is_of_type(node, "Entity")
    }

    /// A local given a value: what is known of it after.
    fn given(&mut self, name: &str, value: &SyntaxNode, facts: &mut Facts) {
        let value = unparenthesized(value);
        facts.remove(&alive(name));
        match self.key(&value) {
            Some(Key::Local(other)) => {
                if facts.contains(&alive(&other)) || !self.tracked.contains(&other) {
                    facts.insert(alive(name));
                } else if let Some(why) = self.why.get(&other).cloned() {
                    self.why.insert(name.to_string(), why);
                }
                self.tracked.insert(name.to_string());
            }
            Some(Key::Stored(text)) => {
                if facts.contains(&alive(&text)) {
                    facts.insert(alive(name));
                } else {
                    self.why
                        .insert(name.to_string(), format!("it is read from '{text}'"));
                }
                self.tracked.insert(name.to_string());
            }
            None => {
                if matches!(
                    value.kind(),
                    K::InvocationExpression
                        | K::ObjectCreationExpression
                        | K::ImplicitObjectCreationExpression
                ) {
                    // A call's result: just made or just found.
                    facts.insert(alive(name));
                    self.tracked.insert(name.to_string());
                } else {
                    self.tracked.remove(name);
                }
            }
        }
    }

    fn report(&mut self, at: &SyntaxNode, key: &str, why: String) {
        let span = at.span();
        if self.found.iter().any(|(it, _)| *it == span) {
            return;
        }
        self.found.push((
            span,
            format!(
                "'{key}' may be an entity destroyed since ({why}): a stash call on a destroyed entity throws; check World.IsDisposed({key}) first",
            ),
        ));
    }
}

impl Rule for Liveness<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        match node.kind() {
            K::AwaitExpression | K::YieldReturnStatement => {
                let what = if node.kind() == K::AwaitExpression {
                    "an await is between"
                } else {
                    "a yield return is between"
                };
                let keys: Vec<String> = facts
                    .iter()
                    .filter_map(|fact| fact.strip_prefix("alive:").map(str::to_string))
                    .collect();
                for key in keys {
                    facts.remove(&alive(&key));
                    self.why.insert(key, what.to_string());
                }
                // Locals and parameters not checked are now the same.
                for name in self.tracked.clone() {
                    self.why.entry(name).or_insert_with(|| what.to_string());
                }
            }
            K::VariableDeclarator => {
                let Some(name) = node.child_token_of_kind(K::IdentifierToken) else {
                    return;
                };
                let name = name.value_text().to_string();
                let Some(value) = node
                    .child_of_kind(K::EqualsValueClause)
                    .and_then(|clause| clause.children().last())
                else {
                    return;
                };
                if self.is_entity(&value) {
                    self.given(&name, &value, facts);
                } else {
                    self.tracked.remove(&name);
                }
            }
            K::DeclarationExpression => {
                // `out var entity`: what a `TryGet` found now.
                if let Some(name) = node
                    .descendant_tokens()
                    .filter(|token| token.kind() == K::IdentifierToken)
                    .last()
                {
                    let name = name.value_text().to_string();
                    facts.insert(alive(&name));
                    self.tracked.insert(name);
                }
            }
            K::SimpleAssignmentExpression => {
                let parts: Vec<SyntaxNode> = node.children().collect();
                let [left, right] = parts.as_slice() else {
                    return;
                };
                match self.key(left) {
                    Some(Key::Local(name)) => {
                        if self.is_entity(right) {
                            self.given(&name, right, facts);
                        }
                    }
                    Some(Key::Stored(text)) => {
                        let fresh =
                            matches!(unparenthesized(right).kind(), K::InvocationExpression);
                        if fresh {
                            facts.insert(alive(&text));
                        } else {
                            facts.remove(&alive(&text));
                        }
                    }
                    None => {}
                }
            }
            K::Argument => {
                // `out entity` given by a call.
                if node.child_token_of_kind(K::OutKeyword).is_some()
                    && let Some(value) = node.children().last()
                    && value.kind() == K::IdentifierName
                {
                    let name = value.text();
                    facts.insert(alive(&name));
                    self.tracked.insert(name);
                }
            }
            K::InvocationExpression => {
                // `Guard.ThrowIf(World.IsDisposed(x), …)`, `Assert(!x.IsDisposed())`:
                // a call handed a liveness check goes on only if it holds.
                if let Some(list) = node.child_of_kind(K::ArgumentList) {
                    let values: Vec<SyntaxNode> = list
                        .children()
                        .filter(|child| child.kind() == K::Argument)
                        .filter_map(|argument| argument.children().last())
                        .collect();
                    for value in values {
                        if let Some((key, _)) = self.liveness_check(&value) {
                            facts.insert(alive(&key));
                        }
                    }
                }
                let Some((target, name, arguments)) = member_call(node) else {
                    return;
                };
                if name.kind() != K::IdentifierName
                    || !matches!(
                        name.text().as_str(),
                        "Get" | "Has" | "Set" | "Add" | "Remove"
                    )
                {
                    return;
                }
                let Some(argument) = arguments.first() else {
                    return;
                };
                if argument.child_tokens().next().is_some() {
                    return;
                }
                let Some(value) = argument.children().last() else {
                    return;
                };
                let Some(key) = self.key(&value) else {
                    return;
                };
                if !self.checker.is_stash(&target) {
                    return;
                }
                let (key, why) = match key {
                    Key::Local(name) => {
                        if !self.tracked.contains(&name) || facts.contains(&alive(&name)) {
                            return;
                        }
                        let why = self.why.get(&name).cloned();
                        (name, why)
                    }
                    Key::Stored(text) => {
                        if facts.contains(&alive(&text)) {
                            return;
                        }
                        let why = self
                            .why
                            .get(&text)
                            .cloned()
                            .unwrap_or_else(|| "it is kept in a field".to_string());
                        (text, Some(why))
                    }
                };
                let Some(why) = why else {
                    return;
                };
                self.report(node, &key, why);
                // One finding a path is enough.
                facts.insert(alive(&key));
            }
            _ => {}
        }
    }

    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts) {
        if condition.kind() != K::InvocationExpression {
            return;
        }
        let Some(list) = condition.child_of_kind(K::ArgumentList) else {
            return;
        };
        let arguments: Vec<SyntaxNode> = list
            .children()
            .filter(|child| child.kind() == K::Argument)
            .filter_map(|argument| argument.children().last())
            .collect();
        if let Some((target, name, _)) = member_call(condition)
            && name.kind() == K::IdentifierName
        {
            match name.text().as_str() {
                "IsDisposed" | "IsNullOrDisposed" => {
                    let checked = match arguments.as_slice() {
                        [entity] => Some(entity.clone()),
                        [] => Some(target),
                        _ => None,
                    };
                    if !value
                        && let Some(checked) = checked
                        && let Some(key) = self.key(&checked)
                    {
                        let key = match key {
                            Key::Local(name) | Key::Stored(name) => name,
                        };
                        facts.insert(alive(&key));
                    }
                    return;
                }
                "Has" | "Get" | "Set" | "Add" | "Remove" if self.checker.is_stash(&target) => {
                    return;
                }
                "Has" if self.checker.is_of_type(&target, "World") => {
                    if value
                        && let [entity] = arguments.as_slice()
                        && let Some(Key::Local(key) | Key::Stored(key)) = self.key(entity)
                    {
                        facts.insert(alive(&key));
                    }
                    return;
                }
                _ => {}
            }
        }
        // A method the entity is handed to in a condition may check it.
        for argument in &arguments {
            if let Some(Key::Local(key) | Key::Stored(key)) = self.key(argument) {
                facts.insert(alive(&key));
            }
        }
    }

    fn enter_loop(&mut self, statement: &SyntaxNode, facts: &mut Facts) {
        if statement.kind() == K::ForEachStatement
            && let Some(name) = statement.child_token_of_kind(K::IdentifierToken)
        {
            let name = name.value_text().to_string();
            facts.insert(alive(&name));
            self.tracked.insert(name);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILTER, system};

    fn live(body: &str) -> Vec<String> {
        system(
            "RLN2005",
            "",
            &format!("{FILTER}  private Stash<Link> _link;\n  private Entity _target;\n{body}"),
        )
    }

    #[test]
    fn an_entity_kept_in_a_field_is_checked_first() {
        assert_eq!(
            live("  void OnUpdate() { _health.Get(_target).Value++; }"),
            ["_health.Get(_target)"]
        );
        assert_eq!(
            live(
                "  void OnUpdate() { foreach (var e in _filter) { var owner = _link.Get(e).Owner; _health.Get(owner).Value++; } }"
            ),
            ["_health.Get(owner)"]
        );
        assert_eq!(
            live(
                "  void OnUpdate() { foreach (var e in _filter) { ref var link = ref _link.Get(e); if (_health.Has(link.Owner)) { } } }"
            ),
            ["_health.Has(link.Owner)"]
        );
        // A comparison with default does not tell a destroyed entity.
        assert_eq!(
            live(
                "  void OnUpdate() { if (_target.Equals(default(Entity))) return; _health.Get(_target).Value++; }"
            ),
            ["_health.Get(_target)"]
        );
    }

    #[test]
    fn a_liveness_check_on_the_path_is_enough() {
        let bodies = [
            "  void OnUpdate() { if (World.IsDisposed(_target)) return; _health.Get(_target).Value++; }",
            "  void OnUpdate() { if (!World.IsDisposed(_target)) { _health.Get(_target).Value++; } }",
            "  void OnUpdate() { if (_target.IsDisposed() || !_health.Has(_target)) return; _health.Get(_target).Value++; }",
            "  void OnUpdate() { foreach (var e in _filter) { var owner = _link.Get(e).Owner; if (World.IsDisposed(owner)) continue; _health.Get(owner).Value++; } }",
            "  void OnUpdate() { if (!World.Has(_target)) return; _health.Get(_target).Value++; }",
            "  void OnUpdate() { if (!Alive(_target)) return; _health.Get(_target).Value++; }\n  bool Alive(Entity e) => !World.IsDisposed(e);",
            // The entity of the iteration, one just made, a parameter.
            "  void OnUpdate() { foreach (var e in _filter) { _health.Get(e).Value++; } }",
            "  void OnUpdate() { var made = World.CreateEntity(); _health.Set(made, new Health()); }",
            "  void Hit(Entity e) { _health.Get(e).Value++; }",
            // Asserted by a call that throws otherwise.
            "  void OnUpdate() { Guard(!World.IsDisposed(_target)); _health.Get(_target).Value++; }\n  void Guard(bool ok) { }",
            // A member of what a caller handed in, or of a call's result.
            "  void Hit(Link link) { _health.Get(link.Owner).Value++; }",
            "  void OnUpdate() { var found = Find(); _health.Get(found.Owner).Value++; }\n  Link Find() => default;",
            // An aspect's own entity.
            "  public interface IAspect { Entity Entity { get; set; } }\n  public struct Ped : IAspect { public Entity Entity { get; set; } public int Hp(Stash<Health> s) => s.Get(Entity).Value; }",
            // Given a fresh value before the use.
            "  void OnUpdate() { _target = World.CreateEntity(); _health.Set(_target, new Health()); }",
        ];
        for body in bodies {
            assert!(live(body).is_empty(), "{body}");
        }
    }

    #[test]
    fn a_check_that_does_not_hold_on_every_path_is_no_check() {
        assert_eq!(
            live(
                "  void OnUpdate(bool b) { if (b && World.IsDisposed(_target)) return; _health.Get(_target).Value++; }"
            ),
            ["_health.Get(_target)"]
        );
        // A stash's own Has throws on a destroyed entity too.
        assert_eq!(
            live(
                "  void OnUpdate() { if (!_health.Has(_target)) return; _health.Get(_target).Value++; }"
            ),
            ["_health.Has(_target)"]
        );
    }

    #[test]
    fn an_await_or_a_callback_makes_any_entity_old() {
        assert_eq!(
            live(
                "  async System.Threading.Tasks.Task Load(Entity e) { _health.Get(e).Value++; await System.Threading.Tasks.Task.Yield(); _health.Get(e).Value++; }"
            ),
            ["_health.Get(e)"]
        );
        assert_eq!(
            live(
                "  public event System.Action Done;\n  void OnUpdate() { foreach (var e in _filter) { Done += () => _health.Get(e).Value++; } }"
            ),
            ["_health.Get(e)"]
        );
        // Checked inside the callback; a lambda that runs at once.
        let bodies = [
            "  public event System.Action Done;\n  void OnUpdate() { foreach (var e in _filter) { Done += () => { if (World.IsDisposed(e)) return; _health.Get(e).Value++; }; } }",
            "  void OnUpdate() { foreach (var e in _filter) { System.Func<bool> now = () => _health.Has(e); Run(() => _health.Get(e)); } }\n  void Run(System.Action a) { a(); }",
        ];
        for body in bodies {
            assert!(live(body).is_empty(), "{body}");
        }
    }
}
