//! RLN2011: a component removed, then read with a plain `Get` in a later
//! loop over a filter that has it in `With<>`.
//!
//! A filter changes when the world commits, not when a stash does: after
//! `stash.Remove(e)` (or `RemoveAll()`) the filters that had the entity
//! still yield it until the next commit, and `stash.Get(e)` of it throws.
//! The rule follows a method's paths: a removal (in a loop over a filter,
//! or of any entity), then, with no `World.Commit()` between, a loop over
//! a filter `With<>` the component whose iteration `Get`s it from its
//! entity with no check (as RLN2001 counts one). A call of a method of the
//! same type is looked into once: the removals it makes and the loops it
//! runs count where it is called. Two loops whose filters cannot share an
//! entity (one has `With<A>`, the other `Without<A>`) are not reported,
//! nor a `Get` in the same loop as the removal.

use std::collections::{HashMap, HashSet};

use rustlyn_diagnostics::Severity;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::paths::{self, Facts, Join, Rule, is_deferred};
use super::{
    AnalyzerDiagnostic, Checker, Component, Shape, Source, bodies, deferred, field_name,
    is_plain_argument, iteration, member_call, type_declaration,
};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("Remove") {
        return;
    }
    for (owner, body) in bodies(root) {
        if owner.kind() != K::MethodDeclaration {
            continue;
        }
        let Some(declaration) = type_declaration(&owner) else {
            continue;
        };
        let mut rule = Stale {
            checker,
            declaration,
            body: body.clone(),
            loops: HashMap::new(),
            found: Vec::new(),
        };
        if !paths::walk(&mut rule, &body, Facts::new()) {
            continue;
        }
        let found = std::mem::take(&mut rule.found);
        for (span, message) in found {
            checker.found.push(AnalyzerDiagnostic::new(
                "RLN2011",
                Severity::Warning,
                span,
                message,
            ));
        }
    }
}

struct Stale<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    declaration: SyntaxNode,
    body: SyntaxNode,
    /// What the filter of each removing loop promises, by its key.
    loops: HashMap<String, Option<Shape>>,
    found: Vec<(TextSpan, String)>,
}

fn removed(component: &Component, key: &str) -> String {
    format!("rm:{}@{key}", component.label)
}

/// Whether two filters can yield no entity in common.
fn disjoint(one: &Shape, two: &Shape) -> bool {
    one.with
        .iter()
        .any(|it| two.without.iter().any(|other| other.same(it)))
        || one
            .without
            .iter()
            .any(|it| two.with.iter().any(|other| other.same(it)))
}

impl Stale<'_, '_, '_, '_> {
    /// The loop over a filter around `node`, inside `within`, whose entity
    /// is `entity`: its statement, filter name and shape.
    fn loop_of(
        &mut self,
        node: &SyntaxNode,
        within: &SyntaxNode,
        entity: &str,
    ) -> Option<(SyntaxNode, String, Option<Shape>)> {
        for ancestor in node.ancestors() {
            if ancestor == *within || is_deferred(ancestor.kind()) {
                return None;
            }
            if let Some((name, collection, _)) = iteration(&ancestor)
                && name == entity
            {
                let (filter, shape) = self.checker.any_filter(&collection)?;
                return Some((ancestor.clone(), filter, shape));
            }
        }
        None
    }

    /// The removal `call` makes: its component and the entity it is given.
    fn removal(&mut self, call: &SyntaxNode) -> Option<(Component, Option<String>)> {
        let (_, component) = self.checker.stash_op(call, &["Remove", "RemoveAll"])?;
        let (_, name, arguments) = member_call(call)?;
        match (name.text().as_str(), arguments.as_slice()) {
            ("RemoveAll", []) => Some((component, None)),
            ("Remove", [argument]) => {
                let entity = argument
                    .children()
                    .last()
                    .filter(|value| value.kind() == K::IdentifierName)
                    .map(|value| value.text())
                    .filter(|entity| is_plain_argument(argument, entity));
                Some((component, entity))
            }
            _ => None,
        }
    }

    /// Records the removal `call` makes inside `within`, under `key` when
    /// it is not in a loop over a filter there. `site` is the call of the
    /// method `within` is the body of, when it is not the walked body: a
    /// removal there of the entity a loop around the call hands it belongs
    /// to that loop.
    fn record(
        &mut self,
        call: &SyntaxNode,
        within: &SyntaxNode,
        key: &str,
        site: Option<&SyntaxNode>,
        facts: &mut Facts,
    ) {
        let Some((component, entity)) = self.removal(call) else {
            return;
        };
        let place = entity.and_then(|entity| self.loop_of(call, within, &entity));
        let (key, shape) = match place {
            Some((statement, _, shape)) => (format!("{key}{}", statement.span().start()), shape),
            None => match site.and_then(|site| self.handing_loop(site)) {
                Some((statement, shape)) => (statement.span().start().to_string(), shape),
                None => (format!("{key}-"), None),
            },
        };
        self.loops.insert(key.clone(), shape);
        facts.insert(removed(&component, &key));
    }

    /// The loop over a filter around a call, in the walked body, whose
    /// entity the call is handed.
    fn handing_loop(&mut self, site: &SyntaxNode) -> Option<(SyntaxNode, Option<Shape>)> {
        let arguments: Vec<SyntaxNode> = site
            .child_of_kind(K::ArgumentList)?
            .children()
            .filter(|child| child.kind() == K::Argument)
            .collect();
        let body = self.body.clone();
        for ancestor in site.ancestors() {
            if ancestor == body || is_deferred(ancestor.kind()) {
                return None;
            }
            if let Some((entity, collection, _)) = iteration(&ancestor)
                && arguments
                    .iter()
                    .any(|argument| is_plain_argument(argument, &entity))
            {
                let (_, shape) = self.checker.any_filter(&collection)?;
                return Some((ancestor.clone(), shape));
            }
        }
        None
    }

    /// A plain `Get` inside a loop over a filter `With<>` its component,
    /// after a removal of it from another loop: the message to report.
    fn stale_get(
        &mut self,
        call: &SyntaxNode,
        within: &SyntaxNode,
        facts: &Facts,
        enclosing: &HashSet<String>,
    ) -> Option<String> {
        let (_, name, arguments) = member_call(call)?;
        if name.kind() != K::IdentifierName || name.text() != "Get" {
            return None;
        }
        let [argument] = arguments.as_slice() else {
            return None;
        };
        let entity = argument.children().last()?;
        if entity.kind() != K::IdentifierName {
            return None;
        }
        let entity = entity.text();
        let component = self.checker.plain_get(call, &entity)?;
        let (statement, filter, shape) = self.loop_of(call, within, &entity)?;
        let shape = shape?;
        if !shape.with.iter().any(|it| it.same(&component)) {
            return None;
        }
        let prefix = format!("rm:{}@", component.label);
        let live = facts.iter().any(|fact| {
            fact.strip_prefix(&prefix).is_some_and(|key| {
                !enclosing.contains(key)
                    && self
                        .loops
                        .get(key.trim_end_matches('^'))
                        .and_then(Option::as_ref)
                        .is_none_or(|removing| !disjoint(removing, &shape))
            })
        });
        if !live {
            return None;
        }
        let scope = statement.children().last()?;
        let source = Source {
            name: entity,
            filter: filter.clone(),
            shape: shape.clone(),
            from: scope.span().start(),
            scope,
            through: None,
        };
        if self.checker.guarded(call, &source, &component) {
            return None;
        }
        let label = &component.label;
        Some(format!(
            "'{label}' is removed earlier in this update, and '{filter}' still yields those entities until the next commit: this Get throws on them; check Has first, or commit between"
        ))
    }

    fn push(&mut self, span: TextSpan, message: String) {
        if !self.found.iter().any(|(at, _)| *at == span) {
            self.found.push((span, message));
        }
    }

    /// The single method of the type `call` calls by its bare name.
    fn callee(&self, call: &SyntaxNode) -> Option<SyntaxNode> {
        let name = field_name(&call.children().next()?)?;
        let methods: Vec<SyntaxNode> = self
            .declaration
            .children()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == name)
            })
            .collect();
        let [method] = methods.as_slice() else {
            return None;
        };
        method
            .children()
            .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause))
    }
}

fn is_commit(call: &SyntaxNode) -> bool {
    member_call(call).is_some_and(|(_, name, arguments)| name.text() == "Commit" && arguments.is_empty())
}

impl Rule for Stale<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::Any
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        if node.kind() != K::InvocationExpression {
            return;
        }
        if is_commit(node) {
            facts.retain(|fact| !fact.starts_with("rm:"));
            return;
        }
        let body = self.body.clone();
        if self.removal(node).is_some() {
            self.record(node, &body, "", None, facts);
            return;
        }
        if facts.iter().any(|fact| fact.starts_with("rm:")) {
            let enclosing: HashSet<String> = node
                .ancestors()
                .take_while(|ancestor| *ancestor != body)
                .filter(|ancestor| ancestor.kind() == K::ForEachStatement)
                .map(|ancestor| ancestor.span().start().to_string())
                .collect();
            if let Some(message) = self.stale_get(node, &body, facts, &enclosing) {
                self.push(node.span(), message);
                return;
            }
        }
        // A method of the type: its loops see what was removed before the
        // call, its removals count after it.
        let Some(inner) = self.callee(node) else {
            return;
        };
        if inner.span().contains_span(node.span()) {
            return;
        }
        let calls: Vec<SyntaxNode> = inner
            .descendants()
            .filter(|call| call.kind() == K::InvocationExpression && !deferred(call, &inner))
            .collect();
        if calls.iter().any(is_commit) {
            facts.retain(|fact| !fact.starts_with("rm:"));
            return;
        }
        if facts.iter().any(|fact| fact.starts_with("rm:")) {
            let empty = HashSet::new();
            for call in &calls {
                if let Some(message) = self.stale_get(call, &inner, facts, &empty) {
                    self.push(call.span(), message);
                }
            }
        }
        let key = format!("c{}:", node.span().start());
        for call in &calls {
            self.record(call, &inner, &key, Some(node), facts);
        }
    }

    fn assume(&mut self, _: &SyntaxNode, _: bool, _: &mut Facts) {}

    /// Coming round an outer loop, a removal made in a loop inside it is
    /// one of an earlier pass: no longer that inner loop's own, which only
    /// its own back edge brings to its other entities.
    fn enter_loop(&mut self, statement: &SyntaxNode, facts: &mut Facts) {
        let span = statement.span();
        let moved: Vec<String> = facts
            .iter()
            .filter(|fact| {
                fact.split_once('@').is_some_and(|(_, key)| {
                    let at = key.strip_prefix('c').unwrap_or(key);
                    let at = at.split([':', '^']).next().unwrap_or("");
                    at.parse::<u32>()
                        .is_ok_and(|at| at > span.start() && at < span.end())
                })
            })
            .cloned()
            .collect();
        for fact in moved {
            facts.remove(&fact);
            facts.insert(format!("{fact}^"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::system;

    const FILTERS: &str = "  private Filter _hurt; private Filter _alive;\n  void OnAwake() { _hurt = World.Filter.With<Health>().With<Dead>().Build(); _alive = World.Filter.With<Health>().Build(); }\n";

    fn stale(body: &str) -> Vec<String> {
        system("RLN2011", "", &format!("{FILTERS}{body}"))
    }

    #[test]
    fn a_component_removed_then_read_through_a_stale_filter() {
        assert_eq!(
            stale(
                "  void OnUpdate() { foreach (var e in _hurt) { _health.Remove(e); } foreach (var e in _alive) { _health.Get(e).Value++; } }"
            ),
            ["_health.Get(e)"]
        );
        // Through methods of the type.
        assert_eq!(
            stale(
                "  void OnUpdate() { Clear(); Heal(); }\n  void Clear() { foreach (var e in _hurt) { _health.Remove(e); } }\n  void Heal() { foreach (var e in _alive) { _health.Get(e).Value++; } }"
            ),
            ["_health.Get(e)"]
        );
    }

    #[test]
    fn a_removal_seen_again_through_an_outer_loop() {
        // A nested loop: the outer pass comes round to entities the inner
        // loop removed the component from.
        assert_eq!(
            stale(
                "  void OnUpdate() { foreach (var o in _hurt) { foreach (var p in _alive) { _health.Get(p).Value++; _health.Remove(p); } } }"
            ),
            ["_health.Get(p)"]
        );
        // A method that walks a filter, run by an outer loop.
        assert_eq!(
            stale(
                "  void OnUpdate() { foreach (var o in _hurt) { Create(); } }\n  void Create() { foreach (var e in _alive) { _health.Get(e).Value++; _health.Remove(e); } }"
            ),
            ["_health.Get(e)"]
        );
    }

    #[test]
    fn a_commit_a_check_or_another_entity_set() {
        let bodies = [
            "  void OnUpdate() { foreach (var e in _hurt) { _health.Remove(e); } World.Commit(); foreach (var e in _alive) { _health.Get(e).Value++; } }",
            "  void OnUpdate() { foreach (var e in _hurt) { _health.Remove(e); } foreach (var e in _alive) { if (!_health.Has(e)) continue; _health.Get(e).Value++; } }",
            "  void OnUpdate() { foreach (var e in _alive) { _health.Get(e).Value++; } foreach (var e in _hurt) { _health.Remove(e); } }",
            // The same loop.
            "  void OnUpdate() { foreach (var e in _alive) { _health.Get(e).Value++; _health.Remove(e); } }",
            // Another component.
            "  void OnUpdate() { foreach (var e in _hurt) { _armor.Remove(e); } foreach (var e in _alive) { _health.Get(e).Value++; } }",
        ];
        for body in bodies {
            assert!(stale(body).is_empty(), "{body}");
        }
        // A removal through a helper on this loop's entity, then `continue`:
        // the next iteration has another entity.
        let body = "  void OnUpdate(bool b) { foreach (var e in _alive) { if (b) { Drop(e); continue; } _health.Get(e).Value++; } }\n  void Drop(Entity t) { _health.Remove(t); }";
        assert!(stale(body).is_empty(), "{body}");
        // Filters that share no entity.
        let body = "  private Filter _dead; private Filter _living;\n  void OnAwake() { _dead = World.Filter.With<Health>().With<Dead>().Build(); _living = World.Filter.With<Health>().Without<Dead>().Build(); }\n  void OnUpdate() { foreach (var e in _dead) { _health.Remove(e); } foreach (var e in _living) { _health.Get(e).Value++; } }";
        assert!(system("RLN2011", "", body).is_empty());
    }
}
