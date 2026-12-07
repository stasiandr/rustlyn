//! Requests: a component a system takes off each entity of a filter once it
//! has handled it.
//!
//! * RLN2003: the loop removes a request its filter has `With<>` on some
//!   paths, and leaves the iteration on another with it still on: the
//!   filter yields the entity again next tick.
//! * RLN2004: `return` inside a `foreach` over a filter: the entities after
//!   this one wait for the next tick.
//!
//! A request is a component named as a one-shot message (`…Request`,
//! `…Event`, `…Create`, `…Initialize`, see [`is_request_like`]) that the
//! loop removes from its entity somewhere and does not update in place.
//! What counts as handled on a way out: the request removed, or the entity
//! out of the filter (another `With<>` component removed, a `Without<>` one
//! set, a component named `…Destroy…` set as a destroy marker, the entity
//! removed), there or in a method of the type the entity is handed to. A
//! way out taken before the entity is looked at at all (a budget per frame,
//! a wait on something global) is not handling the request yet, and a
//! `throw` is not a way the loop goes on: neither is reported. A
//! `RemoveAll()` of the request anywhere in the type clears it for every
//! entity.

use rustlyn_diagnostics::Severity;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::paths::{self, Exit, Facts, Join, Rule};
use super::{
    AnalyzerDiagnostic, Checker, Component, Shape, deferred, end_of, initializer,
    is_plain_argument, member_call, node_after_in, type_declaration,
};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    for statement in root.descendants() {
        if statement.kind() == K::ForEachStatement {
            for_each(checker, &statement);
        }
    }
}

fn for_each(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) {
    let Some(entity) = statement
        .child_token_of_kind(K::IdentifierToken)
        .map(|token| token.value_text().to_string())
    else {
        return;
    };
    let Some(collection) = node_after_in(statement) else {
        return;
    };
    let Some(body) = statement.children().last() else {
        return;
    };
    if body == collection {
        return;
    }
    let Some((filter, shape)) = checker.any_filter(&collection) else {
        return;
    };
    returns(checker, &body, &filter);
    let Some(shape) = shape else {
        return;
    };
    let consumed = consumed(checker, &body, &entity, &shape);
    if consumed.is_empty() {
        return;
    }
    let mut rule = Retired {
        checker,
        entity,
        shape,
        misses: Vec::new(),
    };
    if !paths::walk(&mut rule, &body, Facts::new()) {
        return;
    }
    let misses = std::mem::take(&mut rule.misses);
    let labels: Vec<String> = consumed
        .iter()
        .map(|it| format!("'{}'", it.label))
        .collect();
    let labels = labels.join(", ");
    for (span, how) in misses {
        let place = match how {
            Exit::Continue => "this continue",
            Exit::Break => "this break",
            Exit::Return => "this return",
            _ => "the end of the iteration",
        };
        checker.found.push(AnalyzerDiagnostic::new(
            "RLN2003",
            Severity::Warning,
            span,
            format!(
                "{labels} is removed on other paths but still on the entity at {place}: the filter '{filter}' yields it again next tick; remove it on every way out of the iteration",
            ),
        ));
    }
}

/// The components of the filter's `With<>` the loop removes from its
/// entity on some path, and nothing in the type removes from every entity
/// with `RemoveAll()`.
fn consumed(
    checker: &mut Checker<'_, '_, '_>,
    body: &SyntaxNode,
    entity: &str,
    shape: &Shape,
) -> Vec<Component> {
    let calls: Vec<SyntaxNode> = body
        .descendants()
        .filter(|node| node.kind() == K::InvocationExpression && !deferred(node, body))
        .collect();
    let mut found: Vec<Component> = Vec::new();
    for call in &calls {
        let mut removed: Vec<Component> = checker
            .stash_call(call, entity, &["Remove"])
            .into_iter()
            .collect();
        removed.extend(checker.helper_does(call, entity, &["Remove"]));
        for component in removed {
            if shape.with.iter().any(|it| it.same(&component))
                && !found.iter().any(|it| it.same(&component))
            {
                found.push(component);
            }
        }
    }
    if found.is_empty() {
        return found;
    }
    // A component the loop updates in place is state kept across ticks
    // (a timer, an animation) and removed when done, not a request; so is
    // one that carries data and is not named as a request or an event.
    found.retain(|component| {
        is_request_like(component) && !updates(checker, &calls, body, entity, component)
    });
    // `_request.RemoveAll()` after the loop takes them all off.
    let Some(declaration) = type_declaration(body) else {
        return Vec::new();
    };
    let everything: Vec<SyntaxNode> = declaration
        .descendants()
        .filter(|node| node.kind() == K::InvocationExpression)
        .collect();
    for call in everything {
        let Some((target, name, arguments)) = member_call(&call) else {
            continue;
        };
        if name.kind() != K::IdentifierName || name.text() != "RemoveAll" || !arguments.is_empty() {
            continue;
        }
        if let Some(component) = checker.stash_component(&target) {
            found.retain(|it| !it.same(&component));
        }
    }
    found
}

/// Whether a component is named as a one-shot message: `…Request`,
/// `…Requested`, `…Event`, `…Command`, `…Signal`, `…Message`, or an action
/// asked for once: `…Create`, `…Initialize`, `…Init`. A component named
/// otherwise may be state that waits for its moment (`Hiding`, `Stuck`),
/// which leaving it on is how it waits.
fn is_request_like(component: &Component) -> bool {
    let name = component.label.split('<').next().unwrap_or_default();
    [
        "Request",
        "Requested",
        "Event",
        "Command",
        "Signal",
        "Message",
        "Create",
        "Initialize",
        "Init",
    ]
    .iter()
    .any(|suffix| name.ends_with(suffix))
}

/// Whether the loop writes the component of its entity: `Set`s it, or
/// changes it through a `ref` from its stash.
fn updates(
    checker: &mut Checker<'_, '_, '_>,
    calls: &[SyntaxNode],
    body: &SyntaxNode,
    entity: &str,
    component: &Component,
) -> bool {
    if calls.iter().any(|call| {
        checker
            .stash_call(call, entity, &["Set", "Add"])
            .is_some_and(|it| it.same(component))
    }) {
        return true;
    }
    // `ref var timer = ref _timer.Get(e); timer.Left -= dt;`
    let mut refs = Vec::new();
    for declarator in body
        .descendants()
        .filter(|node| node.kind() == K::VariableDeclarator)
    {
        let Some(value) = initializer(&declarator) else {
            continue;
        };
        if value.kind() != K::RefExpression {
            continue;
        }
        let Some(call) = value.children().next() else {
            continue;
        };
        if checker
            .stash_call(&call, entity, &["Get"])
            .is_some_and(|it| it.same(component))
            && let Some(name) = declarator.child_token_of_kind(K::IdentifierToken)
        {
            refs.push(name.value_text().to_string());
        }
    }
    if refs.is_empty() {
        return false;
    }
    body.descendants().any(|node| {
        let written = (paths::is_assignment(node.kind())
            || matches!(
                node.kind(),
                K::PreIncrementExpression
                    | K::PreDecrementExpression
                    | K::PostIncrementExpression
                    | K::PostDecrementExpression
            ))
        .then(|| node.children().next())
        .flatten();
        written.is_some_and(|mut target| {
            while target.kind() == K::SimpleMemberAccessExpression {
                let Some(inner) = target.children().next() else {
                    return false;
                };
                target = inner;
            }
            target.kind() == K::IdentifierName && refs.contains(&target.text())
        })
    })
}

/// RLN2003 along the paths of one iteration: whether the entity is out of
/// the filter (a component of its `With<>` removed, one of its `Without<>`
/// set, the entity destroyed) where the iteration is left.
struct Retired<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    entity: String,
    shape: Shape,
    misses: Vec<(TextSpan, Exit)>,
}

const GONE: &str = "gone";
/// The entity has been looked at: before that, leaving is not handling the
/// request but not starting on it (a budget per frame, a global wait).
const TOUCHED: &str = "touched";

impl Rule for Retired<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        if node.kind() == K::IdentifierName && node.text() == self.entity {
            facts.insert(TOUCHED.to_string());
        }
        if node.kind() != K::InvocationExpression {
            return;
        }
        let entity = self.entity.clone();
        let mut removed: Vec<Component> = self
            .checker
            .stash_call(node, &entity, &["Remove"])
            .into_iter()
            .collect();
        removed.extend(self.checker.helper_does(node, &entity, &["Remove"]));
        let mut set: Vec<Component> = self
            .checker
            .stash_call(node, &entity, &["Set", "Add"])
            .into_iter()
            .collect();
        set.extend(self.checker.helper_does(node, &entity, &["Set", "Add"]));
        let out = removed
            .iter()
            .any(|component| self.shape.with.iter().any(|it| it.same(component)))
            || set
                .iter()
                .any(|component| self.shape.without.iter().any(|it| it.same(component)))
            // A destroy marker: `Destroy`, `DestroyRequest`, the common
            // way to have an entity removed at the end of the frame.
            || set.iter().any(|component| component.label.contains("Destroy"))
            || destroys(node, &entity);
        if out {
            facts.insert(GONE.to_string());
        }
    }

    fn assume(&mut self, _: &SyntaxNode, _: bool, _: &mut Facts) {}

    fn exit(&mut self, how: Exit, at: &SyntaxNode, facts: &Facts) {
        if how == Exit::Throw || facts.contains(GONE) || !facts.contains(TOUCHED) {
            return;
        }
        let span = if how == Exit::End {
            end_of(at)
        } else {
            at.span()
        };
        if !self.misses.iter().any(|(it, _)| *it == span) {
            self.misses.push((span, how));
        }
    }
}

/// `World.RemoveEntity(entity)` or `entity.Dispose()`.
pub(super) fn destroys(call: &SyntaxNode, entity: &str) -> bool {
    let Some((target, name, arguments)) = member_call(call) else {
        return false;
    };
    if name.kind() != K::IdentifierName {
        return false;
    }
    match name.text().as_str() {
        "RemoveEntity" => arguments
            .first()
            .is_some_and(|argument| is_plain_argument(argument, entity)),
        "Dispose" => arguments.is_empty() && super::is_name(&target, entity),
        _ => false,
    }
}

/// RLN2004: a `return;` in the loop that is not its last word for every
/// entity.
fn returns(checker: &mut Checker<'_, '_, '_>, body: &SyntaxNode, filter: &str) {
    let found: Vec<SyntaxNode> = body
        .descendants()
        .filter(|node| {
            node.kind() == K::ReturnStatement
                && node.children().next().is_none()
                && !deferred(node, body)
                // `foreach (...) { ...; return; }` handles one entity on
                // purpose: that is RLN2005's question, not this one.
                && node.parent() != Some(body)
        })
        .collect();
    for statement in found {
        checker.found.push(AnalyzerDiagnostic::new(
            "RLN2004",
            Severity::Warning,
            statement.span(),
            format!(
                "return leaves the loop over '{filter}': the entities after this one are not handled this tick; use continue to skip just this one",
            ),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::system;

    const REQUESTS: &str = "  private Stash<Request> _request;\n  private Filter _filter;\n  void OnAwake() { _filter = World.Filter.With<Request>().With<Health>().Without<Dead>().Build(); }\n  private Stash<Dead> _dead;\n";

    fn requests(id: &str, update: &str) -> Vec<String> {
        system(
            id,
            "",
            &format!("{REQUESTS}  void OnUpdate() {{ {update} }}"),
        )
    }

    #[test]
    fn a_request_left_on_one_way_out_is_reported() {
        let update = "foreach (var e in _filter) { if (_health.Get(e).Value < 0) continue; _request.Remove(e); }";
        assert_eq!(requests("RLN2003", update), ["continue;"]);
        let update = "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { _request.Remove(e); continue; } _health.Get(e).Value++; }";
        assert_eq!(requests("RLN2003", update), ["}"]);
    }

    #[test]
    fn a_request_removed_on_every_way_out_is_fine() {
        let updates = [
            "foreach (var e in _filter) { _request.Remove(e); if (_health.Get(e).Value < 0) continue; _health.Get(e).Value++; }",
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { _request.Remove(e); continue; } _request.Remove(e); }",
            // Out of the filter another way: destroyed, marked excluded,
            // or another component of the filter taken off.
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { World.RemoveEntity(e); continue; } _request.Remove(e); }",
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { _dead.Set(e, new Dead()); continue; } _request.Remove(e); }",
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { _health.Remove(e); continue; } _request.Remove(e); }",
            // A helper of the type that removes it.
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) { Retire(e); continue; } _request.Remove(e); } } void Retire(Entity t) { _request.Remove(t);",
            // Thrown out: not a way the loop goes on.
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) throw new System.Exception(); _request.Remove(e); }",
            // Removed from all of them after the loop.
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) continue; _request.Remove(e); } _request.RemoveAll();",
            // Never removed here: not a request this system takes.
            "foreach (var e in _filter) { if (_health.Get(e).Value < 0) continue; _health.Get(e).Value++; }",
        ];
        for update in updates {
            assert!(requests("RLN2003", update).is_empty(), "{update}");
        }
    }

    #[test]
    fn a_walk_it_cannot_follow_says_nothing() {
        let update = "foreach (var e in _filter) { if (_health.Get(e).Value < 0) goto done; _request.Remove(e); } done: ;";
        assert!(requests("RLN2003", update).is_empty());
    }

    #[test]
    fn return_inside_a_loop_over_a_filter() {
        let update = "foreach (var e in _filter) { _request.Remove(e); if (_health.Get(e).Value < 0) return; _health.Get(e).Value++; }";
        assert_eq!(requests("RLN2004", update), ["return;"]);
        // `continue`, a value returned (a search), a return in a callback,
        // and a return that ends every iteration are not.
        let updates = [
            "foreach (var e in _filter) { _request.Remove(e); if (_health.Get(e).Value < 0) continue; }",
            "foreach (var e in _filter) { _request.Remove(e); System.Action a = () => { return; }; }",
            "foreach (var e in _filter) { _request.Remove(e); return; }",
        ];
        for update in updates {
            assert!(requests("RLN2004", update).is_empty(), "{update}");
        }
        let body = format!(
            "{REQUESTS}  bool Any() {{ foreach (var e in _filter) {{ if (_health.Get(e).Value < 0) return true; }} return false; }}"
        );
        assert!(system("RLN2004", "", &body).is_empty());
    }

    #[test]
    fn leaving_before_looking_at_the_entity_or_state_kept_on_purpose() {
        let updates = [
            // A budget a frame: the entity is not started on.
            "var n = 0; foreach (var e in _filter) { if (++n > 4) break; if (_health.Get(e).Value < 0) { _request.Remove(e); continue; } _request.Remove(e); }",
            // A global wait before the entity is looked at.
            "foreach (var e in _filter) { if (World == null) continue; _request.Remove(e); }",
        ];
        for update in updates {
            assert!(requests("RLN2003", update).is_empty(), "{update}");
        }
        // A component not named as a request is state that may wait.
        let body = "  private Stash<Armor> _shield;
  private Filter _filter;
  void OnAwake() { _filter = World.Filter.With<Armor>().Build(); }
  void OnUpdate() { foreach (var e in _filter) { if (_health.Get(e).Value < 0) continue; _armor.Remove(e); } }";
        assert!(system("RLN2003", "", body).is_empty());
        // Nor one the loop updates in place.
        let update = "foreach (var e in _filter) { ref var r = ref _request.Get(e); r.Value--; if (r.Value > 0) continue; _request.Remove(e); }";
        assert!(requests("RLN2003", update).is_empty());
    }
}
