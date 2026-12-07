//! What a reference into a stash points at.
//!
//! * RLN2006: the result of `stash.Get(entity, out var exists)` used where
//!   `exists` has not been found true. When the entity has no component,
//!   `Get` returns a reference to the stash's one shared empty value: a
//!   read gets a default, a write changes what every later miss returns.
//!   The flag counts as tested as RLN2001 takes a check: `if (!exists)
//!   continue;`, inside `if (exists)`, behind `exists &&`. Read straight
//!   off the call (`Get(e, out var exists).Value`), the value is read
//!   before anything could test the flag.
//! * RLN2007: a `ref` local taken from a stash (`ref var x = ref
//!   stash.Get(e)`) used after a change to the same stash that moves or
//!   clears what it points at: `Remove` of that entity (or
//!   `World.RemoveEntity` of it) and `RemoveAll()` clear its slot; `Set` or
//!   `Add` of another entity may grow the storage and leave the ref on the
//!   old one. `Set` of the same entity, whose component exists, only
//!   writes the value. The change is seen in the same body, not inside a
//!   method it calls.

use std::collections::HashMap;

use rustlyn_diagnostics::Severity;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::paths::{self, Facts, Join, Rule};
use super::{AnalyzerDiagnostic, Checker, Component, bodies, member_call, unparenthesized};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    let text = root.text();
    if !text.contains("Get(") {
        return;
    }
    for (_, body) in bodies(root) {
        let mut flags = Flags {
            checker,
            bound: HashMap::new(),
            results: HashMap::new(),
            found: Vec::new(),
        };
        if paths::walk(&mut flags, &body, Facts::new()) {
            let found = std::mem::take(&mut flags.found);
            for (span, message) in found {
                checker.found.push(AnalyzerDiagnostic::new(
                    "RLN2006",
                    Severity::Warning,
                    span,
                    message,
                ));
            }
        }
        let mut stale = Stale {
            checker,
            refs: HashMap::new(),
            found: Vec::new(),
        };
        if paths::walk(&mut stale, &body, Facts::new()) {
            let found = std::mem::take(&mut stale.found);
            for (span, message) in found {
                checker.found.push(AnalyzerDiagnostic::new(
                    "RLN2007",
                    Severity::Warning,
                    span,
                    message,
                ));
            }
        }
    }
}

/// `stash.Get(entity, out var flag)`: the flag's name (`_` for a discard).
fn get_with_flag(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) -> Option<String> {
    let (target, name, arguments) = member_call(call)?;
    if name.kind() != K::IdentifierName || name.text() != "Get" {
        return None;
    }
    let [_, out] = arguments.as_slice() else {
        return None;
    };
    out.child_token_of_kind(K::OutKeyword)?;
    if !checker.is_stash(&target) {
        return None;
    }
    let flag = out
        .descendant_tokens()
        .filter(|token| token.kind() == K::IdentifierToken)
        .last()
        .map_or_else(|| "_".to_string(), |token| token.value_text().to_string());
    Some(flag)
}

/// A name written by a plain assignment (`x = …`), or the member a
/// member access names (`other.x`): not a use of a local `x`.
fn is_assigned_here(node: &SyntaxNode) -> bool {
    // `nameof(x)` names it.
    if node.ancestors().any(|ancestor| {
        ancestor.kind() == K::InvocationExpression
            && ancestor.children().next().is_some_and(|callee| {
                callee.kind() == K::IdentifierName && callee.text() == "nameof"
            })
    }) {
        return true;
    }
    node.parent().is_some_and(|parent| {
        (parent.kind() == K::SimpleAssignmentExpression
            && parent.children().next().as_ref() == Some(node))
            || (matches!(
                parent.kind(),
                K::SimpleMemberAccessExpression | K::PointerMemberAccessExpression
            ) && parent.children().next().as_ref() != Some(node))
            || parent.kind() == K::MemberBindingExpression
            || parent.kind() == K::NameColon
            || parent.kind() == K::NameEquals
    })
}

/// The call behind `ref stash.Get(…)` or `stash.Get(…)`.
fn called(value: &SyntaxNode) -> SyntaxNode {
    let value = unparenthesized(value);
    if value.kind() == K::RefExpression
        && let Some(inner) = value.children().next()
    {
        return unparenthesized(&inner);
    }
    value
}

struct Flags<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    /// Each flag, with the locals holding the result of the `Get` that set
    /// it.
    bound: HashMap<String, Vec<String>>,
    /// Each such local, with its flag.
    results: HashMap<String, String>,
    found: Vec<(TextSpan, String)>,
}

impl Flags<'_, '_, '_, '_> {
    fn track(&mut self, local: &str, value: &SyntaxNode, facts: &mut Facts) {
        self.untrack(local);
        facts.remove(&format!("ok:{local}"));
        let call = called(value);
        if call.kind() != K::InvocationExpression {
            return;
        }
        if let Some(flag) = get_with_flag(self.checker, &call) {
            self.bound
                .entry(flag.clone())
                .or_default()
                .push(local.to_string());
            self.results.insert(local.to_string(), flag);
        }
    }

    fn untrack(&mut self, local: &str) {
        if let Some(flag) = self.results.remove(local)
            && let Some(locals) = self.bound.get_mut(&flag)
        {
            locals.retain(|it| it != local);
        }
    }

    fn report(&mut self, span: TextSpan, message: String) {
        if !self.found.iter().any(|(it, _)| *it == span) {
            self.found.push((span, message));
        }
    }
}

impl Rule for Flags<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        match node.kind() {
            K::VariableDeclarator => {
                let Some(name) = node.child_token_of_kind(K::IdentifierToken) else {
                    return;
                };
                let name = name.value_text().to_string();
                match node
                    .child_of_kind(K::EqualsValueClause)
                    .and_then(|clause| clause.children().last())
                {
                    Some(value) => self.track(&name, &value, facts),
                    None => self.untrack(&name),
                }
            }
            K::SimpleAssignmentExpression => {
                let parts: Vec<SyntaxNode> = node.children().collect();
                let [left, right] = parts.as_slice() else {
                    return;
                };
                if left.kind() != K::IdentifierName {
                    return;
                }
                let name = left.text();
                if self.results.contains_key(&name) {
                    self.track(&name, right, facts);
                } else if let Some(locals) = self.bound.remove(&name) {
                    // The flag given something else says nothing more.
                    for local in locals {
                        self.results.remove(&local);
                    }
                }
            }
            K::IdentifierName => {
                let name = node.text();
                let Some(flag) = self.results.get(&name).cloned() else {
                    return;
                };
                if is_assigned_here(node) || facts.contains(&format!("ok:{name}")) {
                    return;
                }
                let message = if flag == "_" {
                    format!(
                        "'{name}' comes from Get(entity, out _): with no component it is the stash's shared empty value; keep the flag and test it first",
                    )
                } else {
                    format!(
                        "'{name}' is used before '{flag}' is tested: with no component it is the stash's shared empty value; test '{flag}' first",
                    )
                };
                self.report(node.span(), message);
                facts.insert(format!("ok:{name}"));
            }
            K::InvocationExpression => {
                // `Guard.ThrowIf(!exists, …)`, `Debug.Assert(exists)`: a call
                // handed the flag asserts it.
                if let Some(list) = node.child_of_kind(K::ArgumentList) {
                    for argument in list.children().filter(|child| child.kind() == K::Argument) {
                        let Some(mut value) = argument.children().last() else {
                            continue;
                        };
                        while matches!(
                            value.kind(),
                            K::LogicalNotExpression | K::ParenthesizedExpression
                        ) {
                            let Some(inner) = value.children().next() else {
                                break;
                            };
                            value = inner;
                        }
                        if value.kind() == K::IdentifierName
                            && let Some(locals) = self.bound.get(&value.text())
                        {
                            for local in locals {
                                facts.insert(format!("ok:{local}"));
                            }
                        }
                    }
                }
                // `stash.Get(e, out var exists).Value`.
                let Some(parent) = node.parent() else {
                    return;
                };
                if parent.kind() != K::SimpleMemberAccessExpression
                    || parent.children().next().as_ref() != Some(node)
                {
                    return;
                }
                let Some(flag) = get_with_flag(self.checker, node) else {
                    return;
                };
                let message = if flag == "_" {
                    "the component is read off Get(entity, out _): with no component it is the stash's shared empty value; keep the flag and test it first".to_string()
                } else {
                    format!(
                        "the component is read off the call before '{flag}' can be tested: with no component it is the stash's shared empty value; take the result into a local and test '{flag}' first",
                    )
                };
                self.report(parent.span(), message);
            }
            _ => {}
        }
    }

    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts) {
        if !value || condition.kind() != K::IdentifierName {
            return;
        }
        if let Some(locals) = self.bound.get(&condition.text()) {
            for local in locals {
                facts.insert(format!("ok:{local}"));
            }
        }
    }
}

struct Stale<'c, 'v, 'a, 'f> {
    checker: &'c mut Checker<'v, 'a, 'f>,
    /// Each `ref` local taken from a stash: the component and the entity.
    refs: HashMap<String, (Component, String)>,
    found: Vec<(TextSpan, String)>,
}

fn compact(node: &SyntaxNode) -> String {
    node.text().chars().filter(|c| !c.is_whitespace()).collect()
}

impl Stale<'_, '_, '_, '_> {
    /// `ref stash.Get(entity…)` or `ref stash.Add(entity…)`.
    fn taken(&mut self, value: &SyntaxNode) -> Option<(Component, String)> {
        let value = unparenthesized(value);
        if value.kind() != K::RefExpression {
            return None;
        }
        let call = called(&value);
        let (target, name, arguments) = member_call(&call)?;
        if name.kind() != K::IdentifierName || !matches!(name.text().as_str(), "Get" | "Add") {
            return None;
        }
        let entity = arguments.first()?;
        if entity.child_tokens().next().is_some() {
            return None;
        }
        let component = self.checker.stash_component(&target)?;
        Some((component, compact(&entity.children().last()?)))
    }

    fn retake(&mut self, local: &str, value: &SyntaxNode, facts: &mut Facts) {
        let prefix = format!("stale:{local}|");
        facts.retain(|fact| !fact.starts_with(&prefix));
        match self.taken(value) {
            Some(taken) => {
                self.refs.insert(local.to_string(), taken);
            }
            None => {
                self.refs.remove(local);
            }
        }
    }
}

impl Rule for Stale<'_, '_, '_, '_> {
    fn join(&self) -> Join {
        Join::Any
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        match node.kind() {
            K::VariableDeclarator => {
                let Some(name) = node.child_token_of_kind(K::IdentifierToken) else {
                    return;
                };
                let name = name.value_text().to_string();
                match node
                    .child_of_kind(K::EqualsValueClause)
                    .and_then(|clause| clause.children().last())
                {
                    Some(value) => self.retake(&name, &value, facts),
                    None => {
                        self.refs.remove(&name);
                    }
                }
            }
            K::SimpleAssignmentExpression => {
                let parts: Vec<SyntaxNode> = node.children().collect();
                if let [left, right] = parts.as_slice()
                    && left.kind() == K::IdentifierName
                    && self.refs.contains_key(&left.text())
                    && unparenthesized(right).kind() == K::RefExpression
                {
                    self.retake(&left.text(), right, facts);
                }
            }
            K::IdentifierName => {
                let name = node.text();
                if !self.refs.contains_key(&name) || is_assigned_here(node) {
                    return;
                }
                let prefix = format!("stale:{name}|");
                let Some(fact) = facts.iter().find(|fact| fact.starts_with(&prefix)).cloned()
                else {
                    return;
                };
                let why = &fact[prefix.len()..];
                let span = node.span();
                if !self.found.iter().any(|(it, _)| *it == span) {
                    let label = &self.refs[&name].0.label;
                    self.found.push((
                        span,
                        format!(
                            "'{name}' is a ref into the stash of '{label}' used after {why}; read what is needed before the change, or take the ref again",
                        ),
                    ));
                }
                facts.retain(|fact| !fact.starts_with(&prefix));
            }
            K::InvocationExpression => {
                if self.refs.is_empty() {
                    return;
                }
                let Some((target, name, arguments)) = member_call(node) else {
                    return;
                };
                if name.kind() != K::IdentifierName {
                    return;
                }
                let method = name.text();
                let first = arguments
                    .first()
                    .and_then(|argument| argument.children().last())
                    .map(|value| compact(&value));
                if method == "RemoveEntity" {
                    let Some(first) = first else { return };
                    for (local, (_, entity)) in &self.refs {
                        if *entity == first {
                            facts.insert(format!(
                                "stale:{local}|{} removed the entity: its slot is cleared",
                                compact(node)
                            ));
                        }
                    }
                    return;
                }
                if !matches!(method.as_str(), "Remove" | "RemoveAll" | "Set" | "Add") {
                    return;
                }
                let Some(component) = self.checker.stash_component(&target) else {
                    return;
                };
                let call = compact(node);
                for (local, (taken, entity)) in &self.refs {
                    if !taken.same(&component) {
                        continue;
                    }
                    let why = match (method.as_str(), &first) {
                        ("RemoveAll", _) => format!("{call}: every slot is cleared"),
                        ("Remove", Some(first)) if first == entity => {
                            format!("{call}: its slot is cleared")
                        }
                        ("Set" | "Add", Some(first)) if first != entity => {
                            format!(
                                "{call}: adding may grow the storage and leave the ref on the old one"
                            )
                        }
                        _ => continue,
                    };
                    facts.insert(format!("stale:{local}|{why}"));
                }
            }
            _ => {}
        }
    }

    fn assume(&mut self, _: &SyntaxNode, _: bool, _: &mut Facts) {}
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILTER, system};

    fn update(id: &str, body: &str) -> Vec<String> {
        system(
            id,
            "",
            &format!("{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ {body} }} }}"),
        )
    }

    #[test]
    fn a_result_read_before_its_flag_is_tested() {
        assert_eq!(
            update(
                "RLN2006",
                "ref var a = ref _armor.Get(e, out var has); has &= a.Value > 0; if (has) a.Value++;"
            ),
            ["a"]
        );
        assert_eq!(
            update(
                "RLN2006",
                "var v = _armor.Get(e, out var has).Value; if (!has) continue;"
            ),
            ["_armor.Get(e, out var has).Value"]
        );
        assert_eq!(
            update(
                "RLN2006",
                "ref var a = ref _armor.Get(e, out _); a.Value++;"
            ),
            ["a"]
        );
        assert_eq!(
            update(
                "RLN2006",
                "ref var a = ref _armor.Get(e, out var has); if (has) { } a.Value++;"
            ),
            ["a"]
        );
    }

    #[test]
    fn a_result_used_once_its_flag_is_tested() {
        let bodies = [
            "ref var a = ref _armor.Get(e, out var has); if (!has) continue; a.Value++;",
            "ref var a = ref _armor.Get(e, out var has); if (has) { a.Value++; }",
            "ref var a = ref _armor.Get(e, out var has); var v = has && a.Value > 0;",
            "ref var a = ref _armor.Get(e, out var has); var v = has ? a.Value : 0;",
            "ref var a = ref _armor.Get(e, out var has); if (has == false) return; a.Value++;",
            "ref var a = ref _armor.Get(e, out var has); var ok = has && _health.Has(e); if (!ok) continue; a.Value++;",
            "ref var a = ref _armor.Get(e, out var has); System.Diagnostics.Debug.Assert(has, nameof(a)); a.Value++;",
        ];
        for body in bodies {
            assert!(update("RLN2006", body).is_empty(), "{body}");
        }
    }

    #[test]
    fn a_ref_used_after_its_stash_changed() {
        assert_eq!(
            update(
                "RLN2007",
                "ref var a = ref _armor.Get(e); _armor.Remove(e); a.Value++;"
            ),
            ["a"]
        );
        assert_eq!(
            update(
                "RLN2007",
                "ref var a = ref _armor.Get(e); var other = World.CreateEntity(); _armor.Set(other, new Armor()); var v = a.Value;"
            ),
            ["a"]
        );
        assert_eq!(
            update(
                "RLN2007",
                "ref var a = ref _armor.Get(e); if (a.Value > 0) _armor.RemoveAll(); _health.Get(e).Value = a.Value;"
            ),
            ["a"]
        );
    }

    #[test]
    fn a_ref_read_before_the_change_or_taken_again() {
        let bodies = [
            "ref var a = ref _armor.Get(e); var v = a.Value; _armor.Remove(e);",
            "ref var a = ref _armor.Get(e); _armor.Remove(e); var n = nameof(a);",
            // Set of the same entity only writes the value it has.
            "ref var a = ref _armor.Get(e); _armor.Set(e, new Armor { Value = 2 }); a.Value++;",
            // Another stash, another entity's removal.
            "ref var a = ref _armor.Get(e); _health.Remove(e); a.Value++;",
            "ref var a = ref _armor.Get(e); var other = World.CreateEntity(); _armor.Remove(other); a.Value++;",
            "ref var a = ref _armor.Get(e); _armor.Remove(e); a = ref _armor.Get(e); a.Value++;",
            // The change on a path that leaves.
            "ref var a = ref _armor.Get(e); if (a.Value < 0) { _armor.Remove(e); continue; } a.Value++;",
            // Passing the value to the change reads it first.
            "ref var a = ref _armor.Get(e); var other = World.CreateEntity(); _armor.Set(other, a);",
        ];
        for body in bodies {
            assert!(update("RLN2007", body).is_empty(), "{body}");
        }
    }
}
