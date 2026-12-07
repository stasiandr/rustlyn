//! RLN2027: a check before an operation that checks for itself.
//!
//! `if (set.Contains(x)) set.Remove(x);`, `if (!set.Contains(x))
//! set.Add(x);` on a `HashSet<T>`, `if (dict.ContainsKey(k))
//! dict.Remove(k);` on a `Dictionary<TKey, TValue>` (Roslyn's CA1868 and
//! CA1853), and `if (stash.Has(e)) stash.Remove(e);` on a Morpeh stash:
//! the operation looks the item up again, does nothing when it would not
//! apply, and returns whether it did anything. Reported only when the
//! branch does nothing else, has no `else`, and both calls are on the same
//! variable or field with the same argument, written the same way.

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::{SymbolKind, Type};
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::super::View;
use super::{AnalyzerDiagnostic, Facts};

pub(super) fn checked_twice(view: &mut View<'_>, _: &Facts, found: &mut Vec<AnalyzerDiagnostic>) {
    let root = view.root.clone();
    let text = root.text();
    if !(text.contains("Contains") || text.contains("Has(")) {
        return;
    }
    for statement in root.descendants() {
        if statement.kind() != K::IfStatement || statement.child_of_kind(K::ElseClause).is_some() {
            continue;
        }
        let parts: Vec<SyntaxNode> = statement.children().collect();
        let [condition, then] = parts.as_slice() else {
            continue;
        };
        let Some(action) = only_call(then) else {
            continue;
        };
        let (condition, negated) = negation(condition);
        let Some((target, check, argument)) = simple_call(&condition) else {
            continue;
        };
        let Some((other, operation, other_argument)) = simple_call(&action) else {
            continue;
        };
        if target.text() != other.text() || argument != other_argument || !is_plain(&target) {
            continue;
        }
        let Some(kind) = container_kind(view, &target) else {
            continue;
        };
        let fits = matches!(
            (kind, check.as_str(), operation.as_str(), negated),
            ("HashSet", "Contains", "Remove", false)
                | ("HashSet", "Contains", "Add", true)
                | ("Dictionary", "ContainsKey", "Remove", false)
                | ("Stash", "Has", "Remove", false)
        );
        if !fits {
            continue;
        }
        let what = if operation == "Add" {
            "Add does nothing when the item is already there"
        } else {
            "Remove does nothing when the item is not there"
        };
        found.push(AnalyzerDiagnostic::new(
            "RLN2027",
            Severity::Info,
            condition.span(),
            format!(
                "{what} and returns whether it did anything: drop the {check} check and call {operation} alone"
            ),
        ));
    }
}

/// The call a branch makes and nothing else: `x.M(a);` or `{ x.M(a); }`.
fn only_call(branch: &SyntaxNode) -> Option<SyntaxNode> {
    let statement = if branch.kind() == K::Block {
        let statements: Vec<SyntaxNode> = branch.children().collect();
        match statements.as_slice() {
            [only] => only.clone(),
            _ => return None,
        }
    } else {
        branch.clone()
    };
    if statement.kind() != K::ExpressionStatement {
        return None;
    }
    let call = statement.children().next()?;
    (call.kind() == K::InvocationExpression).then_some(call)
}

/// The condition without parentheses and one `!`, and whether there was one.
fn negation(condition: &SyntaxNode) -> (SyntaxNode, bool) {
    let bare = unparenthesized(condition);
    if bare.kind() == K::LogicalNotExpression
        && let Some(inner) = bare.children().next()
    {
        return (unparenthesized(&inner), true);
    }
    (bare, false)
}

fn unparenthesized(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    while node.kind() == K::ParenthesizedExpression {
        let Some(inner) = node.children().next() else {
            break;
        };
        node = inner;
    }
    node
}

/// `target.Name(argument)`: the target, the name and the argument's text.
fn simple_call(call: &SyntaxNode) -> Option<(SyntaxNode, String, String)> {
    if call.kind() != K::InvocationExpression {
        return None;
    }
    let parts: Vec<SyntaxNode> = call.children().collect();
    let [callee, list] = parts.as_slice() else {
        return None;
    };
    if callee.kind() != K::SimpleMemberAccessExpression {
        return None;
    }
    let sides: Vec<SyntaxNode> = callee.children().collect();
    let [target, name] = sides.as_slice() else {
        return None;
    };
    if name.kind() != K::IdentifierName {
        return None;
    }
    let arguments: Vec<SyntaxNode> = list
        .children()
        .filter(|child| child.kind() == K::Argument)
        .collect();
    let [argument] = arguments.as_slice() else {
        return None;
    };
    if argument.child_tokens().next().is_some() || argument.child_of_kind(K::NameColon).is_some()
    {
        return None;
    }
    let value = argument.children().last()?;
    if !is_plain(&value) {
        return None;
    }
    Some((target.clone(), name.text(), value.text()))
}

/// A name or a chain of member accesses: evaluated twice, it is the same.
fn is_plain(node: &SyntaxNode) -> bool {
    match node.kind() {
        K::IdentifierName | K::ThisExpression => true,
        K::SimpleMemberAccessExpression => node
            .children()
            .next()
            .is_some_and(|inner| is_plain(&inner)),
        K::NumericLiteralExpression | K::StringLiteralExpression => true,
        _ => false,
    }
}

/// `HashSet`, `Dictionary` (of `System.Collections.Generic`) or `Stash` for
/// a Morpeh stash.
fn container_kind(view: &mut View<'_>, target: &SyntaxNode) -> Option<&'static str> {
    let Type::Named { symbol, .. } = view.type_of(target) else {
        return None;
    };
    let symbols = view.compilation().symbols();
    let ty = symbols.get(symbol);
    let namespace = namespace_of(view, symbol);
    match (ty.name.as_str(), namespace.as_str()) {
        ("HashSet", "System.Collections.Generic") => Some("HashSet"),
        ("Dictionary", "System.Collections.Generic") => Some("Dictionary"),
        ("Stash" | "DisposableStash" | "TagStash", "Scellecs.Morpeh") => Some("Stash"),
        _ => None,
    }
}

/// The dotted name of the namespace a type is declared in.
fn namespace_of(view: &View<'_>, symbol: rustlyn_semantics::SymbolId) -> String {
    let symbols = view.compilation().symbols();
    let mut names = Vec::new();
    let mut container = symbols.get(symbol).container;
    while let Some(at) = container {
        let found = symbols.get(at);
        if found.kind == SymbolKind::Namespace && !found.name.is_empty() {
            names.push(found.name.clone());
        }
        container = found.container;
    }
    names.reverse();
    names.join(".")
}

#[cfg(test)]
mod tests {
    use super::super::tests::found_with;

    const COLLECTIONS: &str = "namespace System.Collections.Generic {\n  public class HashSet<T> { public bool Contains(T item) { return false; } public bool Add(T item) { return false; } public bool Remove(T item) { return false; } }\n  public class Dictionary<K, V> { public bool ContainsKey(K key) { return false; } public bool Remove(K key) { return false; } public void Add(K key, V value) { } }\n}\n";

    fn twice(body: &str) -> Vec<String> {
        let text = format!(
            "{COLLECTIONS}{}namespace Game {{\n using System.Collections.Generic;\n using Scellecs.Morpeh;\n class C {{\n  HashSet<int> _set; Dictionary<int, int> _map; Stash<Health> _health;\n{body}\n }}\n}}\n",
            super::super::morpeh::tests::MORPEH
        );
        found_with(&text, "RLN2027")
    }

    #[test]
    fn a_check_the_operation_makes_itself() {
        assert_eq!(
            twice(
                "  void M(int x, Entity e) { if (_set.Contains(x)) _set.Remove(x); if (!_set.Contains(x)) { _set.Add(x); } if (_map.ContainsKey(x)) _map.Remove(x); if (this._health.Has(e)) this._health.Remove(e); }"
            ),
            [
                "_set.Contains(x)",
                "_set.Contains(x)",
                "_map.ContainsKey(x)",
                "this._health.Has(e)"
            ]
        );
    }

    #[test]
    fn a_check_that_guards_more() {
        let bodies = [
            "  void M(int x) { if (_set.Contains(x)) { _set.Remove(x); System.Console.WriteLine(x); } }",
            "  void M(int x) { if (_set.Contains(x)) _set.Remove(x); else _set.Add(x); }",
            "  void M(int x) { if (_set.Contains(x)) _set.Add(x); }",
            "  void M(int x, int y) { if (_set.Contains(x)) _set.Remove(y); }",
            "  void M(int x) { if (!_map.ContainsKey(x)) _map.Add(x, 1); }",
            "  void M(int x) { if (Make().Contains(x)) Make().Remove(x); }\n  HashSet<int> Make() { return null; }",
        ];
        for body in bodies {
            assert!(twice(body).is_empty(), "{body}");
        }
    }
}
