//! Morpeh's `IntHashMap<T>`.
//!
//! * RLN2024: a `for` loop whose counter runs from 0 to the map's
//!   `length`, `capacity` or `lastIndex` and reads it by index
//!   (`map.data[i]`, `GetValueByIndex(i)`, `GetValueRefByIndex(i)`,
//!   `GetKeyByIndex(i)`). Values sit in slots, and removed ones leave free
//!   slots behind: up to `length` the loop misses values, up to the others
//!   it reads freed slots. A loop up to `capacity` or `lastIndex` that
//!   looks at `slots` (to skip the free ones) is not reported. The map's
//!   enumerator gives the index of each used slot:
//!   `foreach (var index in map)`.
//! * RLN2025: a negative constant key given to the map's `Add`, `Set`,
//!   `Remove`, `Has`, `TryGetValue`, `GetValueByKey`, `GetValueRefByKey`,
//!   `TryGetValueRefByKey` or `TryGetIndex`. The map keeps `key + 1` in a
//!   slot and takes a stored 0 or less for a free slot: a negative key is
//!   lost. Key 0 is fine.

use rustlyn_diagnostics::Severity;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::{AnalyzerDiagnostic, Checker, initializer, is_name, member_call, unparenthesized};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("IntHashMap") && !root.text().contains("ByIndex") {
        return;
    }
    for node in root.descendants() {
        match node.kind() {
            K::ForStatement => by_index(checker, &node),
            K::InvocationExpression => negative_key(checker, &node),
            _ => {}
        }
    }
}

/// RLN2024.
fn by_index(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) {
    // `int i = 0` (or `var`).
    let Some(declarator) = statement
        .child_of_kind(K::VariableDeclaration)
        .and_then(|declaration| {
            let declarators: Vec<SyntaxNode> = declaration
                .children()
                .filter(|child| child.kind() == K::VariableDeclarator)
                .collect();
            match declarators.as_slice() {
                [only] => Some(only.clone()),
                _ => None,
            }
        })
    else {
        return;
    };
    let Some(counter) = declarator
        .child_token_of_kind(K::IdentifierToken)
        .map(|token| token.value_text().to_string())
    else {
        return;
    };
    if !initializer(&declarator)
        .is_some_and(|value| unparenthesized(&value).text() == "0")
    {
        return;
    }
    // `i < map.length`.
    let Some(condition) = statement
        .children()
        .find(|child| matches!(child.kind(), K::LessThanExpression | K::LessThanOrEqualExpression))
    else {
        return;
    };
    let parts: Vec<SyntaxNode> = condition.children().collect();
    let [left, right] = parts.as_slice() else {
        return;
    };
    if !is_name(left, &counter) || right.kind() != K::SimpleMemberAccessExpression {
        return;
    }
    let sides: Vec<SyntaxNode> = right.children().collect();
    let [map, bound] = sides.as_slice() else {
        return;
    };
    let bound = bound.text();
    if !matches!(bound.as_str(), "length" | "capacity" | "lastIndex")
        || !checker.is_of_type(map, "IntHashMap")
    {
        return;
    }
    let map_text = map.text();
    let Some(body) = statement.children().last() else {
        return;
    };
    let reads = body.descendants().any(|node| match node.kind() {
        K::ElementAccessExpression => {
            let parts: Vec<SyntaxNode> = node.children().collect();
            matches!(parts.as_slice(), [array, arguments]
                if array.kind() == K::SimpleMemberAccessExpression
                    && array.children().next().is_some_and(|it| it.text() == map_text)
                    && array.children().last().is_some_and(|it| it.text() == "data")
                    && arguments.children().count() == 1
                    && arguments.children().next().and_then(|argument| argument.children().last()).is_some_and(|index| is_name(&index, &counter)))
        }
        K::InvocationExpression => member_call(&node).is_some_and(|(target, name, arguments)| {
            target.text() == map_text
                && matches!(
                    name.text().as_str(),
                    "GetValueByIndex" | "GetValueRefByIndex" | "GetKeyByIndex"
                )
                && matches!(arguments.as_slice(), [only]
                    if only.children().last().is_some_and(|index| is_name(&index, &counter)))
        }),
        _ => false,
    });
    if !reads {
        return;
    }
    if bound != "length" && body.text().contains("slots") {
        return;
    }
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2024",
        Severity::Info,
        condition.span(),
        format!(
            "the values of '{map_text}' sit in slots that are not dense: iterate it with foreach (var index in {map_text}) and read {map_text}.GetValueByIndex(index)"
        ),
    ));
}

/// RLN2025.
fn negative_key(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) {
    let Some((target, name, arguments)) = member_call(call) else {
        return;
    };
    if !matches!(
        name.text().as_str(),
        "Add"
            | "Set"
            | "Remove"
            | "Has"
            | "TryGetValue"
            | "GetValueByKey"
            | "GetValueRefByKey"
            | "TryGetValueRefByKey"
            | "TryGetIndex"
    ) {
        return;
    }
    let Some(key) = arguments.first().and_then(|argument| argument.children().last()) else {
        return;
    };
    let key = unparenthesized(&key);
    if key.kind() != K::UnaryMinusExpression
        || !key.children().next().is_some_and(|number| {
            let number = unparenthesized(&number);
            number.kind() == K::NumericLiteralExpression
                && number.text().chars().any(|c| ('1'..='9').contains(&c))
        })
    {
        return;
    }
    if !checker.is_of_type(&target, "IntHashMap") {
        return;
    }
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2025",
        Severity::Info,
        key.span(),
        "IntHashMap keeps key + 1 and takes a stored 0 or less for a free slot, so a negative key is lost: use keys of 0 or more",
    ));
}

#[cfg(test)]
mod tests {
    use super::super::tests::system;

    #[test]
    fn a_map_walked_by_index() {
        let body = "  private IntHashMap<int> _map;\n  void Run() { for (int i = 0; i < _map.length; i++) { var v = _map.GetValueByIndex(i); } for (var i = 0; i < _map.capacity; i++) { var v = _map.data[i]; } }";
        assert_eq!(
            system("RLN2024", "", body),
            ["i < _map.length", "i < _map.capacity"]
        );
    }

    #[test]
    fn a_map_walked_by_its_enumerator_or_slots() {
        let body = "  private IntHashMap<int> _map; private int[] _array;\n  void Run() { foreach (var index in _map) { var v = _map.GetValueByIndex(index); } for (int i = 0; i < _map.lastIndex; i++) { if (_map.slots[i].key <= 0) continue; var v = _map.data[i]; } for (int i = 0; i < _array.Length; i++) { var v = _array[i]; } }";
        assert!(system("RLN2024", "", body).is_empty());
    }

    #[test]
    fn a_negative_key() {
        let body = "  private IntHashMap<int> _map;\n  void Run() { _map.Add(-1, 2, out _); _map.Has(0); _map.Has(1); _map.TryGetValue(-(1), out var v); }";
        assert_eq!(system("RLN2025", "", body), ["-1", "-(1)"]);
    }
}
