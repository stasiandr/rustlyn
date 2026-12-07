//! RLN2008: `filter.First()` where the filter may be empty.
//!
//! Morpeh's `Filter.First()` throws on an empty filter. A system made for one
//! entity returns early on `filter.IsEmpty()` first, or is skipped by its
//! `IsEnabled()` while the filter is empty. What counts as a check before
//! the call, on every path: `IsEmpty()` found false, `IsNotEmpty()` or
//! LINQ's `Any()` found true, `GetLengthSlow()` compared with zero, being
//! inside a `foreach` over the filter, and for `OnUpdate`, an `IsEnabled()`
//! of the type that says the filter is not empty. A call of a method of the
//! same type that mentions the filter, inside a condition, counts as a
//! check either way. A method the type calls itself is not judged: its
//! callers may have checked.

use rustlyn_diagnostics::Severity;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};
use rustlyn_text::TextSpan;

use super::paths::{self, Facts, Join, Rule};
use super::{
    AnalyzerDiagnostic, Checker, bodies, called_on, field_name, member_call, node_after_in,
    type_declaration, unparenthesized,
};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("First()") {
        return;
    }
    for (owner, body) in bodies(root) {
        if !matches!(
            owner.kind(),
            K::MethodDeclaration | K::GetAccessorDeclaration | K::ConstructorDeclaration
        ) {
            continue;
        }
        let calls: Vec<SyntaxNode> = body
            .descendants()
            .filter(|node| called_on(node, "First").is_some())
            .collect();
        let mut filters: Vec<String> = Vec::new();
        for call in &calls {
            if let Some(target) = called_on(call, "First")
                && let Some(name) = field_name(&target)
                && !filters.contains(&name)
                && checker.any_filter(&target).is_some()
            {
                filters.push(name);
            }
        }
        if filters.is_empty() {
            continue;
        }
        let Some(declaration) = type_declaration(&owner) else {
            continue;
        };
        let name = owner
            .child_token_of_kind(K::IdentifierToken)
            .map(|token| token.value_text().to_string());
        if let Some(name) = &name
            && owner.kind() == K::MethodDeclaration
            && declaration.descendants().any(|node| {
                node.kind() == K::IdentifierName
                    && node.text() == *name
                    && !owner.span().contains_span(node.span())
            })
        {
            continue;
        }
        let mut rule = Firsts {
            declaration: declaration.clone(),
            filters,
            found: Vec::new(),
        };
        let mut entry = Facts::new();
        if name.as_deref() == Some("OnUpdate")
            && let Some(enabled) = enabled_condition(&declaration)
        {
            paths::assume(&mut rule, &enabled, true, &mut entry);
        }
        if !paths::walk(&mut rule, &body, entry) {
            continue;
        }
        let found = std::mem::take(&mut rule.found);
        for (span, filter) in found {
            checker.found.push(AnalyzerDiagnostic::new(
                "RLN2008",
                Severity::Warning,
                span,
                format!(
                    "First() throws when '{filter}' is empty, and nothing before checks it: return early on {filter}.IsEmpty() (or use FirstOrDefault())",
                ),
            ));
        }
    }
}

/// What `IsEnabled()` of the type returns: `=> _filter.IsNotEmpty();` or
/// `{ return …; }`.
fn enabled_condition(declaration: &SyntaxNode) -> Option<SyntaxNode> {
    let method = declaration.children().find(|node| {
        node.kind() == K::MethodDeclaration
            && node
                .child_token_of_kind(K::IdentifierToken)
                .is_some_and(|token| token.value_text() == "IsEnabled")
            && node
                .child_of_kind(K::ParameterList)
                .is_some_and(|list| list.children().next().is_none())
    })?;
    if let Some(arrow) = method.child_of_kind(K::ArrowExpressionClause) {
        return arrow.children().next();
    }
    let block = method.child_of_kind(K::Block)?;
    let statements: Vec<SyntaxNode> = block.children().collect();
    match statements.as_slice() {
        [only] if only.kind() == K::ReturnStatement => only.children().next(),
        _ => None,
    }
}

struct Firsts {
    declaration: SyntaxNode,
    /// The filters `First()` is called on in the body.
    filters: Vec<String>,
    found: Vec<(TextSpan, String)>,
}

fn some(filter: &str) -> String {
    format!("some:{filter}")
}

impl Firsts {
    /// The filter `node` names, when it is one `First()` is called on here.
    fn filter(&self, node: &SyntaxNode) -> Option<String> {
        let name = field_name(node)?;
        self.filters.contains(&name).then_some(name)
    }

    /// `filter.GetLengthSlow()` compared with a number: whether it being
    /// `value` says the filter has an entity.
    fn length(&self, condition: &SyntaxNode, value: bool) -> Option<String> {
        let parts: Vec<SyntaxNode> = condition.children().collect();
        let [left, right] = parts.as_slice() else {
            return None;
        };
        let count = |node: &SyntaxNode| -> Option<String> {
            let target = called_on(node, "GetLengthSlow")?;
            self.filter(&target)
        };
        let number = |node: &SyntaxNode| -> Option<i64> {
            let node = unparenthesized(node);
            (node.kind() == K::NumericLiteralExpression)
                .then(|| node.text().parse().ok())
                .flatten()
        };
        // Put the count on the left.
        let (filter, kind, n) = if let (Some(filter), Some(n)) = (count(left), number(right)) {
            (filter, condition.kind(), n)
        } else if let (Some(filter), Some(n)) = (count(right), number(left)) {
            let flipped = match condition.kind() {
                K::GreaterThanExpression => K::LessThanExpression,
                K::LessThanExpression => K::GreaterThanExpression,
                K::GreaterThanOrEqualExpression => K::LessThanOrEqualExpression,
                K::LessThanOrEqualExpression => K::GreaterThanOrEqualExpression,
                other => other,
            };
            (filter, flipped, n)
        } else {
            return None;
        };
        let has = match (kind, value) {
            (K::GreaterThanExpression, true) => n >= 0,
            (K::GreaterThanOrEqualExpression, true) => n >= 1,
            (K::NotEqualsExpression, true) | (K::EqualsExpression, false) => n == 0,
            (K::EqualsExpression, true) => n >= 1,
            (K::LessThanExpression, false) => n >= 1,
            (K::LessThanOrEqualExpression, false) => n >= 0,
            _ => false,
        };
        has.then_some(filter)
    }
}

impl Rule for Firsts {
    fn join(&self) -> Join {
        Join::All
    }

    fn after(&mut self, node: &SyntaxNode, facts: &mut Facts) {
        let Some(target) = called_on(node, "First") else {
            return;
        };
        let Some(filter) = self.filter(&target) else {
            return;
        };
        if !facts.contains(&some(&filter)) {
            let span = node.span();
            if !self.found.iter().any(|(it, _)| *it == span) {
                self.found.push((span, filter.clone()));
            }
        }
        facts.insert(some(&filter));
    }

    fn assume(&mut self, condition: &SyntaxNode, value: bool, facts: &mut Facts) {
        if let Some(filter) = self.length(condition, value) {
            facts.insert(some(&filter));
            return;
        }
        let Some((target, name, arguments)) = member_call(condition).or_else(|| {
            // `Ready()`: a call of a method of the type.
            let callee = condition.children().next()?;
            let list = condition.child_of_kind(K::ArgumentList)?;
            (condition.kind() == K::InvocationExpression).then(|| {
                (
                    callee.clone(),
                    callee,
                    list.children()
                        .filter(|child| child.kind() == K::Argument)
                        .collect(),
                )
            })
        }) else {
            return;
        };
        if name.kind() == K::IdentifierName && arguments.is_empty() {
            let method = name.text();
            if let Some(filter) = self.filter(&target) {
                let has = match method.as_str() {
                    "IsEmpty" => !value,
                    "IsNotEmpty" | "Any" => value,
                    _ => false,
                };
                if has {
                    facts.insert(some(&filter));
                }
                return;
            }
        }
        // A method of the type that looks at the filter.
        let Some(method) = field_name(&target).filter(|_| target == name) else {
            return;
        };
        let declared: Vec<SyntaxNode> = self
            .declaration
            .descendants()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == method)
            })
            .collect();
        for declaration in declared {
            let text = declaration.text();
            for filter in self.filters.clone() {
                if text.contains(&filter) {
                    facts.insert(some(&filter));
                }
            }
        }
    }

    fn enter_loop(&mut self, statement: &SyntaxNode, facts: &mut Facts) {
        if statement.kind() == K::ForEachStatement
            && let Some(collection) = node_after_in(statement)
            && let Some(filter) = self.filter(&collection)
        {
            facts.insert(some(&filter));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILTER, system};

    fn first(body: &str) -> Vec<String> {
        system("RLN2008", "", &format!("{FILTER}{body}"))
    }

    #[test]
    fn first_on_a_filter_not_checked() {
        assert_eq!(
            first("  void OnUpdate() { var e = _filter.First(); _health.Get(e).Value++; }"),
            ["_filter.First()"]
        );
        assert_eq!(
            first(
                "  void OnUpdate(bool b) { if (b && _filter.IsEmpty()) return; var e = _filter.First(); }"
            ),
            ["_filter.First()"]
        );
        // An IsEnabled that says nothing of this filter.
        assert_eq!(
            first(
                "  bool IsEnabled() => World != null;\n  void OnUpdate() { var e = _filter.First(); }"
            ),
            ["_filter.First()"]
        );
    }

    #[test]
    fn first_after_a_check() {
        let bodies = [
            "  void OnUpdate() { if (_filter.IsEmpty()) return; var e = _filter.First(); }",
            "  void OnUpdate() { if (!_filter.IsNotEmpty()) { return; } var e = _filter.First(); }",
            "  void OnUpdate() { if (_filter.IsNotEmpty()) { var e = _filter.First(); } }",
            "  void OnUpdate() { if (_filter.GetLengthSlow() == 0) return; var e = _filter.First(); }",
            "  void OnUpdate() { if (0 < _filter.GetLengthSlow()) { var e = _filter.First(); } }",
            "  bool IsEnabled() => _filter.IsNotEmpty() && World != null;\n  void OnUpdate() { var e = _filter.First(); }",
            "  void OnUpdate() { if (!Ready()) return; var e = _filter.First(); }\n  bool Ready() => !_filter.IsEmpty();",
            "  void OnUpdate() { foreach (var x in _filter) { var e = _filter.First(); } }",
            "  void OnUpdate() { var e = _filter.FirstOrDefault(); }",
            // A method the type calls: its caller may check.
            "  void OnUpdate() { if (_filter.IsEmpty()) return; Handle(); }\n  void Handle() { var e = _filter.First(); }",
        ];
        for body in bodies {
            assert!(first(body).is_empty(), "{body}");
        }
    }
}
