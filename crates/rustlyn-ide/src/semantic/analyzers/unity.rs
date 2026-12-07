//! Unity: what costs more than it has to.
//!
//! * RLN2023: `v.magnitude` of a `UnityEngine.Vector2`, `Vector3` or
//!   `Vector4`, or `Vector2.Distance(a, b)` / `Vector3.Distance(a, b)`,
//!   compared with `<`, `>`, `<=` or `>=`: each takes a square root that a
//!   comparison does not need. `sqrMagnitude` compared with the squared
//!   value answers the same. A magnitude used as a number (scaled, stored,
//!   printed) is not reported.

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::SymbolKind;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::super::{Resolved, View};
use super::{AnalyzerDiagnostic, Facts};

pub(super) fn square_roots(view: &mut View<'_>, _: &Facts, found: &mut Vec<AnalyzerDiagnostic>) {
    let root = view.root.clone();
    let text = root.text();
    if !(text.contains("magnitude") || text.contains("Distance")) {
        return;
    }
    for node in root.descendants() {
        if !matches!(
            node.kind(),
            K::LessThanExpression
                | K::GreaterThanExpression
                | K::LessThanOrEqualExpression
                | K::GreaterThanOrEqualExpression
        ) {
            continue;
        }
        for operand in node.children() {
            let mut operand = operand;
            while operand.kind() == K::ParenthesizedExpression {
                let Some(inner) = operand.children().next() else {
                    break;
                };
                operand = inner;
            }
            if let Some(message) = square_root(view, &operand) {
                found.push(AnalyzerDiagnostic::new(
                    "RLN2023",
                    Severity::Info,
                    operand.span(),
                    message,
                ));
            }
        }
    }
}

/// What to say of `operand` when it is a magnitude or a distance of a
/// Unity vector.
fn square_root(view: &mut View<'_>, operand: &SyntaxNode) -> Option<String> {
    let (access, call) = match operand.kind() {
        K::SimpleMemberAccessExpression => (operand.clone(), false),
        K::InvocationExpression => (operand.children().next()?, true),
        _ => return None,
    };
    if access.kind() != K::SimpleMemberAccessExpression {
        return None;
    }
    let name = access.children().last()?;
    let wanted = if call { "Distance" } else { "magnitude" };
    if name.text() != wanted {
        return None;
    }
    let token = name.first_token()?;
    let Resolved::Symbol(symbol) = view.resolve(&token)? else {
        return None;
    };
    let symbols = view.compilation().symbols();
    let member = symbols.get(symbol);
    let expected = if call {
        SymbolKind::Method
    } else {
        SymbolKind::Property
    };
    if member.kind != expected {
        return None;
    }
    let vector = symbols.get(member.container?);
    if !matches!(vector.name.as_str(), "Vector2" | "Vector3" | "Vector4") {
        return None;
    }
    let namespace = symbols.get(vector.container?);
    if namespace.kind != SymbolKind::Namespace
        || namespace.name != "UnityEngine"
        || namespace
            .container
            .is_some_and(|outer| !symbols.get(outer).name.is_empty())
    {
        return None;
    }
    let vector = &vector.name;
    Some(if call {
        format!(
            "{vector}.Distance takes a square root the comparison does not need: compare (a - b).sqrMagnitude with the squared distance"
        )
    } else {
        "magnitude takes a square root the comparison does not need: compare sqrMagnitude with the squared value".to_string()
    })
}

#[cfg(test)]
mod tests {
    use super::super::tests::found_with;

    const UNITY: &str = "namespace UnityEngine {\n  public struct Vector3 {\n    public float magnitude { get { return 0; } }\n    public float sqrMagnitude { get { return 0; } }\n    public static float Distance(Vector3 a, Vector3 b) { return 0; }\n    public static Vector3 operator -(Vector3 a, Vector3 b) { return a; }\n  }\n}\n";

    fn roots(body: &str) -> Vec<String> {
        found_with(
            &format!("{UNITY}class C {{\n  float limit;\n{body}\n}}\n"),
            "RLN2023",
        )
    }

    #[test]
    fn a_square_root_in_a_comparison() {
        assert_eq!(
            roots(
                "  bool Near(UnityEngine.Vector3 a, UnityEngine.Vector3 b) { return (a - b).magnitude < limit || UnityEngine.Vector3.Distance(a, b) >= 2; }"
            ),
            ["(a - b).magnitude", "UnityEngine.Vector3.Distance(a, b)"]
        );
    }

    #[test]
    fn a_magnitude_used_as_a_number() {
        let text = "  float Speed(UnityEngine.Vector3 v) { return v.magnitude * 2; }\n  bool Near(UnityEngine.Vector3 v) { return v.sqrMagnitude < limit * limit; }\n  struct Mine { public float magnitude; }\n  bool Own(Mine m) { return m.magnitude < 1; }";
        assert!(roots(text).is_empty());
    }
}
