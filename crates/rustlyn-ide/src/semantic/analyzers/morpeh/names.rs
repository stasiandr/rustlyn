//! RLN2019: a stash field declared by hand under another name than the one
//! Morpeh's source generator gives a stash of its component.
//!
//! `[IncludeStash(typeof(T))]` adds `_t` for `T`, `_foo_Bar` for `Foo<Bar>`
//! ([`Component::generated_field`]); a stash declared by hand reads the
//! same when it is named the same way, and moves to the attribute without
//! renaming its uses. Only private fields of `Stash<T>` or
//! `DisposableStash<T>` whose component the compiler resolves, and only
//! where the type has one stash of that component: two of them need two
//! names.

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::Type;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::{AnalyzerDiagnostic, Checker, Component};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("Stash<") {
        return;
    }
    for declaration in root
        .descendants()
        .filter(|node| matches!(node.kind(), K::ClassDeclaration | K::StructDeclaration))
    {
        let mut stashes: Vec<(Component, rustlyn_syntax::SyntaxToken)> = Vec::new();
        for field in declaration
            .children()
            .filter(|child| child.kind() == K::FieldDeclaration)
        {
            if field.child_tokens().any(|token| {
                matches!(
                    token.kind(),
                    K::PublicKeyword | K::ProtectedKeyword | K::InternalKeyword | K::StaticKeyword
                )
            }) {
                continue;
            }
            let Some(variables) = field.child_of_kind(K::VariableDeclaration) else {
                continue;
            };
            let Some(ty) = variables.children().next() else {
                continue;
            };
            let Some(component) = stash_component(checker, &ty) else {
                continue;
            };
            for declarator in variables
                .children()
                .filter(|child| child.kind() == K::VariableDeclarator)
            {
                if let Some(token) = declarator.child_token_of_kind(K::IdentifierToken) {
                    stashes.push((component.clone(), token));
                }
            }
        }
        for (component, token) in &stashes {
            if stashes
                .iter()
                .filter(|(other, _)| other.same(component))
                .count()
                != 1
            {
                continue;
            }
            let generated = component.generated_field();
            let name = token.value_text();
            if name == generated {
                continue;
            }
            let label = &component.label;
            checker.found.push(AnalyzerDiagnostic::new(
                "RLN2019",
                Severity::Info,
                token.span(),
                format!(
                    "rename '{name}' to '{generated}', the name the source generator gives a stash of '{label}'"
                ),
            ));
        }
    }
}

/// The component of a written `Stash<T>` type, when the compiler knows it.
fn stash_component(checker: &mut Checker<'_, '_, '_>, ty: &SyntaxNode) -> Option<Component> {
    let resolved = checker.view.model.type_of_syntax(ty);
    let Type::Named {
        symbol,
        type_arguments,
    } = &resolved
    else {
        return None;
    };
    let name = &checker.view.compilation().symbols().get(*symbol).name;
    if !matches!(name.as_str(), "Stash" | "DisposableStash") {
        return None;
    }
    let [argument] = type_arguments.as_slice() else {
        return None;
    };
    checker.component_of_type(argument)
}

#[cfg(test)]
mod tests {
    use super::super::tests::system;

    #[test]
    fn a_stash_named_otherwise() {
        let body = "  private Stash<Box<Health>> _boxes;\n  private Stash<Request> requests;\n  public Stash<Dead> Dead;\n";
        assert_eq!(system("RLN2019", "", body), ["_boxes", "requests"]);
    }

    #[test]
    fn a_stash_named_as_generated() {
        let bodies = [
            "  private Stash<Box<Health>> _box_Health;\n  private Stash<Request> _request;\n",
            // Two stashes of one component need two names.
            "  private Stash<Dead> _dead; private Stash<Dead> _deadToo;\n",
            // A component the compiler does not know.
            "  private Stash<Missing> _whatever;\n",
        ];
        for body in bodies {
            assert!(system("RLN2019", "", body).is_empty(), "{body}");
        }
    }
}
