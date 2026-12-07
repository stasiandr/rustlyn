//! RLN2009: a system that skips the commit after it runs, yet changes the
//! world's structure.
//!
//! Morpeh's `[EcsSystem(skipCommit: true)]` (and any system attribute with a
//! `skipCommit` argument made the same way) tells the group not to commit
//! the world after the system: a component it sets or removes, an entity it
//! creates or removes, is not seen by filters until a later system commits.
//! The check follows `OnUpdate` through the calls it makes, into methods of
//! the project in any file (services, extension methods), and reports the
//! first structural change it reaches: a stash's `Set`, `Add`, `Remove` or
//! `RemoveAll`, `World.CreateEntity()`, `World.RemoveEntity()`, or the old
//! `entity.AddComponent<T>()`/`SetComponent`/`RemoveComponent`. A virtual,
//! abstract or interface call, a delegate and a lambda are not followed. A
//! type that calls `Commit()` itself is not judged.

use std::collections::{HashMap, HashSet};

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::{Modifiers, SemanticModel, SymbolKind, TypeKind};
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::super::super::{Resolved, Semantic, View};
use super::{AnalyzerDiagnostic, Checker, deferred, generic_identifier, member_call};

/// How deep calls are followed.
const DEPTH: usize = 8;

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("ommit") {
        return;
    }
    for class in root
        .descendants()
        .filter(|node| matches!(node.kind(), K::ClassDeclaration | K::StructDeclaration))
    {
        let Some(argument) = skips_commit(&class) else {
            continue;
        };
        if class
            .descendants()
            .any(|node| member_call(&node).is_some_and(|(_, name, _)| name.text() == "Commit"))
        {
            continue;
        }
        let updates: Vec<SyntaxNode> = class
            .children()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == "OnUpdate")
            })
            .filter_map(|method| {
                method
                    .children()
                    .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause))
            })
            .collect();
        let semantic = checker.view.semantic;
        let mut search = Search {
            semantic,
            current: checker.view.tree,
            views: HashMap::new(),
            visited: HashSet::new(),
        };
        let mut changes = Vec::new();
        for body in updates {
            search.scan(
                checker,
                checker.view.tree,
                &body,
                0,
                &mut Vec::new(),
                &mut changes,
            );
        }
        let Some((what, chain)) = changes.first() else {
            continue;
        };
        let via = if chain.is_empty() {
            String::new()
        } else {
            format!(" (through {})", chain.join(" → "))
        };
        let more = match changes.len() {
            1 => String::new(),
            2 => ", and 1 more".to_string(),
            n => format!(", and {} more", n - 1),
        };
        checker.found.push(AnalyzerDiagnostic::new(
            "RLN2009",
            Severity::Warning,
            argument.span(),
            format!(
                "the system skips the commit after it runs, yet changes the world's structure: {what}{via}{more}; filters do not see the change until a later system commits: drop skipCommit",
            ),
        ));
    }
}

/// The `skipCommit: true` argument of a system attribute on the type.
fn skips_commit(class: &SyntaxNode) -> Option<SyntaxNode> {
    for attribute in class
        .children()
        .filter(|child| child.kind() == K::AttributeList)
        .flat_map(|list| list.children().collect::<Vec<_>>())
        .filter(|attribute| attribute.kind() == K::Attribute)
    {
        let name = attribute.children().next()?.text();
        let short = name.rsplit('.').next().unwrap_or(&name).to_string();
        let arguments: Vec<SyntaxNode> = attribute
            .descendants()
            .filter(|node| node.kind() == K::AttributeArgument)
            .collect();
        for (index, argument) in arguments.iter().enumerate() {
            let Some(value) = argument.children().last() else {
                continue;
            };
            if value.kind() != K::TrueLiteralExpression {
                continue;
            }
            let named = argument
                .children()
                .find(|child| matches!(child.kind(), K::NameColon | K::NameEquals))
                .and_then(|name| name.first_token())
                .map(|token| token.value_text().to_string());
            match named {
                Some(name) if name.eq_ignore_ascii_case("skipCommit") => {
                    return Some(argument.clone());
                }
                None if index == 0
                    && matches!(short.as_str(), "EcsSystem" | "EcsSystemAttribute") =>
                {
                    return Some(argument.clone());
                }
                _ => {}
            }
        }
    }
    None
}

struct Search<'s> {
    semantic: &'s Semantic,
    current: usize,
    /// Views of the other files calls lead into.
    views: HashMap<usize, View<'s>>,
    visited: HashSet<(usize, u32)>,
}

impl<'s> Search<'s> {
    /// The structural changes `body` makes, itself or through the calls it
    /// makes, with the methods on the way.
    fn scan(
        &mut self,
        checker: &mut Checker<'_, 's, '_>,
        tree: usize,
        body: &SyntaxNode,
        depth: usize,
        chain: &mut Vec<String>,
        changes: &mut Vec<(String, Vec<String>)>,
    ) {
        if depth > DEPTH || !self.visited.insert((tree, body.span().start())) {
            return;
        }
        let calls: Vec<SyntaxNode> = body
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression && !deferred(node, body))
            .collect();
        for call in calls {
            let (change, callee) = if tree == self.current {
                (structural(checker, &call), callee(checker.view, &call))
            } else {
                let Some(mut view) = self.take_view(tree) else {
                    return;
                };
                let mut ignored = Vec::new();
                let mut other = Checker {
                    view: &mut view,
                    stashes: HashMap::new(),
                    fields: HashMap::new(),
                    found: &mut ignored,
                };
                let change = structural(&mut other, &call);
                let callee = callee(other.view, &call);
                self.views.insert(tree, view);
                (change, callee)
            };
            if let Some(change) = change {
                changes.push((change, chain.clone()));
                continue;
            }
            let Some((name, into, at)) = callee else {
                continue;
            };
            let root = if into == self.current {
                checker.view.root.clone()
            } else {
                let Some(view) = self.take_view(into) else {
                    continue;
                };
                let root = view.root.clone();
                self.views.insert(into, view);
                root
            };
            let Some(inner) = body_at(&root, at) else {
                continue;
            };
            chain.push(format!("{name}()"));
            self.scan(checker, into, &inner, depth + 1, chain, changes);
            chain.pop();
        }
    }

    fn take_view(&mut self, tree: usize) -> Option<View<'s>> {
        match self.views.remove(&tree) {
            Some(view) => Some(view),
            None => self.semantic.view(tree),
        }
    }
}

/// The body of the method declared at `at` in `root`.
fn body_at(root: &SyntaxNode, at: u32) -> Option<SyntaxNode> {
    let token = root.find_token(at)?;
    let owner = SemanticModel::body_owner(token.parent())?;
    if owner.kind() != K::MethodDeclaration {
        return None;
    }
    owner
        .children()
        .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause))
}

/// The method a call goes to, when it is one of the project's with a body
/// that is the one that runs: its name, file and where it is declared.
fn callee(view: &mut View<'_>, call: &SyntaxNode) -> Option<(String, usize, u32)> {
    let callee = call.children().next()?;
    let name = match callee.kind() {
        K::SimpleMemberAccessExpression | K::MemberBindingExpression => callee.children().last()?,
        K::IdentifierName | K::GenericName => callee,
        _ => return None,
    };
    let token = name.first_token()?;
    let Resolved::Symbol(symbol) = view.resolve(&token)? else {
        return None;
    };
    let semantic = view.semantic;
    let symbols = semantic.compilation.symbols();
    let found = symbols.get(symbol);
    if found.kind != SymbolKind::Method
        || found.modifiers.contains(Modifiers::ABSTRACT)
        || found.modifiers.contains(Modifiers::VIRTUAL)
        || found.modifiers.contains(Modifiers::OVERRIDE)
        || found
            .container
            .is_some_and(|it| symbols.get(it).type_kind() == Some(TypeKind::Interface))
    {
        return None;
    }
    let label = match found.container {
        Some(container) => format!("{}.{}", symbols.get(container).name, found.name),
        None => found.name.clone(),
    };
    for location in &found.locations {
        if !semantic.paths.contains_key(&location.tree) {
            continue;
        }
        let root = semantic.compilation.trees().get(location.tree)?.root();
        if body_at(&root, location.span.start()).is_some() {
            return Some((label, location.tree, location.span.start()));
        }
    }
    None
}

/// What structural change a call is, if it is one.
fn structural(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) -> Option<String> {
    let (target, name, arguments) = member_call(call)?;
    let text: String = call.text().split_whitespace().collect::<Vec<_>>().join(" ");
    if name.kind() == K::IdentifierName {
        let method = name.text();
        match method.as_str() {
            "Set" | "Add" | "Remove" | "RemoveAll" if checker.is_stash(&target) => Some(text),
            "CreateEntity" | "RemoveEntity"
                if checker.is_of_type(&target, "World") || target.text().ends_with("World") =>
            {
                Some(text)
            }
            "MigrateTo" | "Dispose"
                if arguments.len() <= 2 && checker.is_of_type(&target, "Entity") =>
            {
                Some(text)
            }
            _ => None,
        }
    } else {
        let generic = generic_identifier(&name)?;
        (matches!(
            generic.as_str(),
            "AddComponent" | "SetComponent" | "RemoveComponent"
        ) && checker.is_of_type(&target, "Entity"))
        .then_some(text)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::super::tests::compile;
    use super::super::tests::{FILTER, MORPEH, system};

    #[test]
    fn a_system_that_skips_the_commit_and_changes_structure() {
        let attribute = "[EcsSystem(skipCommit: true)]";
        assert_eq!(
            system(
                "RLN2009",
                attribute,
                &format!(
                    "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ _armor.Set(e, new Armor()); }} }}"
                )
            ),
            ["skipCommit: true"]
        );
        // Through a method of the type, and a positional argument.
        assert_eq!(
            system(
                "RLN2009",
                "[EcsSystem(true)]",
                &format!(
                    "{FILTER}  void OnUpdate() {{ Spawn(); }}\n  private void Spawn() {{ World.CreateEntity(); }}"
                )
            ),
            ["true"]
        );
    }

    #[test]
    fn a_system_that_only_reads_or_commits() {
        let bodies = [
            format!(
                "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ _health.Get(e).Value++; }} }}"
            ),
            // A callback runs later, a virtual call is not followed.
            format!(
                "{FILTER}  public event System.Action Done;\n  void OnUpdate() {{ Done += () => World.CreateEntity(); Hook(); }}\n  protected virtual void Hook() {{ World.CreateEntity(); }}"
            ),
        ];
        for body in &bodies {
            assert!(
                system("RLN2009", "[EcsSystem(skipCommit: true)]", body).is_empty(),
                "{body}"
            );
        }
        let body = format!("{FILTER}  void OnUpdate() {{ World.CreateEntity(); }}");
        assert!(system("RLN2009", "[EcsSystem]", &body).is_empty());
        assert!(system("RLN2009", "[EcsSystem(skipCommit: false)]", &body).is_empty());
    }

    #[test]
    fn a_change_in_a_service_in_another_file() {
        let system = "namespace Game {\n using Scellecs.Morpeh;\n [EcsSystem(skipCommit: true)]\n public partial class S {\n  public World World;\n  public Spawner Spawner;\n  void OnUpdate() { Spawner.Spawn(World); }\n }\n}\n";
        let service = "namespace Game {\n using Scellecs.Morpeh;\n public class Spawner {\n  public void Spawn(World world) { Make(world); }\n  void Make(World world) { world.CreateEntity(); }\n }\n}\n";
        let semantic = compile(
            &[("M.cs", MORPEH), ("S.cs", system), ("P.cs", service)],
            false,
        )
        .expect("compiled");
        let found: Vec<String> = semantic
            .analyzer_diagnostics(std::path::Path::new("/p/S.cs"), None)
            .expect("analyzed")
            .into_iter()
            .filter(|found| found.id == "RLN2009")
            .map(|found| found.message)
            .collect();
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("world.CreateEntity() (through Spawner.Spawn() → Spawner.Make())"),
            "{}",
            found[0]
        );
    }
}
