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
//!
//! RLN2026 is the converse, hidden for a host to show where it wants (a
//! new system): a type marked `[EcsSystem]` that does not skip the commit
//! and whose `OnUpdate` reaches no structural change at all, followed the
//! same way. Here what cannot be followed counts as a change: a virtual,
//! abstract or interface call, a delegate, a lambda or local function in a
//! body, a method of the project with no body, or a call deeper than the
//! search goes. What is known to change nothing: a stash's `Get`, `Has`,
//! `IsEmpty`, `IsNotEmpty`; a filter's `First`, `FirstOrDefault`,
//! `IsEmpty`, `IsNotEmpty`, `GetLengthSlow`; building a filter; the
//! world's `IsDisposed` and `Has`; and a non-virtual method of a compiled
//! library that is not Morpeh's. Constructors and property accessors are
//! not looked into.

use std::collections::{HashMap, HashSet};

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::{Modifiers, SemanticModel, SymbolKind, TypeKind};
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::super::super::{Resolved, Semantic, View};
use super::{AnalyzerDiagnostic, Checker, deferred, generic_identifier, member_call};

/// How deep calls are followed.
const DEPTH: usize = 8;

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    let text = root.text();
    if !text.contains("ommit") && !text.contains("EcsSystem") {
        return;
    }
    for class in root
        .descendants()
        .filter(|node| matches!(node.kind(), K::ClassDeclaration | K::StructDeclaration))
    {
        let Some(argument) = skips_commit(&class) else {
            may_skip(checker, &class);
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

/// RLN2026: a system that commits after it runs and changes nothing a
/// commit is for.
fn may_skip(checker: &mut Checker<'_, '_, '_>, class: &SyntaxNode) {
    let Some(attribute) = system_attribute(class) else {
        return;
    };
    if class
        .descendants()
        .any(|node| member_call(&node).is_some_and(|(_, name, _)| name.text() == "Commit"))
    {
        return;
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
    if updates.is_empty() {
        return;
    }
    let semantic = checker.view.semantic;
    let mut search = Search {
        semantic,
        current: checker.view.tree,
        views: HashMap::new(),
        visited: HashSet::new(),
    };
    for body in &updates {
        if !search.quiet(checker, checker.view.tree, body, 0) {
            return;
        }
    }
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2026",
        Severity::Hidden,
        attribute.span(),
        "the system makes no structural change: it may skip the commit after it runs (skipCommit: true)",
    ));
}

/// A system attribute on the type (`[EcsSystem]`, or another code
/// generator's attribute named `…System`), with no `skipCommit: true`.
fn system_attribute(class: &SyntaxNode) -> Option<SyntaxNode> {
    class
        .children()
        .filter(|child| child.kind() == K::AttributeList)
        .flat_map(|list| list.children().collect::<Vec<_>>())
        .filter(|attribute| attribute.kind() == K::Attribute)
        .find(|attribute| {
            attribute.children().next().is_some_and(|name| {
                let name = name.text();
                let short = name.rsplit('.').next().unwrap_or(&name).to_string();
                let short = short.strip_suffix("Attribute").unwrap_or(&short);
                short.ends_with("System")
            })
        })
}

/// Whether a call is known to change nothing structural.
fn harmless(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) -> bool {
    if let Some((target, name, _)) = member_call(call) {
        let method = name
            .first_token()
            .map(|token| token.value_text().to_string())
            .unwrap_or_default();
        if checker.is_stash(&target) {
            return matches!(method.as_str(), "Get" | "Has" | "IsEmpty" | "IsNotEmpty");
        }
        if checker.is_of_type(&target, "Filter") {
            return matches!(
                method.as_str(),
                "First" | "FirstOrDefault" | "IsEmpty" | "IsNotEmpty" | "GetLengthSlow"
            );
        }
        if checker.is_of_type(&target, "FilterBuilder") {
            return matches!(method.as_str(), "With" | "Without" | "Build");
        }
        if checker.is_of_type(&target, "World") {
            return matches!(method.as_str(), "IsDisposed" | "Has");
        }
    }
    compiled_elsewhere(checker.view, call)
}

/// Whether a call goes to a non-virtual method of a compiled library other
/// than Morpeh.
fn compiled_elsewhere(view: &mut View<'_>, call: &SyntaxNode) -> bool {
    let Some(callee) = call.children().next() else {
        return false;
    };
    let name = match callee.kind() {
        K::SimpleMemberAccessExpression | K::MemberBindingExpression => callee.children().last(),
        K::IdentifierName | K::GenericName => Some(callee),
        _ => None,
    };
    let Some(token) = name.and_then(|name| name.first_token()) else {
        return false;
    };
    let Some(Resolved::Symbol(symbol)) = view.resolve(&token) else {
        return false;
    };
    let semantic = view.semantic;
    let symbols = semantic.compilation.symbols();
    let found = symbols.get(symbol);
    if found.kind != SymbolKind::Method
        || found
            .locations
            .iter()
            .any(|location| semantic.paths.contains_key(&location.tree))
        || found.modifiers.contains(Modifiers::ABSTRACT)
        || found.modifiers.contains(Modifiers::VIRTUAL)
        || found.modifiers.contains(Modifiers::OVERRIDE)
    {
        return false;
    }
    let mut container = found.container;
    while let Some(at) = container {
        let symbol = symbols.get(at);
        if matches!(
            symbol.type_kind(),
            Some(TypeKind::Interface | TypeKind::Delegate)
        ) {
            return false;
        }
        if symbol.kind == SymbolKind::Namespace && symbol.name == "Scellecs" {
            return false;
        }
        container = symbol.container;
    }
    true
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

    /// Whether `body`, and every call it makes, surely changes nothing
    /// structural.
    fn quiet(
        &mut self,
        checker: &mut Checker<'_, 's, '_>,
        tree: usize,
        body: &SyntaxNode,
        depth: usize,
    ) -> bool {
        if depth > DEPTH {
            return false;
        }
        if !self.visited.insert((tree, body.span().start())) {
            return true;
        }
        if body
            .descendants()
            .any(|node| super::paths::is_deferred(node.kind()))
        {
            return false;
        }
        let calls: Vec<SyntaxNode> = body
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression)
            .collect();
        for call in calls {
            let (change, known, callee) = if tree == self.current {
                (
                    structural(checker, &call),
                    harmless(checker, &call),
                    callee(checker.view, &call),
                )
            } else {
                let Some(mut view) = self.take_view(tree) else {
                    return false;
                };
                let mut ignored = Vec::new();
                let mut other = Checker {
                    view: &mut view,
                    stashes: HashMap::new(),
                    fields: HashMap::new(),
                    found: &mut ignored,
                };
                let change = structural(&mut other, &call);
                let known = harmless(&mut other, &call);
                let callee = callee(other.view, &call);
                self.views.insert(tree, view);
                (change, known, callee)
            };
            if change.is_some() {
                return false;
            }
            if known {
                continue;
            }
            let Some((_, into, at)) = callee else {
                return false;
            };
            let root = if into == self.current {
                checker.view.root.clone()
            } else {
                let Some(view) = self.take_view(into) else {
                    return false;
                };
                let root = view.root.clone();
                self.views.insert(into, view);
                root
            };
            let Some(inner) = body_at(&root, at) else {
                return false;
            };
            if !self.quiet(checker, into, &inner, depth + 1) {
                return false;
            }
        }
        true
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
    fn a_system_that_changes_nothing_may_skip_the_commit() {
        let body = format!(
            "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ if (_armor.Has(e)) Heal(e); }} }}\n  private void Heal(Entity e) {{ _health.Get(e).Value++; }}"
        );
        assert_eq!(system("RLN2026", "[EcsSystem]", &body), ["EcsSystem"]);
        // Another generator's system attribute.
        assert_eq!(
            system(
                "RLN2026",
                "public class FrameSystemAttribute : System.Attribute { }\n [FrameSystem]",
                &body
            ),
            ["FrameSystem"]
        );
    }

    #[test]
    fn a_system_that_changes_or_may_change_structure() {
        let bodies = [
            format!(
                "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ Kill(e); }} }}\n  private void Kill(Entity e) {{ _armor.Remove(e); }}"
            ),
            format!("{FILTER}  void OnUpdate() {{ Hook(); }}\n  protected virtual void Hook() {{ }}"),
            format!(
                "{FILTER}  public delegate void Hook();\n  public Hook Done;\n  void OnUpdate() {{ Done(); }}"
            ),
            format!(
                "{FILTER}  void OnUpdate() {{ System.Action a = () => {{ }}; }}"
            ),
        ];
        for body in &bodies {
            assert!(system("RLN2026", "[EcsSystem]", body).is_empty(), "{body}");
        }
        let body = format!("{FILTER}  void OnUpdate() {{ _health.Get(default); }}");
        assert!(system("RLN2026", "[EcsSystem(skipCommit: true)]", &body).is_empty());
        assert!(system("RLN2026", "", &body).is_empty());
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
