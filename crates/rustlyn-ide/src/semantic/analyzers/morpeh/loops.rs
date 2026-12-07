//! What a loop over a filter, or a filter itself, could leave to Morpeh.
//!
//! * RLN2010: the iteration starts by skipping entities on a presence
//!   check of a component (`if (!stash.Has(e)) continue;`, or the whole
//!   body inside `if (stash.Has(e)) { … }`) that the loop never sets,
//!   adds or removes: the filter can say it with `With<>`/`Without<>`, and
//!   the skipped entities are not walked at all.
//! * RLN2020: a filter field built `With<X>()` and nothing else that the
//!   type only asks `IsEmpty()`/`IsNotEmpty()`: the stash of `X` answers
//!   the same.
//! * RLN2021: a loop over a filter of one component (`With<X>()`, no
//!   `Without<>`) whose body touches its entity only to `Get` that
//!   component, and changes no stash: `foreach (ref var x in stash)` walks
//!   the same values without the entity.
//! * RLN2022: a loop over a filter of one component whose body only
//!   removes it from the entity: `stash.RemoveAll()`.
//!
//! Only filters whose every assignment is a chain [`Checker::filter`]
//! reads are judged.

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::SymbolKind;
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::{
    AnalyzerDiagnostic, Checker, Component, called_on, field_name, is_plain_argument,
    iteration, jumps, member_call, shape_of_all, statements, unparenthesized, values_of,
};

pub(super) fn run(checker: &mut Checker<'_, '_, '_>, root: &SyntaxNode) {
    if !root.text().contains("Filter") {
        return;
    }
    for statement in root.descendants() {
        match statement.kind() {
            K::ForEachStatement => for_each(checker, &statement),
            K::ClassDeclaration | K::StructDeclaration => emptiness_only(checker, &statement),
            _ => {}
        }
    }
}

fn for_each(checker: &mut Checker<'_, '_, '_>, statement: &SyntaxNode) {
    let Some((entity, collection, body)) = iteration(statement) else {
        return;
    };
    let Some((filter, shape)) = checker.filter(&collection) else {
        return;
    };
    presence_checks(checker, &entity, &body, &filter, &shape);
    if let ([only], []) = (shape.with.as_slice(), shape.without.as_slice()) {
        let only = only.clone();
        walk_the_stash(checker, &entity, &collection, &body, &only);
        remove_all(checker, &entity, &collection, &body, &only);
    }
}

/// RLN2010.
fn presence_checks(
    checker: &mut Checker<'_, '_, '_>,
    entity: &str,
    body: &SyntaxNode,
    filter: &str,
    shape: &super::Shape,
) {
    let statements = statements(body);
    // What each check keeps: the condition, its component, and whether the
    // entities kept have it.
    let mut checks: Vec<(SyntaxNode, Component, bool)> = Vec::new();
    match statements.as_slice() {
        [only]
            if only.kind() == K::IfStatement
                && only.child_of_kind(K::ElseClause).is_none()
                && only.children().nth(1).is_some_and(|then| !jumps(&then)) =>
        {
            if let Some(condition) = only.children().next()
                && let Some((component, has)) = presence(checker, &condition, entity)
            {
                checks.push((condition, component, has));
            }
        }
        _ => {
            for statement in &statements {
                if statement.kind() != K::IfStatement
                    || statement.child_of_kind(K::ElseClause).is_some()
                {
                    break;
                }
                let parts: Vec<SyntaxNode> = statement.children().collect();
                let [condition, then] = parts.as_slice() else {
                    break;
                };
                if !only_continues(then) {
                    break;
                }
                let Some((component, has)) = presence(checker, condition, entity) else {
                    break;
                };
                // `continue` when it has: the entities kept lack it.
                checks.push((condition.clone(), component, !has));
            }
        }
    }
    if checks.is_empty() {
        return;
    }
    let changed = changed_in(checker, body, entity);
    for (condition, component, kept_have) in checks {
        let named = shape
            .with
            .iter()
            .chain(shape.without.iter())
            .any(|it| it.same(&component));
        if named || changed.iter().any(|it| it.same(&component)) {
            continue;
        }
        let label = &component.label;
        let message = if kept_have {
            format!(
                "the loop skips the entities of '{filter}' that have no '{label}': build the filter With<{label}>() instead of checking each entity"
            )
        } else {
            format!(
                "the loop skips the entities of '{filter}' that have '{label}': build the filter Without<{label}>() instead of checking each entity"
            )
        };
        checker.found.push(AnalyzerDiagnostic::new(
            "RLN2010",
            Severity::Info,
            condition.span(),
            message,
        ));
    }
}

/// `stash.Has(entity)` or `!stash.Has(entity)`: the component, and whether
/// the condition being true means the entity has it.
fn presence(
    checker: &mut Checker<'_, '_, '_>,
    condition: &SyntaxNode,
    entity: &str,
) -> Option<(Component, bool)> {
    let condition = unparenthesized(condition);
    if condition.kind() == K::LogicalNotExpression {
        let inner = unparenthesized(&condition.children().next()?);
        let (component, has) = presence(checker, &inner, entity)?;
        return Some((component, !has));
    }
    if condition.kind() != K::InvocationExpression {
        return None;
    }
    let (target, name, arguments) = member_call(&condition)?;
    if name.kind() != K::IdentifierName || name.text() != "Has" {
        return None;
    }
    let [argument] = arguments.as_slice() else {
        return None;
    };
    if !is_plain_argument(argument, entity) {
        return None;
    }
    checker
        .stash_component(&target)
        .map(|component| (component, true))
}

/// `continue;` or `{ continue; }`.
fn only_continues(statement: &SyntaxNode) -> bool {
    match statement.kind() {
        K::ContinueStatement => true,
        K::Block => matches!(
            statement.children().collect::<Vec<_>>().as_slice(),
            [only] if only.kind() == K::ContinueStatement
        ),
        _ => false,
    }
}

/// The components the loop body sets, adds or removes, on any entity, there
/// or in a method of the type it hands the entity to.
fn changed_in(checker: &mut Checker<'_, '_, '_>, body: &SyntaxNode, entity: &str) -> Vec<Component> {
    let calls: Vec<SyntaxNode> = body
        .descendants()
        .filter(|node| node.kind() == K::InvocationExpression)
        .collect();
    let mut found = Vec::new();
    for call in &calls {
        if let Some((_, component)) = checker.stash_op(call, &["Set", "Add", "Remove", "RemoveAll"])
        {
            found.push(component);
        }
        if let Some(component) = checker.stash_call(call, entity, &["Set", "Remove"]) {
            found.push(component);
        }
        found.extend(checker.helper_does(call, entity, &["Set", "Add", "Remove"]));
    }
    found
}

/// RLN2021.
fn walk_the_stash(
    checker: &mut Checker<'_, '_, '_>,
    entity: &str,
    collection: &SyntaxNode,
    body: &SyntaxNode,
    component: &Component,
) {
    let mut stash: Option<String> = None;
    for node in body.descendants() {
        match node.kind() {
            K::ParenthesizedLambdaExpression
            | K::SimpleLambdaExpression
            | K::AnonymousMethodExpression
            | K::LocalFunctionStatement => return,
            K::IdentifierName if node.text() == entity => {
                // `stash.Get(entity)` of the filter's component, nothing else.
                let Some(argument) = node.parent().cloned() else {
                    return;
                };
                let Some(call) = argument
                    .parent()
                    .and_then(|list| list.parent())
                    .cloned()
                else {
                    return;
                };
                if argument.kind() != K::Argument || !is_plain_argument(&argument, entity) {
                    return;
                }
                let Some((target, name, arguments)) = member_call(&call) else {
                    return;
                };
                if name.text() != "Get" || arguments.len() != 1 || !is_data_stash(checker, &target)
                {
                    return;
                }
                if checker
                    .stash_component(&target)
                    .is_none_or(|it| !it.same(component))
                {
                    return;
                }
                let Some(field) = field_name(&target) else {
                    return;
                };
                match &stash {
                    Some(seen) if *seen != field => return,
                    _ => stash = Some(field),
                }
            }
            K::InvocationExpression => {
                if !leaves_stashes_alone(checker, &node) {
                    return;
                }
            }
            _ => {}
        }
    }
    let Some(stash) = stash else {
        return;
    };
    let label = &component.label;
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2021",
        Severity::Info,
        collection.span(),
        format!(
            "the loop only reads '{label}' of its entities: walk the stash instead, foreach (ref var item in {stash})"
        ),
    ));
}

/// Whether a stash is of a component with data: one `Get` reads.
fn is_data_stash(checker: &mut Checker<'_, '_, '_>, target: &SyntaxNode) -> bool {
    use rustlyn_semantics::Type;
    match checker.view.type_of(target) {
        Type::Named { symbol, .. } => {
            let name = &checker.view.compilation().symbols().get(symbol).name;
            matches!(name.as_str(), "Stash" | "DisposableStash")
        }
        _ => checker.stash_component(target).is_some(),
    }
}

/// Whether a call inside a loop leaves the stashes as they are: not a
/// change to a stash, not the world's, and not a method of the type that
/// may make one. A stash walked while it changes skips or repeats items.
pub(super) fn leaves_stashes_alone(checker: &mut Checker<'_, '_, '_>, call: &SyntaxNode) -> bool {
    let Some(callee) = call.children().next() else {
        return false;
    };
    if field_name(&callee).is_some() {
        // A method of the type.
        return false;
    }
    let Some((target, name, _)) = member_call(call) else {
        return false;
    };
    if checker.is_stash(&target) {
        return matches!(name.text().as_str(), "Get" | "Has");
    }
    if checker.is_of_type(&target, "World") || checker.is_of_type(&target, "Entity") {
        return false;
    }
    // A static method of a type the compiler knows, given no entity.
    let static_call = checker
        .view
        .model
        .symbol_at(&target)
        .is_some_and(|symbol| {
            checker.view.compilation().symbols().get(symbol).kind == SymbolKind::NamedType
        });
    let arguments: Vec<SyntaxNode> = call
        .child_of_kind(K::ArgumentList)
        .map(|list| list.children().collect())
        .unwrap_or_default();
    static_call
        && arguments.iter().all(|argument| {
            argument
                .children()
                .last()
                .is_some_and(|value| !checker.is_of_type(&value, "Entity"))
        })
}

/// RLN2022.
fn remove_all(
    checker: &mut Checker<'_, '_, '_>,
    entity: &str,
    collection: &SyntaxNode,
    body: &SyntaxNode,
    component: &Component,
) {
    let statements = statements(body);
    let [statement] = statements.as_slice() else {
        return;
    };
    if statement.kind() != K::ExpressionStatement {
        return;
    }
    let Some(call) = statement.children().next() else {
        return;
    };
    if checker
        .stash_call(&call, entity, &["Remove"])
        .is_none_or(|it| !it.same(component))
    {
        return;
    }
    let Some((target, _, arguments)) = member_call(&call) else {
        return;
    };
    let Some(stash) = field_name(&target) else {
        return;
    };
    if arguments.len() != 1 {
        return;
    }
    let label = &component.label;
    checker.found.push(AnalyzerDiagnostic::new(
        "RLN2022",
        Severity::Info,
        collection.span(),
        format!(
            "the loop removes '{label}' from every entity that has it: call {stash}.RemoveAll() instead"
        ),
    ));
}

/// RLN2020: the filter fields of a type that it only asks whether they are
/// empty.
fn emptiness_only(checker: &mut Checker<'_, '_, '_>, declaration: &SyntaxNode) {
    let fields: Vec<SyntaxNode> = declaration
        .children()
        .filter(|child| child.kind() == K::FieldDeclaration)
        .collect();
    for field in fields {
        if field.child_tokens().any(|token| {
            matches!(
                token.kind(),
                K::PublicKeyword | K::ProtectedKeyword | K::InternalKeyword | K::StaticKeyword
            )
        }) {
            continue;
        }
        let declarators: Vec<SyntaxNode> = field
            .child_of_kind(K::VariableDeclaration)
            .map(|declaration| {
                declaration
                    .children()
                    .filter(|child| child.kind() == K::VariableDeclarator)
                    .collect()
            })
            .unwrap_or_default();
        for declarator in declarators {
            let Some(token) = declarator.child_token_of_kind(K::IdentifierToken) else {
                continue;
            };
            let name = token.value_text().to_string();
            let values = values_of(declaration, &name, true);
            let mut only: Option<Component> = None;
            let mut known = !values.is_empty();
            for value in &values {
                if matches!(
                    unparenthesized(value).kind(),
                    K::NullLiteralExpression | K::DefaultLiteralExpression
                ) {
                    continue;
                }
                match shape_of_all(std::slice::from_ref(value), checker) {
                    Some(shape) if shape.with.len() == 1 && shape.without.is_empty() => {
                        let component = shape.with[0].clone();
                        if only.as_ref().is_some_and(|it| !it.same(&component)) {
                            known = false;
                        }
                        only = Some(component);
                    }
                    _ => known = false,
                }
            }
            let Some(component) = only.filter(|_| known) else {
                continue;
            };
            if !only_asked_if_empty(declaration, &name) || used_elsewhere(checker, declaration, &name)
            {
                continue;
            }
            let label = &component.label;
            checker.found.push(AnalyzerDiagnostic::new(
                "RLN2020",
                Severity::Info,
                token.span(),
                format!(
                    "'{name}' is only asked whether it is empty: ask the stash of '{label}' (IsEmpty()/IsNotEmpty()) and drop the filter"
                ),
            ));
        }
    }
}

/// Whether every mention of the field in the type is an assignment of it
/// or `IsEmpty()`/`IsNotEmpty()` on it, and there is at least one of those.
fn only_asked_if_empty(declaration: &SyntaxNode, name: &str) -> bool {
    let mut asked = false;
    for mention in declaration
        .descendants()
        .filter(|node| node.kind() == K::IdentifierName && node.text() == name)
    {
        let mut node = mention.clone();
        if let Some(access) = node.parent()
            && access.kind() == K::SimpleMemberAccessExpression
            && access
                .children()
                .next()
                .is_some_and(|this| this.kind() == K::ThisExpression)
        {
            node = access.clone();
        }
        let Some(parent) = node.parent().cloned() else {
            return false;
        };
        if parent.kind() == K::SimpleAssignmentExpression
            && parent.children().next().as_ref() == Some(&node)
        {
            continue;
        }
        if parent.kind() == K::SimpleMemberAccessExpression
            && let Some(call) = parent.parent()
            && (called_on(call, "IsEmpty").as_ref() == Some(&node)
                || called_on(call, "IsNotEmpty").as_ref() == Some(&node))
        {
            asked = true;
            continue;
        }
        return false;
    }
    asked
}

/// Whether another part of a partial type, in another file, mentions the
/// field.
fn used_elsewhere(checker: &mut Checker<'_, '_, '_>, declaration: &SyntaxNode, name: &str) -> bool {
    if !declaration
        .child_tokens()
        .any(|token| token.kind() == K::PartialKeyword)
    {
        return false;
    }
    let Some(symbol) = checker.view.model.declared_symbol(declaration) else {
        return true;
    };
    let here = checker.view.tree;
    let compilation = checker.view.compilation();
    compilation
        .symbols()
        .get(symbol)
        .locations
        .iter()
        .filter(|location| location.tree != here)
        .any(|location| {
            compilation
                .trees()
                .get(location.tree)
                .is_none_or(|tree| tree.root().text().contains(name))
        })
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILTER, system};

    fn loops(id: &str, body: &str) -> Vec<String> {
        system(id, "", &format!("{FILTER}{body}"))
    }

    #[test]
    fn a_presence_check_that_belongs_in_the_filter() {
        assert_eq!(
            loops(
                "RLN2010",
                "  void OnUpdate() { foreach (var e in _filter) { if (!_armor.Has(e)) continue; _armor.Get(e).Value++; } }"
            ),
            ["!_armor.Has(e)"]
        );
        assert_eq!(
            loops(
                "RLN2010",
                "  void OnUpdate() { foreach (var e in _filter) { if (_armor.Has(e)) { continue; } _health.Get(e).Value++; } }"
            ),
            ["_armor.Has(e)"]
        );
        assert_eq!(
            loops(
                "RLN2010",
                "  void OnUpdate() { foreach (var e in _filter) { if (_armor.Has(e)) { _armor.Get(e).Value++; } } }"
            ),
            ["_armor.Has(e)"]
        );
    }

    #[test]
    fn a_presence_check_the_loop_needs() {
        let bodies = [
            // The loop sets the component it checks.
            "  void OnUpdate() { foreach (var e in _filter) { if (_armor.Has(e)) continue; _armor.Set(e, new Armor()); } }",
            // A check after other work.
            "  void OnUpdate() { foreach (var e in _filter) { _health.Get(e).Value++; if (!_armor.Has(e)) continue; _armor.Get(e).Value++; } }",
            // An `else`: both kinds of entity are handled.
            "  void OnUpdate() { foreach (var e in _filter) { if (_armor.Has(e)) { _armor.Get(e).Value++; } else { _health.Get(e).Value++; } } }",
            // Another entity's component.
            "  void OnUpdate(Entity other) { foreach (var e in _filter) { if (!_armor.Has(other)) continue; _health.Get(e).Value++; } }",
        ];
        for body in bodies {
            assert!(loops("RLN2010", body).is_empty(), "{body}");
        }
        // A filter not built from a chain.
        let body = "  public Filter Given;\n  void OnUpdate() { foreach (var e in Given) { if (!_armor.Has(e)) continue; } }";
        assert!(super::super::tests::system("RLN2010", "", body).is_empty());
    }

    #[test]
    fn a_filter_only_asked_if_empty() {
        let body = "  private Filter _any;\n  void OnAwake() { _any = World.Filter.With<Health>().Build(); }\n  bool IsEnabled() => _any.IsNotEmpty();\n  void OnUpdate() { if (this._any.IsEmpty()) return; }";
        assert_eq!(system_of("RLN2020", body), ["_any"]);
        let kept = [
            // Walked as well.
            "  private Filter _any;\n  void OnAwake() { _any = World.Filter.With<Health>().Build(); }\n  void OnUpdate() { if (_any.IsEmpty()) return; foreach (var e in _any) { } }",
            // Two components.
            "  private Filter _any;\n  void OnAwake() { _any = World.Filter.With<Health>().With<Armor>().Build(); }\n  void OnUpdate() { if (_any.IsEmpty()) return; }",
            // Public: others may walk it.
            "  public Filter Any;\n  void OnAwake() { Any = World.Filter.With<Health>().Build(); }\n  void OnUpdate() { if (Any.IsEmpty()) return; }",
            // First() needs the filter.
            "  private Filter _any;\n  void OnAwake() { _any = World.Filter.With<Health>().Build(); }\n  void OnUpdate() { if (_any.IsEmpty()) return; var e = _any.First(); }",
        ];
        for body in kept {
            assert!(system_of("RLN2020", body).is_empty(), "{body}");
        }
    }

    fn system_of(id: &str, body: &str) -> Vec<String> {
        super::super::tests::system(id, "", body)
    }

    #[test]
    fn a_loop_that_only_reads_its_one_component() {
        assert_eq!(
            loops(
                "RLN2021",
                "  void OnUpdate() { foreach (var e in _filter) { ref var h = ref _health.Get(e); h.Value++; } }"
            ),
            ["_filter"]
        );
        let kept = [
            // The entity is used otherwise.
            "  void OnUpdate() { foreach (var e in _filter) { _health.Get(e).Value++; Use(e); } }\n  void Use(Entity e) { }",
            "  void OnUpdate() { foreach (var e in _filter) { _health.Get(e).Value++; _armor.Get(e).Value++; } }",
            // A change to a stash while walking.
            "  void OnUpdate(Entity other) { foreach (var e in _filter) { _health.Get(e).Value++; _health.Remove(other); } }",
            // A callback.
            "  void OnUpdate() { foreach (var e in _filter) { System.Action a = () => _health.Get(e).Value++; } }",
        ];
        for body in kept {
            assert!(loops("RLN2021", body).is_empty(), "{body}");
        }
        // Two components in the filter.
        let body = "  private Filter _two;\n  void OnAwake() { _two = World.Filter.With<Health>().With<Armor>().Build(); }\n  void OnUpdate() { foreach (var e in _two) { _health.Get(e).Value++; } }";
        assert!(system_of("RLN2021", body).is_empty());
    }

    #[test]
    fn a_loop_that_only_removes_its_one_component() {
        assert_eq!(
            loops(
                "RLN2022",
                "  void OnUpdate() { foreach (var e in _filter) { _health.Remove(e); } }"
            ),
            ["_filter"]
        );
        let kept = [
            "  void OnUpdate() { foreach (var e in _filter) { _armor.Remove(e); } }",
            "  void OnUpdate() { foreach (var e in _filter) { _health.Remove(e); _armor.Remove(e); } }",
            "  void OnUpdate() { foreach (var e in _filter) { if (_health.Get(e).Value > 0) _health.Remove(e); } }",
        ];
        for body in kept {
            assert!(loops("RLN2022", body).is_empty(), "{body}");
        }
        let body = "  private Filter _two;\n  void OnAwake() { _two = World.Filter.With<Health>().Without<Armor>().Build(); }\n  void OnUpdate() { foreach (var e in _two) { _health.Remove(e); } }";
        assert!(system_of("RLN2022", body).is_empty());
    }
}
