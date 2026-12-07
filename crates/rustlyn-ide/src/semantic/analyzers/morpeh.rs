//! Morpeh ECS: what a system does with the entities of its filters.
//!
//! This module reads a component the filter does not promise (RLN2001,
//! RLN2002, below). Its submodules follow paths through a system's bodies
//! with [`paths`], over the same model of filters, stashes and entities:
//!
//! * [`requests`]: RLN2003 a request left on an entity on one way out of
//!   the iteration, RLN2004 `return` inside a loop over a filter.
//! * [`liveness`]: RLN2005 an entity that may have been destroyed (kept in
//!   a field, captured by a callback, held across an `await`) used with a
//!   stash with no `World.IsDisposed` check on the way.
//! * [`refs`]: RLN2006 the result of `Get(entity, out var exists)` used
//!   before `exists` is tested, RLN2007 a `ref` into a stash used after a
//!   change to the stash moved or cleared what it points at.
//! * [`first`]: RLN2008 `filter.First()` with no emptiness check before.
//! * [`commit`]: RLN2009 a system that skips the commit yet makes a
//!   structural change, itself or through the methods it calls; RLN2026
//!   a system that makes none and may skip it.
//! * [`loops`]: RLN2010 a presence check at the top of a loop over a
//!   filter that belongs in the filter, RLN2020 a filter only asked
//!   whether it is empty, RLN2021 a loop over a one-component filter that
//!   could walk the stash, RLN2022 a loop that only removes the filter's
//!   one component.
//! * [`values`]: what is done with a component's value: RLN2012 a copy
//!   taken where a `ref` does, RLN2013 a copy changed in an `async` method
//!   and not set back, RLN2014 `Add` on an entity that may have the
//!   component, RLN2015 `Get` right after `Set`, RLN2016 `Set` of a value
//!   that leaves fields out, RLN2017 `Set` of a value built from the one
//!   there, RLN2018 `Set` of a default value.
//! * [`stale`]: RLN2011 a component removed and then read with `Get` in a
//!   later loop over a filter that still yields the entity before the
//!   commit.
//! * [`names`]: RLN2019 a stash field named other than the generator
//!   names it.
//! * [`maps`]: RLN2024 an `IntHashMap` walked by index, RLN2025 a negative
//!   constant key.
//!
//! Each says nothing where it cannot follow the code: a body with `goto`
//! or `finally`, a call through a delegate or a virtual method, a type the
//! compiler does not know.
//!
//! ## RLN2001, RLN2002
//!
//! A Morpeh system walks a filter and reads components of each entity by
//! reference: `ref var health = ref _health.Get(entity);`. `Stash<T>.Get`
//! with the entity alone throws `InvalidGetOperationException` when the
//! entity has no `T`, in a release build too, and an exception thrown out of
//! a system stops the frame. A filter built `With<T>()` promises `T` on
//! every entity it yields; a component it does not name has to be checked
//! first: `Has`, or `Get(entity, out var exists)`.
//!
//! * RLN2001: `stash.Get(entity)` for an entity of a filter that does not
//!   have that component in `With<>`, with no check before.
//! * RLN2002: the same where the filter says `Without<>` that component: the
//!   call throws on every entity the filter yields.
//!
//! An entity is the filter's when it is the variable of
//! `foreach (var entity in filter)`, a local given `filter.First()`, or the
//! `Entity` parameter of a private method every call of which, in its
//! type, passes such an entity (then a check around every call counts). A
//! filter is a field or a local assigned only a chain
//! `World.Filter.With<A>().Without<B>().Build()`; one assigned anything
//! else, or extended with `Extend<>`, is not known and nothing is said
//! about it. A stash is a field of type `Stash<T>`, or the field
//! `[IncludeStash(typeof(T))]` has the source generator add, named the
//! way the generator names it: `_health` for `Health`,
//! `_foo_Bar` for `Foo<Bar>`.
//!
//! What counts as a check, before the call in the same iteration: the call
//! inside `if (stash.Has(entity))`, after `if (!stash.Has(entity))
//! continue;` (or `return`, `break`, `throw`), the same with the flag of
//! `Get(entity, out var exists)` or a local given such a condition once,
//! the right side of `&&` or `?:` behind such a condition, and a `Set` or
//! `Add` of the component on the entity earlier in the iteration, there or
//! in a method of the same type it is handed to. The component is told by
//! any stash of it, not only the one the call reads.
//!
//! Code in a lambda or a local function inside the loop runs when it is
//! called, maybe after the entity has changed: it is not judged here.

use std::collections::HashMap;

use rustlyn_diagnostics::Severity;
use rustlyn_semantics::{SymbolId, Type, is_body_owner};
use rustlyn_syntax::{SyntaxKind as K, SyntaxNode};

use super::super::View;
use super::{AnalyzerDiagnostic, Facts};

mod commit;
mod first;
mod liveness;
mod loops;
mod maps;
mod names;
mod paths;
mod refs;
mod requests;
mod stale;
mod values;

/// RLN2001 and RLN2002 over the file.
pub(super) fn stash_gets(view: &mut View<'_>, _: &Facts, found: &mut Vec<AnalyzerDiagnostic>) {
    let root = view.root.clone();
    // Most files have nothing to do with Morpeh: the text says so at once.
    let text = root.text();
    if !(text.contains("Get(") || text.contains("GetComponent<")) || !text.contains("Filter") {
        return;
    }
    let mut checker = Checker {
        view,
        stashes: HashMap::new(),
        fields: HashMap::new(),
        found,
    };
    for node in root.descendants() {
        match node.kind() {
            K::ForEachStatement => checker.for_each(&node),
            K::LocalDeclarationStatement => checker.first(&node),
            K::MethodDeclaration => checker.parameters(&node),
            _ => {}
        }
    }
}

/// A component as a filter or a stash names it.
#[derive(Clone, Debug)]
struct Component {
    /// The type, when the compiler knows it.
    symbol: Option<SymbolId>,
    /// `Health`, `Foo<Bar>`: the name without its namespace.
    label: String,
}

impl Component {
    fn same(&self, other: &Self) -> bool {
        // A generic type's symbol is its definition's: `Box<Health>` and
        // `Box<Armor>` are told apart by their labels.
        match (self.symbol, other.symbol) {
            (Some(one), Some(two)) => one == two && self.label == other.label,
            _ => self.label == other.label,
        }
    }

    /// The field `[IncludeStash(typeof(T))]` has the generator add:
    /// `_` and the name with its first letter lowered, then `_` and each
    /// type argument, depth first.
    fn generated_field(&self) -> String {
        let mut parts = self
            .label
            .split(['<', '>', ','])
            .map(str::trim)
            .filter(|part| !part.is_empty());
        let mut name = String::from("_");
        if let Some(first) = parts.next() {
            let mut chars = first.chars();
            if let Some(initial) = chars.next() {
                name.extend(initial.to_lowercase());
                name.push_str(chars.as_str());
            }
        }
        for part in parts {
            name.push('_');
            name.push_str(part);
        }
        name
    }
}

/// What a filter promises about the entities it yields.
#[derive(Clone, Debug, Default)]
struct Shape {
    with: Vec<Component>,
    without: Vec<Component>,
}

impl Shape {
    /// What two assignments of one filter both promise: an entity of
    /// either has what both have, and lacks what both exclude.
    fn meet(mut self, other: Self) -> Self {
        self.with
            .retain(|component| other.with.iter().any(|it| it.same(component)));
        self.without
            .retain(|component| other.without.iter().any(|it| it.same(component)));
        self
    }
}

/// An entity a filter yields, and where it is that filter's.
struct Source {
    name: String,
    filter: String,
    shape: Shape,
    /// The statement the entity is the filter's in.
    scope: SyntaxNode,
    /// Only what starts at or after this.
    from: u32,
    /// For a parameter: the method, and every call of it with the entity
    /// its caller got from a filter.
    through: Option<(String, Vec<Site>)>,
}

/// A call that hands a filter's entity to a method.
struct Site {
    call: SyntaxNode,
    source: Source,
}

struct Checker<'v, 'a, 'f> {
    view: &'v mut View<'a>,
    /// The stash fields `[IncludeStash]` declares, per type declaration.
    stashes: HashMap<u32, HashMap<String, Component>>,
    /// What a filter field of a type declaration promises, by name.
    fields: HashMap<(u32, String), Option<Shape>>,
    found: &'f mut Vec<AnalyzerDiagnostic>,
}

impl Checker<'_, '_, '_> {
    /// `foreach (var entity in filter) body`.
    fn for_each(&mut self, statement: &SyntaxNode) {
        let Some(name) = statement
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
        let Some((filter, shape)) = self.filter(&collection) else {
            return;
        };
        let from = body.span().start();
        self.check(&Source {
            name,
            filter,
            shape,
            scope: body,
            from,
            through: None,
        });
    }

    /// `var entity = filter.First();`, the rest of its block.
    fn first(&mut self, statement: &SyntaxNode) {
        let Some(declaration) = statement.child_of_kind(K::VariableDeclaration) else {
            return;
        };
        let Some(block) = statement.parent().cloned() else {
            return;
        };
        for declarator in declaration
            .children()
            .filter(|child| child.kind() == K::VariableDeclarator)
        {
            let Some(name) = declarator
                .child_token_of_kind(K::IdentifierToken)
                .map(|token| token.value_text().to_string())
            else {
                continue;
            };
            let Some(value) = initializer(&declarator) else {
                continue;
            };
            let Some(collection) = called_on(&value, "First") else {
                continue;
            };
            // A local assigned again is not the filter's any more.
            if assigned_in(&block, &name) {
                continue;
            }
            let Some((filter, shape)) = self.filter(&collection) else {
                continue;
            };
            self.check(&Source {
                name,
                filter,
                shape,
                scope: block.clone(),
                from: statement.span().end(),
                through: None,
            });
        }
    }

    /// The `Entity` parameters of a private method every call of which, in
    /// its type, passes an entity its caller walks a filter for:
    /// `foreach (var e in filter) Process(e);`.
    fn parameters(&mut self, method: &SyntaxNode) {
        // Someone else may call one that is not private.
        if method.child_tokens().any(|token| {
            matches!(
                token.kind(),
                K::PublicKeyword
                    | K::InternalKeyword
                    | K::ProtectedKeyword
                    | K::OverrideKeyword
                    | K::VirtualKeyword
                    | K::AbstractKeyword
                    | K::PartialKeyword
            )
        }) {
            return;
        }
        let Some(name) = method
            .child_token_of_kind(K::IdentifierToken)
            .map(|token| token.value_text().to_string())
        else {
            return;
        };
        let Some(body) = method
            .children()
            .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause))
        else {
            return;
        };
        let Some(list) = method.child_of_kind(K::ParameterList) else {
            return;
        };
        let parameters: Vec<SyntaxNode> = list
            .children()
            .filter(|child| child.kind() == K::Parameter)
            .collect();
        let entities: Vec<(usize, String)> = parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| {
                // No `ref`, `out`, `in`, `this`, `params`.
                parameter
                    .child_tokens()
                    .all(|token| token.kind() == K::IdentifierToken)
                    && parameter
                        .children()
                        .find(|child| child.kind() != K::AttributeList)
                        .is_some_and(|ty| syntax_label(&ty) == "Entity")
            })
            .filter_map(|(index, parameter)| {
                let name = parameter.child_token_of_kind(K::IdentifierToken)?;
                Some((index, name.value_text().to_string()))
            })
            .collect();
        if entities.is_empty() {
            return;
        }
        let Some(declaration) = type_declaration(method) else {
            return;
        };
        let overloads = declaration
            .descendants()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == name)
            })
            .count();
        if overloads != 1 {
            return;
        }
        // Every mention of the method is a call of it: one handed out as a
        // delegate is called by who knows whom.
        let mut calls = Vec::new();
        for mention in declaration
            .descendants()
            .filter(|node| node.kind() == K::IdentifierName && node.text() == name)
        {
            let mut callee = mention.clone();
            if let Some(access) = mention.parent()
                && access.kind() == K::SimpleMemberAccessExpression
                && access.children().last().as_ref() == Some(&mention)
            {
                if access
                    .children()
                    .next()
                    .is_none_or(|this| this.kind() != K::ThisExpression)
                {
                    return;
                }
                callee = access.clone();
            }
            match callee.parent() {
                Some(call)
                    if call.kind() == K::InvocationExpression
                        && call.children().next().as_ref() == Some(&callee) =>
                {
                    calls.push(call.clone());
                }
                _ => return,
            }
        }
        if calls.is_empty() {
            return;
        }
        for (index, parameter) in entities {
            let mut sites = Vec::new();
            let mut shape: Option<Shape> = None;
            let mut filters: Vec<String> = Vec::new();
            for call in &calls {
                let Some(source) = self.caller_source(call, index, parameters.len()) else {
                    sites.clear();
                    break;
                };
                if !filters.contains(&source.filter) {
                    filters.push(source.filter.clone());
                }
                shape = Some(match shape {
                    None => source.shape.clone(),
                    Some(before) => before.meet(source.shape.clone()),
                });
                sites.push(Site {
                    call: call.clone(),
                    source,
                });
            }
            let Some(shape) = shape else { continue };
            if sites.len() != calls.len() || assigned_in(&body, &parameter) {
                continue;
            }
            let from = body.span().start();
            self.check(&Source {
                name: parameter,
                filter: filters.join("', '"),
                shape,
                scope: body.clone(),
                from,
                through: Some((name.clone(), sites)),
            });
        }
    }

    /// The entity a call passes as its argument `index`, when it is the
    /// variable of a `foreach` over a filter around the call.
    fn caller_source(&mut self, call: &SyntaxNode, index: usize, count: usize) -> Option<Source> {
        let list = call.child_of_kind(K::ArgumentList)?;
        let arguments: Vec<SyntaxNode> = list
            .children()
            .filter(|child| child.kind() == K::Argument)
            .collect();
        if arguments.len() != count
            || arguments
                .iter()
                .any(|argument| argument.child_of_kind(K::NameColon).is_some())
        {
            return None;
        }
        let argument = arguments.get(index)?;
        let value = argument.children().last()?;
        if argument.child_tokens().next().is_some() || value.kind() != K::IdentifierName {
            return None;
        }
        let entity = value.text();
        for ancestor in call.ancestors() {
            match ancestor.kind() {
                K::ParenthesizedLambdaExpression
                | K::SimpleLambdaExpression
                | K::AnonymousMethodExpression
                | K::LocalFunctionStatement => return None,
                K::ForEachStatement
                    if ancestor
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == entity) =>
                {
                    let collection = node_after_in(&ancestor)?;
                    let body = ancestor.children().last()?;
                    if !body.span().contains_span(call.span()) {
                        return None;
                    }
                    let (filter, shape) = self.filter(&collection)?;
                    let from = body.span().start();
                    return Some(Source {
                        name: entity,
                        filter,
                        shape,
                        scope: body,
                        from,
                        through: None,
                    });
                }
                kind if is_body_owner(kind) => return None,
                _ => {}
            }
        }
        None
    }

    /// Every `stash.Get(entity)` of the source's entity in its scope.
    fn check(&mut self, source: &Source) {
        let calls: Vec<SyntaxNode> = source
            .scope
            .descendants()
            .filter(|node| {
                node.kind() == K::InvocationExpression
                    && node.span().start() >= source.from
                    && !deferred(node, &source.scope)
            })
            .collect();
        for call in calls {
            let Some(component) = self.plain_get(&call, &source.name) else {
                continue;
            };
            if source.shape.with.iter().any(|it| it.same(&component)) {
                continue;
            }
            let excluded = source.shape.without.iter().any(|it| it.same(&component));
            if self.guarded(&call, source, &component) {
                continue;
            }
            // Through a method: each caller's filter may promise the
            // component, or the caller check before the call. The filters
            // to name are those of the callers that do neither.
            let mut filter = source.filter.clone();
            if let Some((_, sites)) = &source.through {
                let mut open: Vec<String> = Vec::new();
                for site in sites {
                    let promised = site.source.shape.with.iter().any(|it| it.same(&component));
                    if !promised
                        && !self.guarded(&site.call, &site.source, &component)
                        && !open.contains(&site.source.filter)
                    {
                        open.push(site.source.filter.clone());
                    }
                }
                if open.is_empty() {
                    continue;
                }
                filter = open.join("', '");
            }
            let label = &component.label;
            let via = source
                .through
                .as_ref()
                .map_or_else(String::new, |(method, _)| {
                    format!(" (the entity comes from it through {method}())")
                });
            let (filters, verb, does) = if filter.contains("', '") {
                ("filters", "exclude", "do")
            } else {
                ("filter", "excludes", "does")
            };
            let (id, message) = if excluded {
                (
                    "RLN2002",
                    format!(
                        "Get throws on every entity of '{filter}': the {filters} {verb} '{label}' (Without<{label}>){via}",
                    ),
                )
            } else {
                (
                    "RLN2001",
                    format!(
                        "Get throws if '{}' has no '{label}': the {filters} '{filter}' {does} not have With<{label}>{via}; check with Has or Get(entity, out var exists) first",
                        source.name
                    ),
                )
            };
            self.found.push(AnalyzerDiagnostic::new(
                id,
                Severity::Warning,
                call.span(),
                message,
            ));
        }
    }

    /// The component `call` reads by reference with nothing to say whether
    /// it is there: `stash.Get(entity)`, or Morpeh's old
    /// `entity.GetComponent<T>()`.
    fn plain_get(&mut self, call: &SyntaxNode, entity: &str) -> Option<Component> {
        let (target, name, arguments) = member_call(call)?;
        match name.kind() {
            K::IdentifierName if name.text() == "Get" => {
                let [argument] = arguments.as_slice() else {
                    return None;
                };
                if !is_plain_argument(argument, entity) {
                    return None;
                }
                self.stash_component(&target)
            }
            K::GenericName if generic_identifier(&name).as_deref() == Some("GetComponent") => {
                if !arguments.is_empty() || !is_name(&target, entity) {
                    return None;
                }
                let argument = type_arguments(&name).into_iter().next()?;
                Some(self.component_of_syntax(&argument))
            }
            _ => None,
        }
    }

    /// Whether the code before `call` in the iteration makes sure the
    /// entity has the component.
    fn guarded(&mut self, call: &SyntaxNode, source: &Source, component: &Component) -> bool {
        let flags = self.exists_flags(source, component);
        let mut node = call.clone();
        while node != source.scope {
            let Some(parent) = node.parent().cloned() else {
                return false;
            };
            let first = parent.children().next();
            match parent.kind() {
                K::IfStatement => {
                    if let Some(condition) = &first
                        && *condition != node
                        && self.asserts(condition, true, source, component, &flags)
                    {
                        return true;
                    }
                }
                K::ElseClause => {
                    if let Some(statement) = parent.parent()
                        && statement.kind() == K::IfStatement
                        && let Some(condition) = statement.children().next()
                        && self.asserts(&condition, false, source, component, &flags)
                    {
                        return true;
                    }
                }
                K::ConditionalExpression => {
                    let parts: Vec<SyntaxNode> = parent.children().collect();
                    if let [condition, yes, no] = parts.as_slice() {
                        if *yes == node && self.asserts(condition, true, source, component, &flags)
                        {
                            return true;
                        }
                        if *no == node && self.asserts(condition, false, source, component, &flags)
                        {
                            return true;
                        }
                    }
                }
                K::LogicalAndExpression | K::LogicalOrExpression => {
                    let and = parent.kind() == K::LogicalAndExpression;
                    if let Some(left) = &first
                        && *left != node
                        && self.asserts(left, and, source, component, &flags)
                    {
                        return true;
                    }
                }
                K::Block | K::SwitchSection => {
                    for statement in parent.children() {
                        if statement == node {
                            break;
                        }
                        if statement.span().start() < source.from {
                            continue;
                        }
                        if self.makes_sure(&statement, source, component, &flags) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
            node = parent;
        }
        false
    }

    /// Whether a statement before the call makes sure of the component:
    /// `if (!has) continue;`, or a `Set`/`Add` of it on the entity.
    fn makes_sure(
        &mut self,
        statement: &SyntaxNode,
        source: &Source,
        component: &Component,
        flags: &[String],
    ) -> bool {
        if statement.kind() == K::IfStatement
            && statement.child_of_kind(K::ElseClause).is_none()
            && let [condition, then, ..] = statement.children().collect::<Vec<_>>().as_slice()
            && jumps(then)
            && self.asserts(condition, false, source, component, flags)
        {
            return true;
        }
        let calls: Vec<SyntaxNode> = statement
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression && !deferred(node, statement))
            .collect();
        calls.iter().any(|call| {
            self.stash_call(call, &source.name, &["Set", "Add"])
                .is_some_and(|it| it.same(component))
                || self.helper_sets(call, &source.name, component)
        })
    }

    /// Whether `call` is of a method of the same type that sets the
    /// component on the entity it is handed: `if (!wasCovered)
    /// Hide(entity);` where `Hide` does `_covered.Set(entity, …)`.
    fn helper_sets(&mut self, call: &SyntaxNode, entity: &str, component: &Component) -> bool {
        let Some(callee) = call.children().next() else {
            return false;
        };
        let Some(name) = field_name(&callee) else {
            return false;
        };
        let Some(list) = call.child_of_kind(K::ArgumentList) else {
            return false;
        };
        let arguments: Vec<SyntaxNode> = list
            .children()
            .filter(|child| child.kind() == K::Argument)
            .collect();
        let Some(index) = arguments
            .iter()
            .position(|argument| is_plain_argument(argument, entity))
        else {
            return false;
        };
        let Some(declaration) = type_declaration(call) else {
            return false;
        };
        let methods: Vec<SyntaxNode> = declaration
            .descendants()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == name)
            })
            .collect();
        let [method] = methods.as_slice() else {
            return false;
        };
        let Some(parameter) = method
            .child_of_kind(K::ParameterList)
            .and_then(|list| {
                list.children()
                    .filter(|child| child.kind() == K::Parameter)
                    .nth(index)
            })
            .and_then(|parameter| parameter.child_token_of_kind(K::IdentifierToken))
            .map(|token| token.value_text().to_string())
        else {
            return false;
        };
        let inner: Vec<SyntaxNode> = method
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression)
            .collect();
        inner.iter().any(|inner| {
            self.stash_call(inner, &parameter, &["Set", "Add"])
                .is_some_and(|it| it.same(component))
        })
    }

    /// Whether `condition` being `value` means the entity has the component.
    fn asserts(
        &mut self,
        condition: &SyntaxNode,
        value: bool,
        source: &Source,
        component: &Component,
        flags: &[String],
    ) -> bool {
        let parts: Vec<SyntaxNode> = condition.children().collect();
        match condition.kind() {
            K::ParenthesizedExpression => parts
                .first()
                .is_some_and(|inner| self.asserts(inner, value, source, component, flags)),
            K::LogicalNotExpression => parts
                .first()
                .is_some_and(|inner| self.asserts(inner, !value, source, component, flags)),
            K::LogicalAndExpression if value => parts
                .iter()
                .any(|part| self.asserts(part, true, source, component, flags)),
            K::LogicalOrExpression if !value => parts
                .iter()
                .any(|part| self.asserts(part, false, source, component, flags)),
            K::EqualsExpression | K::NotEqualsExpression => {
                let [left, right] = parts.as_slice() else {
                    return false;
                };
                let equals = condition.kind() == K::EqualsExpression;
                let (other, literal) = match (left.kind(), right.kind()) {
                    (_, K::TrueLiteralExpression) => (left, true),
                    (_, K::FalseLiteralExpression) => (left, false),
                    (K::TrueLiteralExpression, _) => (right, true),
                    (K::FalseLiteralExpression, _) => (right, false),
                    _ => return false,
                };
                // `x == true` is x; `x == false` and `x != true` are !x.
                let same = literal == equals;
                self.asserts(
                    other,
                    if same { value } else { !value },
                    source,
                    component,
                    flags,
                )
            }
            K::IdentifierName => {
                let name = condition.text();
                if flags.contains(&name) {
                    return value;
                }
                // `var ready = stash.Has(entity) && …; if (ready) …`: a
                // local given a condition once is that condition.
                let Some(member) = condition
                    .ancestors()
                    .find(|node| is_body_owner(node.kind()))
                else {
                    return false;
                };
                let values = values_of(&member, &name, false);
                match values.as_slice() {
                    [given]
                        if !given.descendants().any(|node| {
                            node.kind() == K::IdentifierName && node.text() == name
                        }) =>
                    {
                        self.asserts(given, value, source, component, flags)
                    }
                    _ => false,
                }
            }
            K::InvocationExpression => {
                value
                    && self
                        .stash_call(condition, &source.name, &["Has"])
                        .is_some_and(|it| it.same(component))
            }
            _ => false,
        }
    }

    /// The flags `stash.Get(entity, out var exists)` sets for the
    /// component in the scope.
    fn exists_flags(&mut self, source: &Source, component: &Component) -> Vec<String> {
        let calls: Vec<SyntaxNode> = source
            .scope
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression)
            .collect();
        let mut flags = Vec::new();
        for call in calls {
            let Some((target, name, arguments)) = member_call(&call) else {
                continue;
            };
            if name.kind() != K::IdentifierName || name.text() != "Get" {
                continue;
            }
            let [entity, out] = arguments.as_slice() else {
                continue;
            };
            if !is_plain_argument(entity, &source.name)
                || out.child_token_of_kind(K::OutKeyword).is_none()
            {
                continue;
            }
            let Some(flag) = out
                .descendant_tokens()
                .filter(|token| token.kind() == K::IdentifierToken)
                .last()
                .map(|token| token.value_text().to_string())
            else {
                continue;
            };
            if self
                .stash_component(&target)
                .is_some_and(|it| it.same(component))
            {
                flags.push(flag);
            }
        }
        flags
    }

    /// `stash.Name(entity, …)` for one of `names`: the stash's component.
    fn stash_call(&mut self, call: &SyntaxNode, entity: &str, names: &[&str]) -> Option<Component> {
        let (target, name, arguments) = member_call(call)?;
        if name.kind() != K::IdentifierName || !names.contains(&name.text().as_str()) {
            // Morpeh's old `entity.Has<T>()`, `entity.SetComponent<T>(…)`.
            let generic = generic_identifier(&name)?;
            let old = match generic.as_str() {
                "Has" => "Has",
                "AddComponent" | "SetComponent" => "Set",
                "RemoveComponent" => "Remove",
                _ => return None,
            };
            if !(names.contains(&old) && is_name(&target, entity)) {
                return None;
            }
            let argument = type_arguments(&name).into_iter().next()?;
            return Some(self.component_of_syntax(&argument));
        }
        let first = arguments.first()?;
        if !is_plain_argument(first, entity) {
            return None;
        }
        self.stash_component(&target)
    }

    /// The component of the stash `target` is: by its type, or by the name
    /// `[IncludeStash]` gives it.
    fn stash_component(&mut self, target: &SyntaxNode) -> Option<Component> {
        if let Type::Named {
            symbol,
            type_arguments,
        } = self.view.type_of(target)
        {
            let name = &self.view.compilation().symbols().get(symbol).name;
            if matches!(name.as_str(), "Stash" | "DisposableStash")
                && let [argument] = type_arguments.as_slice()
                && let Some(component) = self.component_of_type(argument)
            {
                return Some(component);
            }
        }
        let field = field_name(target)?;
        let declaration = type_declaration(target)?;
        self.included(&declaration).get(&field).cloned()
    }

    /// The stashes `[IncludeStash(typeof(T))]` on a type declaration adds.
    fn included(&mut self, declaration: &SyntaxNode) -> &HashMap<String, Component> {
        let key = declaration.span().start();
        if !self.stashes.contains_key(&key) {
            let mut fields = HashMap::new();
            let attributes: Vec<SyntaxNode> = declaration
                .children()
                .filter(|child| child.kind() == K::AttributeList)
                .flat_map(|list| list.children().collect::<Vec<_>>())
                .filter(|attribute| attribute.kind() == K::Attribute)
                .collect();
            for attribute in attributes {
                let Some(name) = attribute.children().next() else {
                    continue;
                };
                let name = name.text();
                let short = name.rsplit('.').next().unwrap_or(&name);
                if !matches!(short, "IncludeStash" | "IncludeStashAttribute") {
                    continue;
                }
                let arguments: Vec<SyntaxNode> = attribute
                    .descendants()
                    .filter(|node| node.kind() == K::AttributeArgument)
                    .collect();
                let Some(ty) = arguments
                    .first()
                    .and_then(|argument| argument.child_of_kind(K::TypeOfExpression))
                    .and_then(|type_of| type_of.children().next())
                else {
                    continue;
                };
                let component = self.component_of_syntax(&ty);
                let named = arguments
                    .get(1)
                    .and_then(|argument| argument.child_of_kind(K::StringLiteralExpression))
                    .and_then(|literal| literal.first_token())
                    .map(|token| token.value_text().to_string())
                    .filter(|name| !name.is_empty());
                let field = named.unwrap_or_else(|| component.generated_field());
                fields.insert(field, component);
            }
            self.stashes.insert(key, fields);
        }
        &self.stashes[&key]
    }

    /// The filter `collection` is and what it promises, when every
    /// assignment of it is a chain this can read.
    fn filter(&mut self, collection: &SyntaxNode) -> Option<(String, Shape)> {
        let name = field_name(collection)?;
        let member = collection
            .ancestors()
            .find(|node| is_body_owner(node.kind()) || node.kind() == K::LocalFunctionStatement)?;
        // A local of the member first.
        let local = values_of(&member, &name, false);
        if !local.is_empty() {
            return shape_of_all(&local, self).map(|shape| (name, shape));
        }
        let declaration = type_declaration(collection)?;
        let key = (declaration.span().start(), name.clone());
        if !self.fields.contains_key(&key) {
            let values = values_of(&declaration, &name, true);
            let shape = if values.is_empty() {
                None
            } else {
                shape_of_all(&values, self)
            };
            self.fields.insert(key.clone(), shape);
        }
        self.fields[&key].clone().map(|shape| (name, shape))
    }

    /// `World.Filter.With<A>().Without<B>().Build()`.
    fn chain(&mut self, value: &SyntaxNode) -> Option<Shape> {
        let value = unparenthesized(value);
        let (mut current, build, arguments) = member_call(&value)?;
        if build.text() != "Build" || !arguments.is_empty() {
            return None;
        }
        let mut shape = Shape::default();
        loop {
            current = unparenthesized(&current);
            match current.kind() {
                K::InvocationExpression => {
                    let (target, name, arguments) = member_call(&current)?;
                    if !arguments.is_empty() {
                        return None;
                    }
                    let which = generic_identifier(&name)?;
                    let argument = type_arguments(&name).into_iter().next()?;
                    let component = self.component_of_syntax(&argument);
                    match which.as_str() {
                        "With" => shape.with.push(component),
                        "Without" => shape.without.push(component),
                        _ => return None,
                    }
                    current = target;
                }
                K::SimpleMemberAccessExpression | K::IdentifierName => {
                    let last = current.children().last().unwrap_or_else(|| current.clone());
                    return (last.text() == "Filter").then_some(shape);
                }
                _ => return None,
            }
        }
    }

    fn component_of_syntax(&mut self, ty: &SyntaxNode) -> Component {
        let resolved = self.view.model.type_of_syntax(ty);
        self.component_of_type(&resolved)
            .unwrap_or_else(|| Component {
                symbol: None,
                label: syntax_label(ty),
            })
    }

    fn component_of_type(&self, ty: &Type) -> Option<Component> {
        let Type::Named { symbol, .. } = ty else {
            return None;
        };
        Some(Component {
            symbol: Some(*symbol),
            label: self.type_label(ty)?,
        })
    }

    fn type_label(&self, ty: &Type) -> Option<String> {
        let Type::Named {
            symbol,
            type_arguments,
        } = ty
        else {
            return None;
        };
        let mut label = self.view.compilation().symbols().get(*symbol).name.clone();
        if !type_arguments.is_empty() {
            let arguments: Option<Vec<String>> = type_arguments
                .iter()
                .map(|argument| self.type_label(argument))
                .collect();
            label.push('<');
            label.push_str(&arguments?.join(","));
            label.push('>');
        }
        Some(label)
    }
}

/// RLN2003–RLN2026 over the file: the rules that follow paths through a
/// system's bodies, and those that read its loops and values.
pub(super) fn flows(view: &mut View<'_>, _: &Facts, found: &mut Vec<AnalyzerDiagnostic>) {
    let root = view.root.clone();
    let text = root.text();
    if !(text.contains("Morpeh") || text.contains("Stash") || text.contains("Filter")) {
        return;
    }
    let mut checker = Checker {
        view,
        stashes: HashMap::new(),
        fields: HashMap::new(),
        found,
    };
    requests::run(&mut checker, &root);
    liveness::run(&mut checker, &root);
    refs::run(&mut checker, &root);
    first::run(&mut checker, &root);
    commit::run(&mut checker, &root);
    loops::run(&mut checker, &root);
    values::run(&mut checker, &root);
    stale::run(&mut checker, &root);
    names::run(&mut checker, &root);
    maps::run(&mut checker, &root);
}

impl Checker<'_, '_, '_> {
    /// Whether `target` is a stash: of a stash type, or a field
    /// `[IncludeStash]` adds.
    fn is_stash(&mut self, target: &SyntaxNode) -> bool {
        if let Type::Named { symbol, .. } = self.view.type_of(target) {
            let name = &self.view.compilation().symbols().get(symbol).name;
            if matches!(name.as_str(), "Stash" | "DisposableStash" | "TagStash") {
                return true;
            }
        }
        self.stash_component(target).is_some()
    }

    /// Whether the compiler says `node` is of a type named `name`.
    fn is_of_type(&mut self, node: &SyntaxNode, name: &str) -> bool {
        matches!(self.view.type_of(node), Type::Named { symbol, .. }
            if self.view.compilation().symbols().get(symbol).name == name)
    }

    /// A Morpeh filter `collection` is: its name, and what it promises
    /// when every assignment of it is a chain this can read.
    fn any_filter(&mut self, collection: &SyntaxNode) -> Option<(String, Option<Shape>)> {
        if let Some((name, shape)) = self.filter(collection) {
            return Some((name, Some(shape)));
        }
        let name = field_name(collection)?;
        self.is_of_type(collection, "Filter")
            .then_some((name, None))
    }

    /// `stash.Name(…)` for one of `names`, whatever entity it is given: the
    /// stash and its component.
    fn stash_op(&mut self, call: &SyntaxNode, names: &[&str]) -> Option<(SyntaxNode, Component)> {
        let (target, name, _) = member_call(call)?;
        if name.kind() != K::IdentifierName || !names.contains(&name.text().as_str()) {
            return None;
        }
        let component = self.stash_component(&target)?;
        Some((target, component))
    }

    /// The components a call of a method of the same type does one of
    /// `names` with to the entity it is handed: `Retire(entity)` where
    /// `Retire` does `_request.Remove(e)`.
    fn helper_does(&mut self, call: &SyntaxNode, entity: &str, names: &[&str]) -> Vec<Component> {
        let Some(callee) = call.children().next() else {
            return Vec::new();
        };
        let Some(name) = field_name(&callee) else {
            return Vec::new();
        };
        let Some(list) = call.child_of_kind(K::ArgumentList) else {
            return Vec::new();
        };
        let arguments: Vec<SyntaxNode> = list
            .children()
            .filter(|child| child.kind() == K::Argument)
            .collect();
        let Some(index) = arguments
            .iter()
            .position(|argument| is_plain_argument(argument, entity))
        else {
            return Vec::new();
        };
        let Some(declaration) = type_declaration(call) else {
            return Vec::new();
        };
        let methods: Vec<SyntaxNode> = declaration
            .descendants()
            .filter(|node| {
                node.kind() == K::MethodDeclaration
                    && node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_some_and(|token| token.value_text() == name)
            })
            .collect();
        let [method] = methods.as_slice() else {
            return Vec::new();
        };
        let Some(parameter) = method
            .child_of_kind(K::ParameterList)
            .and_then(|list| {
                list.children()
                    .filter(|child| child.kind() == K::Parameter)
                    .nth(index)
            })
            .and_then(|parameter| parameter.child_token_of_kind(K::IdentifierToken))
            .map(|token| token.value_text().to_string())
        else {
            return Vec::new();
        };
        let inner: Vec<SyntaxNode> = method
            .descendants()
            .filter(|node| node.kind() == K::InvocationExpression && !deferred(node, method))
            .collect();
        inner
            .iter()
            .filter_map(|inner| self.stash_call(inner, &parameter, names))
            .collect()
    }
}

/// `foreach (var entity in collection) body`: the entity's name, what is
/// walked and the body.
fn iteration(statement: &SyntaxNode) -> Option<(String, SyntaxNode, SyntaxNode)> {
    if statement.kind() != K::ForEachStatement {
        return None;
    }
    let entity = statement
        .child_token_of_kind(K::IdentifierToken)?
        .value_text()
        .to_string();
    let collection = node_after_in(statement)?;
    let body = statement.children().last()?;
    (body != collection).then_some((entity, collection, body))
}

/// The statements of a body: those of a block, or the one statement.
fn statements(body: &SyntaxNode) -> Vec<SyntaxNode> {
    if body.kind() == K::Block {
        body.children().collect()
    } else {
        vec![body.clone()]
    }
}

/// Every body of the file a rule walks: methods, accessors, constructors,
/// local functions and lambdas, each with what it runs.
fn bodies(root: &SyntaxNode) -> Vec<(SyntaxNode, SyntaxNode)> {
    let mut found = Vec::new();
    for node in root.descendants() {
        let body = match node.kind() {
            K::MethodDeclaration
            | K::ConstructorDeclaration
            | K::GetAccessorDeclaration
            | K::SetAccessorDeclaration
            | K::InitAccessorDeclaration
            | K::AddAccessorDeclaration
            | K::RemoveAccessorDeclaration
            | K::LocalFunctionStatement
            | K::OperatorDeclaration
            | K::ConversionOperatorDeclaration => node
                .children()
                .find(|child| matches!(child.kind(), K::Block | K::ArrowExpressionClause)),
            K::ParenthesizedLambdaExpression
            | K::SimpleLambdaExpression
            | K::AnonymousMethodExpression => node.children().last(),
            K::PropertyDeclaration | K::IndexerDeclaration => {
                node.child_of_kind(K::ArrowExpressionClause)
            }
            _ => None,
        };
        if let Some(body) = body {
            found.push((node, body));
        }
    }
    found
}

/// The span to report the end of a body at: its closing brace.
fn end_of(body: &SyntaxNode) -> rustlyn_text::TextSpan {
    if body.kind() == K::Block
        && let Some(brace) = body.last_token()
        && brace.kind() == K::CloseBraceToken
    {
        return brace.span();
    }
    body.span()
}

/// What every assignment promises together; `null` (as `Dispose` clears a
/// filter) is not an assignment of a filter.
fn shape_of_all(values: &[SyntaxNode], checker: &mut Checker<'_, '_, '_>) -> Option<Shape> {
    let mut shape: Option<Shape> = None;
    for value in values {
        if matches!(
            unparenthesized(value).kind(),
            K::NullLiteralExpression | K::DefaultLiteralExpression
        ) {
            continue;
        }
        let this = checker.chain(value)?;
        shape = Some(match shape {
            None => this,
            Some(before) => before.meet(this),
        });
    }
    shape
}

/// What `name` is given in `within`: initializers of its declarations, and
/// the right sides of `name = …` and `this.name = …`. `fields` takes
/// declarations of fields, otherwise of locals.
fn values_of(within: &SyntaxNode, name: &str, fields: bool) -> Vec<SyntaxNode> {
    let mut values = Vec::new();
    for node in within.descendants() {
        match node.kind() {
            K::VariableDeclarator => {
                let is_field = node
                    .ancestors()
                    .nth(1)
                    .is_some_and(|holder| holder.kind() == K::FieldDeclaration);
                if is_field != fields
                    || node
                        .child_token_of_kind(K::IdentifierToken)
                        .is_none_or(|token| token.value_text() != name)
                {
                    continue;
                }
                if let Some(value) = initializer(&node) {
                    values.push(value);
                }
            }
            K::SimpleAssignmentExpression => {
                let parts: Vec<SyntaxNode> = node.children().collect();
                if let [left, right] = parts.as_slice()
                    && field_name(left).as_deref() == Some(name)
                {
                    values.push(right.clone());
                }
            }
            _ => {}
        }
    }
    values
}

/// `name` or `this.name`: the name.
fn field_name(node: &SyntaxNode) -> Option<String> {
    let node = unparenthesized(node);
    match node.kind() {
        K::IdentifierName => Some(node.text()),
        K::SimpleMemberAccessExpression => {
            let parts: Vec<SyntaxNode> = node.children().collect();
            match parts.as_slice() {
                [this, name]
                    if this.kind() == K::ThisExpression && name.kind() == K::IdentifierName =>
                {
                    Some(name.text())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `target.Name(arguments)`: the target, the name node and the arguments.
fn member_call(call: &SyntaxNode) -> Option<(SyntaxNode, SyntaxNode, Vec<SyntaxNode>)> {
    if call.kind() != K::InvocationExpression {
        return None;
    }
    let mut parts = call.children();
    let callee = parts.next()?;
    let list = parts.next()?;
    if callee.kind() != K::SimpleMemberAccessExpression || list.kind() != K::ArgumentList {
        return None;
    }
    let mut sides = callee.children();
    let target = sides.next()?;
    let name = sides.next()?;
    let arguments = list
        .children()
        .filter(|child| child.kind() == K::Argument)
        .collect();
    Some((target, name, arguments))
}

/// `x.Method()` called on what: `filter` of `filter.First()`.
fn called_on(value: &SyntaxNode, method: &str) -> Option<SyntaxNode> {
    let (target, name, arguments) = member_call(&unparenthesized(value))?;
    (name.kind() == K::IdentifierName && name.text() == method && arguments.is_empty())
        .then_some(target)
}

/// An argument passed as it is (no `ref`, `out`, `in`, no name) that is
/// the name `entity`.
fn is_plain_argument(argument: &SyntaxNode, entity: &str) -> bool {
    argument.child_tokens().next().is_none()
        && argument.child_of_kind(K::NameColon).is_none()
        && argument
            .children()
            .last()
            .is_some_and(|value| is_name(&value, entity))
}

fn is_name(node: &SyntaxNode, name: &str) -> bool {
    let node = unparenthesized(node);
    node.kind() == K::IdentifierName && node.text() == name
}

/// The identifier of a generic name: `With` of `With<A>`.
fn generic_identifier(name: &SyntaxNode) -> Option<String> {
    (name.kind() == K::GenericName)
        .then(|| name.child_token_of_kind(K::IdentifierToken))
        .flatten()
        .map(|token| token.value_text().to_string())
}

fn type_arguments(name: &SyntaxNode) -> Vec<SyntaxNode> {
    name.child_of_kind(K::TypeArgumentList)
        .map(|list| list.children().collect())
        .unwrap_or_default()
}

/// `Foo<Bar>` for `Game.Foo<Game.Bar>`: the name as a component's label.
fn syntax_label(ty: &SyntaxNode) -> String {
    match ty.kind() {
        K::QualifiedName | K::AliasQualifiedName => ty
            .children()
            .last()
            .map_or_else(|| ty.text(), |right| syntax_label(&right)),
        K::GenericName => {
            let arguments: Vec<String> = type_arguments(ty).iter().map(syntax_label).collect();
            format!(
                "{}<{}>",
                generic_identifier(ty).unwrap_or_default(),
                arguments.join(",")
            )
        }
        _ => ty.text().chars().filter(|c| !c.is_whitespace()).collect(),
    }
}

/// The value of `name = value` in a declarator.
fn initializer(declarator: &SyntaxNode) -> Option<SyntaxNode> {
    declarator
        .child_of_kind(K::EqualsValueClause)?
        .children()
        .last()
}

/// The node after `in` of a `foreach`: what it walks.
fn node_after_in(statement: &SyntaxNode) -> Option<SyntaxNode> {
    let mut seen = false;
    for element in statement.children_with_tokens() {
        if seen && let Some(node) = element.clone().into_node() {
            return Some(node);
        }
        if element
            .into_token()
            .is_some_and(|token| token.kind() == K::InKeyword)
        {
            seen = true;
        }
    }
    None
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

/// The class, struct or record `node` is declared in.
fn type_declaration(node: &SyntaxNode) -> Option<SyntaxNode> {
    node.ancestors().find(|ancestor| {
        matches!(
            ancestor.kind(),
            K::ClassDeclaration
                | K::StructDeclaration
                | K::RecordDeclaration
                | K::RecordStructDeclaration
        )
    })
}

/// Whether `node` is inside a lambda, an anonymous method or a local
/// function that is itself inside `scope`: code that runs later.
fn deferred(node: &SyntaxNode, scope: &SyntaxNode) -> bool {
    for ancestor in node.ancestors() {
        if ancestor == *scope {
            return false;
        }
        if matches!(
            ancestor.kind(),
            K::ParenthesizedLambdaExpression
                | K::SimpleLambdaExpression
                | K::AnonymousMethodExpression
                | K::LocalFunctionStatement
        ) {
            return true;
        }
    }
    false
}

/// Whether `name` is assigned somewhere in `within`.
fn assigned_in(within: &SyntaxNode, name: &str) -> bool {
    within.descendants().any(|node| {
        node.kind() == K::SimpleAssignmentExpression
            && node
                .children()
                .next()
                .is_some_and(|left| is_name(&left, name))
    })
}

/// Whether a statement never goes on to the next one.
fn jumps(statement: &SyntaxNode) -> bool {
    match statement.kind() {
        K::ContinueStatement
        | K::ReturnStatement
        | K::BreakStatement
        | K::ThrowStatement
        | K::GotoStatement
        | K::YieldBreakStatement => true,
        K::Block => statement.children().last().is_some_and(|last| jumps(&last)),
        _ => false,
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::tests::found_with;

    /// Enough of Morpeh for the analyzer: stashes, a filter builder, a world.
    pub(in super::super) const MORPEH: &str = "\
namespace Scellecs.Morpeh {
  public struct Entity { }
  public interface IComponent { }
  public sealed class Stash<T> where T : struct, IComponent {
    public ref T Get(Entity entity) { throw null; }
    public ref T Get(Entity entity, out bool exist) { throw null; }
    public ref T Add(Entity entity) { throw null; }
    public ref T Add(Entity entity, out bool exist) { throw null; }
    public void Add(Entity entity, in T value) { }
    public void Set(Entity entity) { }
    public void Set(Entity entity, in T value) { }
    public bool Has(Entity entity) { return false; }
    public bool Remove(Entity entity) { return false; }
    public void RemoveAll() { }
    public bool IsEmpty() { return false; }
    public bool IsNotEmpty() { return false; }
    public Enumerator GetEnumerator() { throw null; }
    public struct Enumerator {
      public bool MoveNext() { return false; }
      public ref T Current { get { throw null; } }
    }
  }
  public sealed class TagStash {
    public void Add(Entity entity) { }
    public void Set(Entity entity) { }
    public bool Has(Entity entity) { return false; }
    public bool Remove(Entity entity) { return false; }
    public void RemoveAll() { }
    public bool IsEmpty() { return false; }
    public bool IsNotEmpty() { return false; }
  }
  public struct IntHashMapSlot { public int key; public int next; }
  public sealed class IntHashMap<T> {
    public int length;
    public int capacity;
    public int lastIndex;
    public T[] data;
    public IntHashMapSlot[] slots;
    public Enumerator GetEnumerator() { throw null; }
    public struct Enumerator {
      public bool MoveNext() { return false; }
      public int Current { get { return 0; } }
    }
  }
  public static class IntHashMapExtensions {
    public static bool Add<T>(this IntHashMap<T> map, in int key, in T value, out int slotIndex) { throw null; }
    public static bool Set<T>(this IntHashMap<T> map, in int key, in T value, out int slotIndex) { throw null; }
    public static bool Remove<T>(this IntHashMap<T> map, in int key, out T lastValue) { throw null; }
    public static bool Has<T>(this IntHashMap<T> map, in int key) { return false; }
    public static bool TryGetValue<T>(this IntHashMap<T> map, in int key, out T value) { throw null; }
    public static T GetValueByKey<T>(this IntHashMap<T> map, in int key) { throw null; }
    public static T GetValueByIndex<T>(this IntHashMap<T> map, in int index) { throw null; }
    public static ref T GetValueRefByIndex<T>(this IntHashMap<T> map, in int index) { throw null; }
    public static int GetKeyByIndex<T>(this IntHashMap<T> map, in int index) { return 0; }
  }
  public sealed class Filter {
    public System.Collections.Generic.IEnumerator<Entity> GetEnumerator() { throw null; }
    public Entity First() { throw null; }
    public Entity FirstOrDefault() { throw null; }
    public bool IsEmpty() { return false; }
    public bool IsNotEmpty() { return false; }
    public int GetLengthSlow() { return 0; }
  }
  public static class WorldEntityExtensions {
    public static Entity CreateEntity(this World world) { throw null; }
    public static void RemoveEntity(this World world, Entity entity) { }
    public static bool IsDisposed(this World world, Entity entity) { return false; }
    public static bool Has(this World world, Entity entity) { return false; }
  }
  public static class EntityExtensions {
    public static bool IsDisposed(this Entity entity) { return false; }
  }
  [System.AttributeUsage(System.AttributeTargets.Class)]
  public class EcsSystemAttribute : System.Attribute {
    public EcsSystemAttribute(bool skipCommit = false, bool alwaysEnabled = false) { }
  }
  public struct FilterBuilder {
    public FilterBuilder With<T>() where T : struct, IComponent { return this; }
    public FilterBuilder Without<T>() where T : struct, IComponent { return this; }
    public Filter Build() { return null; }
  }
  public sealed class World { public FilterBuilder Filter => default; public void Commit() { } }
  [System.AttributeUsage(System.AttributeTargets.Class, AllowMultiple = true)]
  public class IncludeStashAttribute : System.Attribute {
    public IncludeStashAttribute(System.Type type, string fieldName = \"\") { }
  }
}
namespace Game {
  using Scellecs.Morpeh;
  public struct Health : IComponent { public int Value; }
  public struct Armor : IComponent { public int Value; }
  public struct Dead : IComponent { }
  public struct Box<T> : IComponent { public T Value; }
  public struct Request : IComponent { public int Value; }
  public struct Link : IComponent { public Entity Owner; }
}
";

    /// The RLN2001/RLN2002 calls in a system whose class body is `body`.
    pub(in super::super) fn system(id: &str, attributes: &str, body: &str) -> Vec<String> {
        let text = format!(
            "{MORPEH}namespace Game {{\n using Scellecs.Morpeh;\n {attributes}\n public partial class S {{\n  public World World;\n  private Stash<Health> _health;\n  private Stash<Armor> _armor;\n{body}\n }}\n}}\n"
        );
        found_with(&text, id)
    }

    pub(in super::super) const FILTER: &str = "  private Filter _filter;\n  void OnAwake() { _filter = World.Filter.With<Health>().Build(); }\n";

    #[test]
    fn a_component_the_filter_has_is_safe_to_get() {
        let body = format!(
            "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ ref var h = ref _health.Get(e); h.Value++; }} }}"
        );
        assert!(system("RLN2001", "", &body).is_empty());
    }

    #[test]
    fn a_component_the_filter_lacks_is_reported() {
        let body = format!(
            "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ ref var a = ref _armor.Get(e); a.Value++; }} }}"
        );
        assert_eq!(system("RLN2001", "", &body), ["_armor.Get(e)"]);
    }

    #[test]
    fn a_check_before_the_get_is_enough() {
        let checks = [
            "if (!_armor.Has(e)) continue; _armor.Get(e).Value++;",
            "if (_armor.Has(e) == false) { continue; } _armor.Get(e).Value++;",
            "if (_armor.Has(e)) { _armor.Get(e).Value++; }",
            "if (!_armor.Has(e)) { } else { _armor.Get(e).Value++; }",
            "var v = _armor.Has(e) ? _armor.Get(e).Value : 0;",
            "var b = _armor.Has(e) && _armor.Get(e).Value > 0;",
            "var b = !_armor.Has(e) || _armor.Get(e).Value > 0;",
            "_armor.Get(e, out var armorExists); if (!armorExists) continue; _armor.Get(e).Value++;",
            "_armor.Set(e, new Armor { Value = 1 }); _armor.Get(e).Value++;",
            "var ready = _armor.Has(e) && _health.Has(e); if (ready) { _armor.Get(e).Value++; }",
            "bool missing = !_armor.Has(e); if (missing) continue; _armor.Get(e).Value++;",
            "if (!_armor.Has(e)) { _armor.Set(e, new Armor()); } _armor.Get(e).Value++;",
            "if (!_armor.Has(e)) { Equip(e); } _armor.Get(e).Value++; } } void Equip(Entity t) { _armor.Set(t, new Armor()); } void X() { {",
            "if (_health.Get(e).Value > 0 && _armor.Has(e)) { _armor.Get(e).Value++; }",
        ];
        for check in checks {
            let body =
                format!("{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ {check} }} }}");
            assert!(system("RLN2001", "", &body).is_empty(), "{check}");
        }
    }

    #[test]
    fn a_check_that_does_not_hold_is_no_check() {
        let checks = [
            "if (_armor.Has(e)) { } _armor.Get(e).Value++;",
            "if (!_armor.Has(e)) { _armor.Get(e).Value++; }",
            "if (_armor.Has(e) || true) { _armor.Get(e).Value++; }",
            "if (_health.Has(e)) { _armor.Get(e).Value++; }",
            "var ready = _armor.Has(e); ready = false; if (ready) { _armor.Get(e).Value++; }",
            "if (!_armor.Has(e)) { System.Console.WriteLine(); } _armor.Get(e).Value++;",
        ];
        for check in checks {
            let body =
                format!("{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ {check} }} }}");
            assert_eq!(system("RLN2001", "", &body), ["_armor.Get(e)"], "{check}");
        }
    }

    #[test]
    fn an_excluded_component_always_throws() {
        let body = "  private Filter _filter;\n  void OnAwake() { _filter = World.Filter.With<Health>().Without<Armor>().Build(); }\n  void OnUpdate() { foreach (var e in _filter) { _armor.Get(e).Value++; } }";
        assert_eq!(system("RLN2002", "", body), ["_armor.Get(e)"]);
        assert!(system("RLN2001", "", body).is_empty());
    }

    #[test]
    fn a_generated_stash_is_known_by_its_name() {
        let body = format!(
            "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ _dead.Get(e); _box_Health.Get(e); _health.Get(e); }} }}"
        );
        let attributes = "[IncludeStash(typeof(Dead))] [IncludeStash(typeof(Box<Health>))]";
        assert_eq!(
            system("RLN2001", attributes, &body),
            ["_dead.Get(e)", "_box_Health.Get(e)"]
        );
    }

    #[test]
    fn a_generic_component_is_told_by_its_type_arguments() {
        let body = "  private Filter _filter;\n  void OnAwake() { _filter = World.Filter.With<Box<Health>>().Without<Box<Dead>>().Build(); }\n  void OnUpdate() { foreach (var e in _filter) { _box_Health.Get(e); _box_Armor.Get(e); _box_Dead.Get(e); } }";
        let attributes = "[IncludeStash(typeof(Box<Health>))] [IncludeStash(typeof(Box<Armor>))] [IncludeStash(typeof(Box<Dead>))]";
        assert_eq!(system("RLN2001", attributes, body), ["_box_Armor.Get(e)"]);
        assert_eq!(system("RLN2002", attributes, body), ["_box_Dead.Get(e)"]);
    }

    #[test]
    fn a_filter_assigned_what_is_not_a_chain_is_not_judged() {
        let body = "  public Filter Given;\n  void OnUpdate() { foreach (var e in Given) { _armor.Get(e); } }";
        assert!(system("RLN2001", "", body).is_empty());
        let body = "  private Filter _filter;\n  void OnAwake(Filter f) { _filter = f; }\n  void OnUpdate() { foreach (var e in _filter) { _armor.Get(e); } }";
        assert!(system("RLN2001", "", body).is_empty());
    }

    #[test]
    fn two_assignments_promise_what_both_do() {
        let body = "  private Filter _filter;\n  void OnAwake(bool b) { if (b) _filter = World.Filter.With<Health>().With<Armor>().Build(); else _filter = World.Filter.With<Health>().Build(); }\n  void Dispose() { _filter = null; }\n  void OnUpdate() { foreach (var e in _filter) { _armor.Get(e); _health.Get(e); } }";
        assert_eq!(system("RLN2001", "", body), ["_armor.Get(e)"]);
    }

    #[test]
    fn a_local_filter_and_first() {
        let body = "  void OnUpdate() { var players = World.Filter.With<Health>().Build(); var p = players.First(); _health.Get(p); _armor.Get(p); foreach (var e in players) { _armor.Get(e); } }";
        assert_eq!(
            system("RLN2001", "", body),
            ["_armor.Get(p)", "_armor.Get(e)"]
        );
    }

    #[test]
    fn an_entity_handed_to_a_private_method() {
        let body = format!(
            "{FILTER}  void OnUpdate() {{ foreach (var e in _filter) {{ Hit(e, 1); if (_armor.Has(e)) Guarded(e); }} }}\n  private void Hit(Entity target, int n) {{ _health.Get(target); _armor.Get(target); }}\n  void Guarded(Entity target) => _armor.Get(target).Value++;"
        );
        assert_eq!(system("RLN2001", "", &body), ["_armor.Get(target)"]);
        // A public method, a delegate, or a caller that is not a filter's:
        // nobody knows what the entity is.
        let body = format!(
            "{FILTER}  void OnUpdate(Entity other) {{ foreach (var e in _filter) {{ Hit(e); Pass(e); Given(e); }} Given(other); System.Action<Entity> d = Pass; }}\n  public void Hit(Entity t) {{ _armor.Get(t); }}\n  void Pass(Entity t) {{ _armor.Get(t); }}\n  void Given(Entity t) {{ _armor.Get(t); }}"
        );
        assert!(system("RLN2001", "", &body).is_empty());
    }

    #[test]
    fn a_caller_whose_filter_has_the_component_needs_no_check() {
        // `Start` walks a filter without `Armor` and sets it before the
        // call; `Refresh` walks one with `Armor`. Neither needs a check.
        let body = "  private Filter _start; private Filter _update;\n  void OnAwake() { _start = World.Filter.With<Health>().Build(); _update = World.Filter.With<Armor>().Build(); }\n  void Start() { foreach (var e in _start) { _armor.Set(e, new Armor()); Shown(e); } }\n  void Refresh() { foreach (var e in _update) { Shown(e); } }\n  void Shown(Entity t) { _armor.Get(t).Value++; _health.Get(t); }";
        let found = system("RLN2001", "", body);
        assert_eq!(found, ["_health.Get(t)"]);
        // The message names the filter of the caller that has no check.
        let text = format!(
            "{}namespace Game {{\n using Scellecs.Morpeh;\n public partial class S {{\n  public World World;\n  private Stash<Health> _health;\n  private Stash<Armor> _armor;\n{body}\n }}\n}}\n",
            MORPEH
        );
        let semantic =
            super::super::super::tests::compile(&[("C.cs", &text)], false).expect("compiled");
        let messages: Vec<String> = semantic
            .analyzer_diagnostics(std::path::Path::new("/p/C.cs"), None)
            .expect("analyzed")
            .into_iter()
            .filter(|found| found.id == "RLN2001")
            .map(|found| found.message)
            .collect();
        assert_eq!(messages.len(), 1);
        assert!(
            messages[0].contains("the filter '_update' does not"),
            "{}",
            messages[0]
        );
    }

    #[test]
    fn code_run_later_and_other_entities_are_not_judged() {
        let body = format!(
            "{FILTER}  void OnUpdate(Entity other) {{ foreach (var e in _filter) {{ System.Action a = () => _armor.Get(e); _armor.Get(other); _armor.Get(e, out var x); }} }}"
        );
        assert!(system("RLN2001", "", &body).is_empty());
    }
}
