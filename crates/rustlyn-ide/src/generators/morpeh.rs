//! What Morpeh's source generator writes, for a compilation that has no
//! output of it.
//!
//! Morpeh (2024.1 and later) leaves part of its components and systems to
//! its generator:
//!
//! * a struct marked `[EcsComponent]` gets the interface of its kind of
//!   stash — `ITagComponent` when it has no instance field or property,
//!   `IDisposableComponent` when it has a `Dispose()`, `IDataComponent`
//!   otherwise, or what `forceVariation:` says — and a static
//!   `GetStash(World)`; with `forceGenerateSlowApi: true` or
//!   `MORPEH_SOURCEGEN_ENABLE_SLOW_COMPONENT_API` also static `Has`, `Set`,
//!   `Remove`, `Add` and `Get` over an entity;
//! * a type marked `[IncludeStash(typeof(C))]` gets a field
//!   `private readonly Stash<C> _c;` (`TagStash` for a tag component,
//!   `DisposableStash<C>` for a disposable one), named by the attribute's
//!   second argument when it has one, else `_` and the component's name
//!   with its first letter in lower case, then `_` and the name of each type
//!   argument, depth first: `Foo<Bar>` is `_foo_Bar`;
//! * a class marked `[MonoProvider(typeof(C))]` (where
//!   `UNITY_2019_1_OR_NEWER` is defined) becomes an `EntityProvider` of
//!   `C`: `serializedData`, a `Stash` property, `GetData()`,
//!   `GetSerializedData()`, and its `[IncludeStash]` stashes as properties.
//!
//! `MORPEH_SOURCEGEN_DISABLE_STASH_SPECIALIZATION` makes every component a
//! data component, as it does for the generator.
//!
//! The generator reads symbols; this reads syntax. A component's kind is
//! worked out from the declarations of the struct in the program's source,
//! all of its parts, and a component named in `typeof` is looked for among
//! them by its name, the namespaces around the use and those it imports;
//! one only in a referenced assembly is taken for a data component. A type
//! is written as the attribute writes it, in a part of the type declared
//! beside the user's (see [`super::syntax::TypeDeclaration::reopen`]).
//!
//! Which types get stash fields is every type with an `[IncludeStash]`:
//! Morpeh's `[EcsSystem]` and `[EcsInitializer]`, and whatever attribute
//! a project's own port of the generator answers to. A host that writes
//! those fields itself turns them off with [`Morpeh::without_stash_fields`].

use std::collections::{HashMap, HashSet};

use rustlyn_syntax::{SyntaxKind, SyntaxNode};

use super::syntax::{self, TypeDeclaration};
use super::{GeneratedSource, GeneratorInput, SourceGenerator};

const MORPEH: &[&str] = &["Scellecs.Morpeh"];
const PROVIDERS: &[&str] = &["Scellecs.Morpeh.Providers"];
const INLINE: &str = "#if !MORPEH_DISABLE_INLINING\n[global::System.Runtime.CompilerServices.MethodImpl(global::System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]\n#endif\n";

/// Morpeh's source generator, emulated. See the [module](self) docs.
#[derive(Clone, Debug)]
pub struct Morpeh {
    stash_fields: bool,
}

impl Default for Morpeh {
    fn default() -> Self {
        Self { stash_fields: true }
    }
}

impl Morpeh {
    /// The same without the `[IncludeStash]` fields of types that are not
    /// providers: for a host whose own generator writes them.
    #[must_use]
    pub fn without_stash_fields(mut self) -> Self {
        self.stash_fields = false;
        self
    }
}

/// Which stash a component is kept in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Variation {
    Tag,
    Disposable,
    Data,
}

impl Variation {
    fn interface(self) -> &'static str {
        match self {
            Self::Tag => "global::Scellecs.Morpeh.ITagComponent",
            Self::Disposable => "global::Scellecs.Morpeh.IDisposableComponent",
            Self::Data => "global::Scellecs.Morpeh.IDataComponent",
        }
    }

    fn stash(self, component: &str) -> String {
        match self {
            Self::Tag => "global::Scellecs.Morpeh.TagStash".to_string(),
            Self::Disposable => format!("global::Scellecs.Morpeh.DisposableStash<{component}>"),
            Self::Data => format!("global::Scellecs.Morpeh.Stash<{component}>"),
        }
    }

    fn get_stash(self, component: &str) -> String {
        match self {
            Self::Tag => format!("GetTagStash<{component}>"),
            Self::Disposable => format!("GetDisposableStash<{component}>"),
            Self::Data => format!("GetStash<{component}>"),
        }
    }

    /// What `forceVariation:` says, `None` for `Unknown` or what is not a
    /// member of `StashVariation`.
    fn forced(value: &SyntaxNode) -> Option<Self> {
        let text = value.text();
        let member = text.rsplit('.').next()?.trim();
        match member {
            "Tag" => Some(Self::Tag),
            "Disposable" => Some(Self::Disposable),
            "Data" => Some(Self::Data),
            _ => None,
        }
    }
}

/// What the parts of a struct say of its kind of component.
#[derive(Clone, Copy, Debug, Default)]
struct Facts {
    forced: Option<Variation>,
    instance_state: bool,
    dispose: bool,
}

impl Facts {
    fn variation(self) -> Variation {
        if let Some(forced) = self.forced {
            forced
        } else if !self.instance_state {
            Variation::Tag
        } else if self.dispose {
            Variation::Disposable
        } else {
            Variation::Data
        }
    }

    /// What one part of a struct declares.
    fn of(node: &SyntaxNode) -> Self {
        let mut facts = Self::default();
        if let Some(component) = syntax::attributes(node)
            .iter()
            .find(|attribute| attribute.is("EcsComponent", MORPEH))
        {
            facts.forced = component
                .argument(2, "forceVariation")
                .and_then(Variation::forced);
        }
        // A positional record struct declares a property for each parameter.
        if node.kind() == SyntaxKind::RecordStructDeclaration
            && node
                .child_of_kind(SyntaxKind::ParameterList)
                .is_some_and(|list| list.children().any(|p| p.kind() == SyntaxKind::Parameter))
        {
            facts.instance_state = true;
        }
        for member in node.children() {
            match member.kind() {
                SyntaxKind::FieldDeclaration
                | SyntaxKind::PropertyDeclaration
                | SyntaxKind::IndexerDeclaration => {
                    if !syntax::is_static(&member) {
                        facts.instance_state = true;
                    }
                }
                SyntaxKind::MethodDeclaration => {
                    let named_dispose = member
                        .child_token_of_kind(SyntaxKind::IdentifierToken)
                        .is_some_and(|name| name.text() == "Dispose");
                    let explicit = member
                        .child_of_kind(SyntaxKind::ExplicitInterfaceSpecifier)
                        .is_some();
                    let no_parameters = member
                        .child_of_kind(SyntaxKind::ParameterList)
                        .is_some_and(|list| {
                            !list.children().any(|p| p.kind() == SyntaxKind::Parameter)
                        });
                    if named_dispose && !explicit && no_parameters {
                        facts.dispose = true;
                    }
                }
                _ => {}
            }
        }
        facts
    }

    fn merge(&mut self, other: Self) {
        self.forced = self.forced.or(other.forced);
        self.instance_state |= other.instance_state;
        self.dispose |= other.dispose;
    }
}

/// Every struct of the program's source, to tell a component's kind by its
/// name.
#[derive(Default)]
struct Structs {
    /// By name and arity: where each is (namespace and outer types, dotted
    /// without arity) and its full name.
    by_name: HashMap<(String, usize), Vec<(String, String)>>,
    facts: HashMap<String, Facts>,
}

impl Structs {
    fn of(input: &GeneratorInput<'_>) -> Self {
        let mut structs = Self::default();
        for file in input.files() {
            for declaration in syntax::type_declarations(&file.tree.root()) {
                if !syntax::is_struct(&declaration.node) {
                    continue;
                }
                let full = declaration.full_name();
                let facts = Facts::of(&declaration.node);
                structs.facts.entry(full.clone()).or_default().merge(facts);
                let place = place(&declaration.namespace, &declaration.containers);
                let entry = structs
                    .by_name
                    .entry((declaration.name.clone(), declaration.type_parameters.len()))
                    .or_default();
                if !entry.iter().any(|(_, known)| *known == full) {
                    entry.push((place, full));
                }
            }
        }
        structs
    }

    /// The kind of the component written `written` in `root`, on
    /// `declaration`; `None` where no struct of the source is it.
    fn variation(
        &self,
        root: &SyntaxNode,
        declaration: &TypeDeclaration,
        written: &SyntaxNode,
    ) -> Option<Variation> {
        let mut written = written.clone();
        if written.kind() == SyntaxKind::IdentifierName {
            let name = written.text();
            if let Some((_, target)) = syntax::aliases(root, &declaration.node)
                .into_iter()
                .rev()
                .find(|(alias, _)| *alias == name)
            {
                written = target;
            }
        }
        let (name, arguments) = syntax::metadata_simple_name(&written);
        let arity = if matches!(
            written.kind(),
            SyntaxKind::GenericName | SyntaxKind::QualifiedName | SyntaxKind::AliasQualifiedName
        ) {
            arguments.len()
        } else {
            0
        };
        let candidates = self.by_name.get(&(name, arity))?;
        let qualifier = match written.kind() {
            SyntaxKind::QualifiedName | SyntaxKind::AliasQualifiedName => written
                .children()
                .next()
                .map(|left| {
                    left.descendant_tokens()
                        .filter(|token| token.kind() == SyntaxKind::IdentifierToken)
                        .map(|token| token.text().to_string())
                        .filter(|part| part != "global")
                        .collect::<Vec<_>>()
                        .join(".")
                })
                .unwrap_or_default(),
            _ => String::new(),
        };
        let chosen: Vec<&(String, String)> = if qualifier.is_empty() {
            let visible = visible_places(root, declaration);
            candidates
                .iter()
                .filter(|(place, _)| visible.contains(place))
                .collect()
        } else {
            candidates
                .iter()
                .filter(|(place, _)| {
                    place == &qualifier || place.ends_with(&format!(".{qualifier}"))
                })
                .collect()
        };
        let chosen = if chosen.is_empty() {
            candidates.iter().collect()
        } else {
            chosen
        };
        let variations: HashSet<Variation> = chosen
            .iter()
            .filter_map(|(_, full)| self.facts.get(full))
            .map(|facts| facts.variation())
            .collect();
        // Two structs of that name that differ: the generator would know
        // which; this does not, and says nothing.
        (variations.len() == 1)
            .then(|| variations.into_iter().next())
            .flatten()
    }
}

/// `Game.Outer` for a type in namespace `Game` nested in `Outer`.
fn place(namespace: &str, containers: &[SyntaxNode]) -> String {
    let mut parts: Vec<String> = Vec::new();
    if !namespace.is_empty() {
        parts.push(namespace.to_string());
    }
    for container in containers {
        if let Some(name) = container.child_token_of_kind(SyntaxKind::IdentifierToken) {
            parts.push(name.text().to_string());
        }
    }
    parts.join(".")
}

/// Where a simple name written on `declaration` may find a type: the
/// namespaces it is in, outward to the global one, the types around it and
/// itself, and the namespaces its file imports.
fn visible_places(root: &SyntaxNode, declaration: &TypeDeclaration) -> HashSet<String> {
    let mut visible = HashSet::new();
    let mut namespace = declaration.namespace.clone();
    loop {
        visible.insert(namespace.clone());
        match namespace.rfind('.') {
            Some(dot) => namespace.truncate(dot),
            None if !namespace.is_empty() => namespace.clear(),
            None => break,
        }
    }
    for depth in 0..=declaration.containers.len() {
        visible.insert(place(
            &declaration.namespace,
            &declaration.containers[..depth],
        ));
    }
    let mut own = declaration.containers.clone();
    own.push(declaration.node.clone());
    visible.insert(place(&declaration.namespace, &own));
    visible.extend(syntax::imported_namespaces(root, &declaration.node));
    visible
}

/// The field `[IncludeStash(typeof(C))]` names for `C`, `None` for a type
/// with no name.
fn field_name(written: &SyntaxNode) -> Option<String> {
    let (name, arguments) = syntax::metadata_simple_name(written);
    let mut chars = name.chars();
    let first = chars.next()?;
    let mut field = String::from("_");
    field.extend(first.to_lowercase());
    field.push_str(chars.as_str());
    walk_arguments(&arguments, &mut field);
    Some(field)
}

fn walk_arguments(arguments: &[SyntaxNode], field: &mut String) {
    for argument in arguments {
        let (name, inner) = syntax::metadata_simple_name(argument);
        field.push('_');
        field.push_str(&name);
        walk_arguments(&inner, field);
    }
}

/// The `[IncludeStash]`s of a declaration: the component as written, and
/// the field's name.
fn stash_requirements(declaration: &TypeDeclaration) -> Vec<(SyntaxNode, String)> {
    declaration
        .attributes()
        .iter()
        .filter(|attribute| attribute.is("IncludeStash", MORPEH))
        .filter_map(|attribute| {
            let typeof_ = attribute.argument(0, "type")?;
            if typeof_.kind() != SyntaxKind::TypeOfExpression {
                return None;
            }
            let written = typeof_
                .children()
                .find(|child| child.kind() != SyntaxKind::OmittedTypeArgument)?;
            // `typeof(Foo<>)` is no component.
            if written
                .descendants()
                .any(|part| part.kind() == SyntaxKind::OmittedTypeArgument)
            {
                return None;
            }
            let named = attribute
                .argument(1, "fieldName")
                .and_then(syntax::string_value)
                .filter(|name| !name.is_empty());
            let name = named.or_else(|| field_name(&written))?;
            Some((written, name))
        })
        .collect()
}

impl SourceGenerator for Morpeh {
    fn name(&self) -> &str {
        "Morpeh"
    }

    fn version(&self) -> u32 {
        1
    }

    fn reads_bodies(&self) -> bool {
        false
    }

    fn generate(&self, input: &GeneratorInput<'_>) -> Vec<GeneratedSource> {
        // Nothing to do for a program that does not mention Morpeh's
        // attributes, which is cheaper to find out than the structs.
        let mentions = crate::semantic::parallel(input.files().len(), |index| {
            let text = input.files()[index].tree.source().text();
            text.contains("EcsComponent")
                || text.contains("IncludeStash")
                || text.contains("MonoProvider")
        });
        if !mentions.iter().any(|&found| found) {
            return Vec::new();
        }
        let structs = Structs::of(input);
        let files = input.files();
        crate::semantic::parallel(files.len(), |index| {
            if !mentions[index] {
                return Vec::new();
            }
            let file = files[index];
            let root = file.tree.root();
            let specialized = !input.is_defined(
                file.assembly,
                "MORPEH_SOURCEGEN_DISABLE_STASH_SPECIALIZATION",
            );
            let slow =
                input.is_defined(file.assembly, "MORPEH_SOURCEGEN_ENABLE_SLOW_COMPONENT_API");
            let unity = input.is_defined(file.assembly, "UNITY_2019_1_OR_NEWER");
            let kind_of = |declaration: &TypeDeclaration, written: &SyntaxNode| {
                if specialized {
                    structs
                        .variation(&root, declaration, written)
                        .unwrap_or(Variation::Data)
                } else {
                    Variation::Data
                }
            };
            let mut out = Vec::new();
            for declaration in syntax::type_declarations(&root) {
                let attributes = declaration.attributes();
                let hint = declaration.full_name().replace('`', "-");
                if syntax::is_struct(&declaration.node)
                    && let Some(component) = attributes
                        .iter()
                        .find(|attribute| attribute.is("EcsComponent", MORPEH))
                {
                    let variation = if specialized {
                        structs
                            .facts
                            .get(&declaration.full_name())
                            .copied()
                            .unwrap_or_default()
                            .variation()
                    } else {
                        Variation::Data
                    };
                    let capacity = component
                        .argument(0, "initialCapacity")
                        .map_or_else(|| "16".to_string(), SyntaxNode::text);
                    let slow = slow
                        || component
                            .argument(1, "forceGenerateSlowApi")
                            .is_some_and(|value| value.kind() == SyntaxKind::TrueLiteralExpression);
                    let shell = declaration.reopen(&root, &[variation.interface()]);
                    out.push(GeneratedSource {
                        assembly: file.assembly,
                        hint: format!("{hint}.component.g.cs"),
                        text: shell.wrap(&component_members(
                            &declaration.name_with_parameters(),
                            variation,
                            &capacity,
                            slow,
                        )),
                    });
                    continue;
                }
                let stashes = stash_requirements(&declaration);
                let provider = attributes
                    .iter()
                    .find(|attribute| attribute.is("MonoProvider", PROVIDERS))
                    .and_then(|attribute| attribute.argument(0, "type"))
                    .filter(|typeof_| typeof_.kind() == SyntaxKind::TypeOfExpression)
                    .and_then(|typeof_| typeof_.children().next());
                if declaration.node.kind() == SyntaxKind::ClassDeclaration
                    && let Some(provided) = provider
                {
                    if !unity {
                        continue;
                    }
                    let variation = kind_of(&declaration, &provided);
                    let stashes: Vec<(String, String, Variation)> = stashes
                        .iter()
                        .map(|(written, name)| {
                            (written.text(), name.clone(), kind_of(&declaration, written))
                        })
                        .collect();
                    let shell = declaration
                        .reopen(&root, &["global::Scellecs.Morpeh.Providers.EntityProvider"]);
                    out.push(GeneratedSource {
                        assembly: file.assembly,
                        hint: format!("{hint}.provider.g.cs"),
                        text: shell.wrap(&provider_members(&provided.text(), variation, &stashes)),
                    });
                    continue;
                }
                if self.stash_fields && !stashes.is_empty() {
                    let mut members = String::new();
                    for (written, name) in &stashes {
                        let variation = kind_of(&declaration, written);
                        members.push_str(&format!(
                            "private readonly {} {name};\n",
                            variation.stash(&written.text())
                        ));
                    }
                    let shell = declaration.reopen(&root, &[]);
                    out.push(GeneratedSource {
                        assembly: file.assembly,
                        hint: format!("{hint}.stashes.g.cs"),
                        text: shell.wrap(&members),
                    });
                }
            }
            out
        })
        .into_iter()
        .flatten()
        .collect()
    }
}

/// The members a component gets.
fn component_members(component: &str, variation: Variation, capacity: &str, slow: bool) -> String {
    let stash = variation.stash(component);
    let mut out = format!(
        "{INLINE}public static {stash} GetStash(global::Scellecs.Morpeh.World world) => global::Scellecs.Morpeh.WorldStashExtensions.{}(world, capacity: {capacity});\n",
        variation.get_stash(component)
    );
    if !slow {
        return out;
    }
    let check = |exception: &str| {
        format!(
            "var world = global::Scellecs.Morpeh.EntityExtensions.GetWorld(entity);\n\
             if (world == null || global::Scellecs.Morpeh.WorldEntityExtensions.IsDisposed(world, entity)) {{\n\
             global::Scellecs.Morpeh.{exception}.ThrowDisposedEntity(entity, typeof({component}));\n}}\n"
        )
    };
    let mut method = |signature: String, exception: &str, body: &str| {
        out.push_str(INLINE);
        out.push_str(&format!("{signature} {{\n{}{body}}}\n", check(exception)));
    };
    method(
        "public static bool Has(global::Scellecs.Morpeh.Entity entity)".into(),
        "InvalidHasOperationException",
        "return GetStash(world).Has(entity);\n",
    );
    method(
        "public static void Set(global::Scellecs.Morpeh.Entity entity)".into(),
        "InvalidSetOperationException",
        "GetStash(world).Set(entity);\n",
    );
    method(
        "public static void Remove(global::Scellecs.Morpeh.Entity entity)".into(),
        "InvalidRemoveOperationException",
        "GetStash(world).Remove(entity);\n",
    );
    if variation != Variation::Tag {
        method(
            format!(
                "public static void Set(global::Scellecs.Morpeh.Entity entity, in {component} value)"
            ),
            "InvalidSetOperationException",
            "GetStash(world).Set(entity, value);\n",
        );
        method(
            format!("public static ref {component} Add(global::Scellecs.Morpeh.Entity entity)"),
            "InvalidAddOperationException",
            "return ref GetStash(world).Add(entity);\n",
        );
        method(
            format!(
                "public static ref {component} Add(global::Scellecs.Morpeh.Entity entity, out bool exist)"
            ),
            "InvalidAddOperationException",
            "var stash = GetStash(world);\nexist = stash.Has(entity);\nif (!exist) {\nreturn ref stash.Add(entity);\n}\nreturn ref stash.Empty;\n",
        );
        method(
            format!("public static ref {component} Get(global::Scellecs.Morpeh.Entity entity)"),
            "InvalidGetOperationException",
            "return ref GetStash(world).Get(entity);\n",
        );
        method(
            format!(
                "public static ref {component} Get(global::Scellecs.Morpeh.Entity entity, out bool success)"
            ),
            "InvalidGetOperationException",
            "var stash = GetStash(world);\nsuccess = stash.Has(entity);\nif (success) {\nreturn ref stash.Get(entity);\n}\nreturn ref stash.Empty;\n",
        );
    }
    out
}

/// The members a `[MonoProvider]` class gets. Odin's inspector attributes
/// of the generator are left out: they declare nothing. `World.Has` is
/// called as the static method it is, since the generated part sees only
/// the `using`s of the user's file.
fn provider_members(
    component: &str,
    variation: Variation,
    stashes: &[(String, String, Variation)],
) -> String {
    let stash = variation.stash(component);
    let default_world = "global::Scellecs.Morpeh.World.Default";
    let mut out = String::new();
    if variation != Variation::Tag {
        out.push_str(&format!(
            "[global::UnityEngine.SerializeField]\n[global::UnityEngine.HideInInspector]\nprivate {component} serializedData;\n"
        ));
    }
    out.push_str(&format!("private {stash} stash;\n"));
    if variation != Variation::Tag {
        out.push_str(&format!(
            "private {component} Data {{\n\
             get {{\nif ({default_world} is {{ }} __world && global::Scellecs.Morpeh.WorldEntityExtensions.Has(__world, this.cachedEntity)) {{\n\
             var data = this.Stash.Get(this.cachedEntity, out var exist);\nif (exist) {{\nreturn data;\n}}\n}}\nreturn this.serializedData;\n}}\n\
             set {{\nif ({default_world} is {{ }} __world && global::Scellecs.Morpeh.WorldEntityExtensions.Has(__world, this.cachedEntity)) {{\nthis.Stash.Set(this.cachedEntity, value);\n}}\nelse {{\nthis.serializedData = value;\n}}\n}}\n}}\n"
        ));
    }
    out.push_str(&format!(
        "public {stash} Stash {{\nget {{\nif (this.stash == null) {{\nthis.stash = {component}.GetStash({default_world});\n}}\nreturn this.stash;\n}}\n}}\n"
    ));
    for (written, name, kind) in stashes {
        let type_ = kind.stash(written);
        out.push_str(&format!(
            "private {type_} __backingField{name};\nprivate {type_} {name} => this.__backingField{name} ??= {written}.GetStash({default_world});\n"
        ));
    }
    if variation != Variation::Tag {
        out.push_str(&format!(
            "public ref {component} GetSerializedData() => ref this.serializedData;\n\
             public ref {component} GetData() {{\nvar ent = this.Entity;\nif ({default_world} is {{ }} __world && global::Scellecs.Morpeh.WorldEntityExtensions.Has(__world, this.cachedEntity)) {{\nif (this.Stash.Has(ent)) {{\nreturn ref this.Stash.Get(ent);\n}}\n}}\nreturn ref this.serializedData;\n}}\n\
             public ref {component} GetData(out bool existOnEntity) {{\nif ({default_world} is {{ }} __world && global::Scellecs.Morpeh.WorldEntityExtensions.Has(__world, this.cachedEntity)) {{\nreturn ref this.Stash.Get(this.cachedEntity, out existOnEntity);\n}}\nexistOnEntity = false;\nreturn ref this.serializedData;\n}}\n"
        ));
    }
    out.push_str(if variation == Variation::Tag {
        "protected sealed override void PreInitialize() {\nthis.Stash.Set(this.cachedEntity);\n}\n"
    } else {
        "protected sealed override void PreInitialize() {\nthis.Stash.Set(this.cachedEntity, this.serializedData);\n}\n"
    });
    out.push_str(&format!(
        "protected sealed override void PreDeinitialize() {{\nvar ent = this.Entity;\nif ({default_world} is {{ }} __world && global::Scellecs.Morpeh.WorldEntityExtensions.Has(__world, ent)) {{\nthis.Stash.Remove(ent);\n}}\n}}\n"
    ));
    out
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use crate::generators::{Generation, Generators};
    use crate::project::{Project, ProjectKind};
    use crate::semantic::Semantic;

    /// Enough of Morpeh for the generated code to bind.
    const MORPEH: &str = "namespace Scellecs.Morpeh {\n\
        using System;\n\
        public interface IComponent { }\n\
        public interface IDataComponent : IComponent { }\n\
        public interface ITagComponent : IComponent { }\n\
        public interface IDisposableComponent : IComponent, IDisposable { }\n\
        public enum StashVariation { Unknown, Tag, Disposable, Data }\n\
        public struct Entity { }\n\
        public sealed class World { public static World Default; }\n\
        public sealed class Stash<T> where T : struct, IComponent {\n\
            public ref T Get(Entity entity) => throw null; public ref T Get(Entity entity, out bool exist) => throw null;\n\
            public bool Has(Entity entity) => false; public void Set(Entity entity, T value) { } public void Remove(Entity entity) { } }\n\
        public static class WorldEntityExtensions { public static bool Has(this World world, Entity entity) => false; }\n\
        public sealed class DisposableStash<T> where T : struct, IDisposableComponent { public ref T Get(Entity entity) => throw null; }\n\
        public sealed class TagStash { public bool Has(Entity entity) => false; public void Set(Entity entity) { } public void Remove(Entity entity) { } }\n\
        public static class WorldStashExtensions {\n\
            public static Stash<T> GetStash<T>(this World world, int capacity = -1) where T : struct, IDataComponent => null;\n\
            public static DisposableStash<T> GetDisposableStash<T>(this World world, int capacity = -1) where T : struct, IDisposableComponent => null;\n\
            public static TagStash GetTagStash<T>(this World world, int capacity = -1) where T : struct, ITagComponent => null;\n\
        }\n\
        [AttributeUsage(AttributeTargets.Struct)] public class EcsComponentAttribute : Attribute {\n\
            public EcsComponentAttribute(int initialCapacity = 16, bool forceGenerateSlowApi = false, StashVariation forceVariation = StashVariation.Unknown) { } }\n\
        [AttributeUsage(AttributeTargets.Class, AllowMultiple = true)] public class IncludeStashAttribute : Attribute {\n\
            public IncludeStashAttribute(Type type, string fieldName = \"\") { } }\n\
        }\n\
        namespace System.Runtime.CompilerServices {\n\
            public enum MethodImplOptions { AggressiveInlining = 256 }\n\
            public sealed class MethodImplAttribute : System.Attribute { public MethodImplAttribute(MethodImplOptions options) { } }\n\
        }";

    fn compile(files: &[(&str, &str)], generators: Generators) -> Semantic {
        compile_with(files, generators, Vec::new())
    }

    fn compile_with(
        files: &[(&str, &str)],
        generators: Generators,
        symbols: Vec<String>,
    ) -> Semantic {
        let project = Project {
            kind: ProjectKind::Folder,
            projects: 0,
            roots: Vec::new(),
            intermediates: Vec::new(),
            files: Vec::new(),
            everything: true,
            references: Vec::new(),
            symbols,
            generated: String::new(),
            assemblies: Vec::new(),
            owned_files: Vec::new(),
            owned_folders: Vec::new(),
            language_versions: Vec::new(),
            owned_only: false,
            unbuilt: Vec::new(),
            assembly_symbols: Vec::new(),
            assembly_references: Vec::new(),
            shared_files: Vec::new(),
            assembly_metadata: Vec::new(),
            assembly_warnings: Vec::new(),
            assembly_nullable: Vec::new(),
        };
        let mut sources: Vec<(PathBuf, String)> =
            vec![(PathBuf::from("/p/Morpeh.cs"), MORPEH.to_string())];
        sources.extend(
            files
                .iter()
                .map(|(name, text)| (PathBuf::from(format!("/p/{name}")), (*text).to_string())),
        );
        let generation = Generation {
            generators,
            output: PathBuf::from("/p/obj/rustlyn-generated"),
            skip: std::collections::HashSet::new(),
        };
        Semantic::build_with(project, sources, &[], None, &generation)
    }

    fn errors(semantic: &Semantic, path: &str) -> Vec<String> {
        crate::deep(|| {
            semantic
                .diagnostics(Path::new(path), None)
                .unwrap_or_default()
                .into_iter()
                .filter(|diagnostic| diagnostic.is_error())
                .map(|diagnostic| format!("{} {}", diagnostic.code(), diagnostic.message()))
                .collect()
        })
    }

    const GAME: &str = "using Scellecs.Morpeh;\n\
        namespace Game.Components {\n\
            [EcsComponent] public partial struct Health { public int value; }\n\
            [EcsComponent(32)] public partial struct Dead { }\n\
            [EcsComponent] public partial struct Handle { public int id; public void Dispose() { } }\n\
            [EcsComponent(forceVariation: StashVariation.Data)] public partial struct Marker { }\n\
            [EcsComponent] public partial struct Link<T> where T : struct { public T value; }\n\
            public struct Target { }\n\
        }";

    const SYSTEM: &str = "using Scellecs.Morpeh;\n\
        using Game.Components;\n\
        using L = Game.Components.Link<Game.Components.Target>;\n\
        namespace Game.Systems {\n\
            [IncludeStash(typeof(Health))]\n\
            [IncludeStash(typeof(Dead))]\n\
            [IncludeStash(typeof(Handle))]\n\
            [IncludeStash(typeof(Marker))]\n\
            [IncludeStash(typeof(Link<Target>))]\n\
            [IncludeStash(typeof(Health), \"_hp\")]\n\
            [IncludeStash(typeof(L))]\n\
            public sealed partial class DamageSystem {\n\
                int Run(Entity entity) {\n\
                    Stash<Health> health = _health;\n\
                    TagStash dead = _dead;\n\
                    DisposableStash<Handle> handle = _handle;\n\
                    Stash<Marker> marker = _marker;\n\
                    Stash<Link<Target>> link = _link_Target;\n\
                    var again = _link_Target == _link_Target;\n\
                    var direct = Health.GetStash(World.Default);\n\
                    TagStash tags = Dead.GetStash(World.Default);\n\
                    return _hp.Get(entity).value + (dead.Has(entity) ? 1 : 0);\n\
                }\n\
            }\n\
        }";

    /// `[IncludeStash]` fields and `[EcsComponent]` interfaces bind as the
    /// generator writes them: each kind of stash, an explicit field name, a
    /// generic component, an alias.
    #[test]
    fn included_stashes_and_components_bind() {
        let semantic = compile(
            &[("Game.cs", GAME), ("DamageSystem.cs", SYSTEM)],
            Generators::builtin(),
        );
        assert_eq!(
            errors(&semantic, "/p/DamageSystem.cs"),
            Vec::<String>::new()
        );
        assert_eq!(errors(&semantic, "/p/Game.cs"), Vec::<String>::new());
        for generated in semantic.generated_files() {
            assert_eq!(
                errors(&semantic, &generated.to_string_lossy()),
                Vec::<String>::new(),
                "{}",
                generated.display()
            );
        }
        assert!(
            semantic
                .generated_files()
                .iter()
                .any(|path| path.starts_with("/p/obj/rustlyn-generated/_/Morpeh"))
        );
    }

    /// Without the generators the same files do not compile: the test
    /// above tests the generator, not the stub.
    #[test]
    fn without_generators_the_members_are_missing() {
        let semantic = compile(
            &[("Game.cs", GAME), ("DamageSystem.cs", SYSTEM)],
            Generators::none(),
        );
        let found = errors(&semantic, "/p/DamageSystem.cs");
        assert!(
            found.iter().any(|error| error.starts_with("CS0103")),
            "{found:?}"
        );
        assert!(semantic.generated_files().is_empty());
    }

    /// Field names follow the generator: first letter lower-cased, type
    /// arguments by their metadata name, depth first.
    #[test]
    fn field_names_follow_the_generator() {
        let name = |written: &str| {
            let tree = rustlyn_syntax::parse(rustlyn_text::SourceText::new(
                "a.cs",
                format!("class C {{ object o = typeof({written}); }}"),
            ));
            let node = tree
                .root()
                .descendants()
                .find(|node| node.kind() == rustlyn_syntax::SyntaxKind::TypeOfExpression)
                .and_then(|node| node.children().next())
                .expect("a typeof");
            super::field_name(&node)
        };
        assert_eq!(name("UIWidgetLink").as_deref(), Some("_uIWidgetLink"));
        assert_eq!(name("Game.Foo<Bar>").as_deref(), Some("_foo_Bar"));
        assert_eq!(
            name("Foo<Bar<int>, string>").as_deref(),
            Some("_foo_Bar_Int32_String")
        );
        assert_eq!(name("Foo<int?>").as_deref(), Some("_foo_Nullable_Int32"));
    }

    /// A stash of a component that is a tag in one namespace and data in
    /// another is the one the use sees.
    #[test]
    fn a_component_is_looked_for_where_the_use_sees_it() {
        let a =
            "using Scellecs.Morpeh;\nnamespace A { [EcsComponent] public partial struct Flag { } }";
        let b = "using Scellecs.Morpeh;\nnamespace B { [EcsComponent] public partial struct Flag { public int x; } }";
        let system = "using Scellecs.Morpeh;\nusing B;\n[IncludeStash(typeof(Flag))]\npartial class S { Stash<Flag> M() => _flag; }";
        let semantic = compile(
            &[("A.cs", a), ("B.cs", b), ("S.cs", system)],
            Generators::builtin(),
        );
        assert_eq!(errors(&semantic, "/p/S.cs"), Vec::<String>::new());
    }

    /// A `[MonoProvider]` class becomes the provider of its component, with
    /// its `[IncludeStash]`es as properties; only where Unity's symbols are.
    #[test]
    fn a_mono_provider_gets_its_stash_and_data() {
        let unity = "namespace UnityEngine { public class SerializeField : System.Attribute { } public class HideInInspector : System.Attribute { } }\n\
            namespace Scellecs.Morpeh.Providers {\n\
                public class MonoProviderAttribute : System.Attribute { public MonoProviderAttribute(System.Type type) { } }\n\
                public abstract class EntityProvider {\n\
                    protected Entity cachedEntity; public Entity Entity => cachedEntity;\n\
                    protected virtual void PreInitialize() { } protected virtual void PreDeinitialize() { }\n\
                }\n\
            }";
        let provider = "using Scellecs.Morpeh.Providers;\nusing Game.Components;\nnamespace Game.Providers {\n\
            [MonoProvider(typeof(Health))]\n\
            [Scellecs.Morpeh.IncludeStash(typeof(Dead))]\n\
            public sealed partial class HealthProvider {\n\
                int M() => GetData().value + GetSerializedData().value + (_dead.Has(Entity) ? 1 : 0) + (Stash.Has(Entity) ? 1 : 0);\n\
            }\n\
            }";
        let files = [
            ("Unity.cs", unity),
            ("Game.cs", GAME),
            ("Provider.cs", provider),
        ];
        let semantic = compile_with(
            &files,
            Generators::builtin(),
            vec!["UNITY_2019_1_OR_NEWER".into()],
        );
        assert_eq!(errors(&semantic, "/p/Provider.cs"), Vec::<String>::new());
        for generated in semantic.generated_files() {
            assert_eq!(
                errors(&semantic, &generated.to_string_lossy()),
                Vec::<String>::new(),
                "{}",
                generated.display()
            );
        }
        let without_unity = compile_with(&files, Generators::builtin(), Vec::new());
        assert!(!errors(&without_unity, "/p/Provider.cs").is_empty());
    }
}
