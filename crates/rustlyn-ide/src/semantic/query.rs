//! Questions a host program asks about a compiled file, to write rules of
//! its own.
//!
//! The editor's questions start from a cursor; a rule starts from the tree.
//! [`Semantic::query`] gives a [`FileQuery`] over one file of the
//! compilation: the syntax tree the compiler read, and for any node of it
//! the type it has ([`FileQuery::type_of`]) and the symbol it binds to
//! ([`FileQuery::symbol_of`]), and what the analyzers report about the file
//! ([`FileQuery::analyzer_diagnostics`]).
//!
//! ```no_run
//! # use rustlyn_ide::Session;
//! # use rustlyn_ide::semantic::query::SyntaxKind;
//! # fn rule(session: &Session, path: &std::path::Path) -> Result<(), rustlyn_ide::Refusal> {
//! let semantic = session.semantic().ok_or(rustlyn_ide::Refusal::NotCompiled)?;
//! let mut file = semantic.query(path)?;
//! for node in file.root().descendants() {
//!     if node.kind() != SyntaxKind::InvocationExpression {
//!         continue;
//!     }
//!     let Some(called) = file.symbol_of(&node) else { continue };
//!     let on_unity_object = called
//!         .containing_type
//!         .as_deref()
//!         .is_some_and(|name| name == "UnityEngine.Object");
//!     if on_unity_object && called.name == "Destroy" {
//!         println!("{}: {}", path.display(), node.text());
//!     }
//! }
//! # Ok(()) }
//! ```
//!
//! Names are fully qualified and dotted from the global namespace, a nested
//! type after its outer one and a generic type with its arity as metadata
//! writes it: `System.Collections.Generic.List`1`,
//! `UnityEngine.ParticleSystem.MainModule`. Spans are UTF-8 byte offsets
//! into [`FileQuery::text`].
//!
//! Binding recurses as deep as the code nests. Ask on a deep stack, such as
//! [`crate::deep`] or a rayon worker, when the code may nest deeply.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use rustlyn_semantics::{Modifiers, SymbolId, Type, TypeKind};

pub use rustlyn_diagnostics::Severity;
pub use rustlyn_semantics::SymbolKind;
pub use rustlyn_syntax::{SyntaxKind, SyntaxNode, SyntaxToken};
pub use rustlyn_text::TextSpan;

use super::{AnalyzerDiagnostic, Resolved, Semantic, View, display_type};
use crate::Refusal;

/// One compiled file, asked about node by node. Bodies bound for one
/// question are kept for the next.
pub struct FileQuery<'a> {
    semantic: &'a Semantic,
    path: PathBuf,
    view: View<'a>,
}

impl std::fmt::Debug for FileQuery<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FileQuery")
            .field("path", &self.path)
            .finish_non_exhaustive()
    }
}

/// The type of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeInfo {
    /// As C# writes it: `List<int>`, `int[]`, `(int, string)`.
    pub display: String,
    /// The fully qualified name of a class, struct, interface, enum or
    /// delegate, without its type arguments; `None` for an array, a tuple,
    /// a type parameter, a pointer, `null`, `dynamic`.
    pub full_name: Option<String>,
    /// The classes it derives from, nearest first, by full name, up to
    /// `System.Object`. A struct's goes through `System.ValueType`, an
    /// enum's through `System.Enum`.
    pub bases: Vec<String>,
    /// Every interface it implements, its bases' and those the interfaces
    /// extend included, by full name.
    pub interfaces: Vec<String>,
}

impl TypeInfo {
    /// Whether the type is `full_name`, derives from it or implements it.
    /// A generic type's name may be given with its arity or without:
    /// `System.Collections.Generic.IEnumerable`1` or
    /// `System.Collections.Generic.IEnumerable`.
    #[must_use]
    pub fn derives_from(&self, full_name: &str) -> bool {
        let named = |name: &String| {
            name == full_name
                || name
                    .rsplit_once('`')
                    .is_some_and(|(stem, arity)| stem == full_name && arity.parse::<u32>().is_ok())
        };
        self.full_name.iter().any(named)
            || self.bases.iter().any(named)
            || self.interfaces.iter().any(named)
    }
}

/// What a name, a call or a declaration binds to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolInfo {
    /// `Local` for a local variable and for a lambda's parameter, which
    /// have no symbol of their own.
    pub kind: SymbolKind,
    /// As declared: `Get`, `Health`; a constructor is `.ctor`.
    pub name: String,
    /// The name from the global namespace: `Game.Health`,
    /// `Scellecs.Morpeh.Stash`1.Get`. A local's is its name.
    pub full_name: String,
    /// The full name of the type a member, or a nested type, is declared
    /// in.
    pub containing_type: Option<String>,
    /// The full names of the attributes on its declaration:
    /// `System.SerializableAttribute`. `None` for what is declared in an
    /// assembly, whose attributes are not read; a partial declaration's are
    /// all of its parts'.
    pub attributes: Option<Vec<String>>,
    /// A field's, property's, event's, parameter's or local's type, or what
    /// a method returns, as declared: for a generic method, in its type
    /// parameters (`T`); [`FileQuery::type_of`] the call has it as the call
    /// returns it.
    pub ty: Option<TypeInfo>,
    pub is_static: bool,
    /// Declared in the project's source, not in an assembly.
    pub in_source: bool,
}

impl Semantic {
    /// Questions about `path`, as it was compiled.
    ///
    /// # Errors
    ///
    /// [`Refusal::NotCompiled`] when the file is not part of the
    /// compilation.
    pub fn query(&self, path: &Path) -> Result<FileQuery<'_>, Refusal> {
        let tree = self.tree_index(path).ok_or(Refusal::NotCompiled)?;
        let view = self.view(tree).ok_or(Refusal::NotCompiled)?;
        Ok(FileQuery {
            semantic: self,
            path: path.to_path_buf(),
            view,
        })
    }

    /// Every file of the compilation, sorted.
    #[must_use]
    pub fn paths(&self) -> Vec<&Path> {
        let mut paths: Vec<&Path> = self.trees.keys().map(PathBuf::as_path).collect();
        paths.sort();
        paths
    }
}

impl<'a> FileQuery<'a> {
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The text the file was compiled from.
    #[must_use]
    pub fn text(&self) -> &'a str {
        self.semantic.text(&self.path).unwrap_or_default()
    }

    /// The root of the syntax tree the compilation uses. Nodes given to
    /// [`Self::type_of`] and [`Self::symbol_of`] come from this tree.
    #[must_use]
    pub fn root(&self) -> &SyntaxNode {
        &self.view.root
    }

    /// The type of an expression, as the compiler bound it; `None` where it
    /// could not work one out.
    pub fn type_of(&mut self, expression: &SyntaxNode) -> Option<TypeInfo> {
        let ty = self.view.type_of(expression);
        if ty == Type::Error {
            return None;
        }
        Some(self.type_info(&ty))
    }

    /// The symbol `node` binds to: a name, `a.b`, `a?.b`, a call (its
    /// method), `new T(...)` (its constructor, the implicit one too),
    /// `this`/`base` (the type), or a declaration (what it declares).
    pub fn symbol_of(&mut self, node: &SyntaxNode) -> Option<SymbolInfo> {
        if let Some(symbol) = self.view.model.declared_symbol(node) {
            return Some(self.symbol_info(symbol));
        }
        let token = name_token(node)?;
        match self.view.resolve(&token)? {
            Resolved::Symbol(symbol) => Some(self.symbol_info(symbol)),
            Resolved::Local { name, ty, .. } => Some(SymbolInfo {
                kind: SymbolKind::Local,
                full_name: name.clone(),
                name,
                containing_type: None,
                attributes: Some(Vec::new()),
                ty: (ty != Type::Error).then(|| self.type_info(&ty)),
                is_static: false,
                in_source: true,
            }),
        }
    }

    /// What the analyzers find in the file: the IDE ones, the thread checks
    /// (`RLN1001`–`RLN1003`) and the Morpeh ones (`RLN2001`–`RLN2009`), at
    /// their default severities, sorted by place. The compiler's own
    /// diagnostics are [`Semantic::diagnostics`]; `.editorconfig` severities
    /// are applied by [`crate::Session::diagnostics`].
    #[must_use]
    pub fn analyzer_diagnostics(&self) -> Vec<AnalyzerDiagnostic> {
        self.semantic
            .analyzer_diagnostics(&self.path, None)
            .unwrap_or_default()
    }

    fn type_info(&self, ty: &Type) -> TypeInfo {
        let compilation = self.view.compilation();
        let symbols = compilation.symbols();
        let model = &self.view.model;
        let mut info = TypeInfo {
            display: display_type(compilation, ty),
            full_name: None,
            bases: Vec::new(),
            interfaces: Vec::new(),
        };
        let Type::Named { symbol, .. } = ty else {
            return info;
        };
        info.full_name = Some(symbols.qualified_name(*symbol));
        // The class chain.
        let mut seen = HashSet::from([*symbol]);
        let mut chain = vec![*symbol];
        let mut current = *symbol;
        while let Some(Type::Named { symbol: base, .. }) = model.binder().base_class_of(current) {
            if !seen.insert(base) {
                break;
            }
            info.bases.push(symbols.qualified_name(base));
            chain.push(base);
            current = base;
        }
        // Interfaces, of the type, its bases and each other.
        let mut pending = chain;
        let mut found = HashSet::new();
        while let Some(at) = pending.pop() {
            for base in model.base_types_of(at) {
                let Type::Named { symbol: base, .. } = base else {
                    continue;
                };
                if symbols.get(base).type_kind() == Some(TypeKind::Interface) && found.insert(base)
                {
                    info.interfaces.push(symbols.qualified_name(base));
                    pending.push(base);
                }
            }
        }
        if symbols.get(*symbol).type_kind() == Some(TypeKind::Interface) {
            // An interface derives from no class, whatever the binder
            // looks members up in.
            info.bases.clear();
        }
        info
    }

    fn symbol_info(&self, symbol: SymbolId) -> SymbolInfo {
        let compilation = self.view.compilation();
        let symbols = compilation.symbols();
        let found = symbols.get(symbol);
        let containing_type = found
            .container
            .filter(|container| symbols.get(*container).kind == SymbolKind::NamedType)
            .map(|container| symbols.qualified_name(container));
        let in_source = !compilation.is_from_metadata(symbol);
        let ty = match found.kind {
            SymbolKind::Method
            | SymbolKind::Field
            | SymbolKind::Property
            | SymbolKind::Event
            | SymbolKind::Parameter
            | SymbolKind::Local => {
                let ty = self.view.model.type_of_symbol(symbol);
                (ty != Type::Error).then(|| self.type_info(&ty))
            }
            _ => None,
        };
        SymbolInfo {
            kind: found.kind,
            name: found.name.clone(),
            full_name: symbols.qualified_name(symbol),
            containing_type,
            attributes: in_source.then(|| self.attributes_of(symbol)),
            ty,
            is_static: found.modifiers.contains(Modifiers::STATIC),
            in_source,
        }
    }

    /// The attributes written on each declaration of `symbol`, by full name.
    fn attributes_of(&self, symbol: SymbolId) -> Vec<String> {
        let compilation = self.view.compilation();
        let mut names: Vec<String> = Vec::new();
        for &(tree, span) in compilation.declaration_nodes(symbol) {
            let Some(view) = self.semantic.view(tree) else {
                continue;
            };
            let Some(node) = view.root.find_node(span) else {
                continue;
            };
            // A field's attributes are on the whole declaration, not on
            // the declarator.
            let declaration = if node.kind() == SyntaxKind::VariableDeclarator {
                node.ancestors().nth(1).unwrap_or(node)
            } else {
                node
            };
            let attributes = declaration
                .children()
                .filter(|child| child.kind() == SyntaxKind::AttributeList)
                // `[return: X]`, `[field: X]` are on something else.
                .filter(|list| {
                    list.child_of_kind(SyntaxKind::AttributeTargetSpecifier)
                        .is_none()
                })
                .flat_map(|list| list.children().collect::<Vec<_>>())
                .filter(|child| child.kind() == SyntaxKind::Attribute);
            for attribute in attributes {
                let Some(ty) = view.attribute_type(&attribute) else {
                    continue;
                };
                let name = compilation.symbols().qualified_name(ty);
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        names
    }
}

/// The token whose binding is the node's.
fn name_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    match node.kind() {
        SyntaxKind::IdentifierName | SyntaxKind::GenericName => node
            .child_tokens()
            .find(|token| token.kind() == SyntaxKind::IdentifierToken),
        SyntaxKind::ThisExpression | SyntaxKind::BaseExpression => node.first_token(),
        SyntaxKind::PredefinedType => node.first_token(),
        SyntaxKind::SimpleMemberAccessExpression
        | SyntaxKind::PointerMemberAccessExpression
        | SyntaxKind::QualifiedName
        | SyntaxKind::AliasQualifiedName
        | SyntaxKind::MemberBindingExpression => name_token(&node.children().last()?),
        SyntaxKind::ConditionalAccessExpression => name_token(&node.children().last()?),
        SyntaxKind::InvocationExpression | SyntaxKind::ParenthesizedExpression => {
            name_token(&node.children().next()?)
        }
        SyntaxKind::ObjectCreationExpression => name_token(
            &node
                .children()
                .find(|child| child.kind() != SyntaxKind::ArgumentList)?,
        ),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::super::tests::compile;
    use super::*;

    const ENGINE: &str = "\
namespace UnityEngine {
  public class Object { public static void Destroy(Object o) { } }
  public class Component : Object { }
  public class Behaviour : Component { }
  public class MonoBehaviour : Behaviour { }
}
namespace Game {
  public interface IUnit { }
  public interface IHero : IUnit { }
  [System.AttributeUsage(System.AttributeTargets.All)]
  public sealed class MarkAttribute : System.Attribute { }
  [Mark]
  public class Player : UnityEngine.MonoBehaviour, IHero {
    [Mark] public int Health;
    [return: Mark] public static T Pick<T>(T a) { return a; }
    public System.Collections.Generic.List<int> Scores;
    void Update() {
      var hp = Health;
      var me = this;
      Destroy(this);
      var picked = Pick(\"x\");
      Scores.Add(hp);
      var made = new Player();
      System.Func<int, int> twice = x => x * 2;
    }
  }
}
";

    fn node(file: &FileQuery<'_>, kind: SyntaxKind, text: &str) -> SyntaxNode {
        file.root()
            .descendants()
            .find(|node| node.kind() == kind && node.text() == text)
            .unwrap_or_else(|| panic!("no {kind:?} `{text}`"))
    }

    #[test]
    fn a_file_outside_the_compilation_is_refused() {
        let semantic = compile(&[("Player.cs", ENGINE)], false).expect("compiled");
        assert_eq!(
            semantic.query(Path::new("/p/Other.cs")).err(),
            Some(Refusal::NotCompiled)
        );
        assert_eq!(semantic.paths(), [Path::new("/p/Player.cs")]);
        let file = semantic.query(Path::new("/p/Player.cs")).expect("compiled");
        assert_eq!(file.text(), ENGINE);
        // The root's text is its span's: the trailing line break is trivia
        // of the end of the file.
        assert_eq!(file.root().text(), ENGINE.trim_end());
    }

    #[test]
    fn an_expression_has_a_type_with_its_bases_and_interfaces() {
        let semantic = compile(&[("Player.cs", ENGINE)], false).expect("compiled");
        let mut file = semantic.query(Path::new("/p/Player.cs")).expect("compiled");
        let this = node(&file, SyntaxKind::ThisExpression, "this");
        let player = file.type_of(&this).expect("typed");
        assert_eq!(player.display, "Player");
        assert_eq!(player.full_name.as_deref(), Some("Game.Player"));
        assert_eq!(
            player.bases,
            [
                "UnityEngine.MonoBehaviour",
                "UnityEngine.Behaviour",
                "UnityEngine.Component",
                "UnityEngine.Object",
                "System.Object"
            ]
        );
        assert_eq!(player.interfaces.len(), 2);
        assert!(player.derives_from("UnityEngine.Object"));
        assert!(player.derives_from("Game.IUnit"));
        assert!(player.derives_from("Game.Player"));
        assert!(!player.derives_from("UnityEngine.ScriptableObject"));

        let scores = node(&file, SyntaxKind::IdentifierName, "Scores");
        let list = file.type_of(&scores).expect("typed");
        assert_eq!(list.display, "List<int>");
        assert_eq!(
            list.full_name.as_deref(),
            Some("System.Collections.Generic.List`1")
        );
        assert!(list.derives_from("System.Collections.Generic.List"));
        assert!(!list.derives_from("UnityEngine.Object"));

        let call = node(&file, SyntaxKind::InvocationExpression, "Pick(\"x\")");
        assert_eq!(file.type_of(&call).expect("typed").display, "string");
        let health = node(&file, SyntaxKind::IdentifierName, "Health");
        let int = file.type_of(&health).expect("typed");
        assert_eq!(int.full_name.as_deref(), Some("System.Int32"));
        assert!(int.derives_from("System.ValueType"));
    }

    #[test]
    fn a_name_a_call_and_a_declaration_bind_to_their_symbols() {
        let semantic = compile(&[("Player.cs", ENGINE)], false).expect("compiled");
        let mut file = semantic.query(Path::new("/p/Player.cs")).expect("compiled");

        let call = node(&file, SyntaxKind::InvocationExpression, "Destroy(this)");
        let destroy = file.symbol_of(&call).expect("bound");
        assert_eq!(destroy.kind, SymbolKind::Method);
        assert_eq!(destroy.name, "Destroy");
        assert_eq!(destroy.full_name, "UnityEngine.Object.Destroy");
        assert_eq!(
            destroy.containing_type.as_deref(),
            Some("UnityEngine.Object")
        );
        assert!(destroy.is_static);
        assert!(destroy.in_source);
        assert_eq!(destroy.ty.expect("returns").display, "void");

        let pick = node(&file, SyntaxKind::InvocationExpression, "Pick(\"x\")");
        let pick = file.symbol_of(&pick).expect("bound");
        assert_eq!(pick.ty.expect("returns").display, "T");
        // `[return: Mark]` is on what it returns, not on the method.
        assert_eq!(pick.attributes, Some(Vec::new()));

        let access = node(
            &file,
            SyntaxKind::SimpleMemberAccessExpression,
            "Scores.Add",
        );
        let add = file.symbol_of(&access).expect("bound");
        assert_eq!(add.name, "Add");
        assert_eq!(
            add.containing_type.as_deref(),
            Some("System.Collections.Generic.List`1")
        );

        let health = node(&file, SyntaxKind::IdentifierName, "Health");
        let field = file.symbol_of(&health).expect("bound");
        assert_eq!(field.kind, SymbolKind::Field);
        assert_eq!(
            field.attributes,
            Some(vec!["Game.MarkAttribute".to_string()])
        );
        assert_eq!(
            field.ty.expect("typed").full_name.as_deref(),
            Some("System.Int32")
        );

        let class = file
            .root()
            .descendants()
            .find(|node| {
                node.kind() == SyntaxKind::ClassDeclaration && node.text().contains("class Player")
            })
            .expect("declared");
        let player = file.symbol_of(&class).expect("declares");
        assert_eq!(player.kind, SymbolKind::NamedType);
        assert_eq!(player.full_name, "Game.Player");
        assert_eq!(
            player.attributes,
            Some(vec!["Game.MarkAttribute".to_string()])
        );

        let local = node(&file, SyntaxKind::IdentifierName, "hp");
        let hp = file.symbol_of(&local).expect("bound");
        assert_eq!(hp.kind, SymbolKind::Local);
        assert_eq!(hp.name, "hp");
        assert_eq!(hp.ty.expect("typed").display, "int");

        let created = node(&file, SyntaxKind::ObjectCreationExpression, "new Player()");
        let created = file.symbol_of(&created).expect("bound");
        assert_eq!(created.kind, SymbolKind::Method);
        assert_eq!(created.containing_type.as_deref(), Some("Game.Player"));

        // A literal binds to nothing.
        let literal = node(&file, SyntaxKind::StringLiteralExpression, "\"x\"");
        assert_eq!(file.symbol_of(&literal), None);
    }

    #[test]
    fn a_symbol_from_an_assembly_has_no_attributes_read() {
        // The real framework, where one is installed: the synthesised core
        // library is source.
        let Some(semantic) = compile(&[("Player.cs", ENGINE)], true) else {
            return;
        };
        let mut file = semantic.query(Path::new("/p/Player.cs")).expect("compiled");
        let access = node(
            &file,
            SyntaxKind::SimpleMemberAccessExpression,
            "Scores.Add",
        );
        let add = file.symbol_of(&access).expect("bound");
        assert!(!add.in_source);
        assert_eq!(add.attributes, None);
    }

    #[test]
    fn the_analyzers_report_through_the_query() {
        let text = "\
namespace Scellecs.Morpeh {
  public struct Entity { }
  public interface IComponent { }
  public sealed class Stash<T> where T : struct, IComponent {
    public ref T Get(Entity entity) { throw null; }
  }
  public sealed class Filter {
    public System.Collections.Generic.IEnumerator<Entity> GetEnumerator() { throw null; }
  }
  public struct FilterBuilder {
    public FilterBuilder With<T>() where T : struct, IComponent { return this; }
    public Filter Build() { return null; }
  }
  public sealed class World { public FilterBuilder Filter => default; }
}
namespace Game {
  using Scellecs.Morpeh;
  public struct Health : IComponent { }
  public struct Armor : IComponent { }
  public class S {
    public World World;
    private Stash<Armor> _armor;
    private Filter _filter;
    void OnAwake() { _filter = World.Filter.With<Health>().Build(); }
    void OnUpdate() { foreach (var e in _filter) { _armor.Get(e); } }
  }
}
";
        let semantic = compile(&[("S.cs", text)], false).expect("compiled");
        let file = semantic.query(Path::new("/p/S.cs")).expect("compiled");
        let found: Vec<(&str, Severity, &str)> = file
            .analyzer_diagnostics()
            .iter()
            .filter(|found| found.id.starts_with("RLN"))
            .map(|found| {
                let at = &text[found.span.start() as usize..found.span.end() as usize];
                (found.id, found.severity, at)
            })
            .collect();
        assert_eq!(found, [("RLN2001", Severity::Warning, "_armor.Get(e)")]);
    }
}
