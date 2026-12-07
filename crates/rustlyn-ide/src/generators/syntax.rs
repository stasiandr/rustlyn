//! What a generator needs from the syntax: the type declarations of a file,
//! with where they are and what attributes they carry, and the text that
//! opens a part of one of them again elsewhere.
//!
//! Everything here is syntax only. An attribute is known by the name it is
//! written with: `[Foo]`, `[FooAttribute]`, or qualified by a namespace the
//! caller accepts.

use rustlyn_syntax::{SyntaxKind, SyntaxNode};

/// A class, struct, interface or record declared in a file.
#[derive(Clone, Debug)]
pub struct TypeDeclaration {
    pub node: SyntaxNode,
    pub name: String,
    /// The names of its type parameters, in order.
    pub type_parameters: Vec<String>,
    /// The namespace it is in, dotted; empty for the global one.
    pub namespace: String,
    /// The types it is nested in, outermost first.
    pub containers: Vec<SyntaxNode>,
}

/// A type declaration's kind as C# writes it before the name in a partial
/// declaration: `class`, `struct`, `interface`, `record`, `record struct`.
#[must_use]
pub fn kind_word(node: &SyntaxNode) -> Option<&'static str> {
    Some(match node.kind() {
        SyntaxKind::ClassDeclaration => "class",
        SyntaxKind::StructDeclaration => "struct",
        SyntaxKind::InterfaceDeclaration => "interface",
        SyntaxKind::RecordDeclaration => "record",
        SyntaxKind::RecordStructDeclaration => "record struct",
        _ => return None,
    })
}

/// Whether `node` is a struct or a record struct.
#[must_use]
pub fn is_struct(node: &SyntaxNode) -> bool {
    matches!(
        node.kind(),
        SyntaxKind::StructDeclaration | SyntaxKind::RecordStructDeclaration
    )
}

fn identifier(node: &SyntaxNode) -> String {
    node.child_token_of_kind(SyntaxKind::IdentifierToken)
        .map(|token| token.text().to_string())
        .unwrap_or_default()
}

fn type_parameters(node: &SyntaxNode) -> Vec<String> {
    node.child_of_kind(SyntaxKind::TypeParameterList)
        .map(|list| {
            list.children()
                .filter(|child| child.kind() == SyntaxKind::TypeParameter)
                .map(|parameter| identifier(&parameter))
                .collect()
        })
        .unwrap_or_default()
}

/// The name a namespace declaration gives, without spaces or comments.
fn dotted(node: &SyntaxNode) -> String {
    node.descendant_tokens()
        .filter(|token| token.kind() == SyntaxKind::IdentifierToken)
        .map(|token| token.text().to_string())
        .collect::<Vec<_>>()
        .join(".")
}

/// Every class, struct, interface and record `root` declares, nested ones
/// too, in the order they are written.
#[must_use]
pub fn type_declarations(root: &SyntaxNode) -> Vec<TypeDeclaration> {
    let mut found = Vec::new();
    collect(root, "", &mut Vec::new(), &mut found);
    found
}

fn collect(
    node: &SyntaxNode,
    namespace: &str,
    containers: &mut Vec<SyntaxNode>,
    found: &mut Vec<TypeDeclaration>,
) {
    for child in node.children() {
        match child.kind() {
            SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration => {
                let name = child
                    .children()
                    .find(|part| {
                        matches!(
                            part.kind(),
                            SyntaxKind::IdentifierName
                                | SyntaxKind::QualifiedName
                                | SyntaxKind::AliasQualifiedName
                        )
                    })
                    .map(|name| dotted(&name))
                    .unwrap_or_default();
                let inner = if namespace.is_empty() {
                    name
                } else {
                    format!("{namespace}.{name}")
                };
                collect(&child, &inner, containers, found);
            }
            _ if kind_word(&child).is_some() => {
                found.push(TypeDeclaration {
                    node: child.clone(),
                    name: identifier(&child),
                    type_parameters: type_parameters(&child),
                    namespace: namespace.to_string(),
                    containers: containers.clone(),
                });
                containers.push(child.clone());
                collect(&child, namespace, containers, found);
                containers.pop();
            }
            _ => {}
        }
    }
}

/// An attribute as it is written.
#[derive(Clone, Debug)]
pub struct Attribute {
    pub node: SyntaxNode,
    /// The last part of its name, without `Attribute`: `IncludeStash`.
    pub name: String,
    /// What qualifies the name, dotted, without `global::`: `Scellecs.Morpeh`;
    /// empty when nothing does.
    pub qualifier: String,
    pub arguments: Vec<Argument>,
}

/// One argument of an attribute.
#[derive(Clone, Debug)]
pub struct Argument {
    /// `name` of `name: value` or `name = value`.
    pub name: Option<String>,
    pub value: SyntaxNode,
}

impl Attribute {
    /// Whether this is the attribute `name` (without `Attribute`) of one of
    /// `namespaces`: written unqualified, or qualified by one of them.
    #[must_use]
    pub fn is(&self, name: &str, namespaces: &[&str]) -> bool {
        self.name == name && (self.qualifier.is_empty() || namespaces.contains(&&*self.qualifier))
    }

    /// The argument for constructor parameter `position`, called `name`:
    /// by name if it is given so, else by where it is.
    #[must_use]
    pub fn argument(&self, position: usize, name: &str) -> Option<&SyntaxNode> {
        if let Some(named) = self
            .arguments
            .iter()
            .find(|argument| argument.name.as_deref() == Some(name))
        {
            return Some(&named.value);
        }
        let positional: Vec<&Argument> = self
            .arguments
            .iter()
            .take_while(|argument| argument.name.is_none())
            .collect();
        positional.get(position).map(|argument| &argument.value)
    }
}

/// The attributes written on `node`, in order.
#[must_use]
pub fn attributes(node: &SyntaxNode) -> Vec<Attribute> {
    node.children()
        .filter(|child| child.kind() == SyntaxKind::AttributeList)
        .flat_map(|list| list.children().collect::<Vec<_>>())
        .filter(|child| child.kind() == SyntaxKind::Attribute)
        .filter_map(|attribute| {
            let name = attribute.children().find(|child| {
                matches!(
                    child.kind(),
                    SyntaxKind::IdentifierName
                        | SyntaxKind::QualifiedName
                        | SyntaxKind::AliasQualifiedName
                        | SyntaxKind::GenericName
                )
            })?;
            let mut parts: Vec<String> = dotted(&name).split('.').map(str::to_string).collect();
            if name.text().contains("::") && parts.first().is_some_and(|first| first == "global") {
                parts.remove(0);
            }
            let last = parts.pop()?;
            let last = last.strip_suffix("Attribute").unwrap_or(&last).to_string();
            let arguments = attribute
                .child_of_kind(SyntaxKind::AttributeArgumentList)
                .map(|list| {
                    list.children()
                        .filter(|child| child.kind() == SyntaxKind::AttributeArgument)
                        .filter_map(|argument| {
                            let named = argument
                                .children()
                                .find(|child| {
                                    matches!(
                                        child.kind(),
                                        SyntaxKind::NameColon | SyntaxKind::NameEquals
                                    )
                                })
                                .map(|named| identifier(&named));
                            let value = argument.children().find(|child| {
                                !matches!(
                                    child.kind(),
                                    SyntaxKind::NameColon | SyntaxKind::NameEquals
                                )
                            })?;
                            Some(Argument {
                                name: named.filter(|name| !name.is_empty()),
                                value,
                            })
                        })
                        .collect()
                })
                .unwrap_or_default();
            Some(Attribute {
                node: attribute.clone(),
                name: last,
                qualifier: parts.join("."),
                arguments,
            })
        })
        .collect()
}

impl TypeDeclaration {
    /// Its attributes, in order.
    #[must_use]
    pub fn attributes(&self) -> Vec<Attribute> {
        attributes(&self.node)
    }

    /// Whether it carries attribute `name` of one of `namespaces` (see
    /// [`Attribute::is`]).
    #[must_use]
    pub fn has_attribute(&self, name: &str, namespaces: &[&str]) -> bool {
        self.attributes()
            .iter()
            .any(|attribute| attribute.is(name, namespaces))
    }

    /// `Name<T, U>`, or `Name`.
    #[must_use]
    pub fn name_with_parameters(&self) -> String {
        with_parameters(&self.name, &self.type_parameters)
    }

    /// Its full name as metadata writes it, dotted, nested types after
    /// their outer one with `+` replaced by `.`, arity after a backtick:
    /// `Game.Outer.Health`, `Game.Pair`2`.
    #[must_use]
    pub fn full_name(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if !self.namespace.is_empty() {
            parts.push(self.namespace.clone());
        }
        for container in &self.containers {
            parts.push(metadata_name(
                &identifier(container),
                type_parameters(container).len(),
            ));
        }
        parts.push(metadata_name(&self.name, self.type_parameters.len()));
        parts.join(".")
    }

    /// The text that declares another part of this type in a file of its
    /// own, around which the caller writes its members: the `extern alias`
    /// and `using` directives of `root` (the file it is declared in) and of
    /// the namespaces around it, the namespaces, the types it is nested in,
    /// and this type, with `bases` added to what it derives from. A name
    /// written in the generated part means what it means where the type is
    /// declared.
    ///
    /// A `global using` is not copied: it is in effect in every file
    /// already.
    #[must_use]
    pub fn reopen(&self, root: &SyntaxNode, bases: &[&str]) -> Shell {
        let mut open = String::from("// <auto-generated/>\n#pragma warning disable\n");
        let mut close = String::new();
        directives(root, &mut open);
        // The namespaces around the declaration, outermost first.
        let namespaces: Vec<SyntaxNode> = {
            let mut found: Vec<SyntaxNode> = self
                .node
                .ancestors()
                .filter(|ancestor| {
                    matches!(
                        ancestor.kind(),
                        SyntaxKind::NamespaceDeclaration
                            | SyntaxKind::FileScopedNamespaceDeclaration
                    )
                })
                .collect();
            found.reverse();
            found
        };
        for namespace in &namespaces {
            let name = namespace
                .children()
                .find(|part| {
                    matches!(
                        part.kind(),
                        SyntaxKind::IdentifierName
                            | SyntaxKind::QualifiedName
                            | SyntaxKind::AliasQualifiedName
                    )
                })
                .map(|name| dotted(&name))
                .unwrap_or_default();
            open.push_str(&format!("namespace {name} {{\n"));
            directives(namespace, &mut open);
            close.insert_str(0, "}\n");
        }
        for container in &self.containers {
            let word = kind_word(container).unwrap_or("class");
            open.push_str(&format!(
                "partial {word} {} {{\n",
                with_parameters(&identifier(container), &type_parameters(container))
            ));
            close.insert_str(0, "}\n");
        }
        let word = kind_word(&self.node).unwrap_or("class");
        open.push_str(&format!("partial {word} {}", self.name_with_parameters()));
        if !bases.is_empty() {
            open.push_str(" : ");
            open.push_str(&bases.join(", "));
        }
        open.push_str(" {\n");
        close.insert_str(0, "}\n");
        close.push_str("#pragma warning restore\n");
        Shell { open, close }
    }
}

/// The two halves of a generated file around the members it adds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shell {
    pub open: String,
    pub close: String,
}

impl Shell {
    /// The whole file, with `members` in the type.
    #[must_use]
    pub fn wrap(&self, members: &str) -> String {
        format!("{}{members}{}", self.open, self.close)
    }
}

fn with_parameters(name: &str, parameters: &[String]) -> String {
    if parameters.is_empty() {
        name.to_string()
    } else {
        format!("{name}<{}>", parameters.join(", "))
    }
}

fn metadata_name(name: &str, arity: usize) -> String {
    if arity == 0 {
        name.to_string()
    } else {
        format!("{name}`{arity}")
    }
}

/// The `extern alias` and `using` directives directly in `scope` (a file
/// or a namespace), but `global using`s, one to a line.
fn directives(scope: &SyntaxNode, out: &mut String) {
    for child in scope.children() {
        match child.kind() {
            SyntaxKind::ExternAliasDirective => {
                out.push_str(&child.text());
                out.push('\n');
            }
            SyntaxKind::UsingDirective
                if child
                    .child_token_of_kind(SyntaxKind::GlobalKeyword)
                    .is_none() =>
            {
                out.push_str(&child.text());
                out.push('\n');
            }
            _ => {}
        }
    }
}

/// The `using X = …;` aliases of `root` and of the namespaces around
/// `node`, by name, innermost last.
#[must_use]
pub fn aliases(root: &SyntaxNode, node: &SyntaxNode) -> Vec<(String, SyntaxNode)> {
    let mut scopes: Vec<SyntaxNode> = node
        .ancestors()
        .filter(|ancestor| {
            matches!(
                ancestor.kind(),
                SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration
            )
        })
        .collect();
    scopes.push(root.clone());
    scopes.reverse();
    let mut found = Vec::new();
    for scope in scopes {
        for using in scope
            .children()
            .filter(|child| child.kind() == SyntaxKind::UsingDirective)
        {
            let Some(equals) = using.child_of_kind(SyntaxKind::NameEquals) else {
                continue;
            };
            let target = using.children().find(|child| {
                child.kind() != SyntaxKind::NameEquals
                    && child.span().start() > equals.span().start()
            });
            if let Some(target) = target {
                found.push((identifier(&equals), target));
            }
        }
    }
    found
}

/// The namespaces `using N;` imports in `root` and the namespaces around
/// `node`, dotted. Static imports and aliases are left out.
#[must_use]
pub fn imported_namespaces(root: &SyntaxNode, node: &SyntaxNode) -> Vec<String> {
    let mut scopes: Vec<SyntaxNode> = node
        .ancestors()
        .filter(|ancestor| {
            matches!(
                ancestor.kind(),
                SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration
            )
        })
        .collect();
    scopes.push(root.clone());
    let mut found = Vec::new();
    for scope in scopes {
        for using in scope
            .children()
            .filter(|child| child.kind() == SyntaxKind::UsingDirective)
        {
            if using.child_of_kind(SyntaxKind::NameEquals).is_some()
                || using
                    .child_token_of_kind(SyntaxKind::StaticKeyword)
                    .is_some()
            {
                continue;
            }
            if let Some(name) = using.children().find(|child| {
                matches!(
                    child.kind(),
                    SyntaxKind::IdentifierName
                        | SyntaxKind::QualifiedName
                        | SyntaxKind::AliasQualifiedName
                )
            }) {
                let name = dotted(&name);
                found.push(name.strip_prefix("global.").unwrap_or(&name).to_string());
            }
        }
    }
    found
}

/// The name a type written as `node` has in metadata, without namespace or
/// arity, and the type arguments written with it: `Foo<Bar>` is `Foo` and
/// `[Bar]`, `int` is `Int32`, `int?` is `Nullable` and `[int]`. An array
/// or a pointer has no name, as in Roslyn.
#[must_use]
pub fn metadata_simple_name(node: &SyntaxNode) -> (String, Vec<SyntaxNode>) {
    match node.kind() {
        SyntaxKind::IdentifierName => (identifier(node), Vec::new()),
        SyntaxKind::GenericName => (
            identifier(node),
            node.child_of_kind(SyntaxKind::TypeArgumentList)
                .map(|list| list.children().collect())
                .unwrap_or_default(),
        ),
        SyntaxKind::QualifiedName | SyntaxKind::AliasQualifiedName => node
            .children()
            .last()
            .map_or((String::new(), Vec::new()), |right| {
                metadata_simple_name(&right)
            }),
        SyntaxKind::PredefinedType => (
            node.first_token()
                .map(|token| predefined_name(token.text()).to_string())
                .unwrap_or_default(),
            Vec::new(),
        ),
        SyntaxKind::NullableType => {
            let inner: Vec<SyntaxNode> = node.children().take(1).collect();
            let reference = inner.first().is_some_and(|inner| {
                inner.kind() == SyntaxKind::PredefinedType
                    && matches!(
                        inner
                            .first_token()
                            .map(|token| token.text().to_string())
                            .as_deref(),
                        Some("string" | "object" | "dynamic")
                    )
            });
            if reference {
                metadata_simple_name(&inner[0])
            } else {
                ("Nullable".to_string(), inner)
            }
        }
        SyntaxKind::TupleType => (
            "ValueTuple".to_string(),
            node.children()
                .filter(|child| child.kind() == SyntaxKind::TupleElement)
                .filter_map(|element| element.children().next())
                .collect(),
        ),
        _ => (String::new(), Vec::new()),
    }
}

/// The name of the type a C# keyword stands for, as metadata writes it.
#[must_use]
pub fn predefined_name(keyword: &str) -> &'static str {
    match keyword {
        "bool" => "Boolean",
        "byte" => "Byte",
        "sbyte" => "SByte",
        "char" => "Char",
        "short" => "Int16",
        "ushort" => "UInt16",
        "int" => "Int32",
        "uint" => "UInt32",
        "long" => "Int64",
        "ulong" => "UInt64",
        "float" => "Single",
        "double" => "Double",
        "decimal" => "Decimal",
        "string" => "String",
        "object" => "Object",
        "nint" => "IntPtr",
        "nuint" => "UIntPtr",
        "void" => "Void",
        _ => "",
    }
}

/// Whether `modifiers` holder `node` has a `static` or `const` modifier.
#[must_use]
pub fn is_static(node: &SyntaxNode) -> bool {
    node.child_tokens().any(|token| {
        matches!(
            token.kind(),
            SyntaxKind::StaticKeyword | SyntaxKind::ConstKeyword
        )
    })
}

/// The string a literal argument says, unescaped.
#[must_use]
pub fn string_value(node: &SyntaxNode) -> Option<String> {
    if node.kind() != SyntaxKind::StringLiteralExpression {
        return None;
    }
    let token = node.first_token()?;
    match token.value() {
        rustlyn_syntax::TokenValue::String(text) => Some(text.to_string()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustlyn_syntax::parse;
    use rustlyn_text::SourceText;

    fn root(text: &str) -> SyntaxNode {
        parse(SourceText::new("a.cs", text)).root()
    }

    #[test]
    fn declarations_know_their_namespace_and_containers() {
        let file = root(
            "namespace A.B { partial class Outer<T> { partial struct Inner { } } }\n\
             namespace C { record struct R(int X); }",
        );
        let found = type_declarations(&file);
        let names: Vec<String> = found.iter().map(TypeDeclaration::full_name).collect();
        assert_eq!(names, ["A.B.Outer`1", "A.B.Outer`1.Inner", "C.R"]);
    }

    #[test]
    fn attributes_are_read_by_name_and_argument() {
        let file = root(
            "[global::Scellecs.Morpeh.IncludeStash(typeof(Foo<Bar>), fieldName: \"x\")]\n\
             [Other.IncludeStash(typeof(Foo))]\n\
             partial class S { }",
        );
        let found = type_declarations(&file);
        let attributes = found[0].attributes();
        assert!(attributes[0].is("IncludeStash", &["Scellecs.Morpeh"]));
        assert!(!attributes[1].is("IncludeStash", &["Scellecs.Morpeh"]));
        assert_eq!(
            attributes[0]
                .argument(1, "fieldName")
                .and_then(string_value)
                .as_deref(),
            Some("x")
        );
    }

    #[test]
    fn a_reopened_part_brings_the_usings_of_its_file_and_namespaces() {
        let text = "using A;\nglobal using G;\nusing X = A.B;\nnamespace N { using M; partial class O { partial struct S<T> { } } }";
        let file = root(text);
        let found = type_declarations(&file);
        let shell = found[1].reopen(&file, &["global::I"]);
        assert_eq!(
            shell.wrap("int x;\n"),
            "// <auto-generated/>\n#pragma warning disable\nusing A;\nusing X = A.B;\n\
             namespace N {\nusing M;\npartial class O {\npartial struct S<T> : global::I {\n\
             int x;\n}\n}\n}\n#pragma warning restore\n"
        );
    }
}
