//! The headers of a file's types, remembered from its tree after the tree
//! itself is let go.
//!
//! What each type of a large project extends is asked of nearly every file,
//! once, long after the files were parsed to declare them. The answer needs
//! the base lists and what names in them are looked up through — the
//! namespaces and types around them and the `using` directives — and none of
//! the members, which are nearly all of the text. So the places of those
//! tokens are kept, and a tree with nothing else in it is parsed when it is
//! asked for: the text with everything else blank, so that every token of
//! it, and every node made of them, is where it is in the file.

use rustlyn_syntax::{ParseOptions, SyntaxElement, SyntaxKind, SyntaxNode, SyntaxTree, parse_with};
use rustlyn_text::{SourceText, TextSpan};

/// What is kept of one file.
#[derive(Clone, Debug)]
pub(crate) struct Headers {
    /// The kept stretches of the text, in order: `(start, end)`.
    kept: Box<[(u32, u32)]>,
}

impl Headers {
    /// The headers of the types of `tree`, or `None` where the whole file
    /// has to be parsed to see them: a file with errors, whose blank text
    /// may be read another way, and a file of top-level statements, whose
    /// types are inside what the statements declare.
    pub(crate) fn of(tree: &SyntaxTree) -> Option<Self> {
        let root = tree.root();
        if tree.has_errors()
            || root
                .children()
                .any(|child| child.kind() == SyntaxKind::GlobalStatement)
        {
            return None;
        }
        let mut found = Kept {
            text: tree.source().text(),
            stretches: Vec::new(),
        };
        for child in root.children() {
            found.scope_member(&child);
        }
        Some(Self {
            kept: found.stretches.into_boxed_slice(),
        })
    }

    /// The tree of the headers of `source`, every node where the file's own
    /// tree has it.
    pub(crate) fn tree(&self, source: &SourceText, options: &ParseOptions) -> SyntaxTree {
        let text = source.text();
        let mut blank = String::with_capacity(text.len());
        let pad = |blank: &mut String, to: usize| {
            blank.extend(std::iter::repeat_n(' ', to - blank.len()));
        };
        for &(start, end) in &self.kept {
            let (start, end) = (start as usize, end as usize);
            pad(&mut blank, start);
            blank.push_str(&text[start..end]);
        }
        parse_with(SourceText::new(source.name(), blank), options)
    }
}

/// The stretches of a text gathered so far.
struct Kept<'t> {
    text: &'t str,
    stretches: Vec<(u32, u32)>,
}

impl Kept<'_> {
    fn token(&mut self, span: TextSpan) {
        if span.length() == 0 {
            return;
        }
        // Blanks between two kept tokens are kept with them; a comment or a
        // directive is not.
        if let Some((_, end)) = self.stretches.last_mut()
            && self.text[*end as usize..span.start() as usize]
                .bytes()
                .all(|byte| byte.is_ascii_whitespace())
        {
            *end = span.end();
            return;
        }
        self.stretches.push((span.start(), span.end()));
    }

    fn all(&mut self, node: &SyntaxNode) {
        for token in node.descendant_tokens() {
            self.token(token.span());
        }
    }

    /// A member of a file or a namespace.
    fn scope_member(&mut self, member: &SyntaxNode) {
        match member.kind() {
            SyntaxKind::UsingDirective | SyntaxKind::ExternAliasDirective => self.all(member),
            SyntaxKind::NamespaceDeclaration | SyntaxKind::FileScopedNamespaceDeclaration => {
                self.around_members(member);
            }
            _ => self.type_member(member),
        }
    }

    /// A member of a type: a type is kept, with or without a base list of
    /// its own, where it or one inside it has any.
    fn type_member(&mut self, member: &SyntaxNode) {
        if is_type(member) && has_bases(member) {
            self.around_members(member);
        }
    }

    /// Everything directly in a declaration but its members, and of its
    /// members what they keep.
    fn around_members(&mut self, declaration: &SyntaxNode) {
        let file_scoped = declaration.kind() == SyntaxKind::FileScopedNamespaceDeclaration;
        // A namespace without braces ends where its last member does, and a
        // declaration is known by where it is.
        let last = file_scoped
            .then(|| declaration.children().last())
            .flatten()
            .map(|member| member.span());
        let mut inside = file_scoped;
        for element in declaration.children_with_tokens() {
            match element {
                SyntaxElement::Token(token) => {
                    inside |= token.kind() == SyntaxKind::OpenBraceToken;
                    self.token(token.span());
                }
                SyntaxElement::Node(node) if last == Some(node.span()) && is_type(&node) => {
                    self.around_members(&node);
                }
                SyntaxElement::Node(node)
                    if inside && is_member(&node) && last != Some(node.span()) =>
                {
                    self.scope_member(&node);
                }
                SyntaxElement::Node(node) => self.all(&node),
            }
        }
    }
}

/// Whether a node inside the braces of a declaration is a member of it, and
/// not a part of its header: in a file-scoped namespace, which has no
/// braces, the name comes first.
fn is_member(node: &SyntaxNode) -> bool {
    !matches!(
        node.kind(),
        SyntaxKind::IdentifierName | SyntaxKind::QualifiedName | SyntaxKind::AliasQualifiedName
    )
}

fn is_type(node: &SyntaxNode) -> bool {
    matches!(
        node.kind(),
        SyntaxKind::ClassDeclaration
            | SyntaxKind::StructDeclaration
            | SyntaxKind::InterfaceDeclaration
            | SyntaxKind::RecordDeclaration
            | SyntaxKind::RecordStructDeclaration
            | SyntaxKind::UnionDeclaration
    )
}

fn has_bases(declaration: &SyntaxNode) -> bool {
    declaration
        .children()
        .any(|child| child.kind() == SyntaxKind::BaseList || is_type(&child) && has_bases(&child))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn headers(text: &str) -> String {
        let options = ParseOptions::with_symbols(["YES"]);
        let tree = parse_with(SourceText::new("File.cs", text), &options);
        assert!(!tree.has_errors(), "{:?}", tree.diagnostics());
        let kept = Headers::of(&tree).expect("kept");
        let small = kept.tree(tree.source(), &options);
        assert!(!small.has_errors(), "{:?}", small.diagnostics());
        // Every node of the small tree is one of the file's, and has what
        // is around it around it.
        for node in small.root().descendants() {
            let has_members = is_type(&node)
                || matches!(
                    node.kind(),
                    SyntaxKind::CompilationUnit
                        | SyntaxKind::NamespaceDeclaration
                        | SyntaxKind::FileScopedNamespaceDeclaration
                );
            if !has_members && !node.is_missing() {
                let own = tree.root().find_node(node.span()).expect("where it was");
                assert_eq!(own.text(), node.text());
            }
        }
        for list in small
            .root()
            .descendants()
            .filter(|node| node.kind() == SyntaxKind::BaseList)
        {
            let own = tree.root().find_node(list.span()).expect("a base list");
            let around = |node: &SyntaxNode| -> Vec<(SyntaxKind, TextSpan)> {
                node.ancestors()
                    .filter(|node| node.kind() != SyntaxKind::CompilationUnit)
                    .map(|node| (node.kind(), node.span()))
                    .collect()
            };
            assert_eq!(around(&own), around(&list));
        }
        small
            .root()
            .descendant_tokens()
            .map(|token| token.text().to_string())
            .collect::<Vec<_>>()
            .join(" ")
            .trim()
            .to_string()
    }

    #[test]
    fn members_are_left_out() {
        assert_eq!(
            headers(
                "using System;\nnamespace N { using M;\n [A(1)] class C<T> : B<T>, I where T : new() \
                 { int x = 1; void F() { if (x > 0) { } } class D : C<int> { string s = \"é{\"; } } }"
            ),
            "using System ; namespace N { using M ; [ A ( 1 ) ] class C < T > : B < T > , I \
             where T : new ( ) { class D : C < int > { } } }"
        );
    }

    #[test]
    fn a_type_without_bases_is_kept_only_around_one_with_them() {
        assert_eq!(headers("class A { int x; } struct S { class B { } }"), "");
        assert_eq!(
            headers("class A { int x; class B : A { } enum E : byte { X } delegate void D(); }"),
            "class A { class B : A { } }"
        );
    }

    #[test]
    fn a_header_reads_as_its_directives_left_it() {
        assert_eq!(
            headers(
                "namespace N;\n#if NO\nusing X;\n#endif\n/// <summary>{</summary>\n\
                 class A // {\n#if YES\n : B\n#else\n : C\n#endif\n{ }\nrecord R(int X) : S(X);"
            ),
            "namespace N ; class A : B { } record R ( int X ) : S ( X ) ;"
        );
    }

    #[test]
    fn a_namespace_without_braces_ends_where_it_did() {
        assert_eq!(
            headers("namespace N; class A : B { int x; } class C { } class D { int y; }"),
            "namespace N ; class A : B { } class D { }"
        );
        assert_eq!(
            headers("namespace N; class A : B { int x; } enum E { X }"),
            "namespace N ; class A : B { } enum E { X }"
        );
    }

    #[test]
    fn a_broken_file_and_one_of_statements_are_read_whole() {
        for text in ["class A : { ", "F(); class A : B { }"] {
            let tree = parse_with(SourceText::new("File.cs", text), &ParseOptions::default());
            assert!(Headers::of(&tree).is_none(), "{text}");
        }
    }
}
