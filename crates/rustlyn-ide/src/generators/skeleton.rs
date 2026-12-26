//! What a file declares, without the bodies: all that most generators read.
//!
//! A generator that asks for declarations gives the same output for a file
//! whatever is inside its methods. So it is shown each file without that:
//! the text with every block emptied, which is a fraction of it, parsed
//! into a tree of the same shape. The skeletons of a whole project are small
//! enough to keep, and after an edit only the edited files' are made again —
//! and where none of them differs, neither does anything generated.

use rustlyn_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken, SyntaxTree};

/// The skeleton of a file: its text without what is inside blocks and after
/// `=>` in members, without comments, and without directives, which have
/// done their work in `tree`. A file with errors is all there: where it is
/// broken, so might be the braces.
pub(crate) fn of(tree: &SyntaxTree) -> String {
    let source = tree.source().text();
    if tree.has_errors() {
        return source.to_owned();
    }
    let mut out = Out {
        text: String::with_capacity(source.len() / 3),
    };
    out.node(&tree.root());
    out.text
}

struct Out {
    text: String,
}

impl Out {
    fn node(&mut self, node: &SyntaxNode) {
        for element in node.children_with_tokens() {
            match element {
                SyntaxElement::Token(token) => self.token(&token),
                SyntaxElement::Node(child) => match child.kind() {
                    SyntaxKind::Block => self.text.push_str("{}"),
                    SyntaxKind::ArrowExpressionClause => self.text.push_str("=>0"),
                    _ => self.node(&child),
                },
            }
        }
    }

    fn token(&mut self, token: &SyntaxToken) {
        for trivia in token.leading_trivia() {
            self.trivia(trivia.kind());
        }
        self.text.push_str(token.text());
        for trivia in token.trailing_trivia() {
            self.trivia(trivia.kind());
        }
    }

    /// One space for a run of blanks or a comment, one line break for a run
    /// with a line break in it.
    fn trivia(&mut self, kind: SyntaxKind) {
        let last = self.text.as_bytes().last().copied();
        if kind == SyntaxKind::EndOfLineTrivia {
            if last == Some(b' ') {
                self.text.pop();
            }
            if !self.text.is_empty() && !self.text.ends_with('\n') {
                self.text.push('\n');
            }
        } else if !matches!(last, None | Some(b' ' | b'\n')) {
            self.text.push(' ');
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustlyn_syntax::{ParseOptions, parse, parse_with};
    use rustlyn_text::SourceText;

    fn kinds(node: &SyntaxNode, out: &mut Vec<(SyntaxKind, String)>) {
        for element in node.children_with_tokens() {
            match element {
                SyntaxElement::Token(token) => {
                    out.push((token.kind(), token.text().to_string()));
                }
                SyntaxElement::Node(child) if child.kind() == SyntaxKind::Block => {
                    out.push((SyntaxKind::Block, String::new()));
                }
                SyntaxElement::Node(child) if child.kind() == SyntaxKind::ArrowExpressionClause => {
                    out.push((SyntaxKind::ArrowExpressionClause, String::new()));
                }
                SyntaxElement::Node(child) => {
                    out.push((child.kind(), String::new()));
                    kinds(&child, out);
                }
            }
        }
    }

    #[test]
    fn a_skeleton_has_the_shape_of_the_file_without_bodies() {
        let text = "using System; // why\n\
            #if FAST\nusing Fast;\n#else\nusing Slow;\n#endif\n\
            namespace A.B\n{\n    /// <summary>Doc</summary>\n    [Loop(LoopType.X /* here */, 3)]\n    \
            public sealed partial class C<T> : Base<T, int>, I where T : new()\n    {\n        \
            const string K = \"a // b\"; int _a = 1, _b;\n        \
            Func<int, int> _f = x => { return x + 1; };\n        \
            public int P { get => _a; set { _a = value; } }\n        \
            public int Q => _a + _b;\n\
            #if FAST\n        void F(int x)\n        {\n#else\n        void F()\n        {\n#endif\n            \
            if (true) { G(); }\n        }\n        C() : base(1) { }\n        ~C() { }\n    }\n    \
            enum E { [M(\"x\")] A = 1, B }\n    delegate void D(ref int x);\n}\n";
        for options in [
            ParseOptions::default(),
            ParseOptions::with_symbols(["FAST"]),
        ] {
            let tree = parse_with(SourceText::new("A.cs", text), &options);
            assert!(!tree.has_errors(), "{:?}", tree.diagnostics());
            let skeleton = of(&tree);
            let again = parse(SourceText::new("A.cs", skeleton.as_str()));
            assert!(!again.has_errors(), "{skeleton}");
            let (mut one, mut other) = (Vec::new(), Vec::new());
            kinds(&tree.root(), &mut one);
            kinds(&again.root(), &mut other);
            assert_eq!(one, other, "{skeleton}");
            assert!(!skeleton.contains("return") && !skeleton.contains('#'));
        }
    }

    #[test]
    fn only_what_is_outside_bodies_changes_it() {
        let of_text = |text: &str| of(&parse(SourceText::new("A.cs", text)));
        let text = "class A { void F() { G(1); } int X => 1; int _y; }";
        let body = "class A { void F() { G(2); void H() { } } int X => 2 + 3;   int _y; /* y */ }";
        let field = "class A { void F() { G(1); } int X => 1; long _y; }";
        assert_eq!(of_text(text), of_text(body));
        assert_ne!(of_text(text), of_text(field));
    }
}
