//! Where a message about a piece of text is: Dafny reports an expression at its operator, a call at
//! its parenthesis, and a declaration at its name.

use bayleaf_core::{DafnyOptions, SourceMap, Span};
use bayleaf_syntax::{lex, parse};

/// The text from the token for `text` on, in a program that has `text` once.
fn reported<'a>(src: &'a str, text: &str) -> &'a str {
    let start = src.find(text).expect("the program has the text");
    let offset = |at: usize| u32::try_from(at).expect("offset");
    let opts = DafnyOptions::default();
    let id = SourceMap::new().add_file("test.dfy", false, src.to_owned());
    let (tokens, _) = lex(id, src, opts.unicode_char);
    let (program, diagnostics) = parse(&tokens, &opts);
    assert!(diagnostics.is_empty(), "{src}: {diagnostics:?}");
    let span = Span::new(id, offset(start), offset(start + text.len()));
    let token = program.reported_tokens.get(span);
    src.get(token.start as usize..token.end as usize)
        .expect("a token of the program")
}

#[test]
fn allocation_reports_the_new_keyword() {
    for text in ["new C()", "new C.Named(1)", "new int[2]", "new array<int>"] {
        let src = format!("method M() {{ var v := {text}; }}");
        assert_eq!(reported(&src, text), "new", "{text}");
    }
}

#[test]
fn frames_and_invariants_report_their_delimiter() {
    let src = "method M() reads {}, (this) { while true invariant (false) { } }";
    for (expr, token) in [("{}", "{"), ("(this)", "("), ("(false)", "(")] {
        assert_eq!(reported(src, expr), token, "{expr}");
    }
}

#[test]
fn expressions_are_at_their_operator() {
    for (expr, token) in [
        ("1 + 2 * x", "+"),
        ("1 - 2 - x", "-"),
        ("p ==> q ==> r", "==>"),
        ("p && q && r", "&&"),
        ("x < y <= z", "<"),
        ("x as nat", "as"),
        ("f(x, 3)", "("),
        ("a.b.c", "c"),
        ("a.b.c(x)", "("),
        ("s[3]", "["),
        ("s[1..3]", "["),
        ("s[1 := 3]", "["),
        ("if p then 1 else 2 + 3", "if p then 1 else 2 + 3"),
        ("-x", "-"),
        ("-(x + 1)", "-"),
        ("!p", "!"),
        ("[1, 2]", "[1, 2]"),
        ("d.(a := 3)", "("),
    ] {
        let src = format!("method M() {{ var v := {expr}; }}");
        assert_eq!(reported(&src, expr), token, "{expr}");
    }
}

#[test]
fn parentheses_keep_the_token_and_the_ones_before_them() {
    let src = "method M() { var v := x / y; var w := (a + b); var u := ((c)) * d; }";
    assert_eq!(reported(src, "x / y"), "/");
    assert_eq!(reported(src, "a + b"), "+");
    assert_eq!(reported(src, "((c)) * d"), "*");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn declarations_are_at_their_name() {
    for (declaration, name) in [
        ("method {:axiom} Foo(x: int)", "Foo"),
        ("predicate Foo(x: int) { true }", "Foo"),
        ("datatype Foo = Bar", "Foo"),
        ("trait Foo { }", "Foo"),
        ("class Foo { }", "Foo"),
        ("newtype Foo = int", "Foo"),
        ("const Foo: int", "Foo"),
        ("module A.Foo { }", "Foo"),
    ] {
        assert_eq!(reported(declaration, declaration), name, "{declaration}");
    }
}
