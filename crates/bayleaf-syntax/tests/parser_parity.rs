#![allow(clippy::literal_string_with_formatting_args)]

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_syntax::{lex, parse};

fn parse_ok(src: &str) {
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let id = sm.add_file("test.dfy", false, src.to_owned());
    let (toks, lex_diags) = lex(id, src, opts.unicode_char);
    assert_eq!(lex_diags, [] as [bayleaf_core::Diagnostic; 0]);
    let (_prog, parse_diags) = parse(&toks, &opts);
    assert_eq!(parse_diags, [] as [bayleaf_core::Diagnostic; 0]);
}

#[test]
fn parses_nested_generics_and_shift_right() {
    parse_ok("datatype Opt<T> = None | Some(v: T) datatype X = X(a: Opt<seq<string>>, b: int)");
    parse_ok("method M() { var x: seq<seq<seq<int>>> := []; }");
}

#[test]
fn parses_cardinality_minus_without_turnstile_conflict() {
    parse_ok("function F(s: string): int requires |s| > 0 { s[|s|-1] as int }");
}

#[test]
fn parses_post_keyword_attributes_and_print_attr() {
    parse_ok("function {:axiom} StringSplit(s: string, d: string): seq<string>");
    parse_ok("method {:print} DebugPrint(s: string) {}");
    parse_ok("@AssumeCrossModuleTermination trait T {}");
}

#[test]
fn parses_contextual_identifiers_and_numeric_ctor() {
    parse_ok("method M(older: int) { var least := older; }");
    parse_ok("datatype SourceDocument = 1_0(file: string, text: string)");
    parse_ok("function F(): (int, int) -> int { (a, b) => a + b }");
}

#[test]
fn parses_stdlib_idioms() {
    parse_ok(
        r"
        opaque function ?<R>(x: R): R { x }
        datatype Res<T, E> = Ok(v: T) | Err(e: E)
        function F(x: Res<(int, int), string>, flag: bool := true): Res<int, string>
        {
          hide *;
          reveal ?;
          var (a, b) :- x;
          :- (if flag then Ok(()) else Err([]));
          Ok(a + b)
        }
        method C(c: char) {
          assume {:axiom} c as int as bv24 < 1114112 as bv24;
        }
        class Box<T> {
          ghost var repr: set<object>
          constructor (v: T)
            reads `repr
          {
            new;
          }
        }
        ",
    );
}

#[test]
fn parses_unbraced_if_case_and_spec_lambdas() {
    parse_ok(
        r"
        lemma L(x: int, y: int) {
          var z: int;
          if
          case x <= y => z := x;
          case y <= x => z := y;
        }
        function M(s: seq<int>, obj: int): seq<int> {
          var f := (d: int) requires d < obj => d + 1;
          var g := c requires c < obj => c + 1;
          s
        }
        ",
    );
}

#[test]
fn parses_while_case_hide_assign_such_that_and_options_scope() {
    let mut sm = SourceMap::new();
    let src = r#"
method W(x: int) {
  while { case x > 0 => break; }
  var y: int;
  y :| assume y > 0;
  hide *;
}
module {:options "/functionSyntax:3"} Old {
  function method OldFn(x: int): int { x }
}
function NewDefault(x: int): int { x } by method { return x; }
"#;
    let id = sm.add_file("case.dfy", false, src.to_owned());
    let opts = DafnyOptions::default();
    let (toks, lex_diags) = lex(id, src, opts.unicode_char);
    assert!(lex_diags.is_empty(), "lex={lex_diags:?}");
    let (prog, parse_diags) = parse(&toks, &opts);
    assert!(parse_diags.is_empty(), "parse={parse_diags:?}");
    assert!(matches!(
        &prog.decls[0],
        bayleaf_syntax::TopDecl::Method(m)
            if matches!(
                m.body.as_ref().and_then(|b| b.stmts.first()),
                Some(bayleaf_syntax::Stmt::While { .. })
            )
                && matches!(
                    m.body.as_ref().and_then(|b| b.stmts.get(2)),
                    Some(bayleaf_syntax::Stmt::AssignSuchThat { has_assume: true, .. })
                )
                && matches!(
                    m.body.as_ref().and_then(|b| b.stmts.get(3)),
                    Some(bayleaf_syntax::Stmt::Hide { .. })
                )
    ));

    // The options apply only to the module that has them.
    let outside = format!("{src}function method Outside(x: int): int {{ x }}\n");
    let id = sm.add_file("outside.dfy", false, outside.clone());
    let (toks, _) = lex(id, &outside, opts.unicode_char);
    let (_, parse_diags) = parse(&toks, &opts);
    let [diag] = parse_diags.as_slice() else {
        panic!("one error expected: {parse_diags:?}");
    };
    assert_eq!(
        diag.message,
        "the phrase 'function method' is not allowed when using --function-syntax:4; to declare a compiled function, use just 'function'"
    );
}

#[test]
fn rejects_mixed_logical_ops_and_handles_utf8_escape_and_shift_right() {
    let mut sm = SourceMap::new();
    let bad_logic = "predicate P(a: bool, b: bool, c: bool) { a || b && c }";
    let id = sm.add_file("logic.dfy", false, bad_logic.to_owned());
    let opts = DafnyOptions::default();
    let (toks, _) = lex(id, bad_logic, opts.unicode_char);
    let (_, parse_diags) = parse(&toks, &opts);
    assert!(
        parse_diags
            .iter()
            .any(|d| d.message.contains("Ambiguous use of && and ||")),
        "expected mixed logical error, got {parse_diags:?}"
    );

    let bad_esc = r#"const s := "\😀";"#;
    let id2 = sm.add_file("esc.dfy", false, bad_esc.to_owned());
    // Dafny's scanner has no message for this; the parser reports the unknown token.
    let (toks, lex_diags) = lex(id2, bad_esc, true);
    assert!(lex_diags.is_empty(), "lex_diags={lex_diags:?}");
    let (_, parse_diags) = parse(&toks, &opts);
    let [diag] = parse_diags.as_slice() else {
        panic!("one error expected: {parse_diags:?}");
    };
    assert_eq!(diag.message, "invalid UnaryExpression");
    assert_eq!(diag.span.start, 11);
}
