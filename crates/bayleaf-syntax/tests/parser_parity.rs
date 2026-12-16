#![allow(clippy::literal_string_with_formatting_args)]

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_syntax::{lex, parse};

fn parse_ok(src: &str) {
    parse_ok_with_opts(src, &DafnyOptions::default());
}

fn parse_ok_with_opts(src: &str, opts: &DafnyOptions) {
    let mut sm = SourceMap::new();
    let id = sm.add_file("test.dfy", false, src.to_owned());
    let (toks, lex_diags) = lex(id, src, opts.unicode_char);
    assert_eq!(lex_diags, [] as [bayleaf_core::Diagnostic; 0]);
    let (_prog, parse_diags) = parse(id, &toks, opts);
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
