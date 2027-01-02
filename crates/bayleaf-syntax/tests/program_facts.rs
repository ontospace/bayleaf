//! The facts that tools get about a program: they come from the syntax tree, not from its text.
#![allow(clippy::literal_string_with_formatting_args)]

use bayleaf_core::{JsonVal, parse_json};
use bayleaf_syntax::program_facts;

fn facts(source: &str) -> JsonVal {
    let json = program_facts(source, "test.dfy", true);
    parse_json(&json).unwrap_or_else(|error| panic!("{error}: {json}"))
}

fn valid(source: &str) -> JsonVal {
    let facts = facts(source);
    assert_eq!(
        at(&facts, "ok").as_bool(),
        Some(true),
        "{source}: {facts:?}"
    );
    facts
}

/// The value at a path such as `members.0.name`.
fn at<'a>(value: &'a JsonVal, path: &str) -> &'a JsonVal {
    path.split('.').fold(value, |value, key| {
        let item = key.parse::<usize>().map_or_else(
            |_| value.get(key),
            |index| value.as_array().and_then(|items| items.get(index)),
        );
        item.unwrap_or_else(|| panic!("no {key} of {path} in {value:?}"))
    })
}

fn text<'a>(value: &'a JsonVal, path: &str) -> &'a str {
    at(value, path)
        .as_str()
        .unwrap_or_else(|| panic!("{path} is no text in {value:?}"))
}

fn texts<'a>(value: &'a JsonVal, list: &str, path: &str) -> Vec<&'a str> {
    let items = at(value, list).as_array().expect("a list");
    items.iter().map(|item| text(item, path)).collect()
}

#[test]
fn comments_and_strings_are_not_statements() {
    let facts = valid(
        "method M() {
           // assume false;
           /* lemma {:axiom} L() /* assume false; */ assume false; */
           print \"assume false; {:axiom}\", @\"assume \"\"false\"\"\";
           var c := '\"'; assert c == '\"'; // '
         }",
    );
    assert_eq!(texts(&facts, "members", "name"), ["M"]);
    assert_eq!(texts(&facts, "statements", "kind"), ["assert"]);
    assert_eq!(texts(&facts, "attributes", "name"), [""; 0]);
}

#[test]
fn bodyless_axioms_and_their_attributes() {
    let facts = valid(
        "module A.B { class C { constructor() {} lemma {:axiom} L(s: set<int>)
             requires s == {} ensures |s| == 0
           function {:extern \"f\"} F(): (r: int) ensures r > 0
           method {:verify false} N() {} } }
         @Axiom lemma At()",
    );
    assert_eq!(
        texts(&facts, "members", "name"),
        ["A.B.C._ctor", "A.B.C.L", "A.B.C.F", "A.B.C.N", "At"]
    );
    assert_eq!(
        texts(&facts, "members", "kind"),
        ["constructor", "lemma", "function", "method", "lemma"]
    );
    let bodies: Vec<_> = (0..5)
        .map(|i| at(&facts, &format!("members.{i}.has_body")).as_bool())
        .collect();
    assert_eq!(
        bodies,
        [true, false, false, true, false].map(Some),
        "the braces of `s == {{}}` are no body"
    );
    assert_eq!(text(&facts, "members.1.attributes.0.name"), "axiom");
    assert_eq!(text(&facts, "members.1.requires.0.text"), "s == { }");
    assert_eq!(text(&facts, "members.1.ensures.0.text"), "| s | == 0");
    assert_eq!(text(&facts, "members.2.attributes.0.args.0.text"), "\"f\"");
    assert_eq!(text(&facts, "members.3.attributes.0.name"), "verify");
    assert_eq!(
        at(&facts, "members.3.attributes.0.args.0.literal").as_bool(),
        Some(false)
    );
    assert_eq!(text(&facts, "members.4.attributes.0.name"), "Axiom");
    assert_eq!(
        at(&facts, "members.4.attributes.0.at").as_bool(),
        Some(true)
    );
}

#[test]
fn statements_in_nested_places() {
    let facts = valid(
        "method M(n: int) {
  if n > 0 { while true { { assume false; } } }
  var x :| assume x > n;
  x :| assume x < n;
  forall i | i > 0 ensures i != 0 { assert i > 0 by { assume (!true); } }
  calc { 1; { expect n == n, \"assume\"; } 1; }
}
function F(): int { assume {:axiom} 1 > 2; 3 }
const c := (assert true; 4)
type T = x: int | (assume x > 1; true) witness *",
    );
    assert_eq!(
        texts(&facts, "statements", "kind"),
        [
            "assume", "assume", "assume", "assert", "assume", "expect", "assume", "assert",
            "assume"
        ]
    );
    assert_eq!(
        texts(&facts, "statements", "expression.text"),
        [
            "false", "x > n", "x < n", "i > 0", "(!true)", "n == n", "1 > 2", "true", "x > 1"
        ]
    );
    assert_eq!(
        texts(&facts, "statements", "member"),
        ["M", "M", "M", "M", "M", "M", "F", "c", "T"]
    );
    let literals: Vec<_> = (0..9)
        .map(|i| at(&facts, &format!("statements.{i}.expression.literal")).as_bool())
        .collect();
    let (yes, no) = (Some(true), Some(false));
    assert_eq!(literals, [no, None, None, None, no, None, None, yes, None]);
    let span = at(&facts, "statements.0.span");
    assert_eq!(text(span, "file"), "test.dfy");
    let position = ["line", "column", "end_line", "end_column"].map(|key| at(span, key).as_u64());
    assert_eq!(position, [2, 29, 2, 42].map(Some));
    assert_eq!(texts(&facts, "attributes", "name"), ["axiom"]);
    assert_eq!(texts(&facts, "blocks", "kind"), ["forall"]);
    assert_eq!(text(&facts, "blocks.0.ensures.0.text"), "i != 0");
}

#[test]
fn specifications_and_expression_trees() {
    let facts = valid(
        "lemma L(x: int, y: int)
           requires false
           requires x<0x1F&&!(y  ==  -1) // comment
           ensures 0 <= x < y || f(x, 1)[2].g == 1.5
           decreases x, y
         {}
         method M() decreases * {
           while * invariant true invariant 1 > 0 decreases * {}
           for i := 0 to 3 invariant i <= 3
         }",
    );
    assert_eq!(
        at(&facts, "members.0.requires.0.literal").as_bool(),
        Some(false)
    );
    let both = at(&facts, "members.0.requires.1");
    assert_eq!(text(both, "text"), "x < 0x1F && !(y == - 1)");
    assert_eq!(text(both, "tree.op"), "&&");
    assert_eq!(text(both, "tree.left.right.value"), "0x1F");
    assert_eq!(text(both, "tree.right.kind"), "not");
    assert_eq!(text(both, "tree.right.operand.op"), "==");
    assert_eq!(text(both, "tree.right.operand.right.kind"), "neg");
    let either = at(&facts, "members.0.ensures.0.tree");
    assert_eq!(text(either, "left.kind"), "chain");
    assert_eq!(text(either, "left.rest.1.operand.text"), "y");
    assert_eq!(text(either, "right.left.text"), "f(x, 1)[2].g");
    assert_eq!(text(either, "right.right.value"), "1.5");
    assert_eq!(texts(&facts, "members.0.decreases", "text"), ["x", "y"]);
    assert_eq!(texts(&facts, "members.1.decreases", "text"), ["*"]);
    assert_eq!(
        texts(&facts, "loops.0.invariants", "text"),
        ["true", "1 > 0"]
    );
    assert_eq!(at(&facts, "loops.0.has_body").as_bool(), Some(true));
    assert_eq!(at(&facts, "loops.1.has_body").as_bool(), Some(false));
}

#[test]
fn attributes_without_an_effect_are_facts_too() {
    let facts = valid(
        "method A() {} module N { method M(b: bool) { if {:axiom} b { return {:x}; } A() {:y}; } }",
    );
    assert_eq!(texts(&facts, "attributes", "name"), ["axiom", "x", "y"]);
    assert_eq!(texts(&facts, "attributes", "member"), ["N.M"; 3]);
}

#[test]
fn sources_with_errors_have_no_facts() {
    for source in [
        "method Broken( { }",
        "lemma L() { assume false; } lemma",
        "lemma L() { assert s == \"open; }",
    ] {
        let facts = facts(source);
        assert_eq!(at(&facts, "ok").as_bool(), Some(false), "{source}");
        assert_eq!(text(&facts, "diagnostics.0.severity"), "error");
        for key in ["members", "statements", "loops", "blocks", "attributes"] {
            assert_eq!(facts.get(key), None, "{source}");
        }
    }
}

#[test]
fn character_mode_selects_the_escapes() {
    let source = "const c := \"\\uD83D\"";
    let ok = |unicode_char| {
        let json = program_facts(source, "test.dfy", unicode_char);
        at(&parse_json(&json).expect("JSON"), "ok").as_bool()
    };
    assert_eq!(ok(false), Some(true));
    assert_eq!(ok(true), Some(false));
}
