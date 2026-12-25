//! Resolver verdicts that need the ghost context, compared with Dafny 4.11.0.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

const PRELUDE: &str = "
codatatype Co = Co(n: int, tail: Co)
datatype NoEq = NoEq(ghost u: int)
type Ghostly = x: int | x > 5 ghost witness 6
type Unknown(00)
class C {}
lemma L() returns (r: int) {}
function Eq<T(==)>(): int { 1 }
function Init<T(0)>(): int { 1 }
";

fn is_accepted(decl: &str) -> bool {
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let src = format!("{PRELUDE}{decl}\n");
    let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{decl}");
    resolve_units(&loaded.units, &opts).is_ok()
}

#[test]
fn guard_is_ghost_only_if_the_compiler_erases_what_it_controls() {
    for (body, expected) in [
        ("ghost var g := 0; if x == y { g := 1; }", true),
        ("if x == y { var r := L(); }", true),
        (
            "if x == y { ghost var g := 1; } else { assert true; }",
            true,
        ),
        ("var n := 0; if x == y { n := 1; }", false),
        ("if x == y { var n := 1; }", false),
        ("while true decreases * { if x == y { break; } }", false),
        ("if x == y { while true decreases * { } }", false),
        ("if x == y { while true decreases 0 }", false),
        ("if x == y { for i := 0 to 3 }", false),
    ] {
        let method = format!("method M(x: Co, y: Co) decreases * {{ {body} }}");
        assert_eq!(is_accepted(&method), expected, "{body}");
    }
}

#[test]
fn type_arguments_need_less_in_ghost_code() {
    for (call, in_compiled, in_ghost) in [
        ("Eq<NoEq>()", false, true),
        ("Eq<Co>()", false, true),
        ("Init<Ghostly>()", false, true),
        ("Init<(ghost Unknown, int)>()", true, true),
        ("Init<C>()", false, false),
    ] {
        let compiled = format!("method M() {{ var w := {call}; }}");
        assert_eq!(is_accepted(&compiled), in_compiled, "{compiled}");
        let ghost = format!("method M() {{ ghost var w := {call}; }}");
        assert_eq!(is_accepted(&ghost), in_ghost, "{ghost}");
    }
}

#[test]
fn const_without_a_value_needs_a_default() {
    assert!(!is_accepted("ghost const c: C"));
    assert!(is_accepted("ghost const c: Ghostly"));
    assert!(!is_accepted("const c: Ghostly"));
    assert!(is_accepted("const a: array<int>"));
}

#[test]
fn a_hidden_type_has_only_its_declared_characteristics() {
    let uses = "method NoRef<T(!new)>() {} method M() { NoRef<A.H>(); }";
    for (decl, expected) in [
        ("type H(!new) = int", true),
        ("type H = int", false),
        ("type H(!new) = x: int | x > 0 witness 1", true),
        ("type H(!new)", true),
        ("type H", false),
    ] {
        let modules =
            format!("module A {{ export provides H {decl} }} module B {{ import A {uses} }}");
        assert_eq!(is_accepted(&modules), expected, "{decl}");
    }
    // The default module cannot be imported, so no other code gives this type a reference.
    assert!(is_accepted(
        "type H method NoRef<T(!new)>() {} method M() { NoRef<H>(); }"
    ));
}

#[test]
fn elements_of_collections_support_equality_in_all_declarations() {
    for (ty, expected) in [
        ("set<int -> int>", false),
        ("iset<int -> int>", false),
        ("imap<int -> int, int>", false),
        ("set<iset<int>>", true),
        ("map<imap<int, bool>, int>", true),
    ] {
        for decl in [
            format!("datatype D = D(x: {ty})"),
            format!("class D {{ var x: {ty} }}"),
            format!("type D = {ty}"),
            format!("method D(x: {ty}) {{ }}"),
        ] {
            assert_eq!(is_accepted(&decl), expected, "{decl}");
        }
        assert!(is_accepted(&format!("class D {{ ghost var x: {ty} }}")));
    }
}
