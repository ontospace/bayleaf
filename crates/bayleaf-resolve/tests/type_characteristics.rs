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
    let opts = DafnyOptions {
        type_system_refresh: false,
        general_newtypes: false,
        general_traits: bayleaf_core::GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };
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

fn errors_of(program: &str) -> Vec<String> {
    errors_with(
        program,
        &DafnyOptions {
            type_system_refresh: false,
            general_newtypes: false,
            general_traits: bayleaf_core::GeneralTraits::Legacy,
            ..DafnyOptions::default()
        },
    )
}

fn errors_with(program: &str, opts: &DafnyOptions) -> Vec<String> {
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(program.to_owned()), opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{program}");
    match resolve_units(&loaded.units, opts) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

#[test]
fn class_needs_a_constructor_for_fields_without_a_known_value() {
    let decls = "
        trait U extends object { var q: K }
        trait V<X> extends object { const v: X }
        class K { }
        type Positive = x: int | x > 0 witness *
        datatype E = E(k: K) ";
    for (class, field) in [
        ("class A extends U { }", Some("'q' of type 'K'")),
        ("class A extends U { var r: K }", Some("'r' of type 'K'")),
        ("class A extends V<K> { }", Some("'v' of type 'K'")),
        ("class A extends V<int> { }", None),
        (
            "trait W<Y> extends V<Y> { } class A extends W<K> { }",
            Some("'v' of type 'K'"),
        ),
        (
            "trait W<Y> extends V<Y> { } class A extends W<int> { }",
            None,
        ),
        (
            "class A { var a: int var b: K const c: K }",
            Some("'b' of type 'K'"),
        ),
        ("class A { ghost const g: K }", Some("'g' of type 'K'")),
        (
            "class A { var x: Positive }",
            Some("'x' of type 'Positive'"),
        ),
        ("class A<X> { ghost var x: X }", Some("'x' of type 'X'")),
        ("class A<X(00)> { ghost var x: X }", None),
        ("class A { var d: E }", Some("'d' of type 'E'")),
        (
            "class A { var k: K? var f: int --> K var a: array<K> }",
            None,
        ),
        ("class A { const c: int := 3 }", None),
        (
            "class A { var k: K constructor Init() { k := new K; } }",
            None,
        ),
    ] {
        let errors = errors_of(&format!("{decls}{class}"));
        let expected: Vec<String> = field
            .map(|field| {
                format!(
                    "class 'A' with fields without known initializers, like {field}, must declare a constructor"
                )
            })
            .into_iter()
            .collect();
        assert_eq!(errors, expected, "{class}");
    }
}

#[test]
fn frames_denote_references() {
    let decls = "
        class K { var n: int var s: set<int> }
        type Sub = k: K? | true
        type Op
        trait Tr extends object { }
        function F(k: K): set<object> { {k} } ";
    let modifies = "a modifies-clause expression";
    let reads = "a reads-clause expression";
    let unchanged = "an unchanged expression";
    let fresh = "the argument of a fresh expression";
    for (decl, expected) in [
        ("method M(k: K) modifies 3 { }", vec![(modifies, "int")]),
        (
            "method M(k: K) modifies F { }",
            vec![(modifies, "K -> set<object>")],
        ),
        (
            "method M(k: K) modifies F(k), k, {k}, k`n, {}, [k] { }",
            vec![],
        ),
        (
            "method M(k: K) modifies k.n, k.s { }",
            vec![(modifies, "int"), (modifies, "set<int>")],
        ),
        (
            "method M<X>(x: X, o: Op) modifies x, o { }",
            vec![(modifies, "X"), (modifies, "Op")],
        ),
        (
            "method M(s: Sub, t: Tr, a: array<int>, m: multiset<K>) modifies s, t, a, m { }",
            vec![],
        ),
        (
            "method M(x: int) modifies match x { case 0 => {} case _ => {} } { }",
            vec![],
        ),
        (
            "method M(x: int) modifies if x == 0 then {} else {3} { }",
            vec![(modifies, "set<int>")],
        ),
        (
            "method M(z: seq<seq<K>>) modifies z { }",
            vec![(modifies, "seq<seq<K>>")],
        ),
        (
            "method M(k: K) { while true modifies 3 { } }",
            vec![(modifies, "int")],
        ),
        ("function G(k: K): int reads 3 { 0 }", vec![(reads, "int")]),
        (
            "function G(k: K, f: int -> set<K>): int reads f, k { 0 }",
            vec![],
        ),
        (
            "function G(f: int -> K): int reads f { 0 }",
            vec![(reads, "int -> K")],
        ),
        ("const c := (k: K) reads k.n => 3", vec![(reads, "int")]),
        (
            "twostate lemma L(k: K) ensures unchanged(3) { }",
            vec![(unchanged, "int")],
        ),
        ("method M(k: K) { assert !fresh(3); }", vec![(fresh, "int")]),
        (
            "method M(k: K, s: seq<K>, i: iset<K>) { ghost var b := fresh(k) || fresh(s) || fresh(i); }",
            vec![],
        ),
        (
            "iterator I(k: K) yields (y: int) reads 3 { }",
            vec![(reads, "int")],
        ),
        (
            "iterator I(k: K) yields (y: int) modifies 3 { }",
            vec![(modifies, "int")],
        ),
        (
            "iterator I(k: K) yields (y: int) reads k, {k} modifies k { }",
            vec![],
        ),
    ] {
        let errors = errors_of(&format!("{decls}{decl}"));
        assert_eq!(errors.len(), expected.len(), "{decl}: {errors:?}");
        for (error, (start, found)) in errors.iter().zip(expected) {
            assert!(
                error.starts_with(start) && error.ends_with(&format!("(instead got {found})")),
                "{decl}: {error}"
            );
        }
    }
}

#[test]
fn constants_without_a_known_value_need_one() {
    let non_ghost = "(which does not have a default compiled value) must give a defining value";
    let ghost = "(which may be empty) must give a defining value";
    for (decl, expected) in [
        (
            "const a: K",
            vec![("static non-ghost const field 'a'", non_ghost)],
        ),
        (
            "ghost const a: K",
            vec![("static ghost const field 'a'", ghost)],
        ),
        (
            "trait T { static const a: K const b: K }",
            vec![("static non-ghost const field 'a'", non_ghost)],
        ),
        (
            "datatype D = D { const a: K ghost const b: K }",
            vec![
                ("non-ghost const field 'a'", non_ghost),
                ("ghost const field 'b'", ghost),
            ],
        ),
        ("const a: K?", vec![]),
    ] {
        let expected: Vec<String> = expected
            .into_iter()
            .map(|(start, end)| format!("{start} of type 'K' {end}"))
            .collect();
        assert_eq!(
            errors_of(&format!("class K {{ }} {decl}")),
            expected,
            "{decl}"
        );
    }
}

#[test]
fn earlier_errors_hide_the_missing_values_of_constants() {
    let decls = "class K { } const c: K datatype D<X(0)> = D(x: X) ";
    for (decl, expected) in [
        (
            "method M(ghost g: int) { var x := g; }",
            "static non-ghost const field 'c'",
        ),
        (
            "method M(d: D<K>) { }",
            "type parameter (X) passed to type D",
        ),
        ("method M() modifies 3 { }", "a modifies-clause expression"),
        (
            "method M() { while true { break L; } }",
            "break label is undefined",
        ),
        (
            "method M() { print forall x: int :: x == 3; }",
            "quantifiers in non-ghost contexts must be compilable",
        ),
        (
            "method M(b: bool) { var x := b as int; }",
            "type conversion to an int-based type",
        ),
    ] {
        let errors = errors_of(&format!("{decls}{decl}"));
        assert_eq!(errors.len(), 1, "{decl}: {errors:?}");
        assert!(errors[0].starts_with(expected), "{decl}: {errors:?}");
    }
}

#[test]
fn a_frame_cannot_name_a_constant() {
    let decls = "trait T extends object { const k: int } class B extends T { } ";
    for (decl, constant) in [
        ("function F(x: B): int reads x`k { 0 }", "k"),
        ("function F(x: set<T>): int reads x`k { 0 }", "k"),
        (
            "class A { const c := 3 function F(): int reads `c { 0 } }",
            "c",
        ),
        ("twostate predicate P(x: T) reads x { unchanged(x`k) }", "k"),
    ] {
        assert_eq!(
            errors_of(&format!("{decls}{decl}")),
            [format!(
                "expression is not allowed to refer to constant field {constant}"
            )],
            "{decl}"
        );
    }
}

#[test]
fn the_frame_of_an_iterator_is_a_set() {
    let decls = "class A { var f: int } ";
    for (frame, expected) in [
        ("reads s", ""),
        ("modifies s, {}, []", ""),
        ("reads q", "type of right argument to + (seq<A>)"),
        ("modifies q", "type of right argument to + (seq<A>)"),
        (
            "modifies multiset(s)",
            "type of right argument to + (multiset<A>)",
        ),
        ("reads a`f", "sorry, a reads clause for an iterator"),
        ("modifies a`f", "sorry, a modifies clause for an iterator"),
    ] {
        let params = "s: set<A>, q: seq<A>, a: A";
        let errors = errors_of(&format!("{decls}iterator I({params}) {frame} {{ }}"));
        assert_eq!(
            errors.len(),
            usize::from(!expected.is_empty()),
            "{frame}: {errors:?}"
        );
        assert!(
            errors.iter().all(|e| e.starts_with(expected)),
            "{frame}: {errors:?}"
        );
    }
}

#[test]
fn a_module_is_not_checked_if_it_depends_on_a_module_with_errors() {
    let bad = "module Bad { class A { constructor () {} } const z: int := true }";
    let class = "class C { constructor () {} } class K { var c: C }";
    for (module, count) in [
        (format!("module M {{ {class} }}"), 2),
        (format!("module M {{ import Bad {class} }}"), 1),
        (
            format!("module N {{ import Bad }} module M {{ import opened N {class} }}"),
            1,
        ),
        // The copy of the wrong constant has the error too.
        (format!("module M refines Bad {{ {class} }}"), 2),
    ] {
        let errors = errors_of(&format!("{bad} {module}"));
        assert_eq!(errors.len(), count, "{module}: {errors:?}");
    }
}

#[test]
fn the_index_of_a_sequence_or_array_is_an_integer() {
    let decls = "newtype N = int ";
    for (index, expected) in [
        ("n", None),
        ("v", None),
        ("w", None),
        ("r", Some("(got real)")),
        ("b", Some("(got bool)")),
    ] {
        let params = "a: array<int>, n: nat, v: bv8, w: N, r: real, b: bool";
        let errors = errors_of(&format!(
            "{decls}method M({params}) {{ var x := a[{index}]; }}"
        ));
        let expected =
            expected.map(|got| format!("incorrect type for selection into array<int> {got}"));
        assert_eq!(errors, Vec::from_iter(expected), "{index}");
    }
}

#[test]
fn a_frame_can_name_a_field_of_this() {
    let error = "'this' is not allowed in a 'static' context";
    for (member, expected) in [
        ("function F(): int reads `f { f }", None),
        (
            "method M() modifies `f { while true decreases 0 modifies `f { } }",
            None,
        ),
        ("twostate predicate P() reads this { unchanged(`f) }", None),
        ("static function F(): int reads `f { 0 }", Some(error)),
        ("static method M() modifies `f { }", Some(error)),
        (
            "method M() modifies `g { }",
            Some("member 'g' does not exist in class 'A'"),
        ),
    ] {
        let errors = errors_of(&format!("class A {{ var f: int {member} }}"));
        let expected = expected.map(str::to_owned);
        assert_eq!(errors, Vec::from_iter(expected), "{member}");
    }
}

#[test]
fn a_frame_names_a_field_of_a_reference() {
    let decls = "
        trait T extends object { var g: int }
        class A extends T { var f: int function H(): int method N() { } }
        function All(): set<A>
        datatype D = D(x: int) ";
    for (frame, expected) in [
        ("a`f, a`g, s`g, q`f, All`f", None),
        ("All`zz", Some("member 'zz' does not exist in class 'A'")),
        ("a`zz", Some("member 'zz' does not exist in class 'A'")),
        ("s`zz", Some("member 'zz' does not exist in class 'A'")),
        ("o`f", Some("member 'f' does not exist in trait 'object'")),
        ("a`H", Some("member H in type A? does not refer to a field")),
        ("a`N", Some("member N in type A? does not refer to a field")),
        (
            "d`x",
            Some("type of the receiver is not fully determined at this program point"),
        ),
    ] {
        let params = "a: A, s: set<A>, q: seq<A>, o: object, d: D";
        let errors = errors_of(&format!(
            "{decls}function F({params}): int reads {frame} {{ 0 }}"
        ));
        assert_eq!(
            errors.first().map(String::as_str),
            expected,
            "{frame}: {errors:?}"
        );
    }
}

#[test]
fn referrers_make_constants_locations_and_need_the_new_type_system() {
    let decls = "class T { var x: int const c: int } ";
    for decl in [
        "function F(t: T): int reads t`c { 0 }",
        "function F(t: T): int reads t`x { 0 }",
        "method M(s: set<T>) modifies s`c { }",
        "twostate predicate P(t: T) { unchanged(t`c) }",
        "class A { const k := 1 function F(): int reads `k { 0 } }",
        "function F(a: array<int>): int reads a`[0] { 0 }",
    ] {
        let program = format!("{decls}{decl}");
        let mut opts = DafnyOptions {
            referrers: true,
            type_system_refresh: true,
            ..DafnyOptions::default()
        };
        assert_eq!(errors_with(&program, &opts), Vec::<String>::new(), "{decl}");
        opts.type_system_refresh = false;
        assert_eq!(
            errors_with(&program, &opts),
            ["Requires --type-system-refresh to resolve"],
            "{decl}"
        );
    }
}
