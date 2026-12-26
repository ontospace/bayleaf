//! The types that `as` and `is` accept, compared with Dafny 4.11.0 for both type resolvers.

use bayleaf_core::{DafnyOptions, GeneralTraits, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

const PRELUDE: &str = "module M {
trait T {}
trait U {}
trait G<X> {}
class C extends T {}
class K<X> extends G<X> {}
datatype D = D1 | D2(x: int)
datatype Box<X> = Box(x: X)
datatype Cov<+X> = Cov(x: X)
newtype NewInt = x: int | 0 <= x < 100
type Small = x: int | 0 <= x < 100
type Tiny = x: NewInt | x < 50
type Short = x: seq<int> | |x| < 5
type SomeC = c: C | true witness *
type SomeT = c: T? | true
";

/// The start of the error for `v <op> <to>`, where `v` has the type `from`.
fn error(from: &str, op: &str, to: &str, refresh: bool) -> Option<String> {
    let opts = DafnyOptions {
        type_system_refresh: refresh,
        general_newtypes: false,
        general_traits: bayleaf_core::GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let src = format!(
        "{PRELUDE}method M<X, B extends T>(v: {from}) {{ ghost var r := v {op} {to}; }}\n}}\n"
    );
    let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{from} {op} {to}");
    let errors = resolve_units(&loaded.units, &opts).err()?;
    assert_eq!(errors.len(), 1, "{from} {op} {to}: {errors:?}");
    Some(errors[0].message.clone())
}

fn assert_errors(refresh: bool, cases: &[(&str, &str, &str, &str)]) {
    for &(from, op, to, expected) in cases {
        let actual = error(from, op, to, refresh).unwrap_or_default();
        assert!(
            actual.starts_with(expected) && actual.is_empty() == expected.is_empty(),
            "{from} {op} {to}: {actual:?}"
        );
    }
}

const TO_INT: &str = "type conversion to an int-based type is allowed only from";
const UNSUPPORTED: &str = "type conversions are not supported to this type";
const NOT_ASSIGNABLE: &str = "type test for type";
const INCOMPATIBLE: &str = "a type test to";
const NON_TRIVIAL: &str = "a non-trivial type test is allowed only for reference types";

#[test]
fn casts_agree_with_dafny() {
    const REFERENCE: &str = "type cast to reference type";
    assert_errors(
        false,
        &[
            ("char", "as", "Tiny", ""),
            ("ORDINAL", "as", "bv8", ""),
            ("bool", "as", "int", TO_INT),
            ("C", "as", "NewInt", TO_INT),
            ("bool", "as", "real", "type conversion to a real-based type"),
            ("bool", "as", "char", "type conversion to a char type"),
            ("bool", "as", "bv8", "type conversion to a bitvector-based"),
            (
                "bool",
                "as",
                "ORDINAL",
                "type conversion to an ORDINAL type",
            ),
            ("int", "as", "bool", UNSUPPORTED),
            ("seq<int>", "as", "seq<int>", UNSUPPORTED),
            ("T", "as", "B", UNSUPPORTED),
            ("object", "as", "K<int>", ""),
            ("G<int>", "as", "K<int>", ""),
            ("G<int>", "as", "K<real>", REFERENCE),
            ("K<int>", "as", "K<nat>", REFERENCE),
            ("T", "as", "U", REFERENCE),
            ("int", "as", "object", REFERENCE),
            ("array<int>", "as", "array2<int>", REFERENCE),
            ("B", "as", "T", REFERENCE),
            ("T", "as", "SomeC", ""),
            (
                "C",
                "as",
                "SomeT",
                "a type cast to a reference type (SomeT)",
            ),
        ],
    );
}

#[test]
fn casts_agree_with_dafny_after_the_type_system_refresh() {
    const OTHER: &str = "type cast to type";
    assert_errors(
        true,
        &[
            ("bool", "as", "int", TO_INT),
            ("int", "as", "bool", OTHER),
            ("seq<nat>", "as", "Short", ""),
            ("Box<int>", "as", "Box<nat>", ""),
            ("Box<int>", "as", "Box<real>", OTHER),
            ("K<int>", "as", "K<nat>", ""),
            ("K<int>", "as", "K<real>", "type cast to reference type"),
            ("B", "as", "T", ""),
            ("T", "as", "B", ""),
            ("X", "as", "D", OTHER),
            ("C", "as", "SomeT", ""),
        ],
    );
}

#[test]
fn type_tests_agree_with_dafny() {
    assert_errors(
        false,
        &[
            ("Small", "is", "int", ""),
            ("seq<nat>", "is", "seq<int>", ""),
            ("int -> int", "is", "int ~> int", ""),
            ("Cov<nat>", "is", "Cov<int>", ""),
            ("int", "is", "NewInt", NOT_ASSIGNABLE),
            ("bool", "is", "int", NOT_ASSIGNABLE),
            ("int", "is", "nat", NON_TRIVIAL),
            ("int ~> int", "is", "int -> int", NON_TRIVIAL),
            ("Cov<int>", "is", "Cov<nat>", NON_TRIVIAL),
            ("Small", "is", "nat", INCOMPATIBLE),
            ("Box<nat>", "is", "Box<int>", INCOMPATIBLE),
            ("T", "is", "SomeC", ""),
            ("T", "is", "U", NOT_ASSIGNABLE),
        ],
    );
    assert_errors(
        true,
        &[
            ("real", "is", "NewInt", ""),
            ("int", "is", "nat", ""),
            ("bool", "is", "int", NOT_ASSIGNABLE),
            ("B", "is", "C", NOT_ASSIGNABLE),
            ("T", "is", "B", ""),
        ],
    );
}

#[test]
fn newtypes_need_a_numeric_base_without_the_option_for_general_newtypes() {
    let resolve = |decl: &str, general_newtypes: bool| {
        let opts = DafnyOptions {
            type_system_refresh: general_newtypes,
            general_newtypes,
            ..DafnyOptions::default()
        };
        let mut sources = SourceMap::new();
        let loaded = load_program_with_includes(&mut sources, &[], Some(decl.to_owned()), &opts);
        resolve_units(&loaded.units, &opts)
            .err()
            .map(|errors| errors[0].message.clone())
    };
    for (decl, base) in [
        ("newtype N = x: bool | x witness true", "bool"),
        ("newtype N = char", "char"),
        ("newtype N = bv8", "bv8"),
        ("newtype N = x: seq<int> | true", "seq<int>"),
    ] {
        let expected = format!("newtypes must be based on some numeric type (got {base})");
        assert_eq!(resolve(decl, false), Some(expected), "{decl}");
        assert_eq!(resolve(decl, true), None, "{decl}");
    }
    for decl in [
        "newtype N = x: nat | x < 9",
        "newtype R = real newtype N = R",
    ] {
        assert_eq!(resolve(decl, false), None, "{decl}");
    }
}

#[test]
fn ordinals_cannot_be_type_arguments() {
    const LOCAL: &str = "an ORDINAL type is not allowed to be used as a type argument";
    for (stmt, expected) in [
        ("var s := [o];", LOCAL),
        ("ghost var s := multiset{o};", LOCAL),
        (
            "P(o);",
            "type parameter 'X' (passed in as 'ORDINAL') to the method 'P'",
        ),
        (
            "assert F([o]) == [o];",
            "type parameter 'X' (passed in as 'seq<ORDINAL>') to function call 'F'",
        ),
        ("assert [o] == [o];", ""),
        ("var p := o;", ""),
    ] {
        let decl = "method P<X>(x: X) {} function F<X>(x: X): X { x }";
        let src = format!("module M {{ {decl} method M(o: ORDINAL) {{ {stmt} }} }}");
        let opts = DafnyOptions::default();
        let mut sources = SourceMap::new();
        let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
        let errors = resolve_units(&loaded.units, &opts)
            .err()
            .unwrap_or_default();
        let actual = errors.first().map_or("", |e| e.message.as_str());
        assert!(
            actual.starts_with(expected) && actual.is_empty() == expected.is_empty(),
            "{stmt}: {actual:?}"
        );
    }
}

#[test]
fn only_general_traits_can_be_parents_of_types_that_are_not_classes() {
    const TRAITS: &str = "trait T {} trait R extends object {}";
    let resolve = |decl: &str, general_traits: GeneralTraits| {
        let opts = DafnyOptions {
            general_traits,
            ..DafnyOptions::default()
        };
        let mut sources = SourceMap::new();
        let src = format!("module M {{ {TRAITS} {decl} }}");
        let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
        let errors = resolve_units(&loaded.units, &opts).err();
        errors.map_or_else(String::new, |errors| errors[0].message.clone())
    };
    for (kind, by_t, by_r) in [
        (
            "datatype",
            "datatype D extends T = D1",
            "datatype D extends R = D1",
        ),
        (
            "codatatype",
            "codatatype D extends T = D1",
            "codatatype D extends R = D1",
        ),
        ("abstract type", "type D extends T", "type D extends R"),
        (
            "newtype",
            "newtype D extends T = int",
            "newtype D extends R = int",
        ),
    ] {
        let disabled = format!("{kind} extending traits is not ");
        assert!(
            resolve(by_t, GeneralTraits::Legacy).starts_with(&disabled),
            "{by_t}"
        );
        let is_disabled = resolve(by_t, GeneralTraits::Datatype).starts_with(&disabled);
        assert_eq!(is_disabled, kind == "newtype", "{by_t}");
        assert_eq!(resolve(by_t, GeneralTraits::Full), "", "{by_t}");
        assert_eq!(
            resolve(by_r, GeneralTraits::Full),
            format!("{kind} is not allowed to extend 'R', because it is a reference type"),
        );
    }
}

/// All errors for `decls`.
fn program_errors(decls: &str, refresh: bool) -> Vec<String> {
    let opts = DafnyOptions {
        type_system_refresh: refresh,
        general_newtypes: false,
        general_traits: bayleaf_core::GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(decls.to_owned()), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{decls}");
    let errors = resolve_units(&loaded.units, &opts)
        .err()
        .unwrap_or_default();
    errors.into_iter().map(|d| d.message).collect()
}

#[test]
fn cyclic_parents_do_not_stop_the_resolver() {
    for decls in [
        "trait T extends T {} trait Z {} method M(t: T) { ghost var w := t as Z; }",
        "trait T<X> extends T<T<X>> {} trait Z {} method M(t: T<int>) { ghost var w := t as Z; }",
        "trait T<X> extends T<T<X>> {} trait Z {} method M(z: Z) returns (b: bool) { b := z is T<int>; }",
    ] {
        let errors = program_errors(decls, false);
        assert!(
            errors.iter().any(|e| e.contains("cycle")),
            "{decls}: {errors:?}"
        );
    }
    // The bounds have no error of their own, but the search must end.
    let bounds =
        "trait Z {} method M<X extends Y, Y extends X>(a: X, z: Z) { ghost var r := z as X; }";
    program_errors(bounds, true);
}

#[test]
fn shared_parents_are_searched_once() {
    let layers = (1..60).map(|i| {
        let parents = format!("A{0}, B{0}", i - 1);
        format!("trait A{i} extends {parents} {{}} trait B{i} extends {parents} {{}}\n")
    });
    let mut decls = "trait Z {} trait A0 {} trait B0 {}\n".to_owned();
    decls.extend(layers);
    decls += "\nmethod M(a: A59) { ghost var up := a as A0; ghost var other := a as Z; }";
    let errors = program_errors(&decls, false);
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn abstract_types_have_variance() {
    for (test, error) in [
        ("o is O<int>", None),
        ("seq(1, _ => o) is seq<O<int>>", None),
        ("p2 is P<nat>", None),
        (
            "o2 is O<nat>",
            Some("a non-trivial type test is allowed only"),
        ),
        (
            "p is P<int>",
            Some("a non-trivial type test is allowed only"),
        ),
        (
            "q is Q<int>",
            Some("a type test to 'Q<int>' must be from a compatible type"),
        ),
    ] {
        let decls = format!(
            "type O<+T> type P<-T> type Q<T>
            method M(o: O<nat>, o2: O<int>, p: P<nat>, p2: P<int>, q: Q<nat>) {{ ghost var r := {test}; }}"
        );
        let errors = program_errors(&decls, false);
        assert_eq!(
            errors.len(),
            usize::from(error.is_some()),
            "{test}: {errors:?}"
        );
        assert!(
            errors
                .iter()
                .zip(error)
                .all(|(e, start)| e.starts_with(start)),
            "{test}: {errors:?}"
        );
    }
}

#[test]
fn omitted_type_arguments_come_from_the_operand() {
    const UNKNOWN: &str = "the type of this is-expression is underspecified";
    for (from, cast, old, new) in [
        ("M?<V>", "as M", None, None),
        ("M<V>", "as A", None, None),
        ("M<V>", "is A", None, Some(UNKNOWN)),
        ("L<nat>", "is L", None, Some(UNKNOWN)),
        ("seq<M<V>>", "is seq<M>", None, Some(UNKNOWN)),
        (
            "A<V>",
            "as M",
            Some(
                "type cast to reference type 'M<?>' must be from an expression assignable to it (got 'A<V>')",
            ),
            None,
        ),
        (
            "object",
            "is M?",
            Some(
                "type test for type 'M?<?>' must be from an expression assignable to it (got 'object')",
            ),
            Some(UNKNOWN),
        ),
    ] {
        let decls = format!(
            "trait A<X> {{}} class M<X> extends A<X> {{}} datatype L<X> = N | C(X)
            method T<V>(e: {from}) {{ ghost var r := e {cast}; }}"
        );
        for (refresh, error) in [(false, old), (true, new)] {
            let errors = program_errors(&decls, refresh);
            assert_eq!(errors, Vec::from_iter(error), "{from} {cast} {refresh}");
        }
    }
}

#[test]
fn the_type_test_gives_the_type_of_literals() {
    const ONLY_REFERENCES: &str = "is allowed only for reference types";
    // The error of the old resolver, and the one of the new resolver.
    for (test, old, new) in [
        ("3 is bv7", None, None),
        ("3 is ORDINAL", None, None),
        ("3 is nat", Some(ONLY_REFERENCES), None),
        ("3.0 is R", None, None),
        ("Nil is L<real>", None, None),
        ("[] is seq<real>", None, None),
        (
            "null is K<(int, real)>",
            None,
            Some("is not run-time checkable"),
        ),
        ("((x: int) => x) is int -> int", None, None),
        (
            "((x: int) => x) is int -> nat",
            Some(ONLY_REFERENCES),
            Some("is not run-time checkable"),
        ),
    ] {
        let decls = format!(
            "class K<X> {{}} datatype L<X> = Nil | Cons(X) newtype R = r: real | true
            method T() returns (b: bool) {{ b := {test}; }}"
        );
        for (refresh, error) in [(false, old), (true, new)] {
            let errors = program_errors(&decls, refresh);
            assert_eq!(
                errors.len(),
                usize::from(error.is_some()),
                "{test} {refresh}: {errors:?}"
            );
            let is_expected = errors.iter().zip(error).all(|(e, part)| e.contains(part));
            assert!(is_expected, "{test} {refresh}: {errors:?}");
        }
    }
}

#[test]
fn compiled_tests_of_functions_are_upcasts() {
    for (from, to, is_allowed) in [
        ("int -> nat", "int -> int", true),
        ("int -> nat", "int --> int", true),
        ("T -> C", "C -> T", true),
        ("C -> T", "T -> C", false),
        ("int --> int", "int -> int", false),
        ("int -> int", "int -> nat", false),
    ] {
        let decls = format!(
            "trait T {{}} class C extends T {{}}
            method M(f: {from}) returns (b: bool) {{ b := f is {to}; }}"
        );
        let errors = program_errors(&decls, true);
        assert_eq!(errors.is_empty(), is_allowed, "{from} is {to}: {errors:?}");
    }
}

const GENERIC_PARENT: &str = "
    trait Tr<T> extends object {}
    class C<T(0)> extends Tr<T> { var v: T constructor() {} }
    datatype Opt<T> = None | Some(T)
    newtype NR = x: real | 0.0 <= x
    newtype NI = x: int | 0 <= x";

#[test]
fn casts_take_types_that_become_known_later() {
    for body in [
        "method M<T>(c: C<int>) { var t := c as Tr; }",
        "class G<T> { method M(c: C<int>) { var t := c as Tr; } }",
        "method M<T>(c: C<int>) { var t: Tr := c; }",
        "method M<T>(o: Opt<int>) { ghost var t := o is Opt; }",
        "method M() { var c := new C(); var t := c as Tr<bool>; }",
        "method M() { var c := new C(); ghost var t := c is Tr<bool>; }",
        "method M() { var x := null; x := new C<int>(); var t := x as Tr; }",
        "method M() { var x := null; x := new C<int>(); ghost var t := x is Tr; }",
        "method M() { var x := null; x := new C<int>(); print x.v; }",
        "method M() { var x := 1.5; ghost var b := x is NR; }",
        "method M() { ghost var c := forall j :: j is bv8 ==> j == j; }",
        "method M(s: seq<int>) { var x := 5; ghost var b := x is NI; var z := s[x]; }",
    ] {
        let errors = program_errors(&format!("{GENERIC_PARENT} {body}"), false);
        assert_eq!(errors, Vec::<String>::new(), "{body}");
    }
}

#[test]
fn casts_are_checked_everywhere() {
    for decl in [
        "method M() { var x := 3; var b := x is bv7; var y: int := x; }",
        "method M() { var x := 5; assert x is int; var b := x is NI; }",
        "method M(r: real) { ghost var b := r is NR; }",
        "type S = x: Tr<int> | x is C witness *",
        "datatype D = D(o: object, b: bool := o is C)",
        "iterator I(q: object) yields (y: int) { var c := q as C; }",
    ] {
        let errors = program_errors(&format!("{GENERIC_PARENT} {decl}"), false);
        assert_eq!(errors.len(), 1, "{decl}: {errors:?}");
    }
}

#[test]
fn assigned_objects_give_a_local_the_common_parent_type() {
    let decls = "
        trait O { function F(): int { 2 } }
        class X extends O {} class Y extends O {} class K {}";
    for (body, count) in [
        ("var o; o := new X; o := new Y; var u := o.F();", 0),
        ("var o := null; o := new X; o := new Y; var u := o.F();", 0),
        ("var o; o := x; o := new Y; var u := o.F();", 0),
        ("var o; o := x; o := new K; var u := o.F();", 1),
    ] {
        let errors = program_errors(&format!("{decls} method M(x: X?) {{ {body} }}"), false);
        assert_eq!(errors.len(), count, "{body}: {errors:?}");
    }
}

#[test]
fn a_test_needs_all_type_arguments_after_the_refresh() {
    let decls = "datatype Opt<T> = None | Some(T)
        method M() { var x := None; ghost var y := x is Opt; x := Some(true); }";
    let errors = program_errors(decls, true);
    assert_eq!(errors, ["the type of this is-expression is underspecified"]);
}

#[test]
fn casts_take_type_arguments_from_the_bound_of_a_type_parameter() {
    let decls =
        format!("{GENERIC_PARENT} method M<X extends Tr<int>>(x: X) {{ var t := x as Tr; }}");
    assert_eq!(program_errors(&decls, true), Vec::<String>::new());
    let errors = program_errors(&decls, false);
    assert_eq!(
        errors,
        [
            "type cast to reference type 'Tr<int>' must be from an expression assignable to it (got 'X')"
        ]
    );
}

#[test]
fn casts_work_with_general_traits_and_general_newtypes() {
    let opts = DafnyOptions {
        type_system_refresh: true,
        general_newtypes: true,
        general_traits: GeneralTraits::Full,
        ..DafnyOptions::default()
    };
    let decls = "
        trait Parent {} trait Other {}
        class Class extends Parent {}
        datatype Dt extends Parent = Blue | Red
        type Abstract extends Parent
        newtype MyInt extends Parent = int
        newtype BoolSet<X> = s: set<X> | true
        newtype IntMap<X, Y> = m: map<X, Y> | true";
    for (body, is_allowed) in [
        (
            "method M(p: Parent) { assert p is Class; assert p is Dt; assert p is MyInt; }",
            true,
        ),
        (
            "method M(p: Parent) { assert p is Abstract; var a := p as Abstract; }",
            true,
        ),
        ("method M(a: Abstract) { var p := a as Parent; }", true),
        (
            "method M(o: Other) { ghost var a := o as Abstract; }",
            false,
        ),
        (
            "method M(s: set<bool>) { var t := s as BoolSet; var u: BoolSet<bool> := t; }",
            true,
        ),
        (
            "method M(m: map<int, real>) { var t := m as IntMap; }",
            true,
        ),
        (
            "method M(t: BoolSet<bool>) { var s := t as set<bool>; }",
            true,
        ),
    ] {
        let mut sources = SourceMap::new();
        let program = format!("{decls} {body}");
        let loaded = load_program_with_includes(&mut sources, &[], Some(program), &opts);
        let errors = resolve_units(&loaded.units, &opts)
            .err()
            .unwrap_or_default();
        assert_eq!(errors.is_empty(), is_allowed, "{body}: {errors:?}");
    }
}

#[test]
fn a_number_is_not_assignable_to_other_types() {
    let decls = "
        class G<T> { var t: T constructor(t: T) { this.t := t; } }
        datatype D<T> = D(x: T)
        function I<T>(x: T): T { x }
        newtype N = x: int | true";
    for (body, count) in [
        ("var y := 30; var x: bool := y;", 1),
        ("var y := D(30); var x: bool := y.x;", 1),
        ("var x: bool := I(30);", 1),
        ("var y := [30]; var x: bool := y[0];", 1),
        ("var y := new G(30); var x: bool := y.t;", 1),
        ("var y := new G(30); if y.t { }", 1),
        ("var y := 30; var b := y == true;", 1),
        ("var y := 30; y := true;", 1),
        ("var y := D(30); y := D(true);", 1),
        ("var y := 30; var x: bv8 := y;", 0),
        (
            "var a := [1, 2]; var j := 1; var u := a[j]; j := 1 as bv29;",
            0,
        ),
        ("var a := [1, 2]; var j; var u := a[j]; j := 1;", 0),
        ("var y := 30; var x: N := y;", 0),
        ("var y := 30; var x: nat := y;", 0),
        ("var y := [30]; var x: seq<N> := y;", 0),
        ("var y := new G(30); var x: N := y.t;", 0),
    ] {
        for refresh in [false, true] {
            let program = format!("{decls} method M() {{ {body} }}");
            let errors = program_errors(&program, refresh);
            assert_eq!(errors.len(), count, "{body}: {errors:?}");
        }
    }
}

#[test]
fn a_local_without_a_declared_type_keeps_the_type_of_its_first_value() {
    let decls = "
        datatype D<T> = D(x: T)
        datatype F = F
        trait T {} class K extends T {} class L extends T {} class U {}";
    for (params, body, count) in [
        ("d: D<bool>", "var y := D(1); y := d;", 1),
        ("f: F, d: D<int>", "var y := f; y := d;", 1),
        ("b: bool, i: int", "var y := b; y := i;", 1),
        ("s: seq<int>, t: set<int>", "var y := s; y := t;", 1),
        ("s: seq<int>, t: seq<bool>", "var y := s; y := t;", 1),
        (
            "s: seq<int>, t: seq<nat>",
            "var y := s; y := t; y := [];",
            0,
        ),
        ("k: K, l: L", "var y := k; y := l; y := new K;", 0),
        ("k: K, u: U?", "var y := k; y := u;", 0),
        ("n: nat, i: int", "var y := n; y := i;", 0),
        ("f: int -> int, g: int --> int", "var y := f; y := g;", 0),
    ] {
        let program = format!("{decls} method M({params}) {{ {body} }}");
        let errors = program_errors(&program, false);
        assert_eq!(errors.len(), count, "{body}: {errors:?}");
    }
}

#[test]
fn a_local_can_get_values_with_a_common_type() {
    let decls = "
        trait T extends object {} trait U extends object {}
        class A extends T {} class B extends T {}
        class C extends T, U {} class D extends T, U {}
        class G<X> {}
        datatype O<+X> = None | Some(x: X)
        newtype R = r: real | true ";
    for (params, body, count) in [
        ("a: map<int, A>, b: map<int, B>", "var x := a; x := b;", 0),
        ("a: imap<int, A>, b: imap<int, B>", "var x := a; x := b;", 0),
        (
            "a: map<int, seq<A>>, b: map<int, seq<B>>",
            "var x := a; x := b;",
            0,
        ),
        ("a: (A, int), b: (B, int)", "var x := a; x := b;", 0),
        (
            "a: seq<(A, int)>, b: seq<(T, int)>",
            "var x := a; x := b;",
            0,
        ),
        ("a: O<A>, b: O<B>", "var x := a; x := b;", 0),
        ("a: int -> A, b: int --> B", "var x := a; x := b;", 0),
        ("a: C, b: D", "var x := a; x := b;", 0),
        ("a: seq<C>, b: seq<D>", "var x := a; x := b;", 0),
        ("r: R", "var x := 3.0; x := r;", 0),
        ("r: R", "var x := (1.0, 2); x := (r, 2);", 0),
        (
            "a: map<int, A>, b: map<int, bool>",
            "var x := a; x := b;",
            1,
        ),
        ("a: (A, int), b: (A, bool)", "var x := a; x := b;", 1),
        ("a: array<bool>, b: array<int>", "var x := a; x := b;", 1),
        ("a: G<bool>, b: G<int>", "var x := a; x := b;", 1),
        ("r: R, b: bool", "var x := 3.0; x := b;", 1),
        ("a: G<A>, b: G<object>", "var x := a; x := b;", 1),
        ("a: array<nat>, b: array<int>", "var x := a; x := b;", 1),
    ] {
        let program = format!("{decls} method M({params}) {{ {body} }}");
        let errors = program_errors(&program, false);
        assert_eq!(errors.len(), count, "{params} {body}: {errors:?}");
    }
}
