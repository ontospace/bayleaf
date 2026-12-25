//! Bounds of quantifiers and comprehensions, compared with Dafny 4.11.0.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

const PRELUDE: &str = "module M {
class C { var f: int }
datatype List<T> = Nil | Cons(T, List<T>)
type O
type N(!new)
type Pos = x | 1 <= x witness 1
type Digit = x: int | 0 <= x < 10
ghost predicate P<T>(x: T) { true }
";

/// The errors for `decl`, without the hints after the first comma.
fn errors(decl: &str) -> Vec<String> {
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let src = format!("{PRELUDE}{decl}\n}}\n");
    let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{decl}");
    let Err(errors) = resolve_units(&loaded.units, &opts) else {
        return Vec::new();
    };
    let short = |d: &bayleaf_core::Diagnostic| d.message.split(',').next().map(str::to_owned);
    errors.iter().filter_map(short).collect()
}

#[test]
fn finite_sets_need_finite_bounds() {
    const ERROR: &str = "the result of a set comprehension must be finite";
    for (set, is_finite) in [
        ("set x: int | P(x)", false),
        ("set x: int | 0 <= x + 2 < 9", true),
        ("set x: int | !(x < 0 || x > 9)", true),
        ("set x: int | 0 <= 2 * x < 9", false),
        ("set x: nat | x < 9", true),
        ("set x: Pos, y: Pos | x < y <= 9 :: (x, y)", true),
        ("set x: Digit | P(x)", true),
        // The type of the elements is finite.
        ("set x: int | P(x) :: x > 3", true),
        ("set c: C | P(c)", true),
        ("set c: C | P(c) :: c.f", false),
        // The preferred bound of `x` is the infinite set.
        (
            "set x: int | 0 <= x < 9 && x in (iset y: int | P(y))",
            false,
        ),
        ("set x: set<int> | x <= {1, 2}", true),
        ("set x: set<int> | {1, 2} <= x", false),
        ("set o: O | allocated(o)", true),
    ] {
        let expected = if is_finite { vec![] } else { vec![ERROR] };
        let method = format!("method M() {{ ghost var s := {set}; }}");
        assert_eq!(errors(&method), expected, "{set}");
    }
}

#[test]
fn functions_and_types_do_not_depend_on_allocated_references() {
    for (decl, owner) in [
        (
            "ghost predicate Q() { exists c: C :: P(c) }",
            "predicate definition",
        ),
        (
            "ghost const q := exists c: C :: P(c)",
            "const field definition",
        ),
        (
            "type Q = x: int | exists c: C :: P(c) witness *",
            "subset type definition",
        ),
        (
            "newtype Q = x: int | exists c: C :: P(c) witness *",
            "newtype definition",
        ),
        (
            "method Q() { ghost var f := (x: int) => exists c: C :: P(c); }",
            "lambda expression",
        ),
    ] {
        let expected = format!(
            "a exists expression involved in a {owner} is not allowed to depend on the set of \
             allocated references"
        );
        assert_eq!(errors(decl), [expected], "{decl}");
    }
    for decl in [
        "method Q() { ghost var b := exists c: C :: P(c); }",
        "ghost predicate Q(s: set<C>) { exists c: C :: c in s && P(c) }",
        "ghost predicate Q() { exists n: N :: P(n) }",
        "ghost predicate Q<T>(l: List<T>) { forall t: T :: t < l ==> P(t) }",
        "ghost predicate R(older c: C) { true } ghost predicate Q() { exists c: C :: R(c) }",
    ] {
        assert_eq!(errors(decl), [""; 0], "{decl}");
    }
    assert_eq!(
        errors("ghost predicate Q() { exists o: O :: allocated(o) }"),
        ["a predicate definition is not allowed to depend on the set of allocated references"]
    );
}

#[test]
fn compiled_code_needs_values_that_it_can_enumerate() {
    for (expr, error) in [
        ("forall x: int :: x in [1] ==> x > 3", None),
        ("forall x: int :: !(2 <= x < 9) || x > 3", None),
        ("set x: Pos | x <= 5", None),
        ("forall c: C :: c == c", Some("quantifiers")),
        ("iset x: int | x > 3", Some("iset comprehensions")),
    ] {
        let expected: Vec<_> = error
            .map(|what| format!("{what} in non-ghost contexts must be compilable"))
            .into_iter()
            .collect();
        assert_eq!(
            errors(&format!("method Q() {{ print {expr}; }}")),
            expected,
            "{expr}"
        );
    }
}

#[test]
fn every_declaration_is_checked() {
    const ERROR: &str = "the result of a set comprehension must be finite";
    const SET: &str = "|set i: int | i > n|";
    for (decl, count) in [
        (
            "datatype D = D(ghost x: set<int> := set i: int | true)".to_owned(),
            1,
        ),
        // Dafny gives the errors in the specification of an iterator two times.
        (format!("iterator I(n: int) decreases {SET} {{}}"), 2),
        (format!("iterator I(n: int) requires {SET} > 0 {{}}"), 2),
        (format!("iterator I(n: int) ensures {SET} > 0 {{}}"), 2),
        (
            format!("iterator I(n: int) yield requires {SET} > 0 {{}}"),
            2,
        ),
        (
            format!("iterator I(n: int) yield ensures {SET} > 0 {{}}"),
            2,
        ),
        (
            format!("iterator I(n: int, c: C) reads if {SET} > 0 then {{c}} else {{}} {{}}"),
            2,
        ),
        (format!("iterator I(n: int) {{ ghost var s := {SET}; }}"), 1),
        (
            format!(
                "function F(n: int): int ~> int {{ (x: int) reads ((y: int) => var s := {SET}; {{}}) => x }}"
            ),
            1,
        ),
    ] {
        assert_eq!(errors(&decl), vec![ERROR; count], "{decl}");
    }
}

#[test]
fn a_stage_with_errors_ends_the_checks_of_its_module() {
    const INFINITE: &str = "method M() { ghost var w := set i: int | i > 0; }";
    const GHOST: &str = "method R() returns (r: bool) { r := forall c: C :: c == c; }";
    const TYPE: &str = "method T() { var x: int := true; }";
    let first = |decl: &str| errors(decl).first().cloned();

    let both = errors(&format!("{INFINITE} {GHOST}"));
    assert_eq!(both, ["the result of a set comprehension must be finite"]);
    let with_type_error = errors(&format!("{INFINITE} {TYPE}"));
    assert_eq!(with_type_error, errors(TYPE));

    let ghost_call = "ghost function F(): int { 3 } method G() { var x: int; x := F(); }";
    assert_eq!(errors(ghost_call).len(), 1);
    assert_eq!(errors(&format!("{ghost_call} {INFINITE}")), both);
    assert_eq!(errors(&format!("{ghost_call} {TYPE}")), with_type_error);

    let other_module = errors(&format!(
        "module A {{ {INFINITE} }} module B {{ class C {{}} {GHOST} }}"
    ));
    assert_eq!(other_module.len(), 3, "{other_module:?}");
    assert_eq!(other_module.get(1), first(GHOST).as_ref());
    // Dafny does not check the module `M` around `A` and `B`.
    assert_eq!(
        other_module[2],
        "not resolving module 'M' because there were errors in resolving its nested module 'A'"
    );
}

#[test]
fn errors_for_functions_in_reads_have_the_position_of_dafny() {
    for (reads, token) in [
        ("h", "h {"),
        ("h.reads", "reads {"),
        ("((y: C) => {y})", "((y"),
    ] {
        let src =
            format!("class C {{}}\nfunction F(h: C ~> set<object>): int reads {reads} {{ 0 }}\n");
        let opts = DafnyOptions::default();
        let mut sources = SourceMap::new();
        let loaded = load_program_with_includes(&mut sources, &[], Some(src.clone()), &opts);
        assert_eq!(loaded.diagnostics, Vec::new(), "{reads}");
        let errors = resolve_units(&loaded.units, &opts)
            .err()
            .unwrap_or_default();
        let starts: Vec<_> = errors.iter().map(|e| e.span.start as usize).collect();
        assert_eq!(
            starts,
            Vec::from_iter(src.find(token)),
            "{reads}: {errors:?}"
        );
    }
}

#[test]
fn only_errors_of_earlier_stages_hide_ghost_errors() {
    let ghost = "method R(ghost g: int) { print g; }";
    for late in [
        "datatype V<+X> = V(f: X -> int)",
        "ghost function F(older x: int): int { x }",
        "method {:rlimit 3} {:resource_limit 4} Q() { }",
    ] {
        assert_eq!(errors(&format!("{ghost} {late}")).len(), 2, "{late}");
    }
}

#[test]
fn a_type_error_does_not_hide_errors_of_the_same_stage() {
    let type_error = "method T() { var z: int := true; }";
    for same_stage in [
        "function F(o: object): bool { old(o) == o }",
        "function G(o: object): bool { unchanged(o) }",
        "function H(): int reads 5 { 3 }",
    ] {
        let count = errors(&format!("{type_error} {same_stage}")).len();
        assert_eq!(count, 2, "{same_stage}");
    }
}
