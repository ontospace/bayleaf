//! A member needs a receiver type when the member is resolved. In
//! particular a lambda can have a contextual type only after its body.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn messages(source: &str, refresh: bool) -> Vec<(u32, String)> {
    let options = DafnyOptions {
        type_system_refresh: refresh,
        general_newtypes: refresh,
        ..DafnyOptions::default()
    };
    let loaded = load_program_with_includes(
        &mut SourceMap::new(),
        &[],
        Some(source.to_owned()),
        &options,
    );
    assert!(loaded.diagnostics.is_empty(), "{source}");
    resolve_units(&loaded.units, &options)
        .err()
        .into_iter()
        .flatten()
        .map(|d| (d.span.start, d.message))
        .collect()
}

fn check(source: &str, columns: &[u32]) {
    for refresh in [true, false] {
        let actual = messages(source, refresh);
        let expected: Vec<_> = columns
            .iter()
            .map(|&col| {
                (
                    col,
                    "type of the receiver is not fully determined at this program point".to_owned(),
                )
            })
            .collect();
        assert_eq!(actual, expected, "{source}, refresh = {refresh}");
    }
}

#[test]
fn earlier_constraints_can_determine_the_receiver() {
    check(
        "function Lambda(): array<int> ~> int { a requires a.Length != 0 => a[0] }",
        &[52],
    );
    check(
        "function Lambda(): array<int> ~> int { (a: array<int>) requires a.Length != 0 reads a => a[0] }",
        &[],
    );
    check(
        "function L(x:array<int>): array<int> ~> int { a requires a == x => a.Length }",
        &[],
    );
    check(
        "function L(x:array<int>): array<int> ~> int { a requires a.Length > 0 && a == x => a.Length }",
        &[59],
    );
}

#[test]
fn frames_and_result_types_do_not_supply_a_member() {
    check(
        "class A { var f:int } function L(): A ~> int { a requires a.f == 0 reads a => a.f }",
        &[60, 80],
    );
    check("function L(): array<int> ~> int { a reads a => a[0] }", &[]);
    check(
        "class C { const v:=0 function X():int { 42 } } function L(): C ~> int { a => a.X() }",
        &[79],
    );
    check(
        "class C { const v:=0 function X():int { 42 } } function L(): C ~> int { (a:C) => a.X() }",
        &[],
    );
}

#[test]
fn captured_and_shadowed_parameters_have_distinct_types() {
    check(
        "function L(): array<int> ~> (int ~> int) { a => i => a.Length }",
        &[55],
    );
    check(
        "function L(): array<int> ~> (array<int> ~> int) { a => (a:array<int>) => a.Length }",
        &[],
    );
}

#[test]
fn unresolved_lambda_inputs_are_not_integer_frame_operands() {
    for refresh in [true, false] {
        let bound = |name| {
            format!(
                "type of bound variable '{name}' could not be determined; please specify the type explicitly"
            )
        };
        let declaration = |ty| {
            let of = if refresh {
                format!(" ('{ty}')")
            } else {
                String::new()
            };
            format!("the type{of} of this variable is underspecified")
        };
        for (value, ty) in [
            ("a => a", "?2 ~> ?2"),
            ("a reads a => 0", "?3 ~> int"),
            ("a requires true => 0", "?4 ~> int"),
        ] {
            let source = format!("method M() {{ var f := {value}; }}");
            assert_eq!(
                messages(&source, refresh),
                [(17, declaration(ty)), (22, bound("a"))],
                "{source} refresh={refresh}"
            );
        }
        assert_eq!(
            messages("method M() { var f := (a,b) reads a,b => a; }", refresh),
            [
                (17, declaration("(?3, ?4) ~> ?3")),
                (36, "the type of this variable is underspecified".to_owned()),
                (23, bound("a")),
                (25, bound("b")),
            ]
        );
        let rejected = messages("method M() { var f := (a:int) reads a => 0; }", refresh);
        let [(36, message)] = rejected.as_slice() else {
            panic!("wrong frame diagnostics {rejected:?}")
        };
        assert!(message.ends_with("(instead got int)"), "{message}");
    }
    check(
        "class C {} method M(o: C) { var f := t requires t == o reads t => 0; }",
        &[],
    );
    check("method M() { var f := (item: int) => item; }", &[]);
}
