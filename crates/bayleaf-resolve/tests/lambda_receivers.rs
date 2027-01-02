//! A member needs a receiver type when the member is resolved. In
//! particular a lambda can have a contextual type only after its body.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn check(source: &str, columns: &[u32]) {
    for refresh in [true, false] {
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
        let actual: Vec<_> = resolve_units(&loaded.units, &options)
            .err()
            .into_iter()
            .flatten()
            .map(|d| (d.span.start, d.message))
            .collect();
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
