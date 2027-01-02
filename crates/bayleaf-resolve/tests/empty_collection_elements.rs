//! An empty display needs an element type even when the enclosing
//! expression has a known type. Compare both resolvers with Dafny 4.11.1.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn check(source: &str, displays: &[(u32, &str)]) {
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
        let expected: Vec<_> = displays
            .iter()
            .map(|&(col, ty)| {
                let detail = if refresh {
                    format!(" ('{ty}')")
                } else {
                    String::new()
                };
                (
                    col,
                    format!("the type{detail} of this expression is underspecified"),
                )
            })
            .collect();
        assert_eq!(actual, expected, "{source}, refresh = {refresh}");
    }
}

#[test]
fn measures_need_a_type_for_each_display() {
    check(
        "function Zero(): int decreases [], {}, multiset{}, map[] { 0 }",
        &[
            (31, "seq<?0>"),
            (35, "set<?2>"),
            (39, "multiset<?4>"),
            (51, "map<?6, ?7>"),
        ],
    );
    check("method M() decreases {} {}", &[(21, "set<?0>")]);
    check(
        "method M() { while false decreases {} {} }",
        &[(35, "set<?1>")],
    );
    check(
        "function Foo(): int decreases |{}| { 0 }",
        &[(31, "set<?0>")],
    );
    check("function Foo(s:set<int>): int decreases {} + s { 0 }", &[]);
    check("method M() decreases [{}, {1}], [[],[1]] {}", &[]);
}

#[test]
fn shared_unresolved_arguments_are_reported_once() {
    check("type Q = x:int | [] == [] witness *", &[(17, "seq<?2>")]);
    check("method M() { assert [] + [] == []; }", &[(20, "seq<?2>")]);
    check("method M() { assert [] == []; }", &[(20, "seq<?2>")]);
    check("method M() { assert [[]] == [[]]; }", &[(21, "seq<?5>")]);
    check("method M() { assert |{}| == 0; }", &[(21, "set<?0>")]);
    check("method M<T>() { var x:seq<T> := []; assert [] == x; }", &[]);
    check("method M() { assert [1] != []; assert {1} != {}; }", &[]);
}
