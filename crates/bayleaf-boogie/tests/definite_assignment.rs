//! Which out-parameters must be assigned: those whose type has no default value.

use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;

const PRELUDE: &str = "
class C {}
type Unknown(00)
type NoClause = c: C | true
datatype Box<T> = Box(t: T)
datatype Grow<T> = Grow(g: Grow<Box<T>>) | Stop
";

fn must_be_assigned(ty: &str) -> bool {
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let src = format!("{PRELUDE}method M<U(00), V(0)>() returns (r: {ty}) {{ assume false; }}\n");
    let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let program = translate_to_boogie(&rewrite_program(&resolved, &opts), &opts);
    format_boogie_program(&program).contains("$defass")
}

#[test]
fn out_parameters_without_a_default_are_tracked() {
    for (ty, expected) in [
        ("int", false),
        ("C", true),
        ("C?", false),
        ("array<int>", false),
        ("NoClause", false),
        ("U", true),
        ("V", false),
        ("(ghost U, int)", false),
        ("(ghost Unknown, int)", false),
        ("(ghost C, int)", true),
        ("Box<U>", true),
        ("Grow<int>", false),
    ] {
        assert_eq!(must_be_assigned(ty), expected, "{ty}");
    }
}
