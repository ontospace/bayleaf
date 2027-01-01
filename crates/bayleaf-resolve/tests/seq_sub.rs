use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn resolve_errors(source: &str) -> Vec<String> {
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(source.to_owned()), &opts);
    assert!(
        loaded.diagnostics.is_empty(),
        "unexpected parse errors: {:?}",
        loaded.diagnostics
    );
    match resolve_units(&loaded.units, &opts) {
        Ok(_) => Vec::new(),
        Err(diags) => diags.into_iter().map(|d| d.message).collect(),
    }
}

#[test]
fn rejects_string_subtraction() {
    let errs = resolve_errors(
        "method Cat(a: string, b: string) returns (r: string) {\n  r := a - b;\n}\n",
    );
    assert_eq!(
        errs,
        [
            "type of - must be of a numeric type, a bitvector type, ORDINAL, char, or a set-like or map-like type (instead got string)"
        ]
    );
}

#[test]
fn rejects_seq_subtraction() {
    let errs = resolve_errors(
        "method Diff(a: seq<int>, b: seq<int>) returns (r: seq<int>) {\n  r := a - b;\n}\n",
    );
    assert_eq!(
        errs,
        [
            "type of - must be of a numeric type, a bitvector type, ORDINAL, char, or a set-like or map-like type (instead got seq<int>)"
        ]
    );
}

#[test]
fn allows_set_and_map_and_int_subtraction() {
    let errs = resolve_errors(
        "method Ok(a: int, b: int, s: set<int>, t: set<int>, m: map<int, int>) returns (ri: int, rs: set<int>, rm: map<int, int>) {\n  ri := a - b;\n  rs := s - t;\n  rm := m - s;\n}\n",
    );
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
}
