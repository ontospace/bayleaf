//! The order of the members that a module gets from the module that it refines.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

/// The order decides the text of the proof tasks. A different order in each run makes the proofs
/// unstable.
#[test]
fn inherited_members_keep_the_order_of_declaration() {
    const COUNT: usize = 40;
    let members: Vec<String> = (0..COUNT)
        .map(|i| format!("  function F{i}(): int {{ {i} }}\n  method M{i}() {{}}\n"))
        .collect();
    let src = format!(
        "abstract module A {{\n{}}}\nmodule B refines A {{\n  method N() {{}}\n}}\n",
        members.concat()
    );
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(src), &opts);
    let program = resolve_units(&loaded.units, &opts).expect("the program is correct");

    let functions = program.functions.iter().map(|f| f.full_name.as_str());
    let functions: Vec<&str> = functions.filter(|n| n.starts_with("B.")).collect();
    let methods = program.methods.iter().map(|m| m.full_name.as_str());
    let methods: Vec<&str> = methods.filter(|n| n.starts_with("B.")).collect();
    let names =
        |kind: &str| -> Vec<String> { (0..COUNT).map(|i| format!("B.{kind}{i}")).collect() };
    // As in Dafny, the members of the module itself come first.
    let mut expected = vec!["B.N".to_owned()];
    expected.extend(names("M"));
    assert_eq!(functions, names("F"));
    assert_eq!(methods, expected);
}
