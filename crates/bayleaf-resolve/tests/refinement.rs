//! The members and types of a refining module, compared with Dafny 4.11.0.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

/// The columns and texts of the errors of `source`, which is one line.
fn errors(source: &str) -> Vec<(u32, String)> {
    let opts = DafnyOptions {
        type_system_refresh: false,
        general_newtypes: false,
        general_traits: bayleaf_core::GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(source.to_owned()), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{source}");
    (resolve_units(&loaded.units, &opts)
        .err()
        .into_iter()
        .flatten())
    .map(|error| (error.span.start, error.message))
    .collect()
}

#[test]
fn accepts_the_refinements_of_dafny() {
    for source in [
        "module A { trait T { method P() } } module R refines A { class D extends T { method P() {} } }",
        "module A { trait T extends object { } } module R refines A { class D extends T { constructor() {} } method M(d: D) returns (t: T) { t := d; } }",
        "module A { method M() { var x := 1; } } module R refines A { method M() { ...; } }",
        "module A { method M() { var x := 1; } } module R refines A { method M() { } }",
        "module A { method M() { var x := 1; } } module R refines A { method M() { ...; assert true; } }",
        "module A { class C { method M() { var x := 1; } } } module R refines A { class C ... { method M() { ...; } } }",
    ] {
        assert_eq!(errors(source), Vec::new(), "{source}");
    }
}

#[test]
fn rejects_a_trait_of_another_module_and_a_new_class_with_an_inherited_name() {
    assert_eq!(
        errors("module A { trait T { } } module R { import A class D extends A.T { } }"),
        [(
            63,
            "class 'D' is in a different module than trait 'A.T'. A class may only extend a trait \
             in the same module, unless the parent trait is annotated with \
             {:termination false} or the class with @AssumeCrossModuleTermination."
                .to_owned()
        )]
    );
    assert_eq!(
        errors("module A { class C { } } module R refines A { class C { } }"),
        [(
            52,
            "to redeclare and refine declaration 'C' from module 'A', you must use the refining \
             (`...`) notation"
                .to_owned()
        )]
    );
}

#[test]
fn trait_extension_respects_export_provides_vs_reveals() {
    let provided = "module A { export provides T trait T {} } \
                    module B { import opened A class C extends T {} }";
    let errs = errors(provided);
    assert!(
        !errs.is_empty(),
        "expected error extending opaque provided trait, got none"
    );

    let revealed_clean = "module A { export reveals T trait {:termination false} T {} } \
                          module B { import opened A class C extends T {} }";
    assert_eq!(errors(revealed_clean), vec![]);
}
