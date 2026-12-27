//! The comparison of the errors of the resolver with those of Dafny.

use bayleaf_core::{DafnyOptions, GeneralTraits, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

/// Compares the errors of each program, as `line,column: text` in the order of the positions.
pub fn check(type_system_refresh: bool, cases: &[(&str, &[&str])]) {
    let opts = DafnyOptions {
        type_system_refresh,
        general_traits: if type_system_refresh {
            GeneralTraits::Datatype
        } else {
            GeneralTraits::Legacy
        },
        ..DafnyOptions::default()
    };
    for (program, expected) in cases {
        let mut sources = SourceMap::new();
        let source = Some((*program).to_owned());
        let loaded = load_program_with_includes(&mut sources, &[], source, &opts);
        let diagnostics = if loaded.diagnostics.is_empty() {
            (resolve_units(&loaded.units, &opts).err()).unwrap_or_default()
        } else {
            loaded.diagnostics
        };
        let mut errors: Vec<(u32, u32, String)> = (diagnostics.into_iter())
            .map(|d| {
                let file = sources.get(d.span.file).expect("the file of an error");
                let at = file.line_col(d.span.start);
                (at.line, at.col_zero_based, d.message)
            })
            .collect();
        errors.sort();
        let errors: Vec<String> = errors
            .into_iter()
            .map(|(line, column, message)| format!("{line},{column}: {message}"))
            .collect();
        assert_eq!(errors, *expected, "{program}");
    }
}
