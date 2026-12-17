#![no_main]

use std::path::PathBuf;

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::{LoadedUnit, lex, parse};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let mut sources = SourceMap::new();
        let file_id = sources.add_file("fuzz.dfy", true, src.to_owned());
        let opts = DafnyOptions::default();
        let (tokens, lex_diags) = lex(file_id, src, opts.unicode_char);
        let (program, parse_diags) = parse(file_id, &tokens, &opts);
        if lex_diags.is_empty() && parse_diags.is_empty() {
            let unit = LoadedUnit {
                file_id,
                path: PathBuf::from("fuzz.dfy"),
                is_root: true,
                is_library: false,
                program,
            };
            let _ = resolve_units(&[unit], &opts);
        }
    }
});
