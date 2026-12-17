#![no_main]

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_driver::format_dafny_source;
use bayleaf_syntax::{lex, parse};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let mut sources = SourceMap::new();
        let file_id = sources.add_file("fuzz.dfy", true, src.to_owned());
        let opts = DafnyOptions::default();
        let (tokens, lex_diags) = lex(file_id, src, opts.unicode_char);
        let (_, parse_diags) = parse(file_id, &tokens, &opts);
        let once = format_dafny_source(src);
        let twice = format_dafny_source(&once);
        if lex_diags.is_empty() && parse_diags.is_empty() {
            assert_eq!(once, twice);
        }
    }
});
