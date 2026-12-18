#![no_main]

use bayleaf_core::{DafnyOptions, FileId};
use bayleaf_driver::format_dafny_source;
use bayleaf_syntax::{lex, parse};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let opts = DafnyOptions::default();
        let (tokens, lex_diags) = lex(FileId(0), src, opts.unicode_char);
        let (_, parse_diags) = parse(&tokens, &opts);
        let once = format_dafny_source(src);
        let twice = format_dafny_source(&once);
        if lex_diags.is_empty() && parse_diags.is_empty() {
            assert_eq!(once, twice);
        }
    }
});
