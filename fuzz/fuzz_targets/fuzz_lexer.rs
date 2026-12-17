#![no_main]

use bayleaf_core::SourceMap;
use bayleaf_syntax::lex;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let mut sources = SourceMap::new();
        let file_id = sources.add_file("fuzz.dfy", true, src.to_owned());
        let _ = lex(file_id, src, true);
        let _ = lex(file_id, src, false);
    }
});
