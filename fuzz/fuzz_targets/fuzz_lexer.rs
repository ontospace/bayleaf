#![no_main]

use bayleaf_core::FileId;
use bayleaf_syntax::lex;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let file_id = FileId(0);
        let _ = lex(file_id, src, true);
        let _ = lex(file_id, src, false);
    }
});
