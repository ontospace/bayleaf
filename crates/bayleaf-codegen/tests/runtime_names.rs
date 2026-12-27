//! Each name that the runtime of a target declares must be reserved, because a program can use the
//! same name.

use bayleaf_codegen::common::{
    CS_RESERVED, GO_RESERVED, JAVA_RESERVED, JS_RESERVED, RUST_RESERVED,
};
use bayleaf_codegen::outline::Outline;
use bayleaf_codegen::{CodegenOptions, Target, compile_program};
use bayleaf_core::GeneralTraits;
use bayleaf_resolve::hir::ResolvedProgram;

fn runtime(target: Target) -> String {
    let opts = CodegenOptions {
        target,
        stem: "out".to_owned(),
        test_mode: false,
        test_filters: Vec::new(),
        optimize_erasable_datatype_wrappers: true,
        unicode_char: true,
        enforce_determinism: true,
        emit_uncompilable_code: false,
        general_traits: GeneralTraits::Legacy,
        outline: Outline::default(),
    };
    compile_program(&ResolvedProgram::default(), &opts)
        .expect("compile")
        .files
        .into_iter()
        .map(|(_, text)| text)
        .collect()
}

fn first_word(text: &str) -> &str {
    let end = text.find(|c: char| !c.is_alphanumeric() && c != '_');
    text.get(..end.unwrap_or(text.len())).unwrap_or("")
}

/// The names after one of `keywords` at the start of a line.
fn declared_after<'a>(source: &'a str, keywords: &[&str]) -> Vec<&'a str> {
    source
        .lines()
        .filter_map(|line| {
            let keyword = keywords.iter().find(|k| line.starts_with(**k))?;
            Some(first_word(line.strip_prefix(*keyword)?))
        })
        .collect()
}

/// The members of the outer class, which are the lines with an indentation of four spaces.
fn members(source: &str) -> Vec<&str> {
    source
        .lines()
        .filter_map(|line| line.strip_prefix("    "))
        .filter(|line| line.starts_with(char::is_alphabetic))
        .filter_map(|line| {
            let keywords = ["class ", "interface ", "struct ", "enum ", "record "];
            if let Some((_, rest)) = keywords.iter().find_map(|k| line.split_once(k)) {
                return Some(first_word(rest));
            }
            let head = line.split(['(', '=', ';', '{']).next()?.trim_end();
            head.rsplit(|c: char| !c.is_alphanumeric() && c != '_')
                .next()
        })
        .collect()
}

#[test]
fn runtime_names_are_reserved() {
    let rust = [
        "fn ", "struct ", "enum ", "trait ", "type ", "mod ", "const ", "static ",
    ];
    let js = ["function ", "class ", "const ", "let ", "var "];
    let go = ["func ", "type ", "var ", "const "];
    let sources = [Target::Rs, Target::Js, Target::Go, Target::Java, Target::Cs].map(runtime);
    let [rs, js_source, go_source, java, cs] = &sources;
    for (declared, reserved) in [
        (declared_after(rs, &rust), RUST_RESERVED),
        (declared_after(js_source, &js), JS_RESERVED),
        (declared_after(go_source, &go), GO_RESERVED),
        (members(java), JAVA_RESERVED),
        (members(cs), CS_RESERVED),
    ] {
        assert_ne!(declared, Vec::<String>::new());
        let missing: Vec<&str> = (declared.into_iter())
            .filter(|name| name.len() > 1 && !reserved.contains(name))
            .collect();
        assert!(missing.is_empty(), "not reserved: {missing:?}");
    }
}
