//! The names and positions that Dafny gives to its verification tasks.

use bayleaf_core::SourceFile;
use bayleaf_resolve::ResolvedProgram;
use bayleaf_syntax::MethodKind;

/// The full name of the member that the procedure `proc_name` verifies.
pub fn dafny_member_name(program: &ResolvedProgram, proc_name: &str) -> String {
    let name = proc_name
        .rsplit_once("$$")
        .map_or(proc_name, |(_, name)| name);
    for dt in &program.datatypes {
        if let Some(ctor_name) = name
            .strip_prefix(&dt.boogie_name)
            .and_then(|rest| rest.strip_prefix('.'))
            && dt
                .ctors
                .iter()
                .any(|c| c.name == ctor_name && c.params.iter().any(|p| p.default.is_some()))
        {
            let module = if dt.module_path.is_empty() {
                "_module."
            } else {
                ""
            };
            return format!("#{module}{}.{ctor_name}", dafny_name(&dt.boogie_name));
        }
    }
    let is_extreme = |kind| matches!(kind, MethodKind::LeastLemma | MethodKind::GreatestLemma);
    let is_prefix_lemma =
        (program.methods.iter()).any(|m| is_extreme(m.kind) && m.boogie_name == name);
    // The body of `by method` has the name of its function.
    let is_by_method =
        |of: &str| (program.functions.iter()).any(|f| f.by_method.is_some() && f.boogie_name == of);
    let name = (name
        .strip_suffix("_by_method")
        .filter(|of| is_by_method(of)))
    .unwrap_or(name);
    let mut full_name = dafny_name(name);
    if is_prefix_lemma {
        full_name.push('#');
    }
    full_name
}

/// The full name of the declaration that has the name `boogie_name` in the Boogie program.
pub fn dafny_name(boogie_name: &str) -> String {
    let name = boogie_name;
    let name = name
        .strip_prefix("Subset#")
        .or_else(|| name.strip_prefix("Newtype#"))
        .unwrap_or(name);
    let name = name.strip_prefix("_module.").unwrap_or(name);
    let mut full_name = String::new();
    for part in name.split('.').filter(|part| *part != "__default") {
        if !full_name.is_empty() {
            full_name.push('.');
        }
        full_name.push_str(if part == "constructor" { "_ctor" } else { part });
    }
    full_name
}

/// The position of the name in the declaration at `start`. A constructor without a name has that of
/// its keyword.
pub fn name_offset(file: &SourceFile, start: u32, full_name: &str) -> u32 {
    let name = full_name.rsplit('.').next().unwrap_or(full_name);
    let name = match name.trim_end_matches('#') {
        "_ctor" => "constructor",
        name => name,
    };
    let is_name = |c: char| c.is_alphanumeric() || ['_', '\'', '?'].contains(&c);
    let mut attribute_depth = 0_u32;
    let mut word = String::new();
    let mut word_start = start;
    let mut offset = start;
    for c in file
        .text
        .get(start as usize..)
        .unwrap_or("")
        .chars()
        .chain([' '])
    {
        if is_name(c) {
            if word.is_empty() {
                word_start = offset;
            }
            word.push(c);
        } else {
            if attribute_depth == 0 && word == name {
                return word_start;
            }
            word.clear();
            match c {
                '{' => attribute_depth += 1,
                '}' => attribute_depth = attribute_depth.saturating_sub(1),
                _ => {}
            }
        }
        offset += u32::try_from(c.len_utf8()).unwrap_or(0);
    }
    start
}
