//! Programs whose names are words or runtime names of a target. Dafny compiles them all.

mod audit_support;

use std::fmt::Write as _;

use audit_support::{ALL, check, check_files};
use bayleaf_codegen::common::{
    CS_RESERVED, GO_RESERVED, JAVA_RESERVED, JS_RESERVED, PY_RESERVED, RUST_RESERVED,
};
use bayleaf_core::{ExitValue, FileId};
use bayleaf_syntax::{TokenKind, lex};

/// The reserved names of a target that Dafny permits as names.
fn permitted(reserved: &'static [&'static str]) -> Vec<&'static str> {
    let mut seen = std::collections::HashSet::new();
    (reserved.iter().copied())
        .filter(|name| {
            let (tokens, _) = lex(FileId(0), name, true);
            let is_name = matches!(tokens.first().map(|t| &t.kind), Some(TokenKind::Ident(_)));
            // Two classes whose names differ only in case need a file system that permits it.
            is_name && !name.starts_with('_') && seen.insert(name.to_lowercase())
        })
        .collect()
}

#[test]
fn reserved_names_as_program_names() {
    for (target, reserved) in [
        ("js", JS_RESERVED),
        ("py", PY_RESERVED),
        ("go", GO_RESERVED),
        ("java", JAVA_RESERVED),
        ("cs", CS_RESERVED),
        ("rs", RUST_RESERVED),
    ] {
        let names = permitted(reserved);
        let mut src = String::new();
        let mut main = String::new();
        for (i, name) in names.iter().enumerate() {
            // A class cannot have the name of the method `Main` in the same module.
            let (open, close, path) = if *name == "Main" {
                (format!("module D{i} {{ "), " }", format!("D{i}."))
            } else {
                (String::new(), "", String::new())
            };
            let _ = writeln!(
                src,
                "module A{i} {{ class {name} {{ var v: int constructor () {{ v := {i}; }} function F(): int reads this {{ v }} }} }}
module B{i} {{ newtype {name} = x: int | 0 <= x < 200 }}
module C{i} {{ datatype {name} = {name}(x: int) | Other }}
{open}class {name} {{ var v: int constructor () {{ v := {i}; }} }}{close}
class M{i} {{ var {name}: int constructor () {{ {name} := 0; }} function {name}F(): int reads this {{ {name} }} }}
class N{i} {{ constructor () {{ }} function {name}(x: int): int {{ x }} }}"
            );
            let _ = writeln!(
                main,
                "var a{i} := new A{i}.{name}(); var b{i}: B{i}.{name} := 3; var c{i} := C{i}.{name}(1); var d{i} := new {path}{name}(); var e{i} := new M{i}(); e{i}.{name} := 5; var f{i} := new N{i}();
t := t + a{i}.F() + b{i} as int + c{i}.x + d{i}.v + e{i}.{name}F() + f{i}.{name}(7);"
            );
        }
        let n = names.len();
        // Values from the runtime must work beside these names.
        let _ = writeln!(
            src,
            "method Main() {{ var t := 0; {main} print t, [1, 2], map[1 := 2], {{3}}, multiset{{1}}, 1.5, (1, 2), 3 as bv8, \"\\n\"; }}"
        );
        let total = n * (n - 1) + 16 * n;
        check(
            &[target],
            &src,
            &format!("{total}[1, 2]map[1 := 2]{{3}}multiset{{1}}1.5(1, 2)3\n"),
        );
    }
}

#[test]
fn unusual_file_names() {
    for name in ["my prog.dfy", "a.b.dfy", "1x.dfy", "class.dfy", "Long.dfy"] {
        check_files(
            "run",
            ALL,
            &["--no-verify"],
            &[(name, "method Main() { print 7, \"\\n\"; }")],
            &[],
            "7\n",
            ExitValue::Success,
        );
    }
}
