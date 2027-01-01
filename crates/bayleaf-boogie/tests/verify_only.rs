//! Member-level `@VerifyOnly` / `{:only}` filtering in Boogie lowering, matching pinned upstream
//! Dafny nightly behavior.

#![allow(clippy::literal_string_with_formatting_args)]

use std::fs;
use std::path::PathBuf;

use bayleaf_boogie::ir::ast::{BoogieCmd, BoogieExpr};
use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;

fn lower_source(src: &str, opts: &DafnyOptions) -> bayleaf_boogie::ir::ast::BoogieProgram {
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(src.to_owned()), opts);
    assert!(
        loaded.diagnostics.is_empty(),
        "parse errors: {:?}",
        loaded.diagnostics
    );
    let resolved = resolve_units(&loaded.units, opts).expect("resolve");
    translate_to_boogie(&rewrite_program(&resolved, opts), opts)
}

fn lower_fixture(rel: &str, opts: &DafnyOptions) -> bayleaf_boogie::ir::ast::BoogieProgram {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../bayleaf-driver/tests/fixtures")
        .join(rel);
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[path], None, opts);
    assert!(
        loaded.diagnostics.is_empty(),
        "parse errors: {:?}",
        loaded.diagnostics
    );
    let resolved = resolve_units(&loaded.units, opts).expect("resolve");
    translate_to_boogie(&rewrite_program(&resolved, opts), opts)
}

fn cmd_has_assert_or_goal(cmd: &BoogieCmd) -> bool {
    match cmd {
        BoogieCmd::Assert(_, _) | BoogieCmd::Goal { .. } => true,
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => {
            then_cmds.iter().any(cmd_has_assert_or_goal)
                || else_cmds.iter().any(cmd_has_assert_or_goal)
        }
        BoogieCmd::Block(inner) | BoogieCmd::LoopScope { body: inner, .. } => {
            inner.iter().any(cmd_has_assert_or_goal)
        }
        _ => false,
    }
}

fn proc_names(program: &bayleaf_boogie::ir::ast::BoogieProgram) -> Vec<String> {
    let mut names: Vec<String> = program
        .procs
        .iter()
        .filter(|p| p.has_call || p.body.iter().any(cmd_has_assert_or_goal))
        .map(|p| p.member_name.clone())
        .collect();
    names.sort();
    names
}

#[test]
fn warn_loops_fixture_emits_no_procs() {
    let opts = DafnyOptions {
        allow_warnings: true,
        ..DafnyOptions::default()
    };
    let program = lower_fixture("options/warn/loops.dfy", &opts);
    let names = proc_names(&program);
    assert!(
        names.is_empty(),
        "expected 0 procs for warn/loops.dfy, got {names:?}"
    );
}

#[test]
fn auditor_members_fixture_emits_exact_four_procs() {
    let opts = DafnyOptions {
        allow_warnings: true,
        ..DafnyOptions::default()
    };
    let program = lower_fixture("options/auditor/members.dfy", &opts);
    assert_eq!(proc_names(&program), vec!["Op", "UseCall", "V4", "V6"]);
    for proc_decl in program
        .procs
        .iter()
        .filter(|p| p.has_call || p.body.iter().any(cmd_has_assert_or_goal))
    {
        if proc_decl.member_name == "UseCall" || proc_decl.member_name == "V4" {
            assert!(
                !proc_decl.body.iter().any(cmd_has_assert_or_goal),
                "suppressed proc {} must not keep assertions",
                proc_decl.member_name
            );
        }
    }
}

#[test]
fn invalid_only_args_and_verify_false_still_activate_verify_only() {
    let opts = DafnyOptions {
        allow_warnings: true,
        ..DafnyOptions::default()
    };
    for src in [
        "method {:only \"x\"} A() { assert true; }\nmethod B() { assert false; }\n",
        "method {:only 1} A() { assert true; }\nmethod B() { assert false; }\n",
        "method {:only} {:verify false} A() { assert false; }\nmethod B() { assert false; }\n",
        "@VerifyOnly method A() { assert true; }\nmethod B() { assert false; }\n",
    ] {
        let program = lower_source(src, &opts);
        let names = proc_names(&program);
        assert!(
            !names.contains(&"B".to_owned()),
            "B must be suppressed for:\n{src}\ngot {names:?}"
        );
    }
}

#[test]
fn assert_only_does_not_activate_member_verify_only() {
    let opts = DafnyOptions::default();
    let program = lower_source(
        "method A() { assert {:only} true; assert false; }\nmethod B() { assert false; }\n",
        &opts,
    );
    assert_eq!(proc_names(&program), vec!["A", "B"]);
    let body = &program
        .procs
        .iter()
        .find(|p| p.member_name == "A")
        .expect("A")
        .body;
    assert!(
        body.iter()
            .any(|cmd| matches!(cmd, BoogieCmd::Assert(_, BoogieExpr::BoolLit(true))))
    );
    assert!(
        body.iter()
            .any(|cmd| matches!(cmd, BoogieCmd::Assume(BoogieExpr::BoolLit(false))))
    );
    assert_eq!(
        body.iter()
            .filter(|cmd| cmd_has_assert_or_goal(cmd))
            .count(),
        1
    );
}

#[test]
fn suppressed_non_axiom_function_keeps_ensures_check_only() {
    let opts = DafnyOptions {
        allow_warnings: true,
        ..DafnyOptions::default()
    };
    let program = lower_source(
        concat!(
            "method {:only} OnlyM() { }\n",
            "function PlainF(): int ensures false { 1 }\n",
            "function BodyBad(): int { 1 / 0 }\n",
            "function {:axiom} AxF(): int ensures false\n",
            "function {:verify false} VfF(): int ensures false { 1 }\n",
            "const CBad: int := 1 / 0\n",
            "function BM(): int ensures true { 1 } by method { assert false; return 1; }\n",
        ),
        &opts,
    );
    assert_eq!(proc_names(&program), vec!["AxF", "BM", "PlainF"]);
    let plain_f = program
        .procs
        .iter()
        .find(|p| p.member_name == "PlainF")
        .expect("PlainF proc");
    assert!(plain_f.body.iter().any(cmd_has_assert_or_goal));
    let ax_f = program
        .procs
        .iter()
        .find(|p| p.member_name == "AxF")
        .expect("AxF proc");
    assert!(ax_f.has_call);
    assert!(!ax_f.body.iter().any(cmd_has_assert_or_goal));
}

#[test]
fn verify_only_is_scoped_per_file_with_include() {
    let dir = std::env::temp_dir().join(format!("bayleaf_verify_only_bgl_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let b_path = dir.join("b.dfy");
    let a_path = dir.join("a.dfy");
    fs::write(&b_path, "method InB() { assert false; }\n").expect("write b");
    fs::write(
        &a_path,
        "include \"b.dfy\"\nmethod {:only} OnlyA() { assert true; }\nmethod OtherA() { assert false; }\n",
    )
    .expect("write a");

    let opts = DafnyOptions {
        allow_warnings: true,
        verify_included_files: true,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[a_path], None, &opts);
    assert!(loaded.diagnostics.is_empty(), "{:?}", loaded.diagnostics);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let program = translate_to_boogie(&rewrite_program(&resolved, &opts), &opts);
    let _ = fs::remove_dir_all(&dir);

    assert_eq!(proc_names(&program), vec!["InB", "OnlyA"]);
}

#[test]
fn iterator_and_datatype_defaults_are_not_suppressed() {
    let opts = DafnyOptions {
        allow_warnings: true,
        ..DafnyOptions::default()
    };
    let program = lower_source(
        concat!(
            "method {:only} OnlyM() { }\n",
            "datatype Dt = Dt(x: int := 1 / 0)\n",
            "iterator It() yields (y: int) ensures false { y := 1; yield; }\n",
        ),
        &opts,
    );
    let names = proc_names(&program);
    assert!(names.iter().any(|n| n.contains("Dt")), "got {names:?}");
    assert!(names.iter().any(|n| n.contains("It")), "got {names:?}");
}
