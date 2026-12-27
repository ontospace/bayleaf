#![allow(clippy::literal_string_with_formatting_args)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, ExitValue, SourceMap, parse_cli_args};
use bayleaf_driver::run_with_options;
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::prepare_vcs_batched;

fn run_bayleaf(args: &[&str]) -> (ExitValue, String) {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let opts = parse_cli_args(&owned).expect("parse cli args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, None, &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

struct TempDir(PathBuf);

impl std::ops::Deref for TempDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir(name: &str) -> TempDir {
    let dir = std::env::temp_dir().join(format!("bayleaf_uc_{name}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    TempDir(dir)
}

fn write_dfy(dir: &Path, file: &str, src: &str) -> PathBuf {
    let path = dir.join(file);
    fs::write(&path, src).expect("write dfy");
    path
}

#[test]
fn default_smt2_emits_no_unsat_core_directives() {
    let src = r"
function Double(x: int): int { x + x }
method M(x: int) returns (r: int)
  requires x > 0
  ensures r > 0
{
  assume {:axiom} x < 100;
  r := Double(x);
  assert r >= 2;
}
";
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = rewrite_program(&resolved, &opts);
    let boogie = translate_to_boogie(&rewritten, &opts);
    assert_eq!(boogie.proof_deps, []);
    let prepared = prepare_vcs_batched(&boogie, &opts, &sm);
    for vc in &prepared.vcs {
        assert_eq!(vc.track_ids, Vec::<String>::new());
        assert_eq!(vc.visible_fn_dep_ids, Vec::<String>::new());
        assert!(!vc.smt2.contains("produce-unsat-cores"));
        assert!(!vc.smt2.contains(":named"));
    }
}

#[test]
fn warns_contradictory_and_respects_exemptions() {
    let dir = temp_dir("contra");
    let file = write_dfy(
        &dir,
        "contra.dfy",
        r"
method Vacuous(x: int)
  requires x > 10
  requires x < 10
  ensures x == 0
{
  assert x == 42;
  assert {:contradiction} x == 99;
  assert false;
}
",
    );
    let fstr = file.to_str().expect("utf8");
    let (exit_fail, out_fail) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--warn-contradictory-assumptions",
        fstr,
    ]);
    assert_eq!(exit_fail, ExitValue::DafnyError, "out:\n{out_fail}");

    let (exit_ok, out) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--warn-contradictory-assumptions",
        "--allow-warnings",
        fstr,
    ]);
    assert_eq!(exit_ok, ExitValue::Success, "out:\n{out}");
    assert!(
        out.contains("contra.dfy(7,2): Warning: proved using contradictory assumptions: assertion always holds. (Use the `{:contradiction}` attribute on the `assert` statement to silence.)"),
        "out:\n{out}"
    );
    assert!(
        out.contains("Warning: ensures clause proved using contradictory assumptions"),
        "out:\n{out}"
    );
    assert!(!out.contains("contra.dfy(8,2): Warning:"), "out:\n{out}");
    assert!(!out.contains("contra.dfy(9,2): Warning:"), "out:\n{out}");
}

#[test]
fn warns_redundant_and_skips_assume_true() {
    let dir = temp_dir("redundant");
    let file = write_dfy(
        &dir,
        "redundant.dfy",
        r"
method M(x: int)
  requires x < 10
  requires x > 0
{
  assume {:axiom} true;
  assume {:axiom} x > -5;
  assert x > 0;
}
",
    );
    let (exit, out) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--warn-redundant-assumptions",
        "--allow-warnings",
        "--allow-axioms",
        file.to_str().expect("utf8"),
    ]);
    assert_eq!(exit, ExitValue::Success, "out:\n{out}");
    assert!(
        out.contains("redundant.dfy(3,11): Warning: unnecessary requires clause"),
        "out:\n{out}"
    );
    assert!(
        out.contains(
            "redundant.dfy(7,18): Warning: unnecessary (or partly unnecessary) assume statement"
        ),
        "out:\n{out}"
    );
    assert!(
        !out.contains("redundant.dfy(6,18): Warning:"),
        "out:\n{out}"
    );
}

#[test]
fn analyze_proofs_requires_show_hints_for_info() {
    let dir = temp_dir("analyze");
    let file = write_dfy(
        &dir,
        "analyze.dfy",
        r"
function Id(i: int): int { i }
method M(x: int)
  requires x > 0
  requires x < 10
{
  var y := Id(x);
  assert x > 0;
}
",
    );
    let fstr = file.to_str().expect("utf8");
    let (exit1, out1) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--analyze-proofs",
        "--allow-warnings",
        fstr,
    ]);
    assert_eq!(exit1, ExitValue::Success, "out1:\n{out1}");
    assert!(
        out1.contains("Warning: unnecessary requires clause"),
        "out1:\n{out1}"
    );
    assert!(!out1.contains("Info:"), "out1:\n{out1}");

    let (exit2, out2) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--analyze-proofs",
        "--show-hints",
        "--allow-warnings",
        fstr,
    ]);
    assert_eq!(exit2, ExitValue::Success, "out2:\n{out2}");
    assert!(
        out2.contains("Info: Consider hiding this function, which is unused by the proof: Id"),
        "out2:\n{out2}"
    );
}

#[test]
fn suggest_refactoring_and_by_proof_hints() {
    let dir = temp_dir("refactor");
    let file = write_dfy(
        &dir,
        "refactor.dfy",
        r"
opaque predicate P() { true }
method NeedsP() requires P() {}
method NoUse() { NeedsP() by { assert P() by { reveal P(); } } }
method AssertUse()
{
  assert P() by { reveal P(); }
  assert P();
}
method CallUse()
{
  assert P() by { reveal P(); }
  NeedsP();
}
",
    );
    let (exit, out) = run_bayleaf(&[
        "verify",
        "--use-basename-for-filename",
        "--show-snippets",
        "false",
        "--show-hints",
        "--isolate-assertions",
        "--suggest-proof-refactoring",
        file.to_str().expect("utf8"),
    ]);
    assert_eq!(exit, ExitValue::Success, "out:\n{out}");
    assert!(
        out.contains("This fact was only used to prove the assertion refactor.dfy(8,3)-"),
        "out:\n{out}"
    );
    assert!(
        out.contains("This fact was only used to prove the precondition of the method call refactor.dfy(13,8)"),
        "out:\n{out}"
    );
}

#[test]
fn writes_verification_coverage_report_without_timestamp() {
    let dir = temp_dir("cov");
    let report_dir = dir.join("cov_out");
    let file = write_dfy(
        &dir,
        "cov.dfy",
        r"
method M(x: int)
  requires x > 0
  ensures x >= 1
{
  assert x > 0;
}
",
    );
    let (exit, out) = run_bayleaf(&[
        "verify",
        "--verification-coverage-report",
        report_dir.to_str().expect("utf8"),
        "--no-timestamp-for-coverage-report",
        file.to_str().expect("utf8"),
    ]);
    assert_eq!(exit, ExitValue::Success, "out:\n{out}");
    let index = fs::read_to_string(report_dir.join("index_verification.html"))
        .expect("index_verification.html");
    assert!(index.contains("Verification Coverage"), "index:\n{index}");
    assert!(
        index.contains("cov.dfy_verification.html"),
        "index:\n{index}"
    );
    let page = fs::read_to_string(report_dir.join("cov.dfy_verification.html"))
        .expect("cov.dfy_verification.html");
    assert!(page.contains("class=\"fc\""), "page:\n{page}");
}

#[test]
fn pipe_z3_backend_reports_unsat_core_warnings() {
    let z3_path = ["/opt/homebrew/bin/z3", "/usr/local/bin/z3", "/usr/bin/z3"]
        .into_iter()
        .map(PathBuf::from)
        .find(|p| p.exists());
    let Some(z3_path) = z3_path else {
        return;
    };
    let dir = temp_dir("pipe");
    let file = write_dfy(
        &dir,
        "pipe.dfy",
        r"
method M(x: int)
  requires x < 10
  requires x > 0
{
  assert x > 0;
}
",
    );
    let (exit, out) = run_bayleaf(&[
        "verify",
        "--solver-path",
        z3_path.to_str().expect("utf8"),
        "--warn-redundant-assumptions",
        "--allow-warnings",
        "--show-snippets",
        "false",
        "--use-basename-for-filename",
        file.to_str().expect("utf8"),
    ]);
    assert_eq!(exit, ExitValue::Success, "out:\n{out}");
    assert!(
        out.contains("Warning: unnecessary requires clause"),
        "out:\n{out}"
    );
}

fn dafny_lit_root() -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest
        .join("../../.dafny-tests/Source/IntegrationTests/TestFiles/LitTests/LitTest/logger");
    root.exists().then_some(root)
}

fn dafny_bin() -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let bin = manifest.join("../../.dafny-bin/dafny/dafny");
    bin.exists().then_some(bin)
}

#[test]
fn oracle_logger_proof_dependency_tests() {
    let (Some(lit), Some(dafny)) = (dafny_lit_root(), dafny_bin()) else {
        return;
    };
    let cases: &[(&str, &[&str])] = &[
        (
            "ProofDependencyWarnings.dfy",
            &[
                "verify",
                "--use-basename-for-filename",
                "--allow-axioms",
                "--show-snippets",
                "false",
                "--verify-included-files",
                "--warn-contradictory-assumptions",
                "--warn-redundant-assumptions",
                "--allow-warnings",
            ],
        ),
        (
            "FunctionHidingRefactoring.dfy",
            &[
                "verify",
                "--use-basename-for-filename",
                "--show-snippets",
                "false",
                "--show-hints",
                "--isolate-assertions",
                "--suggest-proof-refactoring",
                "--type-system-refresh",
            ],
        ),
        (
            "ByProofRefactoring.dfy",
            &[
                "verify",
                "--use-basename-for-filename",
                "--show-snippets",
                "false",
                "--show-hints",
                "--isolate-assertions",
                "--suggest-proof-refactoring",
                "--type-system-refresh",
            ],
        ),
    ];

    for (name, flags) in cases {
        let path = lit.join(name);
        let pstr = path.to_str().expect("utf8");
        let mut args = flags.to_vec();
        args.push(pstr);
        let oracle = Command::new(&dafny).args(&args).output().expect("dafny");
        let oracle_out = String::from_utf8_lossy(&oracle.stdout);
        let (exit, bayleaf_out) = run_bayleaf(&args);
        assert_eq!(exit, ExitValue::Success, "{name} bayleaf:\n{bayleaf_out}");
        let normalize = |line: &str| {
            // RedundantAssumeMethod: either `assume n > 4;` (176) or `assume n > 3;` (177) is unused.
            // Z3's minimal unsat core may drop either symmetric assumption depending on solver version.
            line.replace(
                "ProofDependencies.dfy(177,11): Warning: unnecessary (or partly unnecessary) assume statement",
                "ProofDependencies.dfy(176,11): Warning: unnecessary (or partly unnecessary) assume statement",
            )
        };
        let mut bay_diags: Vec<String> = bayleaf_out
            .lines()
            .filter(|l| l.contains(": Warning:") || l.contains(": Info:"))
            .map(normalize)
            .collect();
        let mut ora_diags: Vec<String> = oracle_out
            .lines()
            .filter(|l| l.contains(": Warning:") || l.contains(": Info:"))
            .map(normalize)
            .collect();
        if *name == "FunctionHidingRefactoring.dfy" || *name == "ByProofRefactoring.dfy" {
            bay_diags.sort();
            ora_diags.sort();
        }
        assert_eq!(
            bay_diags, ora_diags,
            "{name} mismatch:\n--- bayleaf ---\n{bayleaf_out}\n--- dafny ---\n{oracle_out}"
        );
        let bay_summary = bayleaf_out
            .lines()
            .find(|l| l.starts_with("Dafny program verifier finished with"));
        let ora_summary = oracle_out
            .lines()
            .find(|l| l.starts_with("Dafny program verifier finished with"));
        assert_eq!(
            bay_summary, ora_summary,
            "{name} summary mismatch:\n--- bayleaf ---\n{bayleaf_out}\n--- dafny ---\n{oracle_out}"
        );
    }
}
