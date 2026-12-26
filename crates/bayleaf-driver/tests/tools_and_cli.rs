use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, ExitValue, SourceMap, parse_cli_args};
use bayleaf_driver::run_with_options;
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::format_dafny_source;
use bayleaf_vc::generate_vcs;

fn run(args: &[&str], stdin: Option<&str>) -> (ExitValue, String) {
    let opts = parse_cli_args(args).expect("parse args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, stdin.map(str::to_owned), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

#[test]
fn format_preserves_comments_verbatim_strings_and_is_idempotent() {
    let messy = concat!(
        "\nmethod   Test(x: int) returns (y: int)\n",
        "requires x > 0\n",
        "ensures y >= x\n",
        "{\n",
        "  /* outer /* nested { } */ comment */\n",
        "  var s := @\"multi   \n",
        "  { line }\n",
        "    verbatim \"\"quote\"\"\";\n",
        "  var c := '{';\n",
        "  var a'b' := 1;\n",
        "    if x > 1 {\n",
        "  y := x + 1; // trailing } comment\n",
        "    } else {\n",
        "        y := x;\n",
        "  }\n",
        "}\n",
    );
    let once = format_dafny_source(messy);
    let twice = format_dafny_source(&once);
    assert_eq!(once, twice, "formatter must be idempotent:\n{once}");
    assert!(once.contains("  requires x > 0\n  ensures y >= x\n"));
    assert!(once.contains("  var s := @\"multi   \n"));
    assert!(once.contains("    verbatim \"\"quote\"\"\";"));
    assert!(once.contains("  /* outer /* nested { } */ comment */"));
    assert!(once.contains("  var a'b' := 1;\n"));
    assert!(once.contains("  } else {\n    y := x;\n  }"));

    let dir = std::env::temp_dir().join(format!("bayleaf_fmt_test_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let file = dir.join("sample.dfy");
    fs::write(&file, messy).expect("write messy");
    let file_s = file.to_string_lossy().into_owned();

    // --check on unformatted file exits with FormatError (5).
    let opts_check_bad =
        parse_cli_args(["format", "--check", &file_s]).expect("parse format check");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts_check_bad, None, &mut out),
        ExitValue::FormatError
    );

    // --print writes formatted output without modifying disk file.
    let opts_print = parse_cli_args(["format", "--print", &file_s]).expect("parse print");
    let mut print_out = Vec::new();
    assert_eq!(
        run_with_options(&opts_print, None, &mut print_out),
        ExitValue::Success
    );
    assert_eq!(String::from_utf8_lossy(&print_out), once);
    assert_eq!(fs::read_to_string(&file).expect("read"), messy);

    // In-place format updates disk file; subsequent --check passes with Success (0).
    let opts_inplace = parse_cli_args(["format", &file_s]).expect("parse inplace");
    let mut empty_out = Vec::new();
    assert_eq!(
        run_with_options(&opts_inplace, None, &mut empty_out),
        ExitValue::Success
    );
    assert_eq!(fs::read_to_string(&file).expect("read formatted"), once);
    assert_eq!(
        run_with_options(&opts_check_bad, None, &mut empty_out),
        ExitValue::Success
    );

    // Invalid syntax fails safely without modifying the file, and reports disk path (not <stdin>).
    let broken = "method Broken( { {";
    fs::write(&file, broken).expect("write broken");
    let mut err_out = Vec::new();
    assert_eq!(
        run_with_options(&opts_inplace, None, &mut err_out),
        ExitValue::DafnyError
    );
    let err_s = String::from_utf8_lossy(&err_out);
    assert!(err_s.contains("sample.dfy"), "err={err_s}");
    assert!(!err_s.contains("<stdin>"), "err={err_s}");
    assert_eq!(fs::read_to_string(&file).expect("preserved"), broken);
    let _ = fs::remove_dir_all(&dir);
}

/// Dafny has no `free` clauses, so an audit stops at the syntax error.
fn assert_free_clause_is_rejected(src: &str, position: &str) {
    let src = src.replace("  ensures y == x", "  free ensures y == x");
    let (exit, txt) = run(&["audit", "--stdin"], Some(&src));
    assert_eq!(exit, ExitValue::DafnyError, "txt={txt}");
    let error = format!("{position}: Error: this symbol not expected in MethodSpec");
    assert!(txt.contains(&error), "txt={txt}");
    assert!(!txt.contains("[FreeClause]"), "txt={txt}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn audit_reports_assumptions_axioms_and_excludes_trait_stubs() {
    let src = r"
trait Printable {
  method Render() returns (s: string)
    ensures |s| >= 0
}

method {:axiom} TrustedAxiom(x: int)
  ensures x == x

method {:extern} ExternalCall(x: int)
  ensures x > 0

method {:verify false} UncheckedMethod() {
  assume false;
}

datatype Status = Ok | Fail {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): Status { this }
}

method DivergingLoop(n: int)
  decreases *
{
  var x: int :| assume x > 0;
  x :| assume x > 1;
  :- assume Ok;
  while true
    decreases *
  {
    break;
  }
}

lemma BodylessLemma(x: int)
  ensures x == x

method PlainEnsure(x: int) returns (y: int)
  ensures y == x
{
  y := x;
}
";
    let (exit, txt) = run(&["audit", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "txt={txt}");
    assert!(txt.contains("[Axiom] TrustedAxiom"), "txt={txt}");
    assert!(txt.contains("[Extern] ExternalCall"), "txt={txt}");
    assert!(txt.contains("[Unverified] UncheckedMethod"), "txt={txt}");
    assert!(
        txt.contains("[AssumeStatement] UncheckedMethod"),
        "txt={txt}"
    );
    assert!(txt.contains("[NonTermination] DivergingLoop"), "txt={txt}");
    assert_eq!(
        txt.matches("[AssumeStatement] DivergingLoop").count(),
        3,
        "expected VarInit::SuchThat, AssignSuchThat, and ExpectKind::Assume findings: {txt}"
    );
    assert!(
        txt.contains("[BodylessWithPostcondition] BodylessLemma"),
        "txt={txt}"
    );
    assert!(!txt.contains("PlainEnsure"), "txt={txt}");
    assert_free_clause_is_rejected(src, "(39,2)");
    assert!(
        !txt.contains("Printable.Render"),
        "trait abstract stub must not be flagged: {txt}"
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn audit_respects_allow_flags_and_formats_reports() {
    let src = r"
method {:axiom} TrustedAxiom(x: int)
  ensures x == x

method {:extern} ExternalCall(x: int)
  ensures x > 0

method BadAssume() {
  assume false;
}

lemma BodylessLemma(x: int)
  ensures x == x

method PlainEnsure(x: int) returns (y: int)
  ensures y == x
{
  y := x;
}

method Diverge()
  decreases *
{
}
";
    let (exit, allow_txt) = run(
        &[
            "audit",
            "--allow-axioms",
            "--allow-external-contracts",
            "--stdin",
        ],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "{allow_txt}");
    assert!(!allow_txt.contains("[Axiom]"), "{allow_txt}");
    assert!(!allow_txt.contains("[AssumeStatement]"), "{allow_txt}");
    assert!(
        !allow_txt.contains("[BodylessWithPostcondition]"),
        "{allow_txt}"
    );
    assert!(!allow_txt.contains("[Extern]"), "{allow_txt}");
    // Neither flag is about termination.
    assert!(
        allow_txt.contains("[NonTermination] Diverge"),
        "{allow_txt}"
    );
    assert_free_clause_is_rejected(src, "(16,2)");

    let (exit, md) = run(&["audit", "--report-format:markdown", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "{md}");
    assert!(md.contains("# Dafny Audit Report"));
    assert!(md.contains("| Location | Symbol | Issue | Description | Mitigation |"));

    let html_file = std::env::temp_dir().join(format!("bayleaf_audit_{}.html", std::process::id()));
    let html_arg = html_file.to_string_lossy().into_owned();
    let (exit, out) = run(
        &[
            "audit",
            "/reportFormat:html",
            &format!("/reportFile:{html_arg}"),
            "--stdin",
        ],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "{out}");
    let html = fs::read_to_string(&html_file).expect("read html audit");
    assert!(html.contains("<table>"));
    assert!(html.contains("TrustedAxiom"));
    let _ = fs::remove_file(&html_file);
}

#[test]
fn measure_complexity_and_legacy_flags_work_end_to_end() {
    let valid = r"
lemma Simple(x: int)
  ensures x + 1 > x
{}
";
    let (exit, report) = run(
        &["measure-complexity", "--iterations:3", "--stdin"],
        Some(valid),
    );
    assert_eq!(exit, ExitValue::Success, "{report}");
    assert!(report.contains("Complexity report (3 iterations):"));
    assert!(report.contains("passed 3/3"));

    let (exit, out) = run(
        &[
            "measure-complexity",
            "--iterations:1",
            "--max-resource-count:1",
            "--stdin",
        ],
        Some(valid),
    );
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("exceeded --max-resource-count"), "out={out}");

    let invalid = r"
lemma Bad(x: int)
  ensures x > 0
{}
";
    let (exit, out) = run(
        &[
            "verify",
            "--no-cache",
            "--stdin",
            "/dafnyVerify:0",
            "/randomSeed:7",
        ],
        Some(invalid),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(out.contains("0 verified, 0 errors"), "out={out}");
}

#[test]
fn fuzz_smoke_pipeline_500_cases() {
    const SEEDS: [&str; 6] = [
        "method M(x: int) returns (y: int) requires x >= 0 ensures y > x { y := x + 1; }",
        "datatype List<T> = Nil | Cons(head: T, tail: List<T>)",
        "function F(s: seq<int>): nat decreases |s| { if |s| == 0 then 0 else 1 + F(s[1..]) }",
        "class Box { var v: int constructor(x: int) { v := x; } }",
        "lemma L(m: map<int, int>) requires 1 in m ensures m[1] == m[1] {}",
        "module Mod { export provides A type A = x: int | x >= 0 }",
    ];
    const TOKENS: [&str; 12] = [
        "method ",
        "lemma ",
        "requires ",
        "ensures ",
        "{ ",
        "} ",
        "( ",
        ") ",
        "int ",
        "=> ",
        "\"str\" ",
        "/* c */ ",
    ];
    let mut rng: u64 = 0x5EED_CAFE_1234_5678;
    let opts = DafnyOptions::default();

    for case_idx in 0..500_usize {
        rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let src = if case_idx % 2 == 0 {
            let mut base = SEEDS[case_idx % SEEDS.len()].as_bytes().to_vec();
            if !base.is_empty() {
                let pos =
                    usize::try_from(rng % u64::try_from(base.len()).unwrap_or(1)).unwrap_or(0);
                let kind = rng % 4;
                if kind == 0 {
                    base.remove(pos);
                } else if kind == 1 {
                    base[pos] = b' ';
                } else if kind == 2 && pos < base.len() {
                    base.insert(pos, b';');
                }
            }
            String::from_utf8_lossy(&base).into_owned()
        } else {
            let mut soup = String::new();
            let count = usize::try_from((rng >> 8) % 18 + 1).unwrap_or(4);
            for _ in 0..count {
                rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let tidx = usize::try_from((rng >> 16) % u64::try_from(TOKENS.len()).unwrap_or(1))
                    .unwrap_or(0);
                soup.push_str(TOKENS[tidx]);
            }
            soup
        };

        let mut sources = SourceMap::new();
        let file_id = sources.add_file("fuzz_smoke.dfy", true, src.clone());
        let (tokens, lex_diags) = bayleaf_syntax::lex(file_id, &src, opts.unicode_char);
        let (program, parse_diags) = bayleaf_syntax::parse(&tokens, &opts);
        let once = format_dafny_source(&src);
        let twice = format_dafny_source(&once);
        assert_eq!(
            once, twice,
            "formatter idempotence failed on case {case_idx}"
        );

        if lex_diags.is_empty() && parse_diags.is_empty() {
            let unit = bayleaf_syntax::LoadedUnit {
                file_id,
                path: PathBuf::from("fuzz_smoke.dfy"),
                is_root: true,
                is_library: false,
                program,
                line_starts: bayleaf_syntax::line_starts(&sources, file_id),
            };
            if let Ok(resolved) = resolve_units(&[unit], &opts) {
                let rewritten = rewrite_program(&resolved, &opts);
                let boogie = translate_to_boogie(&rewritten, &opts);
                let _ = generate_vcs(&boogie, &opts, &sources);
            }
        }
    }
}

#[test]
fn experimental_doc_generates_markdown_and_html() {
    let src = r"
/// A pair of values.
datatype Pair<A, B> = Pair(first: A, second: B)

/// Increment an integer by one.
function Inc(x: int): int
  ensures Inc(x) == x + 1
{
  x + 1
}
";
    let (exit, md) = run(&["doc", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "md={md}");
    assert!(md.contains("Increment an integer by one."), "md={md}");
    assert!(md.contains("**Pair**"), "md={md}");
    assert!(md.contains("`Inc`(x: int) -> `int`"), "md={md}");

    let (exit, html) = run(&["doc", "--report-format:html", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "html={html}");
    assert!(html.contains("<!DOCTYPE html>"), "html={html}");
    assert!(html.contains("<title>&lt;stdin&gt;</title>"), "html={html}");
    assert!(html.contains("Inc"), "html={html}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn experimental_generate_tests_emits_parseable_dafny_tests() {
    let src = r"
module Math {
  function Add(a: int, b: int): int { a + b }
}
method Echo(s: string) returns (out: string) { out := s; }
";
    let (exit, gen_s) = run(&["generate-tests", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "gen={gen_s}");
    assert!(gen_s.contains("method {:test}"), "gen={gen_s}");
    assert!(gen_s.contains("Math.Add("), "gen={gen_s}");
    assert!(gen_s.contains("Echo("), "gen={gen_s}");

    let mut sources = SourceMap::new();
    let fid = sources.add_file("gen.dfy", true, gen_s.clone());
    let (toks, lex_d) = bayleaf_syntax::lex(fid, &gen_s, true);
    let (_, parse_d) = bayleaf_syntax::parse(&toks, &DafnyOptions::default());
    assert!(lex_d.is_empty(), "lex={lex_d:?}");
    assert!(parse_d.is_empty(), "parse={parse_d:?}");
}

#[test]
fn experimental_find_dead_code_detects_unreachable_and_vacuous() {
    let src = r"
predicate AlwaysTrue(x: int) { true }

method Unreachable(x: int) returns (y: int) {
  y := x;
  return;
  y := x + 1;
}

method DeadBranch(x: int) {
  if false {
    print x;
  }
}

method Vacuous(x: int)
  requires AlwaysTrue(x) && x > 0 && x < 0
{
}
";
    let (exit, s) = run(&["find-dead-code", "--no-cache", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::Success, "out={s}");
    assert!(s.contains("Unreachable statement"), "out={s}");
    assert!(s.contains("Unreachable then-branch"), "out={s}");
    assert!(
        s.contains("Precondition of `Vacuous` is unsatisfiable"),
        "out={s}"
    );
    assert!(
        s.contains("Dead code analysis complete: 3 finding(s)."),
        "out={s}"
    );

    // Missing input file propagates PreprocessingError (1), not DafnyError (2).
    let (exit, out) = run(&["doc"], None);
    assert_eq!(exit, ExitValue::PreprocessingError, "out={out}");
}

#[test]
fn find_dead_code_reports_findings_in_declaration_order_for_any_core_count() {
    let mut src = String::new();
    let mut expected = Vec::new();
    for i in 0..6 {
        // Every other precondition is satisfiable, so a shifted verdict would be visible.
        let contradiction = if i % 2 == 0 { "&& x < 0" } else { "" };
        let _ = writeln!(
            src,
            "method M{i}(x: int) requires x > {i} {contradiction} {{ if false {{ print x; }} }}"
        );
        let _ = writeln!(
            src,
            "function F{i}(x: int): int requires x > {i} {contradiction} {{ x }}"
        );
        expected.push("Unreachable then-branch (`if false`)".to_owned());
        if i % 2 == 0 {
            expected.push(format!(
                "Precondition of `M{i}` is unsatisfiable (vacuous dead code)"
            ));
        }
    }
    for i in (0..6).step_by(2) {
        expected.push(format!(
            "Precondition of `F{i}` is unsatisfiable (vacuous dead code)"
        ));
    }
    for cores in ["1", "4"] {
        let args = ["find-dead-code", "--no-cache", "--cores", cores, "--stdin"];
        let (exit, out) = run(&args, Some(&src));
        assert_eq!(exit, ExitValue::Success, "out={out}");
        let found: Vec<&str> = out
            .lines()
            .filter_map(|l| l.split_once("[DeadCode] ").map(|(_, msg)| msg))
            .collect();
        assert_eq!(found, expected, "cores={cores}");
    }
}

/// The probes share one program, but none may use the contradiction of another one.
#[test]
fn find_dead_code_keeps_the_probes_apart() {
    let src = "
predicate P(x: int) requires x < x { true }
lemma Contradiction(x: int) requires x < x {}
method Caller(x: int) requires (Contradiction(x); x > 0) {}
method Uses(x: int) requires x < x && P(x) {}
method Satisfiable(x: int) requires x > 0 { if x > 1 { Contradiction(x); } }
";
    let args = ["find-dead-code", "--no-cache", "--stdin"];
    let (exit, out) = run(&args, Some(src));
    assert_eq!(exit, ExitValue::Success, "out={out}");
    let vacuous: Vec<&str> = out
        .lines()
        .filter_map(|l| l.split_once("Precondition of `"))
        .filter_map(|(_, rest)| rest.split('`').next())
        .collect();
    assert_eq!(vacuous, ["Contradiction", "Uses", "P"], "out={out}");
}

/// At this depth the probes need more than the 2 MiB default stack of a test thread.
#[test]
fn find_dead_code_handles_deep_preconditions() {
    // Unoptimized stack frames are several times larger.
    let depth = if cfg!(debug_assertions) { 100 } else { 2000 };
    let sum = format!("x{}", " + 1".repeat(depth));
    let src = format!(
        "method A(x: int) requires {sum} > 0 && x < -{} {{}}\nmethod B(x: int) requires {sum} > 0 {{}}\n",
        depth + 5
    );
    let args = ["find-dead-code", "--no-cache", "--cores", "4", "--stdin"];
    // The front end recurses too, and a test thread has less stack than the main thread.
    let (exit, out) = std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || run(&args, Some(&src)))
        .expect("spawn")
        .join()
        .expect("analysis");
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Precondition of `A` is unsatisfiable")
            && out.contains("Dead code analysis complete: 1 finding(s)."),
        "out={out}"
    );
}

#[test]
fn experimental_merge_coverage_reports_merges_csvs_rfc4180() {
    let dir = std::env::temp_dir().join(format!("bayleaf_cov_merge_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let f1 = dir.join("c1.csv");
    let f2 = dir.join("c2.csv");
    let out_file = dir.join("merged.csv");
    fs::write(
        &f1,
        "Location,Hits\nfoo.dfy:10,2\n\"foo.dfy(20,5)\",1\nfoo.dfy:20,0\n",
    )
    .expect("write c1");
    fs::write(
        &f2,
        "Location,Hits\nfoo.dfy:10,3\n\"foo.dfy(20,5)\",4\nfoo.dfy:30,1\n",
    )
    .expect("write c2");

    let opts = parse_cli_args([
        "merge-coverage-reports",
        "-o",
        &out_file.to_string_lossy(),
        &f1.to_string_lossy(),
        &f2.to_string_lossy(),
    ])
    .expect("parse merge");
    let mut out = Vec::new();
    assert_eq!(run_with_options(&opts, None, &mut out), ExitValue::Success);
    let merged = fs::read_to_string(&out_file).expect("read merged");
    assert!(merged.contains("Location,Hits"), "merged={merged}");
    assert!(merged.contains("foo.dfy:10,5"), "merged={merged}");
    assert!(merged.contains("\"foo.dfy(20,5)\",5"), "merged={merged}");
    assert!(merged.contains("foo.dfy:20,0"), "merged={merged}");
    assert!(merged.contains("foo.dfy:30,1"), "merged={merged}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn verify_propagates_bprint_and_log_write_errors() {
    let dir = std::env::temp_dir().join(format!("bayleaf_io_err_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    // Pointing --bprint / --log-format at an existing directory triggers an I/O write error.
    let dir_s = dir.to_string_lossy().into_owned();
    let src = "lemma Ok() ensures true {}\n";

    let (exit, out) = run(
        &["verify", "--no-cache", "--bprint", &dir_s, "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::PreprocessingError, "out={out}");

    let log_arg = format!("text;LogFileName={dir_s}");
    let (exit, out) = run(
        &["verify", "--no-cache", "--log-format", &log_arg, "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::PreprocessingError, "out={out}");

    let _ = fs::remove_dir_all(&dir);
}
