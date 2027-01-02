use std::fmt::Write as _;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, ExitValue, SourceMap, parse_cli_args};
use bayleaf_driver::run_with_options;
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_prepared_vcs};
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::prepare_vcs_for_ast_subset;

const CHILD_ENV: &str = "BAYLEAF_PROVER_PASS_CHILD";

/// Many small VCs: some the prover can discharge, some that need Z3, some that fail.
fn mixed_source() -> String {
    let mut src = String::new();
    for i in 0..8 {
        let _ = writeln!(
            src,
            "method M{i}(x: int, y: int) returns (r: int)\n  requires x > {i}\n  ensures r > {i}\n{{\n  r := x;\n  assert x > {i};\n  assert x * y == y * x;\n  assert y != {i};\n}}"
        );
    }
    src
}

#[test]
fn output_is_the_same_for_any_core_count_with_and_without_batches() {
    let src = mixed_source();
    for extra in [&[][..], &["--isolate-assertions"][..]] {
        let outputs: Vec<(ExitValue, String)> = ["1", "4"]
            .into_iter()
            .map(|cores| {
                let mut args = vec!["verify", "--no-cache", "--cores", cores, "--stdin"];
                args.extend_from_slice(extra);
                let opts = parse_cli_args(&args).expect("parse args");
                let mut out = Vec::new();
                let exit = run_with_options(&opts, Some(src.clone()), &mut out);
                (exit, String::from_utf8_lossy(&out).into_owned())
            })
            .collect();
        assert_eq!(outputs[0], outputs[1], "extra={extra:?}");
        assert_eq!(outputs[0].0, ExitValue::VerificationError);
        assert_eq!(
            outputs[0]
                .1
                .matches("assertion could not be proved")
                .count(),
            8,
            "out={}",
            outputs[0].1
        );
    }
}

/// The cache root comes from the environment, so the cached half runs in a child process.
#[test]
fn unbatched_vcs_hit_the_cache_before_the_prover() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let guard =
        TempDir(std::env::temp_dir().join(format!("bayleaf_prover_pass_{}", std::process::id())));
    let dir = &guard.0;
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).expect("create cache root");
    let output = Command::new(std::env::current_exe().expect("test binary"))
        .args(["--exact", "cached_vcs_skip_the_prover_child", "--ignored"])
        .env(CHILD_ENV, "1")
        .env("BAYLEAF_CACHE_DIR", dir)
        .output()
        .expect("run child test");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
#[ignore = "runs as a child of unbatched_vcs_hit_the_cache_before_the_prover"]
fn cached_vcs_skip_the_prover_child() {
    if std::env::var_os(CHILD_ENV).is_none() {
        return;
    }
    let opts = DafnyOptions {
        isolate_assertions: true,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(mixed_source()), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let boogie = translate_to_boogie(&rewrite_program(&resolved, &opts), &opts);
    let solve = || {
        let calls = AtomicUsize::new(0);
        let skip = std::collections::HashSet::<String>::new();
        let mut prepared = prepare_vcs_for_ast_subset(&boogie, &opts, &sources, &skip);
        assert!(prepared.batches.is_empty());
        let (report, stats) = solve_prepared_vcs(&mut prepared, &opts, |_, _, _| {
            calls.fetch_add(1, Ordering::Relaxed);
            false
        });
        let results: Vec<(Z3Status, Vec<usize>)> = report
            .results
            .into_iter()
            .map(|r| (r.status, r.failing_assertions))
            .collect();
        (results, stats.cache_hits, calls.into_inner())
    };
    let (cold, cold_hits, cold_calls) = solve();
    assert_eq!((cold_hits, cold_calls), (0, cold.len()));
    let (warm, warm_hits, warm_calls) = solve();
    assert_eq!(warm, cold);
    // Z3 answers the failing VCs with "incomplete", and such verdicts are never stored.
    let proved = cold.iter().filter(|r| r.0 == Z3Status::Unsat).count();
    assert_eq!((cold.len(), proved), (32, 24));
    assert_eq!((warm_hits, warm_calls), (proved, cold.len() - proved));
}

#[test]
fn initialized_array_bounds_survive_partial_proof_discharge() {
    let source = r"method Bound(values: array<nat>) returns (v: int)
  ensures values.Length == 0 ==> v == -1
  ensures values.Length > 0 ==> forall i :: 0 <= i < values.Length ==> values[i] <= v
  ensures values.Length > 0 ==> v in values[..]
{
  if values.Length == 0 { return -1; }
  v := values[0];
  var count := 1;
  while count < values.Length
    invariant 1 <= count <= values.Length
    invariant v in values[..]
    invariant forall j :: 0 <= j < count ==> values[j] <= v
  {
    if values[count] > v { v := values[count]; }
    count := count + 1;
  }
}
method Observe() {
  var a := new nat[][1,2,3,50,5,51];
  var m := Bound(a);
  assert m == 51;
}
";
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache"]).expect("options");
    let check = |input: String, expected: ExitValue, diagnostics: &str| {
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(input), &mut out);
        let text = String::from_utf8(out).expect("output");
        assert_eq!(exit, expected, "{text}");
        assert_eq!(text, diagnostics);
    };
    check(
        source.to_owned(),
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        source.replace("m == 51", "m == 50"),
        ExitValue::VerificationError,
        r"<stdin>(21,2): Error: assertion could not be proved
   |
21 |   assert m == 50;
   |   ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
",
    );
}
