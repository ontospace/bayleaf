mod bench;
mod corpus;
mod corrected;
mod diff;
mod lit;
mod process;
mod verification_oracle;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

fn arg_dir_or(args: &[String], default: impl FnOnce() -> PathBuf) -> PathBuf {
    let mut skip_next = false;
    for arg in args {
        if skip_next {
            skip_next = false;
            continue;
        }
        if matches!(
            arg.as_str(),
            "--seeds"
                | "--corpus"
                | "--targets"
                | "--diff-tsv"
                | "--base"
                | "--out"
                | "--limit"
                | "--timeout"
                | "--workers"
                | "--count"
                | "--seed"
                | "--known-diffs"
                | "--suites"
        ) {
            skip_next = true;
            continue;
        }
        if !arg.starts_with('-') && arg.parse::<usize>().is_err() {
            return PathBuf::from(arg);
        }
    }
    default()
}

fn flag_value(args: &[String], flag: &str) -> Option<String> {
    if let Some(pos) = args.iter().position(|a| a == flag) {
        return args.get(pos + 1).cloned();
    }
    let prefix = format!("{flag}=");
    args.iter()
        .find_map(|a| a.strip_prefix(&prefix).map(str::to_owned))
}

fn default_upstream_dir() -> PathBuf {
    PathBuf::from(".dafny-tests/Source/IntegrationTests/TestFiles/LitTests/LitTest")
}

fn default_corpus_dir() -> PathBuf {
    if let Ok(env_dir) = env::var("BAYLEAF_CORPUS_DIR")
        && !env_dir.trim().is_empty()
    {
        return PathBuf::from(env_dir);
    }
    let upstream_sample = default_upstream_dir().join("dafny1");
    if upstream_sample.exists() {
        return upstream_sample;
    }
    PathBuf::from("corpus")
}

fn find_stdlib_doo() -> Option<PathBuf> {
    env::var("BAYLEAF_STDLIB_DOO")
        .ok()
        .into_iter()
        .chain(
            [
                ".dafny-bin/dafny/DafnyStandardLibraries.doo",
                "/opt/homebrew/opt/dafny/libexec/DafnyStandardLibraries.doo",
                "/usr/local/opt/dafny/libexec/DafnyStandardLibraries.doo",
            ]
            .map(str::to_owned),
        )
        .map(PathBuf::from)
        .find(|p| p.exists())
}

fn find_bayleaf_bin() -> PathBuf {
    let raw = if let Ok(env_bin) = env::var("BAYLEAF_BIN")
        && !env_bin.trim().is_empty()
    {
        PathBuf::from(env_bin)
    } else {
        let exe = env::current_exe().expect("current_exe");
        let dir = exe.parent().expect("parent");
        let candidate = dir.join("bayleaf");
        if candidate.exists() {
            candidate
        } else {
            PathBuf::from("target/release/bayleaf")
        }
    };
    std::path::absolute(&raw).unwrap_or(raw)
}

fn parse_usize_flag(args: &[String], flag: &str) -> Option<usize> {
    flag_value(args, flag).and_then(|v| v.parse::<usize>().ok())
}

fn parse_u64_flag(args: &[String], flag: &str) -> Option<u64> {
    flag_value(args, flag).and_then(|v| v.parse::<u64>().ok())
}

fn parse_targets_arg(args: &[String]) -> Vec<String> {
    flag_value(args, "--targets").map_or_else(
        || vec!["rs".to_owned(), "js".to_owned()],
        |raw| {
            raw.split(',')
                .map(|s| s.trim().to_ascii_lowercase())
                .filter(|s| !s.is_empty())
                .collect()
        },
    )
}

fn parse_seeds_arg(args: &[String]) -> Option<usize> {
    let pos = args.iter().position(|a| a == "--seeds")?;
    Some(
        args.get(pos + 1)
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(10),
    )
}

fn check_stdlib(bayleaf_bin: &Path, doo_path: &Path) -> bool {
    let stdlib_start = Instant::now();
    let res = Command::new(bayleaf_bin)
        .arg("resolve")
        .arg(doo_path)
        .output()
        .expect("run bayleaf on stdlib");
    let stdlib_elapsed = stdlib_start.elapsed();
    if res.status.success() {
        println!(
            "DafnyStandardLibraries.doo: PASS in {:.1}ms",
            stdlib_elapsed.as_secs_f64() * 1000.0
        );
        true
    } else {
        eprintln!(
            "DafnyStandardLibraries.doo: FAIL\n{}",
            String::from_utf8_lossy(&res.stdout)
        );
        false
    }
}

#[allow(clippy::too_many_lines)]
fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let has = |flag: &str| args.iter().any(|a| a == flag);
    let smoke_only = has("--smoke-only");
    let bench = has("--bench");
    let upstream_parse = has("--upstream-parse");
    let verify_lit = has("--verify-lit");
    let strict_lit_counts = has("--strict-lit-counts");
    let comp_lit = has("--comp-lit");
    let verify_mode = has("--verify");
    let mutation_mode = has("--mutation");
    let diff_fixtures = has("--diff-fixtures");
    let diff_corpus = has("--diff-corpus");
    let diff_mutate = has("--diff-mutate");
    let diff_tsv = flag_value(&args, "--diff-tsv");
    let cold_flag = has("--cold");
    let bench_verify = has("--bench-verify");
    let bench_parity = has("--bench-parity");
    let compare_dafny = has("--compare-dafny");
    let allow_failures = has("--allow-failures");
    let seeds_count = parse_seeds_arg(&args);
    let targets = parse_targets_arg(&args);

    for arg in &args {
        if arg.starts_with('-')
            && !matches!(
                arg.as_str(),
                "--smoke-only"
                    | "--bench"
                    | "--upstream-parse"
                    | "--verify-lit"
                    | "--strict-lit-counts"
                    | "--comp-lit"
                    | "--verify"
                    | "--mutation"
                    | "--diff-fixtures"
                    | "--diff-corpus"
                    | "--diff-mutate"
                    | "--diff-tsv"
                    | "--base"
                    | "--out"
                    | "--limit"
                    | "--timeout"
                    | "--workers"
                    | "--cold"
                    | "--count"
                    | "--seed"
                    | "--known-diffs"
                    | "--strict-diffs"
                    | "--suites"
                    | "--bench-verify"
                    | "--bench-parity"
                    | "--compare-dafny"
                    | "--allow-failures"
                    | "--seeds"
                    | "--corpus"
                    | "--targets"
            )
            && !arg.starts_with("--corpus=")
            && !arg.starts_with("--targets=")
            && !arg.starts_with("--diff-tsv=")
            && !arg.starts_with("--base=")
            && !arg.starts_with("--out=")
            && !arg.starts_with("--limit=")
            && !arg.starts_with("--timeout=")
            && !arg.starts_with("--workers=")
            && !arg.starts_with("--count=")
            && !arg.starts_with("--seed=")
            && !arg.starts_with("--known-diffs=")
            && !arg.starts_with("--suites=")
        {
            eprintln!("Unknown compat-harness flag: {arg}");
            return ExitCode::FAILURE;
        }
    }

    let bayleaf_bin = find_bayleaf_bin();
    println!(
        "compat-harness using bayleaf binary: {}",
        bayleaf_bin.display()
    );

    if diff_fixtures {
        let timeout_secs = parse_u64_flag(&args, "--timeout").unwrap_or(30);
        let out_path = flag_value(&args, "--out").map(PathBuf::from);
        let known_diffs = flag_value(&args, "--known-diffs").map(PathBuf::from);
        let strict_diffs = has("--strict-diffs");
        return diff::run_diff_fixtures(
            &bayleaf_bin,
            timeout_secs,
            out_path.as_deref(),
            known_diffs.as_deref(),
            strict_diffs,
        );
    }

    if let Some(tsv_str) = diff_tsv {
        let Some(base_str) = flag_value(&args, "--base") else {
            eprintln!("--diff-tsv requires --base <dir>");
            return ExitCode::FAILURE;
        };
        let timeout_secs = parse_u64_flag(&args, "--timeout").unwrap_or(30);
        let limit = parse_usize_flag(&args, "--limit");
        let workers = parse_usize_flag(&args, "--workers");
        let out_path = flag_value(&args, "--out").map(PathBuf::from);
        let known_diffs = flag_value(&args, "--known-diffs").map(PathBuf::from);
        let strict_diffs = has("--strict-diffs");
        return diff::run_diff_tsv(
            &bayleaf_bin,
            Path::new(&tsv_str),
            Path::new(&base_str),
            diff::TsvRunOptions {
                out_json: out_path.as_deref(),
                limit,
                timeout_secs,
                workers,
                cold: cold_flag,
                known_diffs: known_diffs.as_deref(),
                strict_diffs,
                suites: None,
            },
        );
    }

    if diff_corpus {
        let base_path = flag_value(&args, "--base").map(PathBuf::from);
        let timeout_secs = parse_u64_flag(&args, "--timeout").unwrap_or(90);
        let limit = parse_usize_flag(&args, "--limit");
        let workers = parse_usize_flag(&args, "--workers");
        let out_path = flag_value(&args, "--out").map(PathBuf::from);
        let known_diffs = flag_value(&args, "--known-diffs").map(PathBuf::from);
        let strict_diffs = has("--strict-diffs");
        let suites: Option<Vec<String>> = flag_value(&args, "--suites").map(|raw| {
            raw.split(',')
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
                .collect()
        });
        return diff::run_diff_corpus(
            &bayleaf_bin,
            base_path.as_deref(),
            diff::TsvRunOptions {
                out_json: out_path.as_deref(),
                limit,
                timeout_secs,
                workers,
                cold: cold_flag,
                known_diffs: known_diffs.as_deref(),
                strict_diffs,
                suites: suites.as_deref(),
            },
        );
    }

    if diff_mutate {
        let count = parse_usize_flag(&args, "--count").unwrap_or(40);
        let seed = parse_u64_flag(&args, "--seed").unwrap_or(1);
        let timeout_secs = parse_u64_flag(&args, "--timeout").unwrap_or(30);
        let corpus_opt = flag_value(&args, "--corpus").map(PathBuf::from);
        return diff::run_diff_mutate(
            &bayleaf_bin,
            corpus_opt.as_deref(),
            count,
            seed,
            timeout_secs,
        );
    }

    if !process::run_smoke_checks(&bayleaf_bin) {
        return ExitCode::FAILURE;
    }

    if smoke_only {
        println!("Smoke checks passed.");
        return ExitCode::SUCCESS;
    }

    if upstream_parse {
        return lit::run_upstream_parse(
            &bayleaf_bin,
            &arg_dir_or(&args, default_upstream_dir),
            allow_failures,
        );
    }

    if verify_lit {
        return lit::run_verify_lit(
            &bayleaf_bin,
            &arg_dir_or(&args, default_upstream_dir),
            allow_failures,
            strict_lit_counts,
        );
    }

    if bench_parity {
        return bench::run_parity_benchmark(&bayleaf_bin, &arg_dir_or(&args, default_upstream_dir));
    }

    if comp_lit {
        return lit::run_comp_lit(
            &bayleaf_bin,
            &arg_dir_or(&args, default_upstream_dir),
            &targets,
            allow_failures,
        );
    }

    let corpus_dir = flag_value(&args, "--corpus")
        .map_or_else(|| arg_dir_or(&args, default_corpus_dir), PathBuf::from);

    let mut files = Vec::new();
    corpus::collect_dfy_files(&corpus_dir, &mut files);
    files.sort();

    if files.is_empty() {
        eprintln!(
            "No .dfy files found under {} (set --corpus or BAYLEAF_CORPUS_DIR)",
            corpus_dir.display()
        );
        return ExitCode::FAILURE;
    }

    if verify_mode {
        return corpus::run_verify_corpus(&bayleaf_bin, &files, compare_dafny);
    }

    if mutation_mode {
        return corpus::run_mutation_checks(&bayleaf_bin, &files);
    }

    if let Some(n_seeds) = seeds_count {
        return corpus::run_seed_parity(&bayleaf_bin, &files, n_seeds);
    }

    if bench_verify {
        return bench::run_verify_benchmark(&bayleaf_bin, &files);
    }

    run_resolve_corpus(&bayleaf_bin, &files, bench)
}

fn run_resolve_corpus(bayleaf_bin: &Path, files: &[PathBuf], bench: bool) -> ExitCode {
    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let start_bayleaf = Instant::now();
    for file in files {
        let extra = fs::read_to_string(file).map_or_default(|s| corpus::detect_flags_in_source(&s));
        let out = Command::new(bayleaf_bin)
            .arg("resolve")
            .args(&extra)
            .arg(file)
            .output()
            .expect("failed to execute bayleaf");
        if out.status.success() {
            passed += 1;
        } else {
            failed += 1;
            let stdout = String::from_utf8_lossy(&out.stdout);
            eprintln!("FAIL ({}):\n{}", file.display(), stdout.trim_end());
        }
    }
    let bayleaf_elapsed = start_bayleaf.elapsed();

    println!(
        "Corpus parse/resolve: {passed}/{} passed, {failed} failed in {:.3}s",
        files.len(),
        bayleaf_elapsed.as_secs_f64()
    );

    if let Some(doo_path) = find_stdlib_doo()
        && !check_stdlib(bayleaf_bin, &doo_path)
    {
        failed += 1;
    }

    if bench && !bench::run_resolve_benchmark(bayleaf_bin, files) {
        failed += 1;
    }

    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
