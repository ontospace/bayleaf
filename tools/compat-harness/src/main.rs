mod bench;
mod corpus;
mod lit;
mod process;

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
        if matches!(arg.as_str(), "--seeds" | "--corpus" | "--targets") {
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
    if let Ok(env_doo) = env::var("BAYLEAF_STDLIB_DOO") {
        let p = PathBuf::from(env_doo);
        if p.exists() {
            return Some(p);
        }
    }
    for candidate in [
        "/opt/homebrew/opt/dafny/libexec/DafnyStandardLibraries.doo",
        "/usr/local/opt/dafny/libexec/DafnyStandardLibraries.doo",
        "/opt/homebrew/Cellar/dafny/4.11.0/libexec/DafnyStandardLibraries.doo",
        "/usr/local/Cellar/dafny/4.11.0/libexec/DafnyStandardLibraries.doo",
    ] {
        let p = PathBuf::from(candidate);
        if p.exists() {
            return Some(p);
        }
    }
    None
}

fn find_bayleaf_bin() -> PathBuf {
    let exe = env::current_exe().expect("current_exe");
    let dir = exe.parent().expect("parent");
    let candidate = dir.join("bayleaf");
    if candidate.exists() {
        return candidate;
    }
    PathBuf::from("target/release/bayleaf")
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
    let smoke_only = args.iter().any(|a| a == "--smoke-only");
    let bench = args.iter().any(|a| a == "--bench");
    let upstream_parse = args.iter().any(|a| a == "--upstream-parse");
    let verify_lit = args.iter().any(|a| a == "--verify-lit");
    let comp_lit = args.iter().any(|a| a == "--comp-lit");
    let verify_mode = args.iter().any(|a| a == "--verify");
    let mutation_mode = args.iter().any(|a| a == "--mutation");
    let bench_verify = args.iter().any(|a| a == "--bench-verify");
    let bench_parity = args.iter().any(|a| a == "--bench-parity");
    let compare_dafny = args.iter().any(|a| a == "--compare-dafny");
    let allow_failures = args.iter().any(|a| a == "--allow-failures");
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
                    | "--comp-lit"
                    | "--verify"
                    | "--mutation"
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
