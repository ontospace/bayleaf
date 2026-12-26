use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::corpus::detect_flags_in_source;

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run_verify_benchmark(bayleaf: &Path, files: &[PathBuf]) -> ExitCode {
    let sample: Vec<(PathBuf, Vec<&'static str>)> = files
        .iter()
        .filter_map(|f| {
            let src = fs::read_to_string(f).ok()?;
            if src.contains("Std.") || src.lines().count() > 500 {
                return None;
            }
            let flags = detect_flags_in_source(&src);
            Some((f.clone(), flags))
        })
        .take(10)
        .collect();
    if sample.is_empty() {
        eprintln!("No <= 500L sample files found.");
        return ExitCode::FAILURE;
    }

    let cache_dir = env::temp_dir().join(format!("bayleaf-bench-cache-{}", std::process::id()));
    let _ = fs::remove_dir_all(&cache_dir);
    let _guard = TempDirGuard(cache_dir.clone());

    let b_cold_start = Instant::now();
    for (f, extra) in &sample {
        let out = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(extra)
            .arg("--no-cache")
            .arg(f)
            .output()
            .expect("run bayleaf cold verify");
        if !out.status.success() {
            eprintln!("Cold verify failed on {}", f.display());
            return ExitCode::FAILURE;
        }
    }
    let b_cold = b_cold_start.elapsed().as_secs_f64();

    // Prime cache once, then measure warm.
    for (f, extra) in &sample {
        let out = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(extra)
            .arg(f)
            .output()
            .expect("run bayleaf warm prime");
        if !out.status.success() {
            eprintln!("Warm prime verify failed on {}", f.display());
            return ExitCode::FAILURE;
        }
    }
    let b_warm_start = Instant::now();
    for (f, extra) in &sample {
        let out = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(extra)
            .arg(f)
            .output()
            .expect("run bayleaf warm verify");
        if !out.status.success() {
            eprintln!("Warm verify failed on {}", f.display());
            return ExitCode::FAILURE;
        }
    }
    let b_warm = b_warm_start.elapsed().as_secs_f64();

    let d_start = Instant::now();
    for (f, extra) in &sample {
        let out = Command::new("dafny")
            .arg("verify")
            .args(extra)
            .arg(f)
            .output()
            .expect("run dafny verify");
        if !out.status.success() {
            eprintln!("Dafny verify failed on {}", f.display());
            return ExitCode::FAILURE;
        }
    }
    let d_elapsed = d_start.elapsed().as_secs_f64();

    let cold_speedup = d_elapsed / b_cold.max(1e-6);
    let warm_speedup = d_elapsed / b_warm.max(1e-6);
    println!(
        "Verify benchmark ({} files <=500L): dafny={d_elapsed:.3}s | bayleaf cold={b_cold:.3}s ({cold_speedup:.1}x) | bayleaf warm={b_warm:.3}s ({warm_speedup:.1}x)",
        sample.len()
    );
    ExitCode::SUCCESS
}

pub fn run_resolve_benchmark(bayleaf: &Path, files: &[PathBuf]) -> bool {
    let sample: Vec<(PathBuf, Vec<&'static str>)> = files
        .iter()
        .take(10)
        .filter_map(|f| {
            let src = fs::read_to_string(f).ok()?;
            Some((f.clone(), detect_flags_in_source(&src)))
        })
        .collect();
    if sample.is_empty() {
        return true;
    }
    let b_start = Instant::now();
    for (f, extra) in &sample {
        let out = Command::new(bayleaf)
            .arg("resolve")
            .args(extra)
            .arg(f)
            .output()
            .expect("run bayleaf resolve");
        if !out.status.success() {
            eprintln!("Bayleaf resolve failed on {}", f.display());
            return false;
        }
    }
    let b_elapsed = b_start.elapsed();

    let d_start = Instant::now();
    for (f, extra) in &sample {
        let out = Command::new("dafny")
            .arg("resolve")
            .args(extra)
            .arg(f)
            .output()
            .expect("run dafny resolve");
        if !out.status.success() {
            eprintln!("Dafny resolve failed on {}", f.display());
            return false;
        }
    }
    let d_elapsed = d_start.elapsed();

    let speedup = d_elapsed.as_secs_f64() / b_elapsed.as_secs_f64().max(1e-6);
    println!(
        "Resolve benchmark ({} files): bayleaf={:.3}s vs dafny={:.3}s ({speedup:.1}x)",
        sample.len(),
        b_elapsed.as_secs_f64(),
        d_elapsed.as_secs_f64(),
    );
    true
}

pub fn run_parity_benchmark(bayleaf: &Path, root: &Path) -> ExitCode {
    const BENCH_FILES: [&str; 10] = [
        "dafny0/DTypes.dfy",
        "dafny0/LegacyConversions.dfy",
        "git-issues/git-issue-867.dfy",
        "dafny0/MultiSets.dfy",
        "dafny3/Inc.dfy",
        "VSI-Benchmarks/b3.dfy",
        "dafny1/PriorityQueue.dfy",
        "wishlist/git-issue-6158.dfy",
        "ghost/Aliasing.dfy",
        "vstte2012/Combinators.dfy",
    ];
    if !root.exists() {
        eprintln!(
            "Upstream Dafny LitTest directory not found at {}.",
            root.display()
        );
        return ExitCode::FAILURE;
    }

    println!(
        "{:<32} {:>9} {:>9} {:>8}  {:>6}",
        "File", "bayleaf", "dafny", "speedup", "rc"
    );
    println!("{}", "-".repeat(72));
    let mut ratios: Vec<f64> = Vec::new();
    let mut ran = 0_usize;
    for rel in BENCH_FILES {
        let file = root.join(rel);
        if !file.exists() {
            println!("{rel:<32} (missing)");
            continue;
        }
        let text = fs::read_to_string(&file).unwrap_or_default();
        let meta = crate::lit::analyze_lit_runs(&text, false);
        let mut flags = crate::lit::extract_upstream_flags_for_lines(&file, &meta.flag_lines);
        if !flags.iter().any(|f| f.starts_with("--allow-axioms")) {
            flags.push("--allow-axioms".to_owned());
        }
        if !flags
            .iter()
            .any(|f| f.starts_with("--verification-time-limit"))
        {
            flags.push("--verification-time-limit:15".to_owned());
        }

        let b_start = Instant::now();
        let b_out = Command::new(bayleaf)
            .arg("verify")
            .arg("--no-cache")
            .args(&flags)
            .arg(&file)
            .output()
            .expect("run bayleaf parity bench");
        let b_ms = b_start.elapsed().as_secs_f64() * 1000.0;
        let b_rc = b_out.status.code().unwrap_or(-1);

        let d_start = Instant::now();
        let d_out = Command::new("dafny")
            .arg("verify")
            .args(&flags)
            .arg(&file)
            .output()
            .expect("run dafny parity bench");
        let d_ms = d_start.elapsed().as_secs_f64() * 1000.0;
        let d_rc = d_out.status.code().unwrap_or(-1);

        let ratio = d_ms / b_ms.max(1.0);
        ratios.push(ratio);
        ran += 1;
        let rc_label = if b_rc == d_rc {
            format!("{b_rc}={d_rc}")
        } else {
            format!("{b_rc}!{d_rc}")
        };
        println!("{rel:<32} {b_ms:>7.0}ms {d_ms:>7.0}ms {ratio:>7.2}x  {rc_label:>6}");
    }
    if ran > 0 {
        #[allow(clippy::cast_precision_loss)]
        let geo = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ran as f64).exp();
        println!("{}", "-".repeat(72));
        println!("Geometric mean speedup ({ran} files): {geo:.2}x (bayleaf vs upstream dafny)");
    }
    ExitCode::SUCCESS
}
