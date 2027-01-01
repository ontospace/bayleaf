use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

#[allow(clippy::too_many_lines)]
pub fn run_verify_corpus(bayleaf: &Path, files: &[PathBuf], compare_dafny: bool) -> ExitCode {
    let oracle = if compare_dafny {
        let Some(path) = crate::diff::resolve_dafny_oracle() else {
            eprintln!(
                "Dafny oracle not found. Set BAYLEAF_DAFNY_BIN, run `just setup-dafny`, or put `dafny` on PATH."
            );
            return ExitCode::FAILURE;
        };
        Some(path)
    } else {
        None
    };

    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let mut failures = Vec::new();
    let started = Instant::now();

    for file in files {
        let src = fs::read_to_string(file).unwrap_or_default();
        let is_std = src.contains("Std.");
        let mut extra = detect_flags_in_source(&src);
        extra.push("--no-cache");
        extra.push("--verification-time-limit:5");
        let f_start = Instant::now();
        let out = Command::new(bayleaf)
            .arg("verify")
            .args(&extra)
            .arg(file)
            .output()
            .expect("execute bayleaf");
        let f_secs = f_start.elapsed().as_secs_f64();
        if f_secs > 1.5 {
            eprintln!("  SLOW ({f_secs:.2}s): {}", file.display());
        }

        let mut ok = out.status.success();
        let stdout_str = String::from_utf8_lossy(&out.stdout);
        let stderr_str = String::from_utf8_lossy(&out.stderr);
        if ok && is_std && stdout_str.contains("0 verified, 0 errors") {
            ok = false;
            failures.push(format!(
                "{} (unexpected 0 verified, 0 errors on Std.* file)",
                file.display()
            ));
        } else if let Some(oracle_bin) = &oracle {
            let mut d_extra = detect_flags_in_source(&src);
            d_extra.push("--verification-time-limit:15");
            let d_out = Command::new(oracle_bin)
                .arg("verify")
                .args(&d_extra)
                .arg(file)
                .output()
                .expect("execute dafny");
            let b_code = out.status.code().unwrap_or(-1);
            let d_code = d_out.status.code().unwrap_or(-1);
            let d_stdout = String::from_utf8_lossy(&d_out.stdout);
            let d_stderr = String::from_utf8_lossy(&d_out.stderr);
            let (outcome, detail) = crate::diff::compare_verify_outputs(
                b_code,
                &stdout_str,
                &stderr_str,
                d_code,
                &d_stdout,
                &d_stderr,
            );
            match outcome {
                crate::diff::DiffOutcome::Matched => {
                    ok = true;
                }
                crate::diff::DiffOutcome::UpstreamCrash => {
                    ok = true;
                    eprintln!("  [upstream_crash] {}: {detail}", file.display());
                }
                _ => {
                    ok = false;
                    failures.push(format!(
                        "{} ({}): {detail}",
                        file.display(),
                        outcome.as_str()
                    ));
                }
            }
        } else if !ok {
            let msg = stdout_str.lines().take(4).collect::<Vec<_>>().join(" | ");
            failures.push(format!(
                "{} (exit {:?}): {msg}",
                file.display(),
                out.status.code()
            ));
        }

        if ok {
            passed += 1;
        } else {
            failed += 1;
        }
    }

    let elapsed = started.elapsed().as_secs_f64();
    let total = passed + failed;
    println!(
        "Corpus verify (cold --no-cache): {passed}/{total} passed, {failed} failed in {elapsed:.3}s"
    );
    for f in failures.iter().take(25) {
        eprintln!("  FAIL: {f}");
    }
    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

pub fn run_mutation_checks(bayleaf: &Path, files: &[PathBuf]) -> ExitCode {
    let mut candidates: Vec<(PathBuf, String)> = Vec::new();
    for file in files {
        if let Ok(src) = fs::read_to_string(file)
            && src.contains("ensures ")
            && src.contains(" == ")
            && let Some(mutated) = mutate_ensures(&src)
        {
            candidates.push((file.clone(), mutated));
            if candidates.len() >= 12 {
                break;
            }
        }
    }

    let mut rejected = 0_usize;
    let mut false_accepts = 0_usize;
    let pid = std::process::id();
    for (idx, (file, mutated)) in candidates.iter().enumerate() {
        let tmp = file
            .parent()
            .map_or_else(std::env::temp_dir, Path::to_path_buf)
            .join(format!(".bayleaf-mut-{pid}-{idx}.dfy"));
        if fs::write(&tmp, mutated).is_err() {
            continue;
        }
        let _guard = TempFileGuard(tmp.clone());
        let mut extra = detect_flags_in_source(mutated);
        extra.push("--no-cache");
        extra.push("--verification-time-limit:5");
        let out = Command::new(bayleaf)
            .arg("verify")
            .args(&extra)
            .arg(&tmp)
            .output()
            .expect("run bayleaf");
        let code = out.status.code();
        if code == Some(4) {
            rejected += 1;
        } else {
            false_accepts += 1;
            eprintln!(
                "UNEXPECTED OUTCOME on mutation of {} (exit {code:?})",
                file.display()
            );
        }
    }

    println!("Mutation check: {rejected} rejected with exit 4, {false_accepts} false accepts");
    if false_accepts == 0 && rejected > 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[allow(clippy::literal_string_with_formatting_args)]
fn mutate_ensures(src: &str) -> Option<String> {
    let mut search_from = 0_usize;
    while let Some(rel) = src.get(search_from..)?.find("ensures ") {
        let pos = search_from + rel;
        let line_start = src.get(..pos)?.rfind('\n').map_or(0, |i| i + 1);
        let prefix_on_line = src.get(line_start..pos)?.trim();
        let decl_start = src.get(..pos)?.rfind("\nfunction ").or_else(|| {
            src.get(..pos)?
                .rfind("\nlemma ")
                .or_else(|| src.get(..pos)?.rfind("\nmethod "))
        });
        let header = decl_start.and_then(|d| src.get(d..pos)).unwrap_or("");
        if prefix_on_line.is_empty() && !header.contains("{:axiom}") {
            let mut end = src
                .get(pos..)?
                .find('\n')
                .map_or(src.len(), |off| pos + off);
            while let Some(rest) = src.get(end..) {
                let next_trim = rest.trim_start_matches([' ', '\t', '\r', '\n']);
                if next_trim.starts_with("&&") || next_trim.starts_with("||") {
                    let ws_len = rest.len() - next_trim.len();
                    let next_line_rel = src
                        .get(end + ws_len..)?
                        .find('\n')
                        .unwrap_or(src.len() - (end + ws_len));
                    end = end + ws_len + next_line_rel;
                } else {
                    break;
                }
            }
            let mut out = String::with_capacity(src.len() + 32);
            out.push_str(src.get(..pos)?);
            out.push_str("ensures false");
            out.push_str(src.get(end..)?);
            return Some(out);
        }
        search_from = pos + "ensures ".len();
    }
    None
}

pub fn run_seed_parity(bayleaf: &Path, files: &[PathBuf], n_seeds: usize) -> ExitCode {
    let sample: Vec<(&PathBuf, Vec<&'static str>)> = files
        .iter()
        .filter_map(|f| {
            let src = fs::read_to_string(f).ok()?;
            if src.contains("Std.") {
                return None;
            }
            Some((f, detect_flags_in_source(&src)))
        })
        .take(10)
        .collect();
    let mut ok = 0_usize;
    let mut bad = 0_usize;
    for (f, base_flags) in &sample {
        for seed in 0..n_seeds {
            let seed_opt = format!("smt.random_seed={seed}");
            let out = Command::new(bayleaf)
                .arg("verify")
                .args(base_flags)
                .arg("--no-cache")
                .arg("--verification-time-limit:5")
                .args(["--solver-option", &seed_opt])
                .arg(f)
                .output()
                .expect("run bayleaf");
            if out.status.success() {
                ok += 1;
            } else {
                bad += 1;
                eprintln!("Seed {seed} failed on {}", f.display());
            }
        }
    }
    println!(
        "Seed parity ({n_seeds} seeds x {} files): {ok} passed, {bad} failed",
        sample.len()
    );
    if bad == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

pub fn collect_dfy_files(dir: &Path, out: &mut Vec<PathBuf>) {
    collect_dfy_files_excluding(dir, &[], out);
}

/// Like [`collect_dfy_files`], also skipping directories named in `excluded`.
pub fn collect_dfy_files_excluding(dir: &Path, excluded: &[&str], out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            let skip = p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                matches!(n, "worktrees" | ".git" | "node_modules" | "target")
                    || excluded.contains(&n)
            });
            if !skip {
                collect_dfy_files_excluding(&p, excluded, out);
            }
        } else if p.extension().and_then(|e| e.to_str()) == Some("dfy") {
            out.push(p);
        }
    }
}

pub fn detect_flags_in_source(src: &str) -> Vec<&'static str> {
    let mut flags = Vec::new();
    if src.contains("string-semantics=javascript-utf16") {
        flags.push("--unicode-char:false");
        flags.push("--allow-deprecation");
    }
    if src.contains("Std.") {
        flags.push("--standard-libraries");
    }
    flags
}
