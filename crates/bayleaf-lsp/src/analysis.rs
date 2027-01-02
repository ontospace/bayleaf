//! Analysis of one document: the front end (parse, includes, resolve) and the verification.

use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, Diagnostic, ReportedTokens, Severity, SourceMap};
use bayleaf_resolve::{ResolvedProgram, resolve_units};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{
    CancelToken, Z3Status, can_use_ast_path, solve_prepared_vcs, solve_vcs_detailed,
};
use bayleaf_syntax::{
    LoadedUnit, has_errors, lex, lint_precedence, load_program_with_includes, parse_file,
    read_source_text,
};
use bayleaf_vc::{generate_vcs, prepare_vcs_for_ast_subset};

use crate::{LspDiag, SymbolEntry, collect_symbols, diag_to_lsp, uri_to_path};

/// Time limit per VC when the user set no limit. An editor session must not wait forever for
/// the diagnostics of one hard VC.
const DEFAULT_TIME_LIMIT_SECS: u64 = 30;

/// The published result of an analysis.
#[derive(Debug, Default)]
pub struct Findings {
    pub diags: Vec<LspDiag>,
    pub failed_members: BTreeSet<String>,
}

/// What an analysis read, which decides whether a save can reuse its result.
pub enum AnalysisInputs {
    /// Only the document text, because it did not parse and includes no file.
    TextOnly,
    /// The text and the files in the stored [`IncludeSet`].
    Includes,
    /// Files that did not load, so a repeated analysis can have another result.
    Unknown,
}

pub enum FrontEndOutcome {
    /// The text has errors, and these are all of its diagnostics.
    Rejected(Vec<LspDiag>),
    /// The text resolves and must be verified. The program's warnings start with those of the
    /// parser.
    Resolved(Box<ResolvedProgram>, SourceMap),
}

pub struct FrontEnd {
    pub symbols: Vec<SymbolEntry>,
    pub inputs: AnalysisInputs,
    pub includes: Option<IncludeSet>,
    pub outcome: FrontEndOutcome,
}

/// One loaded file, in `SourceMap` order after the document itself.
struct IncludedFile {
    path: PathBuf,
    text: String,
    reported_tokens: ReportedTokens,
    /// `false` for a library that is built into the binary.
    on_disk: bool,
}

/// The parsed include closure of a document, kept so that an edit does not parse it again.
pub struct IncludeSet {
    requested: Vec<PathBuf>,
    /// Whether [`Self::is_current`] can see every input.
    checkable: bool,
    files: Vec<IncludedFile>,
    libraries: Vec<(PathBuf, Option<Vec<u8>>)>,
    units: Vec<LoadedUnit>,
    /// The parser's warnings about the files.
    warnings: Vec<Diagnostic>,
    /// What [`Self::include_targets`] gave when the files were loaded.
    targets: Vec<PathBuf>,
}

impl IncludeSet {
    /// Load `requested` after the document, which must be the only file in `sources`.
    fn load(
        sources: &mut SourceMap,
        requested: Vec<PathBuf>,
        doc_path: &Path,
        opts: &DafnyOptions,
    ) -> Result<Self, Vec<Diagnostic>> {
        // Snapshot external libraries before parsing, so a change during the
        // load also invalidates reuse. Directory libraries need a fresh load.
        let libraries: Vec<_> = opts
            .libraries
            .iter()
            .map(|path| {
                let bytes = path.is_file().then(|| fs::read(path).ok()).flatten();
                (path.clone(), bytes)
            })
            .collect();
        let loaded = load_program_with_includes(sources, &requested, None, opts);
        if !loaded.diagnostics.is_empty() {
            return Err(loaded.diagnostics);
        }
        let is_plain = |p: &PathBuf| {
            p.extension()
                .is_none_or(|e| !e.eq_ignore_ascii_case("doo") && !e.eq_ignore_ascii_case("toml"))
        };
        let library_ids: HashSet<_> = loaded
            .units
            .iter()
            .filter(|unit| unit.is_library)
            .map(|unit| unit.file_id)
            .collect();
        let files = sources
            .files()
            .iter()
            .skip(1)
            .map(|f| {
                let on_disk = !library_ids.contains(&f.id);
                IncludedFile {
                    path: f.path.clone(),
                    text: f.text.clone(),
                    reported_tokens: f.reported_tokens.clone(),
                    on_disk,
                }
            })
            .collect();
        // An include cycle can load the document from disk; the open text replaces that copy.
        let root_norm = canonical(doc_path);
        let mut units = loaded.units;
        units.retain(|unit| canonical(&unit.path) != root_norm);
        for unit in &mut units {
            unit.is_root = false;
        }
        let mut set = Self {
            checkable: requested.iter().all(is_plain) && libraries.iter().all(|(_, s)| s.is_some()),
            requested,
            files,
            libraries,
            units,
            warnings: loaded.warnings,
            targets: Vec::new(),
        };
        set.targets = set.include_targets();
        // The loader preserves logical paths for diagnostics. Compare both
        // sides by physical identity, including symlinks in parent paths.
        let paths: HashSet<_> = set.files.iter().map(|f| canonical(&f.path)).collect();
        set.checkable &= set.targets.iter().all(|t| paths.contains(t.as_path()));
        Ok(set)
    }

    /// Register the files again, which gives them the file ids that the parsed units refer to.
    fn add_files_to(&self, sources: &mut SourceMap) {
        for file in &self.files {
            let id = sources.add_file(&file.path, false, file.text.clone());
            sources.set_reported_tokens(id, file.reported_tokens.clone());
        }
    }

    /// The file that each include in the set leads to now.
    fn include_targets(&self) -> Vec<PathBuf> {
        let nested = self
            .units
            .iter()
            .filter(|unit| !unit.is_library)
            .flat_map(|unit| {
                let base = unit.path.parent().unwrap_or_else(|| Path::new("."));
                unit.program.includes.iter().map(|inc| base.join(&inc.path))
            });
        self.requested
            .iter()
            .cloned()
            .chain(nested)
            .map(|path| canonical(&without_dot_segments(&path)))
            .collect()
    }

    /// Whether loading again would give the same files with the same contents.
    pub fn is_current(&self) -> bool {
        // A link that now points to another file changes the closure, not only the contents.
        self.checkable
            && self
                .libraries
                .iter()
                .all(|(path, bytes)| bytes.as_ref().is_some_and(|old| fs::read(path).is_ok_and(|new| new == *old)))
            && self.include_targets() == self.targets
            // Editors and source-control tools can preserve size and mtime.
            // Only an equal input can justify reusing parsed units and proofs.
            && self.files.iter().filter(|f| f.on_disk).all(|f| {
                read_source_text(&f.path).is_ok_and(|text| text == f.text)
            })
    }
}

fn canonical(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Parse and resolve `text`, reusing `previous` includes when they are still current.
pub fn run_front_end(
    opts: &DafnyOptions,
    uri: &str,
    text: &str,
    previous: Option<IncludeSet>,
) -> FrontEnd {
    let (doc_path, is_stdin) =
        uri_to_path(uri).map_or_else(|| (PathBuf::from(uri), true), |p| (p, false));
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(&doc_path, is_stdin, text.to_owned());
    let (tokens, mut diags) = lex(file_id, text, opts.unicode_char);
    let (mut program, parse_diags) = parse_file(&mut sources, file_id, &tokens, opts);
    lint_precedence(&mut program, &tokens, &sources, file_id);
    diags.extend(parse_diags);
    let is_rejected = has_errors(&diags);
    if is_rejected && program.includes.is_empty() {
        return FrontEnd {
            symbols: Vec::new(),
            inputs: AnalysisInputs::TextOnly,
            includes: previous,
            outcome: FrontEndOutcome::Rejected(document_diagnostics(&diags, &sources)),
        };
    }

    let base_dir = doc_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let requested: Vec<PathBuf> = program
        .includes
        .iter()
        .map(|inc| base_dir.join(&inc.path))
        .collect();
    let reusable = previous.filter(|set| set.requested == requested && set.is_current());
    let mut includes = if let Some(set) = reusable {
        set.add_files_to(&mut sources);
        set
    } else {
        match IncludeSet::load(&mut sources, requested, &doc_path, opts) {
            Ok(set) => set,
            Err(include_diags) => {
                diags.extend(include_diags);
                return FrontEnd {
                    symbols: Vec::new(),
                    inputs: AnalysisInputs::Unknown,
                    includes: None,
                    outcome: FrontEndOutcome::Rejected(document_diagnostics(&diags, &sources)),
                };
            }
        }
    };

    if is_rejected {
        return FrontEnd {
            symbols: Vec::new(),
            inputs: AnalysisInputs::Includes,
            includes: Some(includes),
            outcome: FrontEndOutcome::Rejected(document_diagnostics(&diags, &sources)),
        };
    }

    // The resolver needs one slice with the document first.
    let root = LoadedUnit {
        file_id,
        path: doc_path,
        is_root: true,
        is_library: false,
        program,
        line_starts: bayleaf_syntax::line_starts(&sources, file_id),
    };
    includes.units.insert(0, root);
    let resolved = resolve_units(&includes.units, opts);
    includes.units.remove(0);

    let mut symbols = Vec::new();
    diags.extend(includes.warnings.iter().cloned());
    let outcome = match resolved {
        Err(resolver_diags) => {
            diags.extend(resolver_diags);
            FrontEndOutcome::Rejected(document_diagnostics(&diags, &sources))
        }
        Ok(mut resolved) => {
            resolved.warnings.splice(0..0, diags);
            collect_symbols(&resolved, file_id, &sources, &mut symbols);
            FrontEndOutcome::Resolved(Box::new(resolved), sources)
        }
    };
    FrontEnd {
        symbols,
        inputs: AnalysisInputs::Includes,
        includes: Some(includes),
        outcome,
    }
}

/// What the client sees at the document, which is the first file in `sources`.
///
/// Like Dafny, the server does not publish at the URI of an included file, because that file can
/// have its own analysis. Its errors become one error at the start of the document, and its
/// warnings are dropped.
fn document_diagnostics(diags: &[Diagnostic], sources: &SourceMap) -> Vec<LspDiag> {
    let mut files = sources.files().iter();
    let document = files.next().map(|f| f.id);
    let mut out: Vec<LspDiag> = diags
        .iter()
        .filter(|d| Some(d.span.file.source()) == document)
        .map(|d| diag_to_lsp(d, sources))
        .collect();
    out.extend(files.filter_map(|file| {
        let first = diags
            .iter()
            .find(|d| d.span.file.source() == file.id && d.severity == Severity::Error)?;
        Some(LspDiag {
            start_line: 0,
            start_char: 0,
            end_line: 0,
            end_char: 1,
            severity: 1,
            message: format!(
                "the file {} contains error(s) when used by this project, but is part of a different project. The first error is:\n{}",
                without_dot_segments(&file.path).display(),
                first.message
            ),
        })
    }));
    out
}

/// Remove `.` and `..` from an absolute path, without a look at the file system.
fn without_dot_segments(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            _ => out.push(part),
        }
    }
    out
}

/// `opts` with the server's time limit, unless the user set a limit of any kind.
fn with_server_time_limit(opts: &DafnyOptions) -> DafnyOptions {
    let mut opts = opts.clone();
    let boogie_limit = opts.boogie_options.iter().any(|b| {
        let flag = b.trim_start_matches(['/', '-']);
        flag.starts_with("timeLimit:") || flag.starts_with("rlimit:")
    });
    if opts.resource_limit.is_none() && !boogie_limit {
        opts.verification_time_limit
            .get_or_insert(DEFAULT_TIME_LIMIT_SECS);
    }
    opts
}

/// Verify a resolved program; `None` when `token` was cancelled.
///
/// This is the driver's cached solve path without its member cache and fast prover, so verdicts
/// for unchanged VCs, also failing ones, come from the structural cache.
pub fn verify_resolved(
    resolved: &ResolvedProgram,
    sources: &SourceMap,
    opts: &DafnyOptions,
    token: &CancelToken,
) -> Option<Findings> {
    let live = || (!token.is_cancelled()).then_some(());
    live()?;
    let rewritten = rewrite_program(resolved, opts);
    live()?;
    let boogie = translate_to_boogie(&rewritten, opts);
    live()?;
    // The resolver clamps `{:timeLimit}` to the option, so only the solver sees the default.
    let solve_opts = with_server_time_limit(opts);
    let (vcs, report) = if can_use_ast_path(&solve_opts) {
        let skip_none = HashSet::<String>::new();
        let mut prepared = prepare_vcs_for_ast_subset(&boogie, &solve_opts, sources, &skip_none);
        live()?;
        let (report, _) = solve_prepared_vcs(&mut prepared, &solve_opts, |_, _, _| false);
        (prepared.vcs, report)
    } else {
        let vcs = generate_vcs(&boogie, &solve_opts, sources);
        live()?;
        let report = solve_vcs_detailed(&vcs, &solve_opts);
        (vcs, report)
    };
    live()?;

    let mut diags = resolved.warnings.clone();
    let mut failed_members = BTreeSet::new();
    for (vc, res) in vcs.iter().zip(&report.results) {
        if res.status == Z3Status::Unsat {
            continue;
        }
        failed_members.insert(vc.member_name.clone());
        if res.failing_assertions.is_empty() {
            diags.push(Diagnostic::error(vc.span, "verification failed"));
        } else {
            diags.extend(
                res.failing_assertions
                    .iter()
                    .filter_map(|&idx| vc.assertions.get(idx))
                    .map(|meta| Diagnostic::error(meta.span, meta.diagnostic_message())),
            );
        }
    }
    Some(Findings {
        diags: document_diagnostics(&diags, sources),
        failed_members,
    })
}

#[cfg(test)]
mod tests {
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    const CHILD_ENV: &str = "BAYLEAF_LSP_CACHE_CHILD";
    static SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("bayleaf_lsp_analysis_{}_{seq}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }

        fn write(&self, name: &str, text: &str) {
            fs::write(self.0.join(name), text).expect("write file");
        }

        fn uri(&self, name: &str) -> String {
            format!("file://{}", self.0.join(name).display())
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn uncached() -> DafnyOptions {
        DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        }
    }

    fn resolved(front: &FrontEnd) -> (&ResolvedProgram, &SourceMap) {
        match &front.outcome {
            FrontEndOutcome::Resolved(program, sources) => (program, sources),
            FrontEndOutcome::Rejected(diags) => panic!("must resolve: {diags:?}"),
        }
    }

    fn verify(opts: &DafnyOptions, uri: &str, text: &str) -> Vec<(usize, usize, String)> {
        let front = run_front_end(opts, uri, text, None);
        let (program, sources) = resolved(&front);
        let findings = verify_resolved(program, sources, opts, &CancelToken::default())
            .expect("not cancelled");
        findings
            .diags
            .into_iter()
            .map(|d| (d.start_line, d.start_char, d.message))
            .collect()
    }

    #[test]
    fn reused_includes_resolve_like_freshly_loaded_ones() {
        let dir = TempDir::new();
        dir.write("base.dfy", "function Base(x: int): int { x }\n");
        dir.write(
            "mid.dfy",
            "include \"base.dfy\"\nfunction Mid(x: int): int { Base(x) }\n",
        );
        let uri = dir.uri("main.dfy");
        let opts = uncached();
        let first = "include \"mid.dfy\"\nmethod A() { assert Mid(1) == 1; }\n";
        let edited = "include \"mid.dfy\"\n\nmethod B() { assert Mid(2) == 2; }\n";

        let set = run_front_end(&opts, &uri, first, None).includes;
        assert!(set.as_ref().is_some_and(IncludeSet::is_current));
        // A syntax error in between must not lose the parsed includes.
        let broken = run_front_end(&opts, &uri, "include \"mid.dfy\"\nmethod {", set);
        assert!(matches!(broken.inputs, AnalysisInputs::Includes));
        let warm = run_front_end(&opts, &uri, edited, broken.includes);
        let cold = run_front_end(&opts, &uri, edited, None);
        let (warm_program, warm_sources) = resolved(&warm);
        let (cold_program, cold_sources) = resolved(&cold);
        // The debug text of a hash map/set has no fixed order, so compare those fields on their own.
        assert_eq!(warm_program.included_files, cold_program.included_files);
        assert_eq!(warm_program.call_tokens, cold_program.call_tokens);
        let without_file_set = |program: &ResolvedProgram| {
            let mut program = program.clone();
            program.included_files.clear();
            program.call_tokens.clear();
            format!("{program:?}")
        };
        assert_eq!(
            without_file_set(warm_program),
            without_file_set(cold_program)
        );
        assert_eq!(format!("{warm_sources:?}"), format!("{cold_sources:?}"));

        dir.write("base.dfy", "function Base(x: int): int { x + 1 }\n");
        let set = warm.includes.expect("includes");
        assert!(!set.is_current(), "a nested include changed on disk");
        let reloaded = run_front_end(&opts, &uri, edited, Some(set));
        let (_, sources) = resolved(&reloaded);
        assert!(sources.files().iter().any(|f| f.text.contains("x + 1")));
    }

    #[test]
    fn an_edit_that_preserves_length_and_mtime_invalidates_includes() {
        let dir = TempDir::new();
        dir.write("value.dfy", "function F(): int { 1 }\n");
        let path = dir.0.join("value.dfy");
        let mtime = fs::metadata(&path)
            .expect("file metadata")
            .modified()
            .expect("mtime");
        let text = "include \"value.dfy\"\nmethod M() { assert F() == 1; }\n";
        let uri = dir.uri("main.dfy");
        let front = run_front_end(&uncached(), &uri, text, None);
        let set = front.includes.expect("includes");
        assert!(set.is_current());
        dir.write("value.dfy", "function F(): int { 2 }\n");
        fs::File::options()
            .write(true)
            .open(&path)
            .expect("open value file")
            .set_modified(mtime)
            .expect("restore mtime");
        assert_eq!(
            fs::metadata(&path)
                .expect("file metadata")
                .modified()
                .expect("mtime"),
            mtime
        );
        assert!(!set.is_current());
        let updated = run_front_end(&uncached(), &uri, text, Some(set));
        let (_, sources) = resolved(&updated);
        assert!(
            sources
                .files()
                .iter()
                .any(|file| file.text.contains("{ 2 }"))
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_link_to_another_file_of_the_set_makes_the_includes_stale() {
        let dir = TempDir::new();
        dir.write("x.dfy", "function X(): int { 1 }\n");
        dir.write("y.dfy", "function Y(): int { 2 }\n");
        let link = |target: &str, name: &str| {
            let _ = fs::remove_file(dir.0.join(name));
            std::os::unix::fs::symlink(dir.0.join(target), dir.0.join(name)).expect("link");
        };
        link("x.dfy", "a.dfy");
        link("y.dfy", "b.dfy");
        let text = "include \"a.dfy\"\ninclude \"b.dfy\"\nmethod M() { assert X() == 1; }\n";
        let front = run_front_end(&uncached(), &dir.uri("main.dfy"), text, None);
        let set = front.includes.expect("includes");
        assert!(set.is_current());

        link("y.dfy", "a.dfy");
        assert!(!set.is_current());
        let reloaded = run_front_end(&uncached(), &dir.uri("main.dfy"), text, Some(set));
        assert!(matches!(reloaded.outcome, FrontEndOutcome::Rejected(_)));
    }

    #[test]
    fn editor_reports_the_source_assertion_message() {
        let src = r#"method Check(x: int) { assert {:error "expected zero"} x == 0; }"#;
        let results = verify(&uncached(), "file:///tmp/bayleaf_custom.dfy", src);
        assert_eq!(results, [(0, 23, "expected zero".to_owned())]);
    }

    #[test]
    fn cached_path_reports_what_the_smt2_path_reports() {
        let src = concat!(
            "function Inc(x: int): int { x + 1 }\n",
            "lemma Good(x: int) ensures Inc(x) == x + 1 {}\n",
            "lemma Bad(x: int) ensures x > 0 {}\n",
            "method Div(a: int, b: int) returns (r: int) { r := a / b; }\n",
            "method Post(x: int) returns (r: int) ensures r > x { r := x; }\n",
            "method Fine(x: int) returns (r: int) ensures r > x { r := x + 1; }\n",
            "method Loop(n: nat) { var i := 0; while i < n invariant i <= n { i := i + 2; } }\n",
        );
        let opts = uncached();
        let front = run_front_end(&opts, "file:///tmp/bayleaf_lsp_paths.dfy", src, None);
        let (program, sources) = resolved(&front);
        let boogie = translate_to_boogie(&rewrite_program(program, &opts), &opts);
        let vcs = generate_vcs(&boogie, &opts, sources);
        let report = solve_vcs_detailed(&vcs, &opts);
        let mut expected = Vec::new();
        for (vc, res) in vcs.iter().zip(&report.results) {
            for &idx in &res.failing_assertions {
                let d = diag_to_lsp(
                    &Diagnostic::error(vc.assertions[idx].span, vc.assertions[idx].message.clone()),
                    sources,
                );
                expected.push((d.start_line, d.start_char, d.message));
            }
        }
        assert_eq!(expected.len(), 4, "{expected:?}");
        assert_eq!(
            verify(&opts, "file:///tmp/bayleaf_lsp_paths.dfy", src),
            expected
        );
    }

    #[test]
    fn cancelled_verification_has_no_findings() {
        let opts = uncached();
        let src = "lemma Bad(x: int) ensures x > 0 {}\n";
        let front = run_front_end(&opts, "file:///tmp/bayleaf_lsp_cancel.dfy", src, None);
        let (program, sources) = resolved(&front);
        let token = CancelToken::default();
        token.cancel();
        assert!(verify_resolved(program, sources, &opts, &token).is_none());
    }

    #[test]
    fn default_time_limit_applies_only_without_a_user_limit() {
        let limit = |opts: DafnyOptions| with_server_time_limit(&opts).verification_time_limit;
        assert_eq!(
            limit(DafnyOptions::default()),
            Some(DEFAULT_TIME_LIMIT_SECS)
        );
        let user = |secs| DafnyOptions {
            verification_time_limit: Some(secs),
            ..DafnyOptions::default()
        };
        assert_eq!(limit(user(5)), Some(5));
        assert_eq!(limit(user(0)), Some(0));
        assert_eq!(
            limit(DafnyOptions {
                resource_limit: Some(1000),
                ..DafnyOptions::default()
            }),
            None
        );
        assert_eq!(
            limit(DafnyOptions {
                boogie_options: vec!["/timeLimit:7".to_owned()],
                ..DafnyOptions::default()
            }),
            None
        );
    }

    /// The cache root comes from the environment, so the cached half runs in a child process.
    #[test]
    fn failing_verdicts_come_from_the_cache() {
        let dir = TempDir::new();
        let output = Command::new(std::env::current_exe().expect("test binary"))
            .args([
                "--exact",
                "analysis::tests::failing_verdicts_child",
                "--ignored",
            ])
            .env(CHILD_ENV, "1")
            .env("BAYLEAF_CACHE_DIR", &dir.0)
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
    #[ignore = "runs as a child of failing_verdicts_come_from_the_cache"]
    fn failing_verdicts_child() {
        if std::env::var_os(CHILD_ENV).is_none() {
            return;
        }
        let root = PathBuf::from(std::env::var_os("BAYLEAF_CACHE_DIR").expect("cache root"));
        let src = "method M(x: int, y: int) {\n  if x > 0 {\n    assert y > 0;\n  } else {\n    assert y > 1;\n  }\n}\n";
        let opts = DafnyOptions::default();
        let uri = "file:///tmp/bayleaf_lsp_sat_cache.dfy";
        let cold = verify(&opts, uri, src);
        assert_ne!(cold, []);
        assert_eq!(verify(&opts, uri, src), cold);

        // Point the stored verdict at the other assertion: only a cache hit can report it.
        let mut changed = 0;
        for shard in fs::read_dir(root.join("vc-cache-v3")).expect("cache dir") {
            for entry in fs::read_dir(shard.expect("shard").path()).expect("shard dir") {
                let path = entry.expect("entry").path();
                let text = fs::read_to_string(&path).expect("read entry");
                let lines: Vec<&str> = text.lines().collect();
                if lines[0] == "sat-v2" {
                    let other = if lines[2] == "0" { "1" } else { "0" };
                    fs::write(&path, format!("sat-v2\n{}\n{other}\n", lines[1])).expect("rewrite");
                    changed += 1;
                }
            }
        }
        assert_eq!(changed, 1);
        assert_ne!(verify(&opts, uri, src), cold);
    }
}
