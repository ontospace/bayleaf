use std::path::PathBuf;

use crate::exit::ExitValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    Version,
    Help,
    Resolve,
    Verify,
    Build,
    Run,
    Translate,
    Format,
    Audit,
    MeasureComplexity,
    Server,
    Test,
    Doc,
    GenerateTests,
    FindDeadCode,
    MergeCoverageReports,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionSyntax {
    V3,
    V4,
    Migration3To4,
    ExperimentalDefaultGhost,
    ExperimentalDefaultCompiled,
    ExperimentalPredicateAlwaysGhost,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantifierSyntax {
    Version3,
    Version4,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GeneralTraits {
    Legacy,
    Datatype,
    Full,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LogFormatKind {
    Text,
    Csv,
    Trx,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AuditReportFormat {
    #[default]
    Text,
    Markdown,
    Html,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogFormatSpec {
    pub kind: LogFormatKind,
    pub log_file_name: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct DafnyOptions {
    pub command: Command,
    pub unicode_char: bool,
    pub unicode_char_explicit_false: bool,
    pub allow_warnings: bool,
    pub allow_deprecation: bool,
    pub standard_libraries: bool,
    pub function_syntax: FunctionSyntax,
    pub quantifier_syntax: QuantifierSyntax,
    pub type_system_refresh: bool,
    pub general_traits: GeneralTraits,
    pub verification_time_limit: Option<u64>,
    pub resource_limit: Option<u64>,
    pub cores: Option<String>,
    pub verify_included_files: bool,
    pub filter_symbol: Vec<String>,
    pub filter_position: Vec<String>,
    pub isolate_assertions: bool,
    pub log_format: Vec<LogFormatSpec>,
    pub solver_path: Option<PathBuf>,
    pub solver_log: Option<PathBuf>,
    pub solver_options: Vec<String>,
    pub boogie_options: Vec<String>,
    pub bprint: Option<PathBuf>,
    pub prelude: Option<PathBuf>,
    pub libraries: Vec<PathBuf>,
    pub use_basename_for_filename: bool,
    pub show_snippets: bool,
    pub stdin: bool,
    pub no_cache: bool,
    pub strict_fresh_solver: bool,
    pub disable_nonlinear_arithmetic: bool,
    pub manual_lemma_induction: bool,
    pub manual_triggers: bool,
    pub induction_mode: Option<u8>,
    pub extract_counterexample: bool,
    pub reads_clauses_on_methods: bool,
    pub enforce_determinism: bool,
    pub track_print_effects: bool,
    pub relax_definite_assignment: bool,
    pub default_function_opacity: Option<String>,
    pub allow_axioms: bool,
    pub allow_external_contracts: bool,
    pub referrers: bool,
    pub optimize_erasable_datatype_wrappers: bool,
    pub translate_target: Option<String>,
    pub output_path: Option<PathBuf>,
    pub no_verify: bool,
    pub format_check: bool,
    pub format_print: bool,
    pub audit_report_format: AuditReportFormat,
    pub audit_report_file: Option<PathBuf>,
    pub iterations: usize,
    pub random_seed: Option<u64>,
    pub max_resource_count: Option<u64>,
    pub inputs: Vec<PathBuf>,
    pub cli_warnings: Vec<String>,
}

impl Default for DafnyOptions {
    fn default() -> Self {
        Self {
            command: Command::Verify,
            unicode_char: true,
            unicode_char_explicit_false: false,
            allow_warnings: false,
            allow_deprecation: false,
            standard_libraries: false,
            function_syntax: FunctionSyntax::V4,
            quantifier_syntax: QuantifierSyntax::Version4,
            type_system_refresh: false,
            general_traits: GeneralTraits::Legacy,
            verification_time_limit: None,
            resource_limit: None,
            cores: None,
            verify_included_files: false,
            filter_symbol: Vec::new(),
            filter_position: Vec::new(),
            isolate_assertions: false,
            log_format: Vec::new(),
            solver_path: None,
            solver_log: None,
            solver_options: Vec::new(),
            boogie_options: Vec::new(),
            bprint: None,
            prelude: None,
            libraries: Vec::new(),
            use_basename_for_filename: false,
            show_snippets: true,
            stdin: false,
            no_cache: false,
            strict_fresh_solver: false,
            disable_nonlinear_arithmetic: false,
            manual_lemma_induction: false,
            manual_triggers: false,
            induction_mode: None,
            extract_counterexample: false,
            reads_clauses_on_methods: false,
            enforce_determinism: false,
            track_print_effects: false,
            relax_definite_assignment: false,
            default_function_opacity: None,
            allow_axioms: false,
            allow_external_contracts: false,
            referrers: false,
            optimize_erasable_datatype_wrappers: true,
            translate_target: None,
            output_path: None,
            no_verify: false,
            format_check: false,
            format_print: false,
            audit_report_format: AuditReportFormat::Text,
            audit_report_file: None,
            iterations: 10,
            random_seed: None,
            max_resource_count: None,
            inputs: Vec::new(),
            cli_warnings: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliError {
    pub exit: ExitValue,
    pub message: String,
}

impl DafnyOptions {
    /// Validate CLI option combinations and warning-as-error rules, matching Dafny 4.11.0.
    ///
    /// # Errors
    /// Returns [`CliError`] if warning-as-error fails or options are mutually incompatible.
    pub fn validate(&self) -> Result<(), CliError> {
        if self.standard_libraries && !self.unicode_char {
            return Err(CliError {
                exit: ExitValue::DafnyError,
                message:
                    "Error: --standard-libraries is not compatible with --unicode-char:false\n"
                        .to_owned(),
            });
        }
        if !self.cli_warnings.is_empty() && !self.allow_warnings {
            let mut msg = String::new();
            for w in &self.cli_warnings {
                msg.push_str(w);
                msg.push('\n');
            }
            msg.push_str(
                "Compilation failed because warnings were found and --allow-warnings is false\n",
            );
            return Err(CliError {
                exit: ExitValue::DafnyError,
                message: msg,
            });
        }
        Ok(())
    }
}

/// Parse Dafny 4.11.0 CLI arguments (modern `--flag[:|=]val`, `--flag val`, and legacy `/flag:val`).
///
/// # Errors
/// Returns [`CliError`] on unrecognized flags, missing option values, or invalid enum/integer values.
#[allow(clippy::too_many_lines)]
pub fn parse_cli_args<I, S>(args: I) -> Result<DafnyOptions, CliError>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let raw: Vec<String> = args.into_iter().map(|s| s.as_ref().to_owned()).collect();
    let mut opts = DafnyOptions::default();
    let mut idx = 0_usize;
    let mut seen_command = false;
    let mut passthrough = false;

    while let Some(arg) = raw.get(idx) {
        if passthrough {
            opts.inputs.push(PathBuf::from(arg));
            idx += 1;
            continue;
        }
        if arg == "--" {
            passthrough = true;
            idx += 1;
            continue;
        }
        if !seen_command && !arg.starts_with('-') && !arg.starts_with('/') {
            if let Some(cmd) = parse_subcommand(arg) {
                opts.command = cmd;
                seen_command = true;
                idx += 1;
                if cmd == Command::Translate
                    && let Some(target) = raw.get(idx)
                    && !target.starts_with('-')
                    && split_flag(target).is_none()
                {
                    opts.translate_target = Some(target.clone());
                    idx += 1;
                }
                continue;
            }
            // Legacy CLI invocation without subcommand (`dafny file.dfy`) defaults to Verify.
            seen_command = true;
        }

        if let Some((name, inline_val)) = split_flag(arg) {
            match name.as_str() {
                "version" => {
                    opts.command = Command::Version;
                    return Ok(opts);
                }
                "h" | "help" | "?" | "help-internal" => {
                    opts.command = Command::Help;
                    return Ok(opts);
                }
                "unicode-char" => {
                    let v = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.unicode_char = v;
                    opts.unicode_char_explicit_false = !v;
                }
                "allow-warnings" => {
                    opts.allow_warnings = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "allow-deprecation" => {
                    opts.allow_deprecation = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "standard-libraries" => {
                    opts.standard_libraries = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "type-system-refresh" => {
                    opts.type_system_refresh =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "general-newtypes"
                | "dont-verify-dependencies"
                | "fast-smt"
                | "warn-shadowing"
                | "warn-missing-constructor-parentheses"
                | "warn-contradictory-assumptions"
                | "warn-redundant-assumptions"
                | "show-hints"
                | "analyze-proofs"
                | "suggest-proof-refactoring"
                | "legacy-module-names"
                | "find-project"
                | "include-runtime"
                | "trace"
                | "trace-times"
                | "trace-pos" => {
                    let _ = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "optimize-erasable-datatype-wrapper" | "optimize-erasable-datatype-wrappers" => {
                    opts.optimize_erasable_datatype_wrappers =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "verify-included-files" => {
                    opts.verify_included_files =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "isolate-assertions" => {
                    opts.isolate_assertions = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "use-basename-for-filename" => {
                    opts.use_basename_for_filename =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "show-snippets" => {
                    opts.show_snippets = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "stdin" => {
                    opts.stdin = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "no-cache" => {
                    opts.no_cache = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "strict-fresh-solver" => {
                    opts.strict_fresh_solver =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "function-syntax" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.function_syntax = parse_function_syntax(&v)?;
                }
                "quantifier-syntax" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.quantifier_syntax = parse_quantifier_syntax(&v)?;
                }
                "general-traits" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.general_traits = parse_general_traits(&v)?;
                }
                "verification-time-limit" | "time-limit" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = v.parse::<u64>().map_err(|_| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    opts.verification_time_limit = Some(parsed);
                }
                "resource-limit" | "rlimit" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = parse_resource_limit(&v).ok_or_else(|| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    opts.resource_limit = Some(parsed);
                }
                "cores" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.cores = Some(v);
                }
                "filter-symbol" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.filter_symbol.push(v);
                }
                "filter-position" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.filter_position.push(v);
                }
                "log-format" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.log_format.push(parse_log_format(&v)?);
                }
                "solver-path" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.solver_path = Some(PathBuf::from(v));
                }
                "solver-log" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.solver_log = Some(PathBuf::from(v));
                }
                "solver-option" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let stripped = v.trim_matches('"');
                    let clean = stripped.strip_prefix("O:").unwrap_or(stripped).to_owned();
                    opts.solver_options.push(clean);
                }
                "boogie" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.boogie_options.push(v);
                }
                "bprint" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.bprint = Some(PathBuf::from(v));
                }
                "prelude" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.prelude = Some(PathBuf::from(v));
                }
                "library" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.libraries.push(PathBuf::from(v));
                }
                "disable-nonlinear-arithmetic" => {
                    opts.disable_nonlinear_arithmetic =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "manual-lemma-induction" => {
                    opts.manual_lemma_induction =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "extract-counterexample" => {
                    opts.extract_counterexample =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "reads-clauses-on-methods" => {
                    opts.reads_clauses_on_methods =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "enforce-determinism" => {
                    opts.enforce_determinism =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "track-print-effects" => {
                    opts.track_print_effects =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "relax-definite-assignment" => {
                    opts.relax_definite_assignment =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "default-function-opacity" => {
                    opts.default_function_opacity =
                        Some(take_value(name.as_str(), inline_val, &raw, &mut idx)?);
                }
                "allow-axioms" => {
                    opts.allow_axioms = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "allow-external-contracts" => {
                    opts.allow_external_contracts =
                        take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "referrers" => {
                    opts.referrers = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "no-verify" | "hidden-no-verify" => {
                    opts.no_verify = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "dafny-verify" => {
                    let verify = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.no_verify = !verify;
                }
                "target" | "t" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.translate_target = Some(v);
                }
                "output" | "o" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.output_path = Some(PathBuf::from(v));
                }
                "prover-opt" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let clean = v.strip_prefix("O:").unwrap_or(&v).to_owned();
                    opts.solver_options.push(clean);
                }
                "check" => {
                    opts.format_check = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "report-format" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.audit_report_format = match v.to_ascii_lowercase().as_str() {
                        "text" => AuditReportFormat::Text,
                        "markdown" | "md" => AuditReportFormat::Markdown,
                        "html" => AuditReportFormat::Html,
                        _ => {
                            return Err(CliError {
                                exit: ExitValue::DafnyError,
                                message: format!("Unsupported --report-format '{v}'\n"),
                            });
                        }
                    };
                }
                "report-file" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    opts.audit_report_file = Some(PathBuf::from(v));
                }
                "iterations" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = v.parse::<usize>().map_err(|_| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    if parsed == 0 {
                        return Err(CliError {
                            exit: ExitValue::DafnyError,
                            message: format!("--{name} must be >= 1\n"),
                        });
                    }
                    opts.iterations = parsed;
                }
                "random-seed" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = v.parse::<u64>().map_err(|_| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    opts.random_seed = Some(parsed);
                }
                "max-resource-count" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = v.parse::<u64>().map_err(|_| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    opts.max_resource_count = Some(parsed);
                }
                "manual-triggers" => {
                    opts.manual_triggers = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                }
                "auto-triggers" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    match v.as_str() {
                        "0" | "false" => opts.manual_triggers = true,
                        "1" | "true" => opts.manual_triggers = false,
                        _ => {
                            return Err(CliError {
                                exit: ExitValue::DafnyError,
                                message: format!("Invalid boolean/int for --{name}: {v}\n"),
                            });
                        }
                    }
                }
                "induction" => {
                    let v = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    let parsed = v.parse::<u8>().map_err(|_| CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Invalid integer for --{name}: {v}\n"),
                    })?;
                    opts.induction_mode = Some(parsed);
                    if parsed == 0 {
                        opts.manual_lemma_induction = true;
                    }
                }
                "print" => {
                    if opts.command == Command::Format {
                        opts.format_print = take_bool(name.as_str(), inline_val, &raw, &mut idx)?;
                    } else if inline_val.is_some()
                        || raw.get(idx + 1).is_some_and(|next| {
                            !next.starts_with('-')
                                && split_flag(next).is_none()
                                && !looks_like_input_file(next)
                        })
                    {
                        let _ = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    }
                }
                // Recognized informational / compatibility flags accepted without error.
                "progress"
                | "log-level"
                | "log-location"
                | "boogie-filter"
                | "rprint"
                | "print-mode"
                | "rewrite-focal-predicates"
                | "compile"
                | "error-limit"
                | "vcs-max-keep-going-splits"
                | "vcs-max-splits"
                | "vcs-load"
                | "arith"
                | "compile-verbose"
                | "spill-target-code"
                | "deprecation"
                | "dprint" => {
                    if inline_val.is_some()
                        || raw.get(idx + 1).is_some_and(|next| {
                            !next.starts_with('-')
                                && split_flag(next).is_none()
                                && !looks_like_input_file(next)
                        })
                    {
                        let _ = take_value(name.as_str(), inline_val, &raw, &mut idx)?;
                    }
                }
                _ => {
                    return Err(CliError {
                        exit: ExitValue::DafnyError,
                        message: format!("Unrecognized option '{arg}'\n"),
                    });
                }
            }
        } else {
            opts.inputs.push(PathBuf::from(arg));
        }
        idx += 1;
    }

    if opts.unicode_char_explicit_false
        && !opts.allow_deprecation
        && opts.command != Command::Resolve
    {
        opts.cli_warnings
            .push("CLI: Warning: the option unicode-char has been deprecated.".to_owned());
    }

    Ok(opts)
}

fn parse_subcommand(arg: &str) -> Option<Command> {
    match arg {
        "resolve" => Some(Command::Resolve),
        "verify" => Some(Command::Verify),
        "build" => Some(Command::Build),
        "run" => Some(Command::Run),
        "translate" => Some(Command::Translate),
        "format" => Some(Command::Format),
        "audit" => Some(Command::Audit),
        "measure-complexity" => Some(Command::MeasureComplexity),
        "server" => Some(Command::Server),
        "test" => Some(Command::Test),
        "doc" => Some(Command::Doc),
        "generate-tests" => Some(Command::GenerateTests),
        "find-dead-code" => Some(Command::FindDeadCode),
        "merge-coverage-reports" => Some(Command::MergeCoverageReports),
        _ => None,
    }
}

fn split_flag(arg: &str) -> Option<(String, Option<String>)> {
    let stripped = if let Some(rest) = arg.strip_prefix("--") {
        rest
    } else if let Some(rest) = arg.strip_prefix('/') {
        // Distinguish Unix file paths (`/Users/.../foo.dfy`) from legacy Windows/Dafny `/flag:val`.
        let key_part = rest.split([':', '=']).next().unwrap_or(rest);
        if key_part.is_empty()
            || key_part.contains('/')
            || PathBuf::from(rest).extension().is_some_and(|ext| {
                !rest.contains([':', '='])
                    && (ext.eq_ignore_ascii_case("dfy")
                        || ext.eq_ignore_ascii_case("doo")
                        || ext.eq_ignore_ascii_case("toml"))
            })
        {
            return None;
        }
        rest
    } else {
        let rest = arg.strip_prefix('-')?;
        if rest.is_empty() {
            return None;
        }
        rest
    };

    if let Some(sep_idx) = stripped.find([':', '='])
        && let (Some(key), Some(val)) = (stripped.get(..sep_idx), stripped.get(sep_idx + 1..))
    {
        return Some((normalize_flag_name(key), Some(val.to_owned())));
    }
    Some((normalize_flag_name(stripped), None))
}

fn looks_like_input_file(arg: &str) -> bool {
    std::path::Path::new(arg).extension().is_some_and(|ext| {
        ext.eq_ignore_ascii_case("dfy")
            || ext.eq_ignore_ascii_case("doo")
            || ext.eq_ignore_ascii_case("toml")
    })
}

fn normalize_flag_name(raw: &str) -> String {
    match raw {
        "unicodeChar" => "unicode-char".to_owned(),
        "allowWarnings" => "allow-warnings".to_owned(),
        "allowDeprecation" => "allow-deprecation".to_owned(),
        "standardLibraries" => "standard-libraries".to_owned(),
        "functionSyntax" => "function-syntax".to_owned(),
        "quantifierSyntax" => "quantifier-syntax".to_owned(),
        "typeSystemRefresh" => "type-system-refresh".to_owned(),
        "generalTraits" => "general-traits".to_owned(),
        "generalNewtypes" => "general-newtypes".to_owned(),
        "verificationTimeLimit" | "timeLimit" => "verification-time-limit".to_owned(),
        "resourceLimit" => "resource-limit".to_owned(),
        "verifyIncludedFiles" | "verifyAllModules" => "verify-included-files".to_owned(),
        "dontVerifyDependencies" => "dont-verify-dependencies".to_owned(),
        "filterSymbol" | "proc" => "filter-symbol".to_owned(),
        "filterPosition" => "filter-position".to_owned(),
        "isolateAssertions" | "vcsSplitOnEveryAssert" => "isolate-assertions".to_owned(),
        "logFormat" => "log-format".to_owned(),
        "solverPath" => "solver-path".to_owned(),
        "solverLog" | "proverLog" => "solver-log".to_owned(),
        "solverOption" => "solver-option".to_owned(),
        "useBaseNameForFileName" => "use-basename-for-filename".to_owned(),
        "showSnippets" => "show-snippets".to_owned(),
        "disableNonlinearArithmetic" => "disable-nonlinear-arithmetic".to_owned(),
        "manualLemmaInduction" => "manual-lemma-induction".to_owned(),
        "manualTriggers" => "manual-triggers".to_owned(),
        "autoTriggers" => "auto-triggers".to_owned(),
        "extractCounterexample" => "extract-counterexample".to_owned(),
        "readsClausesOnMethods" => "reads-clauses-on-methods".to_owned(),
        "enforceDeterminism" => "enforce-determinism".to_owned(),
        "trackPrintEffects" => "track-print-effects".to_owned(),
        "relaxDefiniteAssignment" => "relax-definite-assignment".to_owned(),
        "warnShadowing" => "warn-shadowing".to_owned(),
        "defaultFunctionOpacity" => "default-function-opacity".to_owned(),
        "allowAxioms" => "allow-axioms".to_owned(),
        "allowExternalContracts" => "allow-external-contracts".to_owned(),
        "warnMissingConstructorParentheses" => "warn-missing-constructor-parentheses".to_owned(),
        "warnContradictoryAssumptions" => "warn-contradictory-assumptions".to_owned(),
        "warnRedundantAssumptions" => "warn-redundant-assumptions".to_owned(),
        "vcsCores" => "cores".to_owned(),
        "proverOpt" => "prover-opt".to_owned(),
        "noVerify" => "no-verify".to_owned(),
        "dafnyVerify" => "dafny-verify".to_owned(),
        "randomSeed" => "random-seed".to_owned(),
        "boogieOpt" => "boogie".to_owned(),
        "out" => "output".to_owned(),
        "compileTarget" => "target".to_owned(),
        "reportFormat" => "report-format".to_owned(),
        "reportFile" => "report-file".to_owned(),
        "maxResourceCount" => "max-resource-count".to_owned(),
        "errorLimit" => "error-limit".to_owned(),
        "vcsMaxKeepGoingSplits" => "vcs-max-keep-going-splits".to_owned(),
        "vcsMaxSplits" => "vcs-max-splits".to_owned(),
        "vcsLoad" => "vcs-load".to_owned(),
        "compileVerbose" => "compile-verbose".to_owned(),
        "spillTargetCode" => "spill-target-code".to_owned(),
        "traceTimes" => "trace-times".to_owned(),
        "tracePOs" => "trace-pos".to_owned(),
        other => other.to_owned(),
    }
}

fn take_value(
    name: &str,
    inline_val: Option<String>,
    raw: &[String],
    idx: &mut usize,
) -> Result<String, CliError> {
    if let Some(v) = inline_val {
        return Ok(v);
    }
    let next_idx = *idx + 1;
    let Some(next) = raw.get(next_idx) else {
        return Err(CliError {
            exit: ExitValue::DafnyError,
            message: format!("Required argument missing for option: '--{name}'\n"),
        });
    };
    *idx = next_idx;
    Ok(next.clone())
}

fn take_bool(
    name: &str,
    inline_val: Option<String>,
    raw: &[String],
    idx: &mut usize,
) -> Result<bool, CliError> {
    let Some(val) = inline_val else {
        // Check optional explicit `true`/`false` next token; otherwise `--flag` means `true`.
        if let Some(next) = raw.get(*idx + 1) {
            if next.eq_ignore_ascii_case("true") {
                *idx += 1;
                return Ok(true);
            }
            if next.eq_ignore_ascii_case("false") {
                *idx += 1;
                return Ok(false);
            }
        }
        return Ok(true);
    };
    if val.eq_ignore_ascii_case("true") || val == "1" {
        Ok(true)
    } else if val.eq_ignore_ascii_case("false") || val == "0" {
        Ok(false)
    } else {
        Err(CliError {
            exit: ExitValue::DafnyError,
            message: format!("Invalid boolean value '{val}' for '--{name}'\n"),
        })
    }
}

fn parse_function_syntax(val: &str) -> Result<FunctionSyntax, CliError> {
    match val {
        "3" => Ok(FunctionSyntax::V3),
        "4" => Ok(FunctionSyntax::V4),
        "migration3to4" => Ok(FunctionSyntax::Migration3To4),
        "experimentalDefaultGhost" => Ok(FunctionSyntax::ExperimentalDefaultGhost),
        "experimentalDefaultCompiled" => Ok(FunctionSyntax::ExperimentalDefaultCompiled),
        "experimentalPredicateAlwaysGhost" => Ok(FunctionSyntax::ExperimentalPredicateAlwaysGhost),
        _ => Err(CliError {
            exit: ExitValue::DafnyError,
            message: format!("Invalid --function-syntax value '{val}'\n"),
        }),
    }
}

fn parse_quantifier_syntax(val: &str) -> Result<QuantifierSyntax, CliError> {
    match val {
        "3" | "Version3" => Ok(QuantifierSyntax::Version3),
        "4" | "Version4" => Ok(QuantifierSyntax::Version4),
        _ => Err(CliError {
            exit: ExitValue::DafnyError,
            message: format!("Invalid --quantifier-syntax value '{val}'\n"),
        }),
    }
}

fn parse_resource_limit(raw: &str) -> Option<u64> {
    let s = raw.trim().replace('_', "");
    if let Ok(n) = s.parse::<u64>() {
        return Some(n);
    }
    let (mantissa, exp_str) = s.split_once(['e', 'E'])?;
    let exp = exp_str.parse::<u32>().ok()?;
    let (int_part, frac_part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    if int_part.is_empty() && frac_part.is_empty() {
        return None;
    }
    let digits = format!("{int_part}{frac_part}");
    let val = digits.parse::<u64>().ok()?;
    let frac_len = u32::try_from(frac_part.len()).ok()?;
    if exp >= frac_len {
        let pow = 10_u64.checked_pow(exp - frac_len)?;
        val.checked_mul(pow)
    } else {
        let pow = 10_u64.checked_pow(frac_len - exp)?;
        Some(val / pow)
    }
}

fn parse_general_traits(val: &str) -> Result<GeneralTraits, CliError> {
    match val {
        "legacy" => Ok(GeneralTraits::Legacy),
        "datatype" => Ok(GeneralTraits::Datatype),
        "full" => Ok(GeneralTraits::Full),
        _ => Err(CliError {
            exit: ExitValue::DafnyError,
            message: format!("Invalid --general-traits value '{val}'\n"),
        }),
    }
}

fn parse_log_format(val: &str) -> Result<LogFormatSpec, CliError> {
    let mut parts = val.split(';');
    let kind_str = parts.next().unwrap_or("");
    let kind = match kind_str.to_ascii_lowercase().as_str() {
        "text" => LogFormatKind::Text,
        "csv" => LogFormatKind::Csv,
        "trx" => LogFormatKind::Trx,
        "json" => LogFormatKind::Json,
        _ => {
            return Err(CliError {
                exit: ExitValue::DafnyError,
                message: format!("Unsupported --log-format '{val}'\n"),
            });
        }
    };
    let mut log_file_name = None;
    for param in parts {
        let trimmed = param.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((k, v)) = trimmed.split_once('=')
            && k.eq_ignore_ascii_case("LogFileName")
        {
            log_file_name = Some(PathBuf::from(v.trim()));
        }
    }
    Ok(LogFormatSpec {
        kind,
        log_file_name,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unicode_char_false_triggers_warning_as_error_by_default() {
        let opts = parse_cli_args(["verify", "--unicode-char:false", "foo.dfy"])
            .expect("parse must succeed");
        let err = opts
            .validate()
            .expect_err("must fail without --allow-deprecation");
        assert_eq!(err.exit, ExitValue::DafnyError);
        assert!(err.message.contains("unicode-char has been deprecated"));
        assert!(err.message.contains("--allow-warnings is false"));

        let res_opts = parse_cli_args(["resolve", "--unicode-char:false", "foo.dfy"])
            .expect("resolve parse must succeed");
        assert!(res_opts.validate().is_ok());
    }

    #[test]
    fn unicode_char_false_with_allow_deprecation_succeeds() {
        let opts = parse_cli_args([
            "verify",
            "--unicode-char:false",
            "--allow-deprecation",
            "foo.dfy",
        ])
        .expect("parse must succeed");
        assert!(opts.validate().is_ok());
    }

    #[test]
    fn log_format_parses_vstest_filename() {
        let opts = parse_cli_args([
            "verify",
            "--log-format",
            "text;LogFileName=/tmp/verify.txt",
            "foo.dfy",
        ])
        .expect("parse must succeed");
        assert_eq!(opts.log_format.len(), 1);
        assert_eq!(opts.log_format[0].kind, LogFormatKind::Text);
        assert_eq!(
            opts.log_format[0].log_file_name,
            Some(PathBuf::from("/tmp/verify.txt"))
        );
    }

    #[test]
    fn parses_legacy_slash_flags_and_auxiliary_options() {
        let opts = parse_cli_args([
            "/verifyAllModules:1",
            "/vcsCores:4",
            "/proverOpt:O:smt.random_seed=7",
            "/dafnyVerify:0",
            "/randomSeed:42",
            "/out:/tmp/out.rs",
            "/compile:0",
            "/proc:*Foo*",
            "/reportFormat:markdown",
            "/iterations:5",
            "/maxResourceCount:100000",
            "/Users/example/test.dfy",
        ])
        .expect("legacy flags must parse");
        assert!(opts.verify_included_files);
        assert_eq!(opts.cores.as_deref(), Some("4"));
        assert_eq!(opts.solver_options, vec!["smt.random_seed=7"]);
        assert!(opts.no_verify);
        assert_eq!(opts.random_seed, Some(42));
        assert_eq!(opts.output_path, Some(PathBuf::from("/tmp/out.rs")));
        assert_eq!(opts.filter_symbol, vec!["*Foo*"]);
        assert_eq!(opts.audit_report_format, AuditReportFormat::Markdown);
        assert_eq!(opts.iterations, 5);
        assert_eq!(opts.max_resource_count, Some(100_000));
        assert_eq!(opts.inputs, vec![PathBuf::from("/Users/example/test.dfy")]);

        let fmt_opts = parse_cli_args(["format", "--check", "--print", "a.dfy"])
            .expect("format flags must parse");
        assert_eq!(fmt_opts.command, Command::Format);
        assert!(fmt_opts.format_check);
        assert!(fmt_opts.format_print);

        let trigger_and_induction_opts = parse_cli_args([
            "verify",
            "--manual-triggers",
            "--solver-option=\"O:smt.arith.solver=6\"",
            "/induction:3",
            "a.dfy",
        ])
        .expect("trigger and induction flags must parse");
        assert!(trigger_and_induction_opts.manual_triggers);
        assert_eq!(
            trigger_and_induction_opts.solver_options,
            vec!["smt.arith.solver=6"]
        );
        assert_eq!(trigger_and_induction_opts.induction_mode, Some(3));

        let auto0 = parse_cli_args(["/autoTriggers:0", "/induction:0", "a.dfy"])
            .expect("autoTriggers:0 must parse");
        assert!(auto0.manual_triggers);
        assert_eq!(auto0.induction_mode, Some(0));
        assert!(auto0.manual_lemma_induction);

        let rlimit_sci = parse_cli_args(["verify", "--resource-limit", "10e6", "a.dfy"])
            .expect("scientific resource-limit must parse");
        assert_eq!(rlimit_sci.resource_limit, Some(10_000_000));
        let rlimit_colon =
            parse_cli_args(["verify", "--resource-limit:5e6", "a.dfy"]).expect("5e6 must parse");
        assert_eq!(rlimit_colon.resource_limit, Some(5_000_000));
    }

    #[test]
    fn equals_flags_with_colons_and_bare_compat_flags_preserve_inputs() {
        let opts = parse_cli_args([
            "verify",
            "--prover-opt=O:smt.random_seed=7",
            "--filter-position=file.dfy:10",
            "--deprecation",
            "foo.dfy",
        ])
        .expect("equals flags with colons must parse");
        assert_eq!(opts.solver_options, vec!["smt.random_seed=7"]);
        assert_eq!(opts.filter_position, vec!["file.dfy:10"]);
        assert_eq!(opts.inputs, vec![PathBuf::from("foo.dfy")]);

        let tr = parse_cli_args(["translate", "/target:js", "foo.dfy"])
            .expect("translate /target:js must parse");
        assert_eq!(tr.command, Command::Translate);
        assert_eq!(tr.translate_target.as_deref(), Some("js"));
        assert_eq!(tr.inputs, vec![PathBuf::from("foo.dfy")]);

        let uc = parse_cli_args([
            "verify",
            "--unicode-char:false",
            "--unicode-char:true",
            "foo.dfy",
        ])
        .expect("unicode-char toggle must parse");
        assert!(uc.validate().is_ok());
    }
}
