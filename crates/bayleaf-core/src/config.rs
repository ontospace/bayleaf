use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::exit::ExitValue;
use crate::options::{ProjectValue, ValueKind, is_dafny_option, option_kind};

/// What `verify --progress` prints while it verifies.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Progress {
    #[default]
    None,
    /// A line before each declaration.
    Symbol,
    /// Also a line after each verification condition.
    Batch,
}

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
    Smt,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuditReportFormat {
    Text,
    MarkdownTable,
    MarkdownIetf,
    Html,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogFormatSpec {
    pub kind: LogFormatKind,
    pub log_file_name: Option<PathBuf>,
}

/// Default per-VC verification time limit in seconds, matching upstream Dafny nightly
/// (`--verification-time-limit` default of `30`; `0` disables the limit).
pub const DEFAULT_VERIFICATION_TIME_LIMIT_SECS: u64 = 30;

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
    /// Lets a newtype have any base type.
    pub general_newtypes: bool,
    pub general_traits: GeneralTraits,
    pub verification_time_limit: Option<u64>,
    pub resource_limit: Option<u64>,
    /// Maximum errors reported per procedure (`0` = unlimited). Defaults to `5`, matching Dafny.
    pub error_limit: usize,
    pub cores: Option<String>,
    pub verify_included_files: bool,
    pub filter_symbol: Vec<String>,
    /// The regular expression that selects the methods of `test`.
    pub methods_to_test: Option<String>,
    pub filter_position: Vec<String>,
    pub isolate_assertions: bool,
    pub warn_contradictory_assumptions: bool,
    pub warn_redundant_assumptions: bool,
    pub analyze_proofs: bool,
    pub suggest_proof_refactoring: bool,
    pub show_hints: bool,
    pub verification_coverage_report: Option<PathBuf>,
    pub no_timestamp_for_coverage_report: bool,
    pub log_format: Vec<LogFormatSpec>,
    /// The message of Dafny for the first wrong value of `--log-format`.
    pub log_format_error: Option<String>,
    pub solver_path: Option<PathBuf>,
    pub solver_log: Option<PathBuf>,
    /// A CLI prover option missing the SMT-LIB option prefix. The prover
    /// reports it at the first selected task, after resolution.
    pub solver_option_error: Option<String>,
    /// A Dafny prover option is applied before the implementation's solver
    /// setting. Native callers can instead supply a direct solver override.
    pub prover_arithmetic_option: bool,
    pub solver_options: Vec<String>,
    pub boogie_options: Vec<String>,
    pub bprint: Option<PathBuf>,
    pub prelude: Option<PathBuf>,
    pub libraries: Vec<PathBuf>,
    pub use_basename_for_filename: bool,
    pub show_snippets: bool,
    pub warn_shadowing: bool,
    pub warn_missing_constructor_parentheses: bool,
    /// Generates `A_mB` and not `A.B` for the name of a nested module.
    pub legacy_module_names: bool,
    /// Searches for a project file in the folder of the first input and in its parents.
    pub find_project: bool,
    /// Writes the runtime next to the generated code. `None` is the default of the command.
    pub include_runtime: Option<bool>,
    pub stdin: bool,
    pub smt_timeout_ms: Option<u64>,
    pub smt_version: bool,
    pub smt_help: bool,
    pub no_cache: bool,
    pub strict_fresh_solver: bool,
    pub disable_nonlinear_arithmetic: bool,
    pub manual_lemma_induction: bool,
    pub manual_triggers: bool,
    pub induction_mode: Option<u8>,
    pub extract_counterexample: bool,
    pub reads_clauses_on_methods: bool,
    pub enforce_determinism: bool,
    /// Adds the identifier and the explanation of errors, and the files that the compiler writes.
    pub verbose: bool,
    pub progress: Progress,
    /// Keeps the translated source files of `run` and `build`.
    pub spill_translation: bool,
    /// Writes the code for Rust also if the program has a construct that Rust does not support.
    pub emit_uncompilable_code: bool,
    /// The names of the options on the command line. They win against a project file.
    pub given: BTreeSet<String>,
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
    pub audit_report_format: Option<AuditReportFormat>,
    pub audit_report_file: Option<PathBuf>,
    /// Compare the report with the report file and do not write it.
    pub audit_compare_report: bool,
    /// The number of seeds of `measure-complexity`.
    pub iterations: usize,
    /// The number of results that `measure-complexity` shows.
    pub worst_amount: usize,
    pub random_seed: Option<u64>,
    pub max_resource_count: Option<u64>,
    /// `find-dead-code`: how often a loop head is visited. `None` uses the loop invariants.
    pub loop_unroll: Option<usize>,
    /// `find-dead-code`: the maximum length of a sequence.
    pub length_limit: Option<u32>,
    /// `find-dead-code`: the directory for the coverage report.
    pub coverage_report: Option<PathBuf>,
    pub inputs: Vec<PathBuf>,
    /// The project file that gave some of the options and inputs.
    pub project_file: Option<PathBuf>,
    /// The project file has a warning, which counts for `allow_warnings`.
    pub has_project_warning: bool,
    /// The arguments that `run` gives to the user program.
    pub program_args: Vec<String>,
    /// Messages that a command prints before all other output.
    pub cli_notes: Vec<String>,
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
            type_system_refresh: true,
            general_newtypes: true,
            general_traits: GeneralTraits::Datatype,
            verification_time_limit: None,
            resource_limit: None,
            error_limit: 5,
            cores: None,
            verify_included_files: false,
            filter_symbol: Vec::new(),
            methods_to_test: None,
            filter_position: Vec::new(),
            isolate_assertions: false,
            warn_contradictory_assumptions: false,
            warn_redundant_assumptions: false,
            analyze_proofs: false,
            suggest_proof_refactoring: false,
            show_hints: false,
            verification_coverage_report: None,
            no_timestamp_for_coverage_report: false,
            log_format: Vec::new(),
            log_format_error: None,
            solver_path: None,
            solver_log: None,
            solver_option_error: None,
            prover_arithmetic_option: false,
            solver_options: Vec::new(),
            boogie_options: Vec::new(),
            bprint: None,
            prelude: None,
            libraries: Vec::new(),
            use_basename_for_filename: false,
            show_snippets: true,
            warn_shadowing: false,
            warn_missing_constructor_parentheses: false,
            legacy_module_names: false,
            find_project: false,
            include_runtime: None,
            stdin: false,
            smt_timeout_ms: None,
            smt_version: false,
            smt_help: false,
            no_cache: false,
            strict_fresh_solver: false,
            disable_nonlinear_arithmetic: false,
            manual_lemma_induction: false,
            manual_triggers: false,
            induction_mode: None,
            extract_counterexample: false,
            reads_clauses_on_methods: false,
            enforce_determinism: false,
            verbose: false,
            progress: Progress::None,
            spill_translation: false,
            emit_uncompilable_code: false,
            given: BTreeSet::new(),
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
            audit_report_format: None,
            audit_report_file: None,
            audit_compare_report: false,
            iterations: 1,
            worst_amount: 10,
            random_seed: None,
            max_resource_count: None,
            loop_unroll: None,
            length_limit: None,
            coverage_report: None,
            inputs: Vec::new(),
            project_file: None,
            has_project_warning: false,
            program_args: Vec::new(),
            cli_notes: Vec::new(),
            cli_warnings: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliError {
    pub exit: ExitValue,
    pub message: String,
    /// The command line does not fit the command. Dafny then prints the help on stdout and the
    /// message on stderr.
    pub is_usage: bool,
}

const fn dafny_error(message: String) -> CliError {
    CliError {
        exit: ExitValue::DafnyError,
        message,
        is_usage: false,
    }
}

const fn usage_error(message: String) -> CliError {
    CliError {
        exit: ExitValue::PreprocessingError,
        message,
        is_usage: true,
    }
}

/// Boogie's SMT-LIB prover has its own option namespace. These settings
/// and command-line arguments belong to the prover, not to (set-option).
#[must_use]
pub fn is_prover_setting(raw: &str) -> bool {
    let name = raw.split_once('=').map_or(raw, |(key, _)| key);
    raw.starts_with("C:")
        || matches!(
            name,
            "PROVER_PATH"
                | "PROVER_NAME"
                | "LOG_FILE"
                | "APPEND_LOG_FILE"
                | "FORCE_LOG_STATUS"
                | "MEMORY_LIMIT"
                | "VERBOSITY"
                | "TIME_LIMIT"
                | "BATCH_MODE"
                | "SOLVER"
                | "USE_WEIGHTS"
                | "INSPECTOR"
                | "LOGIC"
        )
}

impl DafnyOptions {
    /// Effective per-VC verification time limit in seconds (`None` means unlimited, matching
    /// upstream Dafny's `--verification-time-limit` default of 30s where `0` disables the limit).
    #[must_use]
    pub fn effective_verification_time_limit(&self, vc_limit: Option<u64>) -> Option<u64> {
        let raw = vc_limit
            .or(self.verification_time_limit)
            .unwrap_or(DEFAULT_VERIFICATION_TIME_LIMIT_SECS);
        (raw > 0).then_some(raw)
    }

    /// Dafny matches a substring of the source name. A final dot instead
    /// anchors the preceding text at the end of that name.
    #[must_use]
    pub fn matches_symbol(&self, name: &str) -> bool {
        self.filter_symbol.is_empty()
            || self.filter_symbol.iter().any(|filter| {
                filter.strip_suffix('.').map_or_else(
                    || name.contains(filter.as_str()),
                    |suffix| name.ends_with(suffix),
                )
            })
    }

    /// Add an argument that is not an option. `run` has one file; the rest goes to the program.
    fn push_operand(&mut self, arg: &str) {
        if self.command == Command::Run && !self.inputs.is_empty() {
            self.program_args.push(arg.to_owned());
        } else {
            self.inputs.push(PathBuf::from(arg));
        }
    }

    /// Validate CLI option combinations and warning-as-error rules, matching upstream Dafny nightly.
    ///
    /// # Errors
    /// Returns [`CliError`] if warning-as-error fails or options are mutually incompatible.
    pub fn validate(&self) -> Result<(), CliError> {
        if self.standard_libraries && !self.unicode_char {
            return Err(dafny_error(
                "Error: --standard-libraries is not compatible with --unicode-char:false\n"
                    .to_owned(),
            ));
        }
        Ok(())
    }

    /// Whether any enabled option requires Z3 unsat-core proof dependency tracking.
    #[must_use]
    pub const fn needs_unsat_cores(&self) -> bool {
        self.warn_contradictory_assumptions
            || self.warn_redundant_assumptions
            || self.analyze_proofs
            || self.suggest_proof_refactoring
            || self.verification_coverage_report.is_some()
    }

    /// Sets the option `name`. Returns `false` if there is no such option.
    #[allow(clippy::too_many_lines)]
    fn apply_flag(&mut self, name: &str, flag: &mut Flag<'_>) -> Result<bool, CliError> {
        let opts = self;
        match name {
            "unicode-char" => {
                let v = flag.boolean()?;
                opts.unicode_char = v;
                opts.unicode_char_explicit_false = !v;
            }
            "allow-warnings" => opts.allow_warnings = flag.boolean()?,
            "allow-deprecation" => opts.allow_deprecation = flag.boolean()?,
            "standard-libraries" => opts.standard_libraries = flag.boolean()?,
            "type-system-refresh" => opts.type_system_refresh = flag.boolean()?,
            "general-newtypes" => opts.general_newtypes = flag.boolean()?,
            "warn-shadowing" => opts.warn_shadowing = flag.boolean()?,
            "warn-missing-constructor-parentheses" => {
                opts.warn_missing_constructor_parentheses = flag.boolean()?;
            }
            "legacy-module-names" => opts.legacy_module_names = flag.boolean()?,
            "find-project" => opts.find_project = flag.boolean()?,
            "include-runtime" => opts.include_runtime = Some(flag.boolean()?),
            "dont-verify-dependencies" | "fast-smt" => {
                flag.boolean()?;
            }
            "warn-contradictory-assumptions" => {
                opts.warn_contradictory_assumptions = flag.boolean()?;
            }
            "warn-redundant-assumptions" => {
                opts.warn_redundant_assumptions = flag.boolean()?;
            }
            "show-hints" => {
                opts.show_hints = flag.boolean()?;
            }
            "analyze-proofs" => {
                opts.analyze_proofs = flag.boolean()?;
            }
            "suggest-proof-refactoring" => {
                opts.suggest_proof_refactoring = flag.boolean()?;
            }
            "verification-coverage-report" => {
                opts.verification_coverage_report = Some(flag.path()?);
            }
            "no-timestamp-for-coverage-report" => {
                opts.no_timestamp_for_coverage_report = flag.boolean()?;
            }
            "optimize-erasable-datatype-wrapper" | "optimize-erasable-datatype-wrappers" => {
                opts.optimize_erasable_datatype_wrappers = flag.boolean()?;
            }
            "verify-included-files" => opts.verify_included_files = flag.boolean()?,
            "isolate-assertions" => opts.isolate_assertions = flag.boolean()?,
            "use-basename-for-filename" => opts.use_basename_for_filename = flag.boolean()?,
            "show-snippets" => opts.show_snippets = flag.boolean()?,
            "stdin" => opts.stdin = flag.boolean()?,
            "no-cache" => opts.no_cache = flag.boolean()?,
            "strict-fresh-solver" => opts.strict_fresh_solver = flag.boolean()?,
            "function-syntax" => opts.function_syntax = parse_function_syntax(&flag.value()?)?,
            "quantifier-syntax" => {
                opts.quantifier_syntax = parse_quantifier_syntax(&flag.value()?)?;
            }
            "general-traits" => opts.general_traits = parse_general_traits(&flag.value()?)?,
            "verification-time-limit" | "time-limit" => {
                opts.verification_time_limit = Some(flag.uint()?);
            }
            "resource-limit" | "rlimit" => {
                let v = flag.value()?;
                let parsed = parse_resource_limit(&v)
                    .ok_or_else(|| usage_error(format!("Cannot parse resource limit: {v}\n")))?;
                opts.resource_limit = Some(parsed);
            }
            "error-limit" => {
                opts.error_limit = flag.uint()?;
            }
            "cores" => {
                let cores = flag.value()?;
                check_cores(&cores)?;
                opts.cores = Some(cores);
            }
            "filter-symbol" => opts.filter_symbol = vec![flag.value()?],
            "methods-to-test" => {
                let pattern = flag.value()?;
                crate::regex::Regex::new(&pattern)
                    .map_err(|message| dafny_error(format!("{message}\n")))?;
                opts.methods_to_test = Some(pattern);
            }
            "filter-position" => opts.filter_position.push(flag.value()?),
            "log-format" => match parse_log_format(&flag.value()?) {
                Ok(spec) => opts.log_format.push(spec),
                Err(message) => {
                    opts.log_format_error.get_or_insert(message);
                }
            },
            "solver-path" => opts.solver_path = Some(flag.path()?),
            "solver-log" => opts.solver_log = Some(flag.path()?),
            "solver-option" | "prover-opt" => {
                let v = flag.value()?;
                let stripped = v.trim_matches('"');
                if let Some(option) = stripped.strip_prefix("O:") {
                    opts.prover_arithmetic_option |= option.starts_with("smt.arith.solver=");
                    // Keep the prefix when a solver parameter happens to have
                    // the name of a prover setting.
                    let name = if is_prover_setting(option) {
                        stripped
                    } else {
                        option
                    };
                    opts.solver_options.push(name.to_owned());
                } else if let Some(solver) = stripped.strip_prefix("SOLVER=")
                    && !["z3", "cvc5", "yices2", "noop"]
                        .iter()
                        .any(|name| solver.eq_ignore_ascii_case(name))
                {
                    opts.solver_option_error.get_or_insert_with(|| {
                        "Invalid SOLVER value; must be 'Z3' or 'CVC5' or 'Yices2' or 'noop'"
                            .to_owned()
                    });
                } else if is_prover_setting(stripped) {
                    opts.solver_options.push(stripped.to_owned());
                } else {
                    opts.solver_option_error
                        .get_or_insert_with(|| format!("Unrecognised prover option: {stripped}"));
                }
            }
            "boogie" => {
                let raw = flag.value()?;
                opts.prover_arithmetic_option |= raw.starts_with("/proverOpt:O:smt.arith.solver=")
                    || raw.starts_with("-proverOpt:O:smt.arith.solver=");
                opts.boogie_options.push(raw);
            }
            "bprint" => opts.bprint = Some(flag.path()?),
            "prelude" => opts.prelude = Some(flag.path()?),
            "library" => opts.libraries.push(flag.path()?),
            "disable-nonlinear-arithmetic" => {
                opts.disable_nonlinear_arithmetic = flag.boolean()?;
            }
            "manual-lemma-induction" => opts.manual_lemma_induction = flag.boolean()?,
            "extract-counterexample" => opts.extract_counterexample = flag.boolean()?,
            "reads-clauses-on-methods" => opts.reads_clauses_on_methods = flag.boolean()?,
            "enforce-determinism" => opts.enforce_determinism = flag.boolean()?,
            "track-print-effects" => opts.track_print_effects = flag.boolean()?,
            "relax-definite-assignment" => opts.relax_definite_assignment = flag.boolean()?,
            "default-function-opacity" => {
                let name = enum_value("default-function-opacity", &flag.value()?)?;
                opts.default_function_opacity = Some(name.to_owned());
            }
            "allow-axioms" => opts.allow_axioms = flag.boolean()?,
            "allow-external-contracts" => opts.allow_external_contracts = flag.boolean()?,
            "referrers" => opts.referrers = flag.boolean()?,
            "no-verify" | "hidden-no-verify" => opts.no_verify = flag.boolean()?,
            "dafny-verify" => opts.no_verify = !flag.boolean()?,
            "target" => opts.translate_target = Some(flag.value()?),
            "output" => opts.output_path = Some(flag.path()?),
            "check" => opts.format_check = flag.boolean()?,
            "report-format" => {
                let v = flag.value()?;
                opts.audit_report_format = Some(match v.as_str() {
                    "txt" => AuditReportFormat::Text,
                    "md" | "markdown" | "md-table" | "markdown-table" => {
                        AuditReportFormat::MarkdownTable
                    }
                    "md-ietf" | "markdown-ietf" => AuditReportFormat::MarkdownIetf,
                    "html" => AuditReportFormat::Html,
                    _ => {
                        let values = [
                            "html",
                            "md",
                            "markdown",
                            "md-table",
                            "markdown-table",
                            "md-ietf",
                            "markdown-ietf",
                            "txt",
                        ];
                        return Err(usage_error(not_one_of(&v, &values)));
                    }
                });
            }
            "compare-report" => opts.audit_compare_report = flag.boolean()?,
            "report-file" => opts.audit_report_file = Some(flag.path()?),
            "mutations" => opts.iterations = flag.int()?,
            "worst-amount" => opts.worst_amount = flag.int()?,
            "iterations" => {
                opts.iterations = flag.int()?;
                if opts.iterations == 0 {
                    return Err(dafny_error(format!("--{name} must be >= 1\n")));
                }
            }
            "random-seed" => opts.random_seed = Some(flag.int()?),
            "loop-unroll" if opts.command == Command::FindDeadCode => {
                let visits: i64 = flag.int()?;
                opts.loop_unroll = usize::try_from(visits).ok();
            }
            "length-limit" if opts.command == Command::FindDeadCode => {
                let limit: u32 = flag.uint()?;
                opts.length_limit = (limit > 0).then_some(limit);
            }
            "expected-coverage-report" | "coverage-report"
                if opts.command == Command::FindDeadCode =>
            {
                opts.coverage_report = Some(flag.path()?);
            }
            "print-bpl" if opts.command == Command::FindDeadCode => {
                opts.bprint = Some(flag.path()?);
            }
            // The solver gets only the declarations that a query needs in any case.
            "force-prune" if opts.command == Command::FindDeadCode => {
                flag.boolean()?;
            }
            "max-resource-count" => opts.max_resource_count = Some(flag.int()?),
            "manual-triggers" => opts.manual_triggers = flag.boolean()?,
            "auto-triggers" => {
                let v = flag.value()?;
                opts.manual_triggers = match v.as_str() {
                    "0" | "false" => true,
                    "1" | "true" => false,
                    _ => {
                        return Err(dafny_error(format!(
                            "Invalid boolean/int for --{name}: {v}\n"
                        )));
                    }
                };
            }
            "induction" => {
                let mode: u8 = flag.int()?;
                opts.induction_mode = Some(mode);
                if mode == 0 {
                    opts.manual_lemma_induction = true;
                }
            }
            "print" => {
                if opts.command == Command::Format {
                    opts.format_print = flag.boolean()?;
                } else {
                    flag.skip_optional_value();
                }
            }
            "verbose" => opts.verbose = flag.boolean()?,
            "spill-translation" => opts.spill_translation = flag.boolean()?,
            "emit-uncompilable-code" => opts.emit_uncompilable_code = flag.boolean()?,
            "progress" => {
                let level = flag.value()?;
                opts.progress = match level.to_ascii_lowercase().as_str() {
                    "symbol" => Progress::Symbol,
                    "batch" => Progress::Batch,
                    _ => Progress::None,
                };
            }
            // Recognized informational / compatibility flags accepted without error.
            "log-level"
            | "log-location"
            | "boogie-filter"
            | "rprint"
            | "print-mode"
            | "rewrite-focal-predicates"
            | "compile"
            | "vcs-max-keep-going-splits"
            | "vcs-max-splits"
            | "vcs-load"
            | "arith"
            | "compile-verbose"
            | "spill-target-code"
            | "deprecation"
            | "dprint" => flag.skip_optional_value(),
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// Sets an option from a value in a project file, as if the value came from the command line.
    /// Relative paths start at `project_dir`. An option on the command line wins; if it can have
    /// more than one value, its values come after those of the project file.
    ///
    /// # Errors
    /// Returns the message of Dafny if the option does not accept the value.
    pub fn apply_project_value(
        &mut self,
        name: &str,
        value: &ProjectValue,
        project_dir: &Path,
    ) -> Result<(), String> {
        // Dafny reads these options before the project file.
        if matches!(name, "use-basename-for-filename" | "find-project") {
            return Ok(());
        }
        let Some(kind) = option_kind(self.command, name) else {
            return Ok(());
        };
        let tokens = value.tokens();
        // Without a value, Dafny uses the default of the option.
        if !tokens.iter().all(|token| kind.accepts(token)) {
            return Err(project_value_error(name, value, kind));
        }
        if self.given.contains(name) && !kind.is_list() {
            return Ok(());
        }
        let from_cli = (
            std::mem::take(&mut self.libraries),
            std::mem::take(&mut self.solver_options),
            std::mem::take(&mut self.boogie_options),
            std::mem::take(&mut self.log_format),
        );
        let mut result = Ok(());
        for token in tokens {
            let is_path = matches!(kind, ValueKind::File | ValueKind::FileList);
            let text = if is_path {
                project_dir.join(token).to_string_lossy().into_owned()
            } else if kind == ValueKind::Bool {
                token.trim().to_owned()
            } else {
                token.clone()
            };
            let mut idx = 0;
            let mut flag = Flag::new(name, Some(&text), &[], &mut idx);
            if let Err(err) = self.apply_flag(name, &mut flag) {
                result = Err(err.message.trim_end().to_owned());
            }
        }
        self.libraries.extend(from_cli.0);
        self.solver_options.extend(from_cli.1);
        self.boogie_options.extend(from_cli.2);
        self.log_format.extend(from_cli.3);
        result
    }
}

/// The message of Dafny for a value in a project file that an option does not accept.
#[must_use]
pub fn project_value_error(name: &str, value: &ProjectValue, kind: ValueKind) -> String {
    let type_name = kind.type_name();
    format!("could not parse value '{value}' for option '{name}' that has type '{type_name}'")
}

/// Parse upstream Dafny nightly CLI arguments (modern `--flag[:|=]val`, `--flag val`, and legacy `/flag:val`).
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
    let mut has_command = false;

    while let Some(arg) = raw.get(idx) {
        if arg == "--" {
            for operand in raw.iter().skip(idx + 1) {
                opts.push_operand(operand);
            }
            break;
        }
        // After its file, `run` takes only `--name` and `-n` as options.
        if opts.command == Command::Run
            && !opts.inputs.is_empty()
            && !arg.starts_with("--")
            && (!arg.starts_with('-') || arg.chars().nth(2).is_some_and(|c| c != ':' && c != '='))
        {
            opts.push_operand(arg);
            idx += 1;
            continue;
        }
        if !seen_command && !arg.starts_with('-') && !arg.starts_with('/') {
            if let Some(cmd) = parse_subcommand(arg) {
                opts.command = cmd;
                if cmd == Command::Smt {
                    parse_smt_args(&raw[idx + 1..], &mut opts)?;
                    return Ok(opts);
                }
                seen_command = true;
                has_command = true;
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
            if !arg.contains(['.', '/']) {
                let message = format!(
                    "*** Error: '{arg}': The first input must be a command or a legacy option or file with supported extension\n"
                );
                return Err(CliError {
                    is_usage: false,
                    ..usage_error(message)
                });
            }
            // Legacy CLI invocation without subcommand (`dafny file.dfy`) defaults to Verify.
            seen_command = true;
        }

        if let Some((name, inline_val)) = split_flag(arg) {
            let mut inline_val = inline_val;
            let is_long = arg.starts_with("--");
            match name {
                "version" => {
                    opts.command = Command::Version;
                    return Ok(opts);
                }
                "h" | "help" | "?" | "help-internal" => {
                    opts.command = Command::Help;
                    return Ok(opts);
                }
                "input" if opts.command == Command::Run => {
                    let path = Flag::new(name, inline_val, &raw, &mut idx).path()?;
                    opts.inputs.push(path);
                    idx += 1;
                    continue;
                }
                _ => {}
            }
            let kind = option_kind(opts.command, name);
            // An option of another command is not an option here.
            let is_foreign = is_long && has_command && kind.is_none() && is_dafny_option(name);
            if is_long
                && has_command
                && kind == Some(ValueKind::Bool)
                && let Some(value) = inline_val
                && !ValueKind::Bool.accepts(value)
            {
                opts.push_operand(value);
                inline_val = None;
            }
            let mut flag = Flag::new(name, inline_val, &raw, &mut idx);
            if !is_foreign && opts.apply_flag(name, &mut flag)? {
                opts.given.insert(name.to_owned());
            } else if opts.command == Command::Run && !opts.inputs.is_empty() {
                if is_long {
                    opts.cli_notes.push(format!(
                        "Argument {arg} is not a Dafny option so it was interpreted as an argument to the user program, even though it starts with '--'. Move this argument to after a `--` token to silence this message."
                    ));
                }
                opts.push_operand(arg);
            } else if has_command {
                opts.push_operand(arg);
            } else {
                return Err(dafny_error(format!("Unrecognized option '{arg}'\n")));
            }
        } else {
            opts.push_operand(arg);
        }
        idx += 1;
    }

    // The value of the first option does not matter.
    if has_command
        && opts.enforce_determinism
        && opts.given.contains("enforce-determinism")
        && opts.given.contains("relax-definite-assignment")
    {
        return Err(usage_error(
            "The option relax-definite-assignment can not be used in conjunction with enforce-determinism.\n"
                .to_owned(),
        ));
    }

    if opts.command == Command::Translate && opts.translate_target.is_none() {
        return Err(usage_error(
            "Required command was not provided.\n".to_owned(),
        ));
    }

    // Dafny shows the source text only for commands that have the option for it.
    if option_kind(opts.command, "show-snippets").is_none() {
        opts.show_snippets = false;
    }

    if opts.unicode_char_explicit_false
        && !opts.allow_deprecation
        && opts.command == Command::Verify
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
        "smt" => Some(Command::Smt),
        _ => None,
    }
}

fn parse_smt_u64(flag: &str, raw: &str, allow_sci: bool) -> Result<u64, CliError> {
    let parsed = if allow_sci {
        parse_resource_limit(raw)
    } else {
        raw.trim().parse::<u64>().ok()
    };
    parsed.ok_or_else(|| {
        usage_error(format!(
            "Cannot parse argument '{raw}' for option '--{flag}' as unsigned integer.\n"
        ))
    })
}

fn parse_smt_args(args: &[String], opts: &mut DafnyOptions) -> Result<(), CliError> {
    let mut idx = 0_usize;
    let mut after_double_dash = false;
    while let Some(arg) = args.get(idx) {
        if after_double_dash {
            opts.push_operand(arg);
            idx += 1;
            continue;
        }
        match arg.as_str() {
            "--" => after_double_dash = true,
            "-" | "-in" | "--stdin" => opts.stdin = true,
            "-h" | "--help" | "-?" => {
                opts.smt_help = true;
                return Ok(());
            }
            "--version" | "-v" => {
                opts.smt_version = true;
                return Ok(());
            }
            _ if arg.starts_with('-') => {
                let (name, inline_val) = split_flag(arg)
                    .ok_or_else(|| usage_error(format!("Unrecognized option '{arg}'\n")))?;
                let mut take_val = || -> Result<String, CliError> {
                    if let Some(v) = inline_val {
                        return Ok(v.to_owned());
                    }
                    let next_idx = idx + 1;
                    let next = args.get(next_idx).ok_or_else(|| {
                        usage_error(format!(
                            "Required argument missing for option: '--{name}'.\n"
                        ))
                    })?;
                    idx = next_idx;
                    Ok(next.clone())
                };
                match name {
                    "timeout" => {
                        let v = take_val()?;
                        opts.smt_timeout_ms = Some(parse_smt_u64("timeout", &v, false)?);
                    }
                    "rlimit" | "resource-limit" => {
                        let v = take_val()?;
                        opts.resource_limit = Some(parse_smt_u64("rlimit", &v, true)?);
                    }
                    "seed" | "random-seed" => {
                        let v = take_val()?;
                        opts.random_seed = Some(parse_smt_u64("seed", &v, false)?);
                    }
                    _ => {
                        return Err(usage_error(format!(
                            "Unrecognized option '{arg}' for 'smt'\n"
                        )));
                    }
                }
            }
            _ => opts.push_operand(arg),
        }
        idx += 1;
    }
    if opts.inputs.len() > 1 {
        return Err(usage_error(
            "The 'smt' command accepts at most one input file.\n".to_owned(),
        ));
    }
    if opts.stdin && !opts.inputs.is_empty() {
        return Err(usage_error(
            "Cannot specify both stdin ('-'/'-in'/'--stdin') and an input file for 'smt'.\n"
                .to_owned(),
        ));
    }
    Ok(())
}

fn split_flag(arg: &str) -> Option<(&str, Option<&str>)> {
    let stripped = if let Some(rest) = arg.strip_prefix("--") {
        rest
    } else if let Some(rest) = arg.strip_prefix('/') {
        // Distinguish Unix file paths (`/Users/.../foo.dfy`) from legacy Windows/Dafny `/flag:val`.
        let key_part = rest.split([':', '=']).next().unwrap_or(rest);
        if key_part.is_empty()
            || key_part.contains('/')
            || (!rest.contains([':', '=']) && looks_like_input_file(rest))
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

    let (key, val) = stripped
        .split_once([':', '='])
        .map_or((stripped, None), |(key, val)| (key, Some(val)));
    Some((normalize_flag_name(key), val))
}

fn looks_like_input_file(arg: &str) -> bool {
    std::path::Path::new(arg).extension().is_some_and(|ext| {
        ext.eq_ignore_ascii_case("dfy")
            || ext.eq_ignore_ascii_case("doo")
            || ext.eq_ignore_ascii_case("toml")
    })
}

#[must_use]
pub fn normalize_flag_name(raw: &str) -> &str {
    match raw {
        "unicodeChar" => "unicode-char",
        "allowWarnings" => "allow-warnings",
        "allowDeprecation" => "allow-deprecation",
        "standardLibraries" => "standard-libraries",
        "functionSyntax" => "function-syntax",
        "quantifierSyntax" => "quantifier-syntax",
        "typeSystemRefresh" => "type-system-refresh",
        "generalTraits" => "general-traits",
        "generalNewtypes" => "general-newtypes",
        "verificationTimeLimit" | "timeLimit" => "verification-time-limit",
        "resourceLimit" => "resource-limit",
        "verifyIncludedFiles" | "verifyAllModules" => "verify-included-files",
        "dontVerifyDependencies" => "dont-verify-dependencies",
        "filterSymbol" | "proc" => "filter-symbol",
        "filterPosition" => "filter-position",
        "isolateAssertions" | "vcsSplitOnEveryAssert" => "isolate-assertions",
        "logFormat" => "log-format",
        "solverPath" => "solver-path",
        "solverLog" | "proverLog" => "solver-log",
        "solverOption" => "solver-option",
        "useBaseNameForFileName" => "use-basename-for-filename",
        "showSnippets" => "show-snippets",
        "disableNonlinearArithmetic" => "disable-nonlinear-arithmetic",
        "manualLemmaInduction" => "manual-lemma-induction",
        "manualTriggers" => "manual-triggers",
        "autoTriggers" => "auto-triggers",
        "extractCounterexample" => "extract-counterexample",
        "readsClausesOnMethods" => "reads-clauses-on-methods",
        "enforceDeterminism" => "enforce-determinism",
        "trackPrintEffects" => "track-print-effects",
        "relaxDefiniteAssignment" => "relax-definite-assignment",
        "warnShadowing" => "warn-shadowing",
        "defaultFunctionOpacity" => "default-function-opacity",
        "allowAxioms" => "allow-axioms",
        "allowExternalContracts" => "allow-external-contracts",
        "warnMissingConstructorParentheses" => "warn-missing-constructor-parentheses",
        "warnContradictoryAssumptions" => "warn-contradictory-assumptions",
        "warnRedundantAssumptions" => "warn-redundant-assumptions",
        "vcsCores" => "cores",
        "proverOpt" => "prover-opt",
        "noVerify" => "no-verify",
        "dafnyVerify" => "dafny-verify",
        "randomSeed" => "random-seed",
        "boogieOpt" => "boogie",
        "o" | "out" => "output",
        "t" | "compileTarget" => "target",
        "reportFormat" => "report-format",
        "reportFile" => "report-file",
        "maxResourceCount" => "max-resource-count",
        "errorLimit" => "error-limit",
        "vcsMaxKeepGoingSplits" => "vcs-max-keep-going-splits",
        "vcsMaxSplits" => "vcs-max-splits",
        "vcsLoad" => "vcs-load",
        "compileVerbose" => "compile-verbose",
        "spillTargetCode" => "spill-target-code",
        "traceTimes" => "trace-times",
        "tracePOs" => "trace-pos",
        other => other,
    }
}

/// The flag being parsed, plus the cursor that advances when it consumes the next token.
struct Flag<'a> {
    name: &'a str,
    inline_val: Option<&'a str>,
    raw: &'a [String],
    idx: &'a mut usize,
}

impl<'a> Flag<'a> {
    const fn new(
        name: &'a str,
        inline_val: Option<&'a str>,
        raw: &'a [String],
        idx: &'a mut usize,
    ) -> Self {
        Self {
            name,
            inline_val,
            raw,
            idx,
        }
    }

    fn value(&mut self) -> Result<String, CliError> {
        if let Some(v) = self.inline_val {
            return Ok(v.to_owned());
        }
        let next_idx = *self.idx + 1;
        let Some(next) = self.raw.get(next_idx) else {
            return Err(usage_error(format!(
                "Required argument missing for option: '--{}'.\n",
                self.name
            )));
        };
        *self.idx = next_idx;
        Ok(next.clone())
    }

    fn path(&mut self) -> Result<PathBuf, CliError> {
        self.value().map(PathBuf::from)
    }

    fn int<T: std::str::FromStr>(&mut self) -> Result<T, CliError> {
        let v = self.value()?;
        v.trim()
            .parse()
            .map_err(|_| self.invalid(&v, "System.Int32"))
    }

    fn uint<T: std::str::FromStr>(&mut self) -> Result<T, CliError> {
        let v = self.value()?;
        v.trim()
            .parse()
            .map_err(|_| self.invalid(&v, "System.UInt32"))
    }

    fn invalid(&self, v: &str, type_name: &str) -> CliError {
        usage_error(format!(
            "Cannot parse argument '{v}' for option '--{}' as expected type '{type_name}'.\n",
            self.name
        ))
    }

    fn boolean(&mut self) -> Result<bool, CliError> {
        let Some(val) = self.inline_val else {
            // Check optional explicit `true`/`false` next token; otherwise `--flag` means `true`.
            if let Some(next) = self.raw.get(*self.idx + 1) {
                if next.eq_ignore_ascii_case("true") {
                    *self.idx += 1;
                    return Ok(true);
                }
                if next.eq_ignore_ascii_case("false") {
                    *self.idx += 1;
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
            Err(dafny_error(format!(
                "Invalid boolean value '{val}' for '--{}'\n",
                self.name
            )))
        }
    }

    /// Consume the value of an ignored flag, unless the next token is a flag or an input file.
    fn skip_optional_value(&mut self) {
        if self.inline_val.is_none()
            && self.raw.get(*self.idx + 1).is_some_and(|next| {
                !next.starts_with('-') && split_flag(next).is_none() && !looks_like_input_file(next)
            })
        {
            *self.idx += 1;
        }
    }
}

fn not_one_of(val: &str, values: &[&str]) -> String {
    let mut message = format!("Argument '{val}' not recognized. Must be one of:\n");
    for value in values {
        message.push_str("\t'");
        message.push_str(value);
        message.push_str("'\n");
    }
    message
}

/// Parse a value of `--function-syntax`.
///
/// # Errors
/// Returns an error if `val` is no value of the option.
pub fn parse_function_syntax(val: &str) -> Result<FunctionSyntax, CliError> {
    match val {
        "3" => Ok(FunctionSyntax::V3),
        "4" => Ok(FunctionSyntax::V4),
        "migration3to4" => Ok(FunctionSyntax::Migration3To4),
        "experimentalDefaultGhost" => Ok(FunctionSyntax::ExperimentalDefaultGhost),
        "experimentalDefaultCompiled" => Ok(FunctionSyntax::ExperimentalDefaultCompiled),
        "experimentalPredicateAlwaysGhost" => Ok(FunctionSyntax::ExperimentalPredicateAlwaysGhost),
        _ => Err(usage_error(not_one_of(
            val,
            &[
                "3",
                "4",
                "migration3to4",
                "experimentalDefaultGhost",
                "experimentalDefaultCompiled",
                "experimentalPredicateAlwaysGhost",
            ],
        ))),
    }
}

/// Parse a value of `--quantifier-syntax`.
///
/// # Errors
/// Returns an error if `val` is no value of the option.
pub fn parse_quantifier_syntax(val: &str) -> Result<QuantifierSyntax, CliError> {
    match val {
        "3" | "Version3" => Ok(QuantifierSyntax::Version3),
        "4" | "Version4" => Ok(QuantifierSyntax::Version4),
        _ => Err(usage_error(not_one_of(val, &["3", "4"]))),
    }
}

pub(crate) fn parse_resource_limit(raw: &str) -> Option<u64> {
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
    Ok(match enum_value("general-traits", val)? {
        "Datatype" => GeneralTraits::Datatype,
        "Full" => GeneralTraits::Full,
        _ => GeneralTraits::Legacy,
    })
}

/// The name of the value of an enum option of `dafny verify`.
fn enum_value(option: &str, val: &str) -> Result<&'static str, CliError> {
    let kind = option_kind(Command::Verify, option);
    if let Some(name) = kind.and_then(|kind| kind.enum_name(val)) {
        return Ok(name);
    }
    let (type_name, mut names) = match kind {
        Some(ValueKind::Enum(type_name, names)) => (type_name, names.to_vec()),
        _ => ("", Vec::new()),
    };
    names.sort_unstable();
    Err(usage_error(format!(
        "Cannot parse argument '{val}' for option '--{option}' as expected type 'Microsoft.Dafny.CommonOptionBag+{type_name}'. Did you mean one of the following?\n{}\n",
        names.join("\n")
    )))
}

/// `--cores` has a number or a percentage.
fn check_cores(text: &str) -> Result<(), CliError> {
    let message = match text.strip_suffix('%') {
        Some(number) if number.trim().parse::<f64>().is_ok() => return Ok(()),
        Some(_) => format!("Could not parse percentage {text}\n"),
        None => match text.trim().parse::<u32>() {
            Ok(0) => "Number of cores to use must be greater than 0\n".to_owned(),
            Ok(_) => return Ok(()),
            Err(_) => format!("Could not parse number {text}\n"),
        },
    };
    Err(usage_error(message))
}

/// Reads `<logger>;<name>=<value>,…`. The error is the message of Dafny.
fn parse_log_format(config: &str) -> Result<LogFormatSpec, String> {
    let (logger, parameters) = config.split_once(';').unwrap_or((config, ""));
    let mut log_file_name = None;
    if config.contains(';') {
        for parameter in parameters.split(',') {
            let Some((name, value)) = parameter.split_once('=') else {
                return Err(format!(
                    "unknown parameter to `/verificationLogger:csv`: {parameter}"
                ));
            };
            if name == "LogFileName" {
                log_file_name = Some(PathBuf::from(value));
            }
        }
    }
    let kind = match logger {
        "text" => LogFormatKind::Text,
        "csv" => LogFormatKind::Csv,
        "trx" => LogFormatKind::Trx,
        "json" => LogFormatKind::Json,
        _ => return Err(format!("unsupported verification logger config: {config}")),
    };
    Ok(LogFormatSpec {
        kind,
        log_file_name,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unicode_char_false_is_deprecated_for_verify() {
        let opts = parse_cli_args(["verify", "--unicode-char:false", "foo.dfy"])
            .expect("parse must succeed");
        assert_eq!(
            opts.cli_warnings,
            ["CLI: Warning: the option unicode-char has been deprecated."]
        );

        let res_opts = parse_cli_args(["resolve", "--unicode-char:false", "foo.dfy"])
            .expect("resolve parse must succeed");
        assert_eq!(res_opts.cli_warnings, [""; 0]);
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
        assert_eq!(opts.cli_warnings, [""; 0]);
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
        assert_eq!(
            opts.audit_report_format,
            Some(AuditReportFormat::MarkdownTable)
        );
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

    #[test]
    fn run_gives_operands_after_the_file_to_the_program() {
        let opts = parse_cli_args([
            "run",
            "-t",
            "py",
            "a.dfy",
            "b",
            "/y",
            "-z",
            "--foo",
            "--no-verify",
            "--",
            "--",
            "--foo",
        ])
        .expect("parse");
        assert_eq!(opts.inputs, [PathBuf::from("a.dfy")]);
        assert!(opts.no_verify);
        assert_eq!(opts.program_args, ["b", "/y", "-z", "--foo", "--", "--foo"]);
        assert_eq!(opts.cli_notes.len(), 1);

        let opts = parse_cli_args(["run", "--", "a.dfy", "b"]).expect("parse");
        assert_eq!(opts.inputs, [PathBuf::from("a.dfy")]);
        assert_eq!(opts.program_args, ["b"]);

        let opts = parse_cli_args(["build", "a.dfy", "--", "b.dfy"]).expect("parse");
        assert_eq!(opts.inputs.len(), 2);
        assert_eq!(opts.program_args, Vec::<String>::new());
        // Dafny reports an unknown option as a file that it does not know.
        let opts = parse_cli_args(["build", "a.dfy", "--foo"]).expect("parse");
        assert_eq!(opts.inputs.last(), Some(&PathBuf::from("--foo")));
    }

    #[test]
    fn default_options_match_nightly_defaults() {
        let opts = DafnyOptions::default();
        assert!(opts.type_system_refresh);
        assert!(opts.general_newtypes);
        assert_eq!(opts.general_traits, GeneralTraits::Datatype);
    }

    #[test]
    fn parses_smt_subcommand_flags_and_inputs() {
        let ver = parse_cli_args(["smt", "--version"]).expect("smt --version");
        assert_eq!(ver.command, Command::Smt);
        assert!(ver.smt_version);

        let help = parse_cli_args(["smt", "-h"]).expect("smt -h");
        assert_eq!(help.command, Command::Smt);
        assert!(help.smt_help);

        let stdin_opts = parse_cli_args([
            "smt",
            "--timeout",
            "1500",
            "--rlimit=20000",
            "--seed:42",
            "-in",
        ])
        .expect("smt stdin opts");
        assert_eq!(stdin_opts.command, Command::Smt);
        assert_eq!(stdin_opts.smt_timeout_ms, Some(1500));
        assert_eq!(stdin_opts.resource_limit, Some(20_000));
        assert_eq!(stdin_opts.random_seed, Some(42));
        assert!(stdin_opts.stdin);

        let dash = parse_cli_args(["smt", "-"]).expect("smt -");
        assert!(dash.stdin);

        let file = parse_cli_args(["smt", "--stdin"]).expect("smt --stdin");
        assert!(file.stdin);

        let path = parse_cli_args(["smt", "query.smt2"]).expect("smt file");
        assert_eq!(path.inputs, vec![PathBuf::from("query.smt2")]);
        assert!(!path.stdin);

        assert!(parse_cli_args(["smt", "--stdin", "query.smt2"]).is_err());
        assert!(parse_cli_args(["smt", "a.smt2", "b.smt2"]).is_err());
        assert!(parse_cli_args(["smt", "--unknown"]).is_err());
    }
}
