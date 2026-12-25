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
    /// Lets a newtype have any base type.
    pub general_newtypes: bool,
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
    /// `find-dead-code`: how often a loop head is visited. `None` uses the loop invariants.
    pub loop_unroll: Option<usize>,
    /// `find-dead-code`: the maximum length of a sequence.
    pub length_limit: Option<u32>,
    /// `find-dead-code`: the directory for the coverage report.
    pub coverage_report: Option<PathBuf>,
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
            general_newtypes: false,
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
            loop_unroll: None,
            length_limit: None,
            coverage_report: None,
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

const fn dafny_error(message: String) -> CliError {
    CliError {
        exit: ExitValue::DafnyError,
        message,
    }
}

impl DafnyOptions {
    /// Validate CLI option combinations and warning-as-error rules, matching Dafny 4.11.0.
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
        if !self.cli_warnings.is_empty() && !self.allow_warnings {
            let mut msg = self.cli_warnings.join("\n");
            msg.push_str(
                "\nCompilation failed because warnings were found and --allow-warnings is false\n",
            );
            return Err(dafny_error(msg));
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

    while let Some(arg) = raw.get(idx) {
        if arg == "--" {
            opts.inputs
                .extend(raw.iter().skip(idx + 1).map(PathBuf::from));
            break;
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
            let mut flag = Flag {
                name,
                inline_val,
                raw: &raw,
                idx: &mut idx,
            };
            match name {
                "version" => {
                    opts.command = Command::Version;
                    return Ok(opts);
                }
                "h" | "help" | "?" | "help-internal" => {
                    opts.command = Command::Help;
                    return Ok(opts);
                }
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
                "dont-verify-dependencies"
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
                    flag.boolean()?;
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
                    opts.verification_time_limit = Some(flag.int()?);
                }
                "resource-limit" | "rlimit" => {
                    let v = flag.value()?;
                    let parsed =
                        parse_resource_limit(&v).ok_or_else(|| flag.invalid_integer(&v))?;
                    opts.resource_limit = Some(parsed);
                }
                "cores" => opts.cores = Some(flag.value()?),
                "filter-symbol" => opts.filter_symbol.push(flag.value()?),
                "filter-position" => opts.filter_position.push(flag.value()?),
                "log-format" => opts.log_format.push(parse_log_format(&flag.value()?)?),
                "solver-path" => opts.solver_path = Some(flag.path()?),
                "solver-log" => opts.solver_log = Some(flag.path()?),
                "solver-option" => {
                    let v = flag.value()?;
                    let stripped = v.trim_matches('"');
                    let clean = stripped.strip_prefix("O:").unwrap_or(stripped).to_owned();
                    opts.solver_options.push(clean);
                }
                "boogie" => opts.boogie_options.push(flag.value()?),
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
                "default-function-opacity" => opts.default_function_opacity = Some(flag.value()?),
                "allow-axioms" => opts.allow_axioms = flag.boolean()?,
                "allow-external-contracts" => opts.allow_external_contracts = flag.boolean()?,
                "referrers" => opts.referrers = flag.boolean()?,
                "no-verify" | "hidden-no-verify" => opts.no_verify = flag.boolean()?,
                "dafny-verify" => opts.no_verify = !flag.boolean()?,
                "target" | "t" => opts.translate_target = Some(flag.value()?),
                "output" | "o" => opts.output_path = Some(flag.path()?),
                "prover-opt" => {
                    let v = flag.value()?;
                    let clean = v.strip_prefix("O:").unwrap_or(&v).to_owned();
                    opts.solver_options.push(clean);
                }
                "check" => opts.format_check = flag.boolean()?,
                "report-format" => {
                    let v = flag.value()?;
                    opts.audit_report_format = match v.to_ascii_lowercase().as_str() {
                        "text" => AuditReportFormat::Text,
                        "markdown" | "md" => AuditReportFormat::Markdown,
                        "html" => AuditReportFormat::Html,
                        _ => {
                            return Err(dafny_error(format!(
                                "Unsupported --report-format '{v}'\n"
                            )));
                        }
                    };
                }
                "report-file" => opts.audit_report_file = Some(flag.path()?),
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
                    let limit: u32 = flag.int()?;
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
                | "dprint" => flag.skip_optional_value(),
                _ => return Err(dafny_error(format!("Unrecognized option '{arg}'\n"))),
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

fn normalize_flag_name(raw: &str) -> &str {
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
        "out" => "output",
        "compileTarget" => "target",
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

impl Flag<'_> {
    fn value(&mut self) -> Result<String, CliError> {
        if let Some(v) = self.inline_val {
            return Ok(v.to_owned());
        }
        let next_idx = *self.idx + 1;
        let Some(next) = self.raw.get(next_idx) else {
            return Err(dafny_error(format!(
                "Required argument missing for option: '--{}'\n",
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
        v.parse().map_err(|_| self.invalid_integer(&v))
    }

    fn invalid_integer(&self, v: &str) -> CliError {
        dafny_error(format!("Invalid integer for --{}: {v}\n", self.name))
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
        _ => Err(dafny_error(format!(
            "Invalid --function-syntax value '{val}'\n"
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
        _ => Err(dafny_error(format!(
            "Invalid --quantifier-syntax value '{val}'\n"
        ))),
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
        _ => Err(dafny_error(format!(
            "Invalid --general-traits value '{val}'\n"
        ))),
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
            return Err(dafny_error(format!("Unsupported --log-format '{val}'\n")));
        }
    };
    let mut log_file_name = None;
    for param in parts {
        if let Some((k, v)) = param.trim().split_once('=')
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
