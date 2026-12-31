//! The options of each command of upstream Dafny nightly, as `dafny <command> --help-internal` lists them.

use std::fmt;

use crate::config::Command;

/// The type of the value of an option.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueKind {
    Bool,
    UInt,
    Int,
    /// `--cores`: a number or a percentage.
    Cores,
    /// `--resource-limit`: a number that can have an exponent.
    Resource,
    Text,
    File,
    TextList,
    FileList,
    /// One of the values, which are case-sensitive.
    OneOf(&'static str, &'static [&'static str]),
    /// One of the names of the enum type, in any case.
    Enum(&'static str, &'static [&'static str]),
}

impl ValueKind {
    /// The name of the .NET type, which Dafny prints.
    #[must_use]
    pub const fn type_name(self) -> &'static str {
        match self {
            Self::Bool => "Boolean",
            Self::UInt | Self::Cores | Self::Resource => "UInt32",
            Self::Int => "Int32",
            Self::Text => "String",
            Self::File => "FileInfo",
            Self::TextList | Self::FileList => "IList`1",
            Self::OneOf(name, _) | Self::Enum(name, _) => name,
        }
    }

    /// Can the option have more than one value?
    #[must_use]
    pub const fn is_list(self) -> bool {
        matches!(self, Self::TextList | Self::FileList)
    }

    /// Does Dafny accept the text as a value?
    #[must_use]
    pub fn accepts(self, text: &str) -> bool {
        match self {
            Self::Bool => is_bool(text),
            Self::UInt => text.trim().parse::<u32>().is_ok(),
            Self::Int => text.trim().parse::<i32>().is_ok(),
            Self::Cores => text.strip_suffix('%').map_or_else(
                || text.trim().parse::<u32>().is_ok_and(|cores| cores > 0),
                |percentage| percentage.trim().parse::<f64>().is_ok(),
            ),
            Self::Resource => crate::config::parse_resource_limit(text)
                .is_some_and(|limit| u32::try_from(limit).is_ok()),
            Self::Text | Self::File | Self::TextList | Self::FileList => true,
            Self::OneOf(_, values) => values.contains(&text),
            Self::Enum(..) => self.enum_name(text).is_some(),
        }
    }

    /// The name of the enum value that `text` gives. Like .NET, this accepts names in any case,
    /// numbers, and more than one value with commas between them, which it joins bit by bit.
    #[must_use]
    pub fn enum_name(self, text: &str) -> Option<&'static str> {
        let Self::Enum(_, names) = self else {
            return None;
        };
        let mut number = 0;
        for part in text.split(',').map(str::trim) {
            let position = names
                .iter()
                .position(|name| name.eq_ignore_ascii_case(part));
            number |= match position {
                Some(position) => i64::try_from(position).ok()?,
                None => i64::from(part.parse::<i32>().ok()?),
            };
        }
        let name = usize::try_from(number).ok().and_then(|at| names.get(at));
        name.or_else(|| names.first()).copied()
    }
}

fn is_bool(text: &str) -> bool {
    let text = text.trim();
    text.eq_ignore_ascii_case("true") || text.eq_ignore_ascii_case("false")
}

/// A value in a project file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProjectValue {
    /// The text of a string, a number, or a boolean (`True` or `False`, as .NET prints it).
    Scalar(String),
    Array(Vec<String>),
}

impl fmt::Display for ProjectValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scalar(text) => f.write_str(text),
            Self::Array(_) => f.write_str("Tomlyn.Model.TomlArray"),
        }
    }
}

impl ProjectValue {
    /// The command line values that Dafny makes from the value.
    #[must_use]
    pub fn tokens(&self) -> &[String] {
        match self {
            Self::Scalar(text) => std::slice::from_ref(text),
            Self::Array(elements) => elements,
        }
    }
}

type Block = &'static [(&'static str, ValueKind)];

use ValueKind::{Bool, Cores, Enum, File, FileList, Int, OneOf, Resource, Text, TextList, UInt};

const REPORT: Block = &[
    ("report-file", Text),
    ("report-format", Text),
    ("compare-report", Bool),
];
const RESOLVER: Block = &[
    ("show-hints", Bool),
    ("warn-shadowing", Bool),
    ("warn-missing-constructor-parentheses", Bool),
    ("track-print-effects", Bool),
    ("allow-axioms", Bool),
    ("enforce-determinism", Bool),
    ("allow-external-contracts", Bool),
    ("find-project", Bool),
    ("print-ranges", Bool),
    ("wait-for-debugger", Bool),
    ("ignore-indentation", Bool),
];
const PARSER: Block = &[
    ("stdin", Bool),
    ("verbose", Bool),
    ("cores", Cores),
    ("library", FileList),
    ("allow-deprecation", Bool),
    ("plugin", TextList),
    ("prelude", File),
    (
        "function-syntax",
        OneOf(
            "String",
            &[
                "3",
                "4",
                "migration3to4",
                "experimentalDefaultGhost",
                "experimentalDefaultCompiled",
                "experimentalPredicateAlwaysGhost",
            ],
        ),
    ),
    (
        "quantifier-syntax",
        OneOf("QuantifierSyntaxOptions", &["3", "4"]),
    ),
    ("unicode-char", Bool),
    ("raw-pointers", Bool),
    ("use-basename-for-filename", Bool),
    ("emit-uncompilable-code", Bool),
    (
        "general-traits",
        Enum("GeneralTraitsOptions", &["Legacy", "Datatype", "Full"]),
    ),
    ("general-newtypes", Bool),
    ("type-system-refresh", Bool),
    ("type-inference-trace", Bool),
    ("type-system-debug", Bool),
    ("reads-clauses-on-methods", Bool),
    ("standard-libraries", Bool),
    (
        "log-level",
        Enum(
            "LogEventLevel",
            &[
                "Verbose",
                "Debug",
                "Information",
                "Warning",
                "Error",
                "Fatal",
            ],
        ),
    ),
    ("log-location", Text),
    ("check-source-location-consistency", Bool),
    ("referrers", Bool),
];
const OUTPUT: Block = &[("output", File)];
const TARGET: Block = &[("target", Text), ("spill-translation", Bool)];
const INCLUDE_RUNTIME: Block = &[("include-runtime", Bool)];
const COVERAGE: Block = &[("coverage-report", Text)];
const NO_VERIFY: Block = &[("no-verify", Bool)];
const TRANSLATION: Block = &[
    ("hidden-no-verify", Bool),
    ("optimize-erasable-datatype-wrapper", Bool),
    (
        "test-assumptions",
        Enum("TestAssumptionsMode", &["None", "Externs"]),
    ),
    ("bootstrapping", Bool),
    ("compile-suffix", Bool),
    (
        "system-module",
        Enum(
            "SystemModuleMode",
            &["Include", "Omit", "OmitAllOtherModules"],
        ),
    ),
    ("translation-record", FileList),
    ("legacy-module-names", Bool),
    ("translate-standard-library", Bool),
];
const PROGRESS: Block = &[
    (
        "progress",
        Enum("ProgressLevel", &["None", "Symbol", "Batch"]),
    ),
    ("relax-definite-assignment", Bool),
];
const TIME_LIMIT: Block = &[("verification-time-limit", UInt)];
const INCLUDED: Block = &[
    ("verify-included-files", Bool),
    ("manual-lemma-induction", Bool),
];
const SOLVER_PATH: Block = &[("solver-path", File)];
const BOOGIE: Block = &[
    ("disable-nonlinear-arithmetic", Bool),
    ("isolate-assertions", Bool),
    ("boogie", TextList),
    ("log-format", TextList),
];
const RESOURCE_LIMIT: Block = &[("resource-limit", Resource)];
const SOLVER_OPTION: Block = &[("solver-option", TextList), ("solver-option-help", Bool)];
const SOLVER_PLUGIN: Block = &[("solver-plugin", Text)];
const SOLVER_LOG: Block = &[("solver-log", Text)];
const PROOF: Block = &[
    ("json-output", Bool),
    ("json-diagnostics", Bool),
    ("error-limit", Int),
    (
        "default-function-opacity",
        Enum(
            "DefaultFunctionOpacityOptions",
            &["Transparent", "AutoRevealDependencies", "Opaque"],
        ),
    ),
    ("warn-contradictory-assumptions", Bool),
    ("warn-redundant-assumptions", Bool),
    ("suggest-proof-refactoring", Bool),
    ("analyze-proofs", Bool),
];
const NO_TIMESTAMP: Block = &[("no-timestamp-for-coverage-report", Bool)];
const VERIFICATION: Block = &[
    ("verification-coverage-report", Text),
    ("extract-counterexample", Bool),
    ("manual-triggers", Bool),
    ("show-proof-obligation-expressions", Bool),
];
const SNIPPETS: Block = &[("show-snippets", Bool)];
const PRINT: Block = &[("print", Text)];
const RPRINT: Block = &[("rprint", Text)];
const BOOGIE_PRINT: Block = &[("sprint", Text), ("pprint", Text), ("bprint", Text)];
const PRINT_MODE: Block = &[(
    "print-mode",
    Enum(
        "PrintModes",
        &[
            "Everything",
            "NoIncludes",
            "NoGhostOrIncludes",
            "Serialization",
        ],
    ),
)];
const ALLOW_WARNINGS: Block = &[("allow-warnings", Bool)];
const WARN_AS_ERRORS: Block = &[
    ("warn-as-errors", Bool),
    ("input-format", Enum("InputTypeEnum", &["Source", "Binary"])),
];

/// The part that the commands with a verifier and a console share.
const VERIFY_TAIL: &[Block] = &[
    PROGRESS,
    TIME_LIMIT,
    INCLUDED,
    SOLVER_PATH,
    BOOGIE,
    RESOURCE_LIMIT,
    SOLVER_OPTION,
    SOLVER_PLUGIN,
    SOLVER_LOG,
    PROOF,
    NO_TIMESTAMP,
    VERIFICATION,
];
const CONSOLE: &[Block] = &[
    SNIPPETS,
    PRINT,
    RPRINT,
    BOOGIE_PRINT,
    PRINT_MODE,
    ALLOW_WARNINGS,
    WARN_AS_ERRORS,
];
const FRONT_END: &[Block] = &[RESOLVER, PARSER];

/// The blocks of a command, in the order in which Dafny reads its options.
#[allow(clippy::too_many_lines)]
const fn command_blocks(command: Command) -> &'static [&'static [Block]] {
    match command {
        Command::Version | Command::Help | Command::Smt => &[],
        Command::Resolve => &[CONSOLE, FRONT_END],
        Command::Verify => &[
            &[
                &[("performance-stats", Int)],
                &[("filter-symbol", Text), ("filter-position", Text)],
                &[("dont-verify-dependencies", Bool)],
            ],
            VERIFY_TAIL,
            CONSOLE,
            FRONT_END,
        ],
        Command::Build => &[
            &[
                OUTPUT,
                TARGET,
                INCLUDE_RUNTIME,
                COVERAGE,
                NO_VERIFY,
                TRANSLATION,
            ],
            VERIFY_TAIL,
            CONSOLE,
            FRONT_END,
        ],
        Command::Run => &[
            &[
                &[("input", TextList), ("main-method", Text), ("build", File)],
                TARGET,
                INCLUDE_RUNTIME,
                COVERAGE,
                NO_VERIFY,
                TRANSLATION,
            ],
            VERIFY_TAIL,
            CONSOLE,
            FRONT_END,
        ],
        Command::Translate => &[
            &[
                OUTPUT,
                &[("outer-module", Text)],
                INCLUDE_RUNTIME,
                &[
                    ("include-test-runner", Bool),
                    ("translation-record-output", File),
                ],
                NO_VERIFY,
                TRANSLATION,
            ],
            VERIFY_TAIL,
            CONSOLE,
            FRONT_END,
        ],
        Command::Test => &[
            &[
                OUTPUT,
                &[("methods-to-test", Text)],
                TARGET,
                INCLUDE_RUNTIME,
                COVERAGE,
                NO_VERIFY,
                TRANSLATION,
            ],
            VERIFY_TAIL,
            CONSOLE,
            FRONT_END,
        ],
        Command::Format => &[&[&[("check", Bool)], &[("print", Bool)], PARSER]],
        Command::Audit => &[&[REPORT], FRONT_END],
        Command::MeasureComplexity => &[
            &[
                &[
                    ("mutations", UInt),
                    ("random-seed", UInt),
                    ("worst-amount", UInt),
                ],
                &[("filter-symbol", Text), ("filter-position", Text)],
            ],
            VERIFY_TAIL,
            FRONT_END,
            CONSOLE,
        ],
        Command::Server => &[
            &[
                NO_VERIFY,
                &[
                    ("verify-on", Text),
                    ("notify-ghostness", Bool),
                    ("notify-line-verification-status", Bool),
                    ("cache-verification", UInt),
                    ("use-caching", Bool),
                    ("update-throttling", Int),
                    ("project-file-cache-expiry", Int),
                ],
                BOOGIE_PRINT,
                &[
                    ("javadoclike-docstring-plugin", Bool),
                    ("migrate-signature-and-completion-table", Bool),
                ],
            ],
            VERIFY_TAIL,
            FRONT_END,
        ],
        Command::Doc => &[
            &[
                OUTPUT,
                &[
                    ("program-name", Text),
                    ("file-name", Text),
                    ("modify-time", Bool),
                ],
            ],
            FRONT_END,
        ],
        Command::GenerateTests => &[
            &[
                &[("ignore-warnings", Bool)],
                &[("loop-unroll", Int), ("length-limit", UInt)],
                SOLVER_LOG,
                SOLVER_OPTION,
                SOLVER_PATH,
                SOLVER_PLUGIN,
                RESOURCE_LIMIT,
                TIME_LIMIT,
                &[("print-bpl", Text)],
                COVERAGE,
                NO_TIMESTAMP,
                &[("force-prune", Bool)],
                SNIPPETS,
                PRINT,
                RPRINT,
                BOOGIE_PRINT,
                PRINT_MODE,
                WARN_AS_ERRORS,
            ],
            FRONT_END,
        ],
        Command::FindDeadCode => &[
            &[
                &[("loop-unroll", Int), ("length-limit", UInt)],
                COVERAGE,
                &[("force-prune", Bool)],
                &[("print-bpl", Text)],
                SOLVER_LOG,
                SOLVER_OPTION,
                SOLVER_PATH,
                RESOURCE_LIMIT,
                TIME_LIMIT,
            ],
            CONSOLE,
            FRONT_END,
        ],
        Command::MergeCoverageReports => &[&[NO_TIMESTAMP, &[("only-label", Text)]]],
    }
}

const ALL_COMMANDS: &[Command] = &[
    Command::Resolve,
    Command::Verify,
    Command::Build,
    Command::Run,
    Command::Translate,
    Command::Test,
    Command::Format,
    Command::Audit,
    Command::MeasureComplexity,
    Command::Server,
    Command::Doc,
    Command::GenerateTests,
    Command::FindDeadCode,
    Command::MergeCoverageReports,
];

/// The options of a command, in the order in which Dafny reads them.
pub fn command_options(command: Command) -> impl Iterator<Item = (&'static str, ValueKind)> {
    command_blocks(command)
        .iter()
        .flat_map(|group| group.iter())
        .flat_map(|block| block.iter().copied())
}

/// The type of the value of an option of a command.
#[must_use]
pub fn option_kind(command: Command, name: &str) -> Option<ValueKind> {
    command_options(command).find_map(|(option, kind)| (option == name).then_some(kind))
}

/// Does a command of Dafny have an option with this name?
#[must_use]
pub fn is_dafny_option(name: &str) -> bool {
    matches!(name, "help" | "help-internal" | "version")
        || ALL_COMMANDS
            .iter()
            .any(|command| option_kind(*command, name).is_some())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_have_the_options_of_dafny() {
        // The number of lines of `--help-internal`, without `--help` and `--help-internal`.
        let counts = [
            (Command::Resolve, 45),
            (Command::Verify, 77),
            (Command::Build, 88),
            (Command::Run, 90),
            (Command::Translate, 88),
            (Command::Test, 89),
            (Command::Format, 26),
            (Command::Audit, 38),
            (Command::MeasureComplexity, 78),
            (Command::Server, 76),
            (Command::Doc, 39),
            (Command::GenerateTests, 58),
            (Command::FindDeadCode, 56),
            (Command::MergeCoverageReports, 2),
        ];
        for (command, count) in counts {
            assert_eq!(command_options(command).count(), count, "{command:?}");
        }
        assert!(option_kind(Command::Resolve, "manual-triggers").is_none());
        assert!(is_dafny_option("manual-triggers"));
        assert!(!is_dafny_option("no-cache"));
    }
}
