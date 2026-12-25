pub mod config;
pub mod diagnostic;
pub mod exit;
pub mod hash;
pub mod json;
pub mod log_format;
pub mod options;
pub mod span;

pub use config::{
    AuditReportFormat, Command, DafnyOptions, FunctionSyntax, GeneralTraits, LogFormatKind,
    LogFormatSpec, QuantifierSyntax, normalize_flag_name, parse_cli_args, parse_function_syntax,
    parse_quantifier_syntax,
};
pub use diagnostic::{
    Diagnostic, RelatedLocation, Severity, format_parse_error_summary,
    format_resolve_error_summary, format_resolve_success_summary, format_verify_summary,
    format_verify_summary_full,
};
pub use exit::ExitValue;
pub use hash::{Sha256, bytes_to_hex, hash_bytes, hash_hex};
pub use json::{JsonVal, parse_json};
pub use log_format::{
    LogAssertionDetail, LogBinding, LogCounterexample, LogMemberOutcome, LogMemberResult, LogSpan,
    format_counterexample_lines, format_counterexample_text, format_json_log, json_string,
    parse_counterexample_bindings, write_csv_log, write_json_log, write_text_log, write_trx_log,
};
pub use options::{ProjectValue, is_dafny_option};
pub use span::{FileId, LineCol, SourceFile, SourceMap, Span};
