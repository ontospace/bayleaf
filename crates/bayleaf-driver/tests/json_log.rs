use bayleaf_core::{
    ExitValue, LogAssertionDetail, LogMemberOutcome, LogMemberResult, LogSpan, format_json_log,
    parse_cli_args,
};
use bayleaf_driver::run_with_options;

fn verify_json(src: &str, extra_args: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["verify", "--no-cache", "--stdin"];
    args.extend_from_slice(extra_args);
    let opts = parse_cli_args(args).expect("parse args");
    let mut buf = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut buf);
    (exit, String::from_utf8_lossy(&buf).into_owned())
}

#[test]
fn emits_json_log_file_with_assertion_spans_and_counterexample() {
    struct TempFile(std::path::PathBuf);
    impl Drop for TempFile {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    let guard = TempFile(
        std::env::temp_dir().join(format!("bayleaf_json_log_test_{}.json", std::process::id())),
    );
    let path = &guard.0;
    let _ = std::fs::remove_file(path);
    let flag = format!("json;LogFileName={}", path.display());
    let src = "\
method Bad(x: int)
  requires x >= 0
{
  assert x > 5;
}
";
    let (exit, _stdout) = verify_json(src, &["--extract-counterexample", "--log-format", &flag]);
    assert_eq!(exit, ExitValue::VerificationError);

    let json = std::fs::read_to_string(path).expect("json log written");

    assert!(json.contains("\"version\":1"), "json={json}");
    assert!(json.contains("\"outcome\":\"Errors\""), "json={json}");
    assert!(json.contains("\"failed\":true"), "json={json}");
    assert!(json.contains("\"line\":4"), "json={json}");
    assert!(json.contains("\"counterexample\":{"), "json={json}");
    assert!(json.contains("\"bindings\":["), "json={json}");
}

#[test]
fn emits_json_log_to_stdout_when_filename_is_dash() {
    let src = "\
method Good(x: int)
  ensures x + 1 > x
{
}
";
    let (exit, stdout) = verify_json(src, &["--log-format", "json;LogFileName=-"]);
    assert_eq!(exit, ExitValue::Success);
    assert!(stdout.contains("\"version\":1"), "stdout={stdout}");
    assert!(
        stdout.contains("\"outcome\":\"Correct\""),
        "stdout={stdout}"
    );
    assert!(
        stdout.contains("\"counterexample\":null"),
        "stdout={stdout}"
    );
}

#[test]
fn formats_timed_out_outcome_in_json_log() {
    let members = vec![LogMemberResult {
        random_seed: 0,
        name: "SlowMethod".to_owned(),
        kind: "correctness".to_owned(),
        outcome: LogMemberOutcome::TimedOut,
        duration_micros: 5_000_000,
        resource_count: 1000,
        assertions: vec!["slow".to_owned()],
        span: Some(LogSpan {
            file: "model.dfy".to_owned(),
            line: 2,
            column: 1,
        }),
        assertion_details: vec![LogAssertionDetail {
            file: "model.dfy".to_owned(),
            line: 4,
            column: 3,
            message: "assertion could not be proved".to_owned(),
            failed: false,
            related: None,
            related_message: None,
        }],
        counterexample: None,
    }];
    let json = format_json_log(&members);
    assert!(json.contains("\"outcome\":\"TimedOut\""), "json={json}");
    assert!(json.contains("\"duration_micros\":5000000"), "json={json}");
    assert!(json.contains("\"file\":\"model.dfy\""), "json={json}");
}
