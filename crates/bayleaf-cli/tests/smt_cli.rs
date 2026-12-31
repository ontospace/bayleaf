use std::io::Write as _;
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

fn bayleaf_bin() -> &'static str {
    env!("CARGO_BIN_EXE_bayleaf")
}

#[test]
fn smt_version_prints_z3_version() {
    let out = Command::new(bayleaf_bin())
        .args(["smt", "--version"])
        .output()
        .expect("run bayleaf smt --version");
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Z3"), "unexpected version output: {stdout}");
}

#[test]
fn smt_stdin_dash_and_flag_solve_qf_s_with_model() {
    let query = "(set-logic QF_S)\n\
                 (declare-const url String)\n\
                 (assert (str.prefixof \"http://\" url))\n\
                 (assert (str.contains url \"127.0.0.1\"))\n\
                 (check-sat)\n\
                 (get-model)\n";
    for flag in ["-", "--stdin", "-in"] {
        let mut child = Command::new(bayleaf_bin())
            .args(["smt", flag])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn bayleaf smt");
        child
            .stdin
            .as_mut()
            .expect("stdin")
            .write_all(query.as_bytes())
            .expect("write query");
        let out = child.wait_with_output().expect("wait bayleaf smt");
        assert!(
            out.status.success(),
            "flag={flag} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.starts_with("sat\n(\n"),
            "flag={flag} stdout={stdout}"
        );
        assert!(stdout.contains("127.0.0.1"), "flag={flag} stdout={stdout}");
    }
}

#[test]
fn smt_file_path_solves_unsat_and_rejects_parse_errors() {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("bayleaf-smt-cli-{stamp}"));
    std::fs::create_dir_all(&dir).expect("mkdir");
    let ok_path = dir.join("unsat.smt2");
    std::fs::write(
        &ok_path,
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 1))\n(assert (< x 1))\n(check-sat)\n",
    )
    .expect("write ok");
    let out = Command::new(bayleaf_bin())
        .args(["smt"])
        .arg(&ok_path)
        .output()
        .expect("run file");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout), "unsat\n");

    let bad_path = dir.join("bad.smt2");
    std::fs::write(&bad_path, "(assert (> x 0\n").expect("write bad");
    let bad = Command::new(bayleaf_bin())
        .args(["smt"])
        .arg(&bad_path)
        .output()
        .expect("run bad file");
    assert!(!bad.status.success());
    let _ = std::fs::remove_dir_all(&dir);
}
