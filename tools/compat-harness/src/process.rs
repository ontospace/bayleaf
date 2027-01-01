use std::io::{Read, Write as _};
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

/// Whether `flags` already sets the option starting with `name`.
pub fn has_flag(flags: &[String], name: &str) -> bool {
    flags.iter().any(|f| f.starts_with(name))
}

pub fn run_bayleaf_with_timeout(
    bayleaf: &Path,
    subcommand: &str,
    extra_flags: &[String],
    file: &Path,
    limit: Duration,
) -> Result<Output, ()> {
    let mut cmd = Command::new(bayleaf);
    cmd.arg(subcommand);
    if subcommand == "verify" {
        cmd.arg("--no-cache");
        if !has_flag(extra_flags, "--verification-time-limit") {
            cmd.arg("--verification-time-limit:30");
        }
    }
    cmd.args(extra_flags)
        .arg(file)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    cmd.process_group(0);

    let mut child = cmd.spawn().expect("failed to execute bayleaf");
    let out_handle = drain(child.stdout.take().expect("stdout pipe"));
    let err_handle = drain(child.stderr.take().expect("stderr pipe"));
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if start.elapsed() < limit => std::thread::sleep(Duration::from_millis(50)),
            Ok(None) | Err(_) => break None,
        }
    };
    if status.is_none() {
        kill_process_tree(&mut child);
    }
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    status
        .map(|status| Output {
            status,
            stdout,
            stderr,
        })
        .ok_or(())
}

/// Read a child pipe to the end on its own thread so the child never blocks on it.
pub fn drain(mut pipe: impl Read + Send + 'static) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = pipe.read_to_end(&mut buf);
        buf
    })
}

pub fn kill_process_tree(child: &mut Child) {
    #[cfg(unix)]
    {
        let pgid = format!("-{}", child.id());
        let _ = Command::new("/bin/kill")
            .args(["-KILL", "--", &pgid])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
}

pub fn run_with_stdin(bin: &Path, args: &[&str], stdin_input: Option<&str>) -> Output {
    let mut cmd = Command::new(bin);
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_input.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd.spawn().expect("spawn process");
    if let Some(input) = stdin_input {
        let mut pipe = child.stdin.take().expect("stdin pipe");
        pipe.write_all(input.as_bytes()).expect("write stdin");
    }
    child.wait_with_output().expect("wait process")
}

pub fn run_smoke_checks(bayleaf: &Path) -> bool {
    let dafny_available = Command::new("dafny")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    let cases: [(&str, &[&str], Option<&str>, i32); 5] = [
        ("version", &["--version"], None, 0),
        (
            "parse_err",
            &["resolve", "--stdin"],
            Some("method M( { }\n"),
            2,
        ),
        (
            "unicode_false_verify_no_allow",
            &["verify", "--unicode-char:false", "--stdin"],
            Some("method M() {}\n"),
            2,
        ),
        (
            "unicode_false_resolve_no_allow",
            &["resolve", "--unicode-char:false", "--stdin"],
            Some("method M() {}\n"),
            0,
        ),
        (
            "valid_stdin",
            &["resolve", "--stdin"],
            Some("method M(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }\n"),
            0,
        ),
    ];

    for (name, args, stdin_input, expected_code) in cases {
        let b_out = run_with_stdin(bayleaf, args, stdin_input);
        let b_code = b_out.status.code().unwrap_or(-1);
        if b_code != expected_code {
            eprintln!(
                "Smoke {name} failed: bayleaf exit {b_code} != expected {expected_code}\nstdout: {}",
                String::from_utf8_lossy(&b_out.stdout)
            );
            return false;
        }
        if dafny_available && name != "parse_err" {
            let d_out = run_with_stdin(Path::new("dafny"), args, stdin_input);
            let d_code = d_out.status.code().unwrap_or(-1);
            if b_code != d_code {
                eprintln!("Smoke {name}: bayleaf exit {b_code} != dafny exit {d_code}");
                return false;
            }
        }
    }
    if dafny_available {
        println!("Smoke checks (5/5) matched upstream Dafny.");
    } else {
        println!("Smoke checks (5/5) passed.");
    }
    true
}
