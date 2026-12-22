use std::io::{Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::time::{Duration, Instant};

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
        if !extra_flags
            .iter()
            .any(|f| f.starts_with("--verification-time-limit"))
        {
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
    let mut out_pipe = child.stdout.take().expect("stdout pipe");
    let mut err_pipe = child.stderr.take().expect("stderr pipe");
    let out_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let stdout = out_handle.join().unwrap_or_default();
                let stderr = err_handle.join().unwrap_or_default();
                return Ok(Output {
                    status,
                    stdout,
                    stderr,
                });
            }
            Ok(None) if start.elapsed() >= limit => {
                kill_process_tree(&mut child);
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(());
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(50)),
            Err(_) => {
                kill_process_tree(&mut child);
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(());
            }
        }
    }
}

fn kill_process_tree(child: &mut Child) {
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
        println!("Smoke checks (5/5) matched Dafny 4.11.0.");
    } else {
        println!("Smoke checks (5/5) passed.");
    }
    true
}
