//! Findings of the bug audit in the formatter and the upstream sync scripts (package WP-42).
//! The expected formatter results are those of `dafny format` 4.11.0.
#![allow(clippy::unwrap_used)]

use std::fs;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;
use bayleaf_syntax::format_dafny_source;

/// Compare the formatter's result with Dafny's. `None`: Dafny does not change the source.
fn check(cases: &[(&str, Option<&str>)]) {
    for (src, expected) in cases {
        assert_eq!(
            format_dafny_source(src),
            expected.unwrap_or(src),
            "source: {src:?}"
        );
    }
}

#[test]
fn bug_d_037_line_ends_are_kept() {
    check(&[
        // Inside a verbatim string.
        ("method A() {\n  var s := @\"a\r\nb\";\n}\n", None),
        ("method A() {\r\n  var s := @\"a\r\nb\";\r\n}\r\n", None),
        ("method A() {\n  var s := @\"  \r\n\r\n  \";\r\n}\n", None),
        // Dafny's scanner reads a lone CR in a string as LF, so this keeps the value.
        (
            "const s := @\"a\r\r\nb\r\"\r\n",
            Some("const s := @\"a\n\r\nb\n\"\r\n"),
        ),
        // Elsewhere.
        (
            "method A() {\r\n    var x := 1;\r\n\r\n\r\n}\r\n",
            Some("method A() {\r\n  var x := 1;\r\n\r\n\r\n}\r\n"),
        ),
        (
            "method A() {\r\nvar x := 1;\nvar y := 2;\r\n}\n",
            Some("method A() {\r\n  var x := 1;\n  var y := 2;\r\n}\n"),
        ),
        (
            "method A() {\r   var x := 1;   \r\r  \r}\r",
            Some("method A() {\r  var x := 1;\r\r\r}\r"),
        ),
        (
            "method A() {\r// c  \r      var y := 1;\n}\n",
            Some("method A() {\r  // c\r  var y := 1;\n}\n"),
        ),
        ("/* a  \r\n   b  \r\n*/\r\nmethod A() {}\r\n", None),
        ("method A() {\n  /* a\r b */\n}\n", None),
    ]);
}

#[test]
fn bug_d_037_a_lone_cr_ends_a_line_comment_and_is_lf_in_a_string() {
    let src = "method M() {\n  var s := @\"a\rb\";\n  assert s[1] == '\\n';\n  assert |s| == 3;\n  // c\r  assert false;\n}\n";
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).unwrap();
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8(out).unwrap();
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(out.matches("Error:").count(), 1, "{out}");
}

#[test]
fn bug_d_038_blank_lines_are_kept() {
    check(&[
        ("method A() {}\n\n\n\nmethod B() {}\n", None),
        ("method A() {\n\n\n  var x := 1;\n\n\n}\n", None),
        ("method A()\n\n  requires true\n\n\n{\n}\n", None),
        ("\n\n\nmethod A() {}\n", None),
        ("\n\n// c\n\n\n\nmethod A() {}\n", None),
        ("method A() {}\n\n\n", None),
        ("method A() {}", None),
        ("", None),
        ("\n\n", None),
        // Spaces on a blank line go away, but not after the line of the last token.
        (
            "method A() {}\n   \n  \t\nmethod B() {}\n",
            Some("method A() {}\n\n\nmethod B() {}\n"),
        ),
        ("   \n  method A() {}\n", Some("\nmethod A() {}\n")),
        ("method A() {}\n  \n  ", None),
        ("method A() {}\n\t\n// x  \n   \n", None),
        ("method A() {}  // x  \n  ", Some("method A() {}  // x\n  ")),
        ("method A() {\n  }  ", Some("method A() {\n}  ")),
        ("// c  \n  ", None),
    ]);

    let file = std::env::temp_dir().join(format!("bayleaf_wp42_d038_{}.dfy", std::process::id()));
    fs::write(&file, "method A() {}\n\n\nmethod B() {}\n").unwrap();
    let opts = parse_cli_args(["format", "--check", &file.to_string_lossy()]).unwrap();
    let exit = run_with_options(&opts, None, &mut Vec::new());
    let _ = fs::remove_file(&file);
    assert_eq!(exit, ExitValue::Success);
}

#[cfg(unix)]
mod sync_scripts {
    use std::fs;
    use std::os::unix::fs::PermissionsExt as _;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    /// `/bin/bash` is version 3.2 on macOS. There an empty array is unset for `set -u`.
    const BASH: &str = "/bin/bash";

    /// Answers the queries of the sync script, and fails for the URL that contains `$FAIL`.
    const CURL: &str = r#"#!/bin/bash
out=""; url=""
while [ $# -gt 0 ]; do
    case "$1" in -o) out="$2"; shift ;; http*) url="$1" ;; esac
    shift
done
case "$url" in *$FAIL*) exit 22 ;; esac
body='new prelude'
case "$url" in
    *releases/tags/nightly) body='{"name":"Dafny nightly-2026-12-26-97b3bc0","assets":[{"name":"dafny-nightly-2026-12-26-97b3bc0-x64-ubuntu-22.04.zip","browser_download_url":"https://example.invalid/dafny.zip"}]}' ;;
    *commits/97b3bc0) body='{"sha":"97b3bc0315ce2957385358b50802e84be851c444"}' ;;
    *Source/Directory.Build.props) body='<Project><PropertyGroup><VersionPrefix>4.11.1</VersionPrefix></PropertyGroup></Project>' ;;
    *releases/tags/v4.12.0) body='{}' ;;
esac
if [ -n "$out" ]; then echo "$body" > "$out"; else echo "$body"; fi
"#;

    /// A copy of the sync script in a repository of its own, with stubs for the network.
    struct Repo(PathBuf);

    impl Repo {
        fn new(name: &str) -> Self {
            let root =
                std::env::temp_dir().join(format!("bayleaf_wp42_{name}_{}", std::process::id()));
            let _ = fs::remove_dir_all(&root);
            let repo = Self(root);
            let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            repo.script("bin/curl", CURL);
            repo.script(
                "scripts/setup_dafny_tests.sh",
                "#!/bin/bash\necho \"tests at $1\"\nexit \"$SETUP_EXIT\"\n",
            );
            let sync = "scripts/sync_upstream_dafny.sh";
            repo.script(sync, &fs::read_to_string(source.join(sync)).unwrap());
            for path in [
                "crates/bayleaf-driver/src/lib.rs",
                "crates/bayleaf-syntax/src/doo.rs",
                "README.md",
                "AGENTS.md",
                "docs/upstream-sync.md",
            ] {
                repo.file(path, &fs::read_to_string(source.join(path)).unwrap());
            }
            repo.file("crates/bayleaf-boogie/assets/DafnyPrelude.bpl", "old\n");
            repo.file(".dafny-version", "v4.11.0\n");
            let init = Command::new("git")
                .args(["init", "-q"])
                .arg(&repo.0)
                .status();
            assert!(init.unwrap().success());
            repo
        }

        fn file(&self, path: &str, text: &str) {
            let path = self.0.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn script(&self, path: &str, text: &str) {
            self.file(path, text);
            fs::set_permissions(self.0.join(path), fs::Permissions::from_mode(0o755)).unwrap();
        }

        fn sync(&self, args: &[&str], fail_url: &str, setup_exit: &str) -> Output {
            let path = std::env::var("PATH").unwrap();
            Command::new(BASH)
                .arg(self.0.join("scripts/sync_upstream_dafny.sh"))
                .args(args)
                .env("PATH", format!("{}/bin:{path}", self.0.display()))
                .env("FAIL", fail_url)
                .env("SETUP_EXIT", setup_exit)
                .env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .output()
                .unwrap()
        }

        /// The files that `--apply` writes.
        fn state(&self) -> [String; 7] {
            [
                ".dafny-version",
                "crates/bayleaf-boogie/assets/DafnyPrelude.bpl",
                "crates/bayleaf-driver/src/lib.rs",
                "crates/bayleaf-syntax/src/doo.rs",
                "README.md",
                "AGENTS.md",
                "docs/upstream-sync.md",
            ]
            .map(|path| fs::read_to_string(self.0.join(path)).unwrap())
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn bug_d_020_a_failed_sync_changes_nothing() {
        let repo = Repo::new("d020");
        let before = repo.state();
        for (args, fail_url, setup_exit) in [
            (
                &["--apply", "nightly-2026-12-26-97b3bc0", "--skip-doo"][..],
                "nothing",
                "1",
            ),
            (
                &["--apply", "nightly-2026-12-26-97b3bc0", "--skip-doo"],
                "DafnyPrelude",
                "0",
            ),
            (
                &["--apply", "nightly-2026-12-26-97b3bc0", "--skip-doo"],
                "Directory.Build.props",
                "0",
            ),
            (
                &["--apply", "nightly-2026-12-26-97b3bc0"],
                "releases/tags",
                "0",
            ),
            (&["--apply", "4.12.0"], "releases/tags", "0"),
        ] {
            let out = repo.sync(args, fail_url, setup_exit);
            assert!(!out.status.success(), "{fail_url}: {out:?}");
            assert_eq!(repo.state(), before, "{fail_url}");
        }

        let out = repo.sync(
            &["--apply", "nightly-2026-12-26-97b3bc0", "--skip-doo"],
            "nothing",
            "0",
        );
        assert!(out.status.success(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("tests at nightly-2026-12-26-97b3bc0")
        );
        let [version, prelude, driver, doo, readme, agents, upstream_sync] = repo.state();
        assert_eq!(version, "nightly-2026-12-26-97b3bc0\n");
        assert_eq!(prelude, "new prelude\n");
        assert!(driver.contains("const DAFNY_COMPAT_VERSION: &str = \"4.11.1+97b3bc0\";"));
        assert!(doo.contains("const BUNDLED_DAFNY_VERSION: &str = \"4.11.1.0\";"));
        assert!(readme.contains("nightly-2026-12-26-97b3bc0"));
        assert!(agents.contains("nightly-2026-12-26-97b3bc0"));
        assert!(agents.contains("4.11.1+97b3bc0"));
        assert!(upstream_sync.contains("nightly-2026-12-26-97b3bc0"));
        assert!(upstream_sync.contains("4.11.1+97b3bc0"));

        let check_docs = repo.sync(&["--check-docs"], "nothing", "0");
        assert!(check_docs.status.success(), "{check_docs:?}");
    }

    #[test]
    fn ext_7_check_works_without_a_token() {
        let repo = Repo::new("ext7");
        let out = repo.sync(&["--check"], "nothing", "0");
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("Latest upstream Dafny: nightly-2026-12-26-97b3bc0\n"),
            "{stdout}"
        );
    }
}
