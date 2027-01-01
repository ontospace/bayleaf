//! Findings of the bug audit in the language server (package WP-42). The expected diagnostics
//! and status codes are those of the Dafny 4.11.0 language server.
#![allow(clippy::unwrap_used)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};

use bayleaf_core::{DafnyOptions, ExitValue};
use bayleaf_lsp::json::Json;
use bayleaf_lsp::protocol::{read_message, write_message};
use bayleaf_lsp::run_server_io;

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("bayleaf_wp42_{name}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        // The system folder can be a link, and the loader reports the target of a link.
        Self(dir.canonicalize().unwrap())
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn string(text: &str) -> Json {
    Json::Str(text.to_owned())
}

fn uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

/// Open the document `path` with the first text and change it to each of the other ones. Gives
/// the notifications that the server sends.
fn session(path: &Path, texts: &[&str]) -> Vec<Json> {
    let mut input = Vec::new();
    let mut send = |method: &str, params: Json| {
        let msg = Json::object(vec![
            ("jsonrpc", string("2.0")),
            ("method", string(method)),
            ("params", params),
        ]);
        write_message(&mut input, &msg).unwrap();
    };
    for (idx, text) in texts.iter().enumerate() {
        let version = Json::Int(i64::try_from(idx).unwrap() + 1);
        let mut document = vec![("uri", string(&uri(path))), ("version", version)];
        if idx == 0 {
            document.push(("text", string(text)));
            send(
                "textDocument/didOpen",
                Json::object(vec![("textDocument", Json::object(document))]),
            );
        } else {
            let change = Json::object(vec![("text", string(text))]);
            send(
                "textDocument/didChange",
                Json::object(vec![
                    ("textDocument", Json::object(document)),
                    ("contentChanges", Json::Array(vec![change])),
                ]),
            );
        }
    }
    send("exit", Json::Null);

    let opts = DafnyOptions {
        no_cache: true,
        ..DafnyOptions::default()
    };
    let mut output = Vec::new();
    // No `shutdown` came before `exit`.
    assert_eq!(
        run_server_io(&opts, &mut Cursor::new(input), &mut output),
        ExitValue::DafnyError
    );
    let mut reader = Cursor::new(output);
    let mut messages = Vec::new();
    while let Some(msg) = read_message(&mut reader).unwrap() {
        messages.push(msg);
    }
    messages
}

fn params_of<'a>(messages: &'a [Json], method: &str) -> Vec<&'a Json> {
    messages
        .iter()
        .filter(|m| m.get("method").and_then(Json::as_str) == Some(method))
        .filter_map(|m| m.get("params"))
        .collect()
}

/// Each `publishDiagnostics`: its URI, and `(line, character, severity, message)` of the content.
type Published = (String, Vec<(i64, i64, i64, String)>);

fn published(messages: &[Json]) -> Vec<Published> {
    let int = |json: &Json, key: &str| json.get(key).and_then(Json::as_i64).unwrap();
    let text = |json: &Json, key: &str| json.get(key).and_then(Json::as_str).unwrap().to_owned();
    params_of(messages, "textDocument/publishDiagnostics")
        .into_iter()
        .map(|params| {
            let diags = params.get("diagnostics").and_then(Json::as_array).unwrap();
            let diags = diags
                .iter()
                .map(|d| {
                    let start = d.get("range").and_then(|r| r.get("start")).unwrap();
                    (
                        int(start, "line"),
                        int(start, "character"),
                        int(d, "severity"),
                        text(d, "message"),
                    )
                })
                .collect();
            (text(params, "uri"), diags)
        })
        .collect()
}

#[test]
fn bug_d_032_symbol_status_uses_dafny_method_and_codes() {
    let dir = TempDir::new("d032");
    let path = dir.write("a.dfy", "");
    let messages = session(
        &path,
        &["method Good() {}\nmethod Bad() { assert false; }\n"],
    );
    let status = params_of(&messages, "dafny/textDocument/symbolStatus");
    assert_eq!(status.len(), 1, "messages={messages:?}");
    let codes: Vec<(i64, i64)> = status[0]
        .get("namedVerifiables")
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .map(|v| {
            let start = v.get("nameRange").and_then(|r| r.get("start")).unwrap();
            (
                start.get("line").and_then(Json::as_i64).unwrap(),
                v.get("status").and_then(Json::as_i64).unwrap(),
            )
        })
        .collect();
    assert_eq!(codes, [(0, 5), (1, 4)]);
}

#[allow(clippy::literal_string_with_formatting_args)]
#[test]
fn bug_d_034_warnings_of_parser_and_resolver_are_published() {
    let dir = TempDir::new("d034");
    let path = dir.write("a.dfy", "");
    let semicolon = "deprecated style: a semi-colon is not needed here";
    let assume = "program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})";

    // Warnings alone, then warnings with a failed assertion, then a program without either.
    let messages = session(
        &path,
        &[
            "method M(x: int)\n  requires x == 1;\n{\n  assume false;\n}\n",
            "method M(x: int)\n  requires x == 1;\n{\n  assert x == 2;\n}\n",
            "method M() {\n  assume {:axiom} false;\n}\n",
        ],
    );
    let uri = uri(&path);
    let warning = |line, ch, msg: &str| (line, ch, 2, msg.to_owned());
    assert_eq!(
        published(&messages),
        [
            (
                uri.clone(),
                vec![warning(1, 17, semicolon), warning(3, 2, assume)]
            ),
            (
                uri.clone(),
                vec![
                    warning(1, 17, semicolon),
                    (3, 2, 1, "assertion could not be proved".to_owned())
                ]
            ),
            (uri, vec![]),
        ]
    );
}

#[test]
fn bug_d_035_included_file_errors_are_one_error_of_the_document() {
    let dir = TempDir::new("d035");
    let dep = dir.write(
        "dep.dfy",
        "module D {\n  function F(): int { 1 }\n}\n\nmethod Q() { var x: int := true; }\n",
    );
    dir.write("good.dfy", "method R(x: int)\n  requires x == 1;\n{ }\n");
    let path = dir.write("root.dfy", "");
    let messages = session(
        &path,
        &[
            "include \"dep.dfy\"\nmethod M() {}\n",
            "include \"dep.dfy\"\nmethod M() { var y: int := 1 +; }\n",
            // Dafny does not report the warnings of an included file.
            "include \"good.dfy\"\nmethod M() {}\n",
        ],
    );
    let published = published(&messages);
    assert!(published.iter().all(|(to, _)| *to == uri(&path)));
    assert_eq!(published.len(), 3);

    let [(line, character, severity, message)] = published[0].1.as_slice() else {
        panic!("one diagnostic expected: {published:?}");
    };
    assert_eq!((*line, *character, *severity), (0, 0, 1));
    let intro = format!(
        "the file {} contains error(s) when used by this project, but is part of a different project. The first error is:\n",
        dep.display()
    );
    assert!(message.starts_with(&intro), "message={message}");
    assert_eq!(published[1].1[0].0, 1, "the document's own syntax error");
    assert_eq!(published[2].1, []);
}

#[test]
fn review_syntax_errors_of_the_document_and_of_an_include_are_both_published() {
    let dir = TempDir::new("both");
    dir.write("bad.dfy", "method Q() { var x: int := ; }\n");
    let path = dir.write("root.dfy", "");
    let messages = session(
        &path,
        &["include \"bad.dfy\"\nmethod M() { var y: int := 1 +; }\n"],
    );
    let published = published(&messages);
    let [(1, 30, 1, own), (0, 0, 1, included)] = published[0].1.as_slice() else {
        panic!("two diagnostics expected: {published:?}");
    };
    assert_eq!(own, "invalid UnaryExpression");
    assert!(
        included.ends_with("The first error is:\ninvalid Rhs"),
        "{included}"
    );
}

#[test]
fn review_a_byte_order_mark_is_not_a_column() {
    let dir = TempDir::new("bom");
    let path = dir.write("root.dfy", "");
    let messages = session(&path, &["\u{FEFF}const x: int := @@\n"]);
    let error = (0, 16, 1, "invalid UnaryExpression".to_owned());
    assert_eq!(published(&messages)[0].1, [error]);
}
