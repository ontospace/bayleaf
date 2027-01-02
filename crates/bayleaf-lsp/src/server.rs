//! The message loop.
//!
//! One thread reads messages, this loop parses and resolves, and one worker verifies. The loop
//! never waits for the solver, so requests always see the newest text.

use std::any::Any;
use std::collections::{HashMap, VecDeque};
use std::io::{self, Write};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;

use bayleaf_core::{DafnyOptions, ExitValue, SourceMap};
use bayleaf_resolve::ResolvedProgram;
use bayleaf_smt::{CancelToken, WORKER_STACK_BYTES, clean_stale_cache_entries, with_cancel_token};

use crate::analysis::{
    AnalysisInputs, Findings, FrontEndOutcome, IncludeSet, run_front_end, verify_resolved,
};
use crate::json::Json;
use crate::{
    DocumentState, JSONRPC_METHOD_NOT_FOUND, build_document_symbols, document_uri, exit_status,
    handle_definition, handle_hover, publish_diagnostics, publish_doc_status, send_error_response,
    send_response,
};

/// When a message is handled relative to the verification of the text before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RequestOrder {
    /// At once, and queued edits collapse into the newest one.
    Interactive,
    /// After the diagnostics are published, one message at a time.
    AfterVerification,
}

pub enum Event {
    Message(Json),
    InputClosed,
    InputBroken,
    /// The running job ended. The result is `None` if it was cancelled, or a panic payload.
    JobDone(Result<Option<Findings>, Box<dyn Any + Send>>),
}

/// Verification of one version of a document.
pub struct VerifyJob {
    uri: String,
    revision: u64,
    resolved: Box<ResolvedProgram>,
    sources: SourceMap,
    token: CancelToken,
}

struct RunningJob {
    uri: String,
    revision: u64,
    token: CancelToken,
}

pub fn verify_job(opts: &DafnyOptions, job: &VerifyJob) -> Option<Findings> {
    verify_resolved(&job.resolved, &job.sources, opts, &job.token)
}

/// Run the server until `exit`, the end of the input, or an I/O error.
///
/// `events` must be a sender for `inbox`. `verify` runs on the worker thread.
pub fn serve(
    opts: &DafnyOptions,
    order: RequestOrder,
    events: Sender<Event>,
    inbox: Receiver<Event>,
    writer: &mut impl Write,
    verify: &(dyn Fn(&VerifyJob) -> Option<Findings> + Sync),
) -> ExitValue {
    let (jobs, job_queue) = mpsc::channel();
    thread::scope(|scope| {
        let worker = thread::Builder::new()
            .name("lsp-verifier".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn_scoped(scope, move || {
                run_verifier(opts, order, &job_queue, &events, verify);
            });
        if worker.is_err() {
            return ExitValue::DafnyError;
        }
        let mut server = Server {
            opts,
            order,
            writer,
            inbox,
            queue: VecDeque::new(),
            docs: HashMap::new(),
            jobs,
            pending: VecDeque::new(),
            running: None,
            next_revision: 0,
            shutdown_requested: false,
        };
        server.run().unwrap_or(ExitValue::DafnyError)
    })
}

fn run_verifier(
    opts: &DafnyOptions,
    order: RequestOrder,
    jobs: &Receiver<VerifyJob>,
    events: &Sender<Event>,
    verify: &(dyn Fn(&VerifyJob) -> Option<Findings> + Sync),
) {
    for job in jobs {
        let result = catch_unwind(AssertUnwindSafe(|| {
            with_cancel_token(&job.token, || verify(&job))
        }));
        // An interrupted solver can fail in any way; only an uncancelled result counts.
        let result = if job.token.is_cancelled() {
            Ok(None)
        } else {
            result
        };
        if events.send(Event::JobDone(result)).is_err() {
            return;
        }
        if order == RequestOrder::Interactive {
            clean_stale_cache_entries(opts);
        }
    }
}

struct Server<'a, W> {
    opts: &'a DafnyOptions,
    order: RequestOrder,
    writer: &'a mut W,
    inbox: Receiver<Event>,
    /// Events taken from `inbox` but not handled yet.
    queue: VecDeque<Event>,
    docs: HashMap<String, DocumentState>,
    jobs: Sender<VerifyJob>,
    /// Jobs that wait for the worker, at most one per document.
    pending: VecDeque<VerifyJob>,
    running: Option<RunningJob>,
    next_revision: u64,
    shutdown_requested: bool,
}

impl<W: Write> Server<'_, W> {
    fn run(&mut self) -> io::Result<ExitValue> {
        loop {
            self.queue.extend(self.inbox.try_iter());
            let event = match self.queue.pop_front() {
                Some(event) => event,
                None => match self.inbox.recv() {
                    Ok(event) => event,
                    Err(_) => return Ok(exit_status(self.shutdown_requested)),
                },
            };
            match event {
                Event::JobDone(result) => self.finish_job(result)?,
                Event::InputClosed => {
                    self.wait_for_verification()?;
                    return Ok(exit_status(self.shutdown_requested));
                }
                Event::InputBroken => {
                    if self.order == RequestOrder::AfterVerification {
                        self.wait_for_verification()?;
                    }
                    return Ok(ExitValue::DafnyError);
                }
                Event::Message(msg) => {
                    if self.order == RequestOrder::AfterVerification {
                        self.wait_for_verification()?;
                    }
                    if let Some(exit) = self.handle_message(&msg)? {
                        return Ok(exit);
                    }
                }
            }
        }
    }

    /// Finish all jobs, keeping other events queued in their order.
    fn wait_for_verification(&mut self) -> io::Result<()> {
        while self.running.is_some() {
            let done = self
                .queue
                .iter()
                .position(|event| matches!(event, Event::JobDone(_)))
                .and_then(|idx| self.queue.remove(idx));
            match done.map_or_else(|| self.inbox.recv(), Ok) {
                Ok(Event::JobDone(result)) => self.finish_job(result)?,
                Ok(other) => self.queue.push_back(other),
                Err(_) => return Ok(()),
            }
        }
        Ok(())
    }

    /// Handle one message; `Some` ends the server.
    #[allow(clippy::too_many_lines)]
    fn handle_message(&mut self, msg: &Json) -> io::Result<Option<ExitValue>> {
        let id = msg.get("id").cloned();
        let method = msg.get("method").and_then(Json::as_str).unwrap_or("");
        let params = msg.get("params");

        match method {
            "initialized" => {}
            "shutdown" => {
                self.shutdown_requested = true;
                self.cancel_all();
                if let Some(req_id) = id {
                    send_response(self.writer, req_id, Json::Null)?;
                }
            }
            "exit" => return Ok(Some(exit_status(self.shutdown_requested))),
            "textDocument/didOpen" | "textDocument/didChange" => {
                if let Some(update) = TextUpdate::from_message(msg)
                    && !self.is_superseded_in_queue(update.uri)
                {
                    self.update(update.uri, update.version, update.text)?;
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = document_uri(params) {
                    let text = params.and_then(|p| p.get("text")).and_then(Json::as_str);
                    self.save(uri, text)?;
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = document_uri(params) {
                    self.docs.remove(uri);
                    self.cancel_jobs_for(uri);
                    publish_diagnostics(self.writer, uri, Vec::new())?;
                }
            }
            _ => {
                let Some(req_id) = id else {
                    return Ok(None);
                };
                let result = match method {
                    "initialize" => initialize_result(),
                    "textDocument/documentSymbol" => {
                        build_document_symbols(self.docs.get(document_uri(params).unwrap_or("")))
                    }
                    "textDocument/hover" => handle_hover(&self.docs, params),
                    "textDocument/definition" => handle_definition(&self.docs, params),
                    _ => {
                        let message = format!("Method not found: {method}");
                        let code = JSONRPC_METHOD_NOT_FOUND;
                        send_error_response(self.writer, req_id, code, &message)?;
                        return Ok(None);
                    }
                };
                send_response(self.writer, req_id, result)?;
            }
        }
        Ok(None)
    }

    /// Whether the next queued message about `uri` replaces its text again.
    ///
    /// Any other message about `uri` in between must see the current text.
    fn is_superseded_in_queue(&self, uri: &str) -> bool {
        self.order == RequestOrder::Interactive
            && self
                .queue
                .iter()
                .find_map(|event| match event {
                    Event::Message(msg) if document_uri(msg.get("params")) == Some(uri) => {
                        Some(TextUpdate::from_message(msg).is_some())
                    }
                    _ => None,
                })
                .unwrap_or(false)
    }

    /// Replace the text of a document, and publish its errors or queue its verification.
    fn update(&mut self, uri: &str, version: i64, text: &str) -> io::Result<()> {
        self.cancel_jobs_for(uri);
        let includes = self.docs.remove(uri).and_then(|doc| doc.includes);
        let front = run_front_end(self.opts, uri, text, includes);
        let revision = self.next_revision;
        self.next_revision += 1;
        let mut doc = DocumentState {
            text: text.to_owned(),
            version,
            symbols: front.symbols,
            revision,
            inputs: front.inputs,
            includes: front.includes,
            findings: None,
        };
        let published = match front.outcome {
            FrontEndOutcome::Rejected(diags) => {
                let findings = doc.findings.insert(Findings {
                    diags,
                    ..Findings::default()
                });
                publish_doc_status(self.writer, uri, version, &doc.symbols, findings)
            }
            FrontEndOutcome::Resolved(resolved, sources) => {
                self.pending.push_back(VerifyJob {
                    uri: uri.to_owned(),
                    revision,
                    resolved,
                    sources,
                    token: CancelToken::default(),
                });
                self.start_next_job();
                Ok(())
            }
        };
        self.docs.insert(uri.to_owned(), doc);
        published
    }

    /// Publish the stored result again if nothing changed, else analyze again.
    fn save(&mut self, uri: &str, saved_text: Option<&str>) -> io::Result<()> {
        let Some(doc) = self.docs.get(uri) else {
            return Ok(());
        };
        let unchanged = saved_text.is_none_or(|text| text == doc.text)
            && match doc.inputs {
                AnalysisInputs::TextOnly => true,
                AnalysisInputs::Includes => {
                    doc.includes.as_ref().is_some_and(IncludeSet::is_current)
                }
                AnalysisInputs::Unknown => false,
            };
        if !unchanged {
            let version = doc.version;
            let text = saved_text.unwrap_or(&doc.text).to_owned();
            return self.update(uri, version, &text);
        }
        // Without findings the verification is still pending and publishes when it ends.
        doc.findings.as_ref().map_or(Ok(()), |findings| {
            publish_doc_status(self.writer, uri, doc.version, &doc.symbols, findings)
        })
    }

    fn start_next_job(&mut self) {
        if self.running.is_none()
            && let Some(job) = self.pending.pop_front()
        {
            let running = RunningJob {
                uri: job.uri.clone(),
                revision: job.revision,
                token: job.token.clone(),
            };
            if self.jobs.send(job).is_ok() {
                self.running = Some(running);
            }
        }
    }

    /// Start the next job and publish the result, unless its text was replaced or closed.
    fn finish_job(
        &mut self,
        result: Result<Option<Findings>, Box<dyn Any + Send>>,
    ) -> io::Result<()> {
        let finished = self.running.take();
        let findings = result.unwrap_or_else(|payload| resume_unwind(payload));
        self.start_next_job();
        if let Some(job) = finished
            && let Some(findings) = findings
            && let Some(doc) = self.docs.get_mut(&job.uri)
            && doc.revision == job.revision
        {
            let findings = doc.findings.insert(findings);
            publish_doc_status(self.writer, &job.uri, doc.version, &doc.symbols, findings)?;
        }
        Ok(())
    }

    fn cancel_jobs_for(&mut self, uri: &str) {
        self.pending.retain(|job| job.uri != uri);
        if let Some(job) = &self.running
            && job.uri == uri
        {
            job.token.cancel();
        }
    }
}

impl<W> Server<'_, W> {
    fn cancel_all(&mut self) {
        self.pending.clear();
        if let Some(job) = &self.running {
            job.token.cancel();
        }
    }
}

/// The scope in [`serve`] waits for the worker, so stop its solve, also after a panic.
impl<W> Drop for Server<'_, W> {
    fn drop(&mut self) {
        self.cancel_all();
    }
}

fn initialize_result() -> Json {
    Json::object(vec![
        (
            "capabilities",
            Json::object(vec![
                ("textDocumentSync", Json::Int(1)),
                ("hoverProvider", Json::Bool(true)),
                ("definitionProvider", Json::Bool(true)),
                ("documentSymbolProvider", Json::Bool(true)),
            ]),
        ),
        (
            "serverInfo",
            Json::object(vec![
                ("name", Json::Str("bayleaf-lsp".to_owned())),
                ("version", Json::Str(env!("CARGO_PKG_VERSION").to_owned())),
            ]),
        ),
    ])
}

/// The full new text from a well-formed `didOpen` or `didChange`.
struct TextUpdate<'a> {
    uri: &'a str,
    version: i64,
    text: &'a str,
}

impl<'a> TextUpdate<'a> {
    fn from_message(msg: &'a Json) -> Option<Self> {
        let params = msg.get("params")?;
        let doc = params.get("textDocument")?;
        let text = match msg.get("method")?.as_str()? {
            "textDocument/didOpen" => doc.get("text")?,
            "textDocument/didChange" => params
                .get("contentChanges")?
                .as_array()?
                .last()?
                .get("text")?,
            _ => return None,
        };
        Some(Self {
            uri: doc.get("uri")?.as_str()?,
            version: doc.get("version").and_then(Json::as_i64).unwrap_or(0),
            text: text.as_str()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Cursor;
    use std::sync::Mutex;
    use std::time::Duration;

    use super::*;
    use crate::LspDiag;
    use crate::protocol::read_message;

    /// Only a deadlock can reach this limit.
    const DEADLOCK: Duration = Duration::from_secs(120);

    /// Parses each message at `flush` and forwards it to the test.
    struct MessageWriter {
        buf: Vec<u8>,
        out: Sender<Json>,
    }

    impl Write for MessageWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.buf.extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            let bytes = std::mem::take(&mut self.buf);
            if let Some(msg) = read_message(&mut Cursor::new(&bytes))? {
                let _ = self.out.send(msg);
            }
            Ok(())
        }
    }

    /// A client of an interactive server whose verifier waits for the test.
    struct Client {
        events: Sender<Event>,
        output: Receiver<Json>,
        /// Reports the revision of each job that starts.
        started: Receiver<u64>,
        /// Lets one job finish.
        release: Sender<()>,
    }

    impl Drop for Client {
        fn drop(&mut self) {
            // A failed assertion cannot join an interactive server blocked
            // on the next message or a verifier waiting for its release.
            let _ = self.events.send(Event::InputBroken);
        }
    }

    impl Client {
        fn send(&self, method: &str, id: Option<i64>, params: Json) {
            self.events
                .send(Event::Message(message(method, id, params)))
                .expect("server is running");
        }

        fn recv(&self) -> Json {
            self.output.recv_timeout(DEADLOCK).expect("server output")
        }

        fn job_started(&self) -> u64 {
            self.started.recv_timeout(DEADLOCK).expect("job start")
        }

        /// Receive a `publishDiagnostics` and `symbolStatus` pair, returning the version and
        /// the diagnostic messages.
        fn recv_publish(&self) -> (i64, Vec<String>) {
            let publish = self.recv();
            assert_eq!(method_of(&publish), "textDocument/publishDiagnostics");
            let diags = publish
                .get("params")
                .and_then(|p| p.get("diagnostics"))
                .and_then(Json::as_array)
                .expect("diagnostics")
                .iter()
                .filter_map(|d| d.get("message")?.as_str().map(str::to_owned))
                .collect();
            let status = self.recv();
            assert_eq!(method_of(&status), "dafny/textDocument/symbolStatus");
            let version = status
                .get("params")
                .and_then(|p| p.get("version"))
                .and_then(Json::as_i64)
                .expect("version");
            (version, diags)
        }

        fn stop(&self) {
            self.send("shutdown", Some(99), Json::Null);
            assert_eq!(self.recv().get("id"), Some(&Json::Int(99)));
            self.send("exit", None, Json::Null);
        }
    }

    fn method_of(msg: &Json) -> &str {
        msg.get("method").and_then(Json::as_str).unwrap_or("")
    }

    fn message(method: &str, id: Option<i64>, params: Json) -> Json {
        let mut fields = vec![("method", Json::Str(method.to_owned())), ("params", params)];
        if let Some(id) = id {
            fields.push(("id", Json::Int(id)));
        }
        Json::object(fields)
    }

    fn doc_params(uri: &str) -> Json {
        Json::object(vec![(
            "textDocument",
            Json::object(vec![("uri", Json::Str(uri.to_owned()))]),
        )])
    }

    fn open_params(uri: &str, version: i64, text: &str) -> Json {
        Json::object(vec![(
            "textDocument",
            Json::object(vec![
                ("uri", Json::Str(uri.to_owned())),
                ("version", Json::Int(version)),
                ("text", Json::Str(text.to_owned())),
            ]),
        )])
    }

    fn change_params(uri: &str, version: i64, text: &str) -> Json {
        Json::object(vec![
            (
                "textDocument",
                Json::object(vec![
                    ("uri", Json::Str(uri.to_owned())),
                    ("version", Json::Int(version)),
                ]),
            ),
            (
                "contentChanges",
                Json::Array(vec![Json::object(vec![(
                    "text",
                    Json::Str(text.to_owned()),
                )])]),
            ),
        ])
    }

    fn symbol_names(response: &Json) -> Vec<&str> {
        response
            .get("result")
            .and_then(Json::as_array)
            .expect("symbols")
            .iter()
            .filter_map(|s| s.get("name")?.as_str())
            .collect()
    }

    /// Run `script` against a server that already has the `queued` messages in its inbox.
    ///
    /// Each verification reports its start, then blocks until it is released (and finds one
    /// error that names its revision) or cancelled.
    fn with_server(queued: Vec<Json>, script: impl FnOnce(&Client)) -> ExitValue {
        let opts = DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        };
        let (events, inbox) = mpsc::channel();
        let (out, output) = mpsc::channel();
        let (started_tx, started) = mpsc::channel();
        let (release, release_rx) = mpsc::channel::<()>();
        let gate = Mutex::new((started_tx, release_rx));
        for msg in queued {
            events.send(Event::Message(msg)).expect("queue message");
        }
        let server_events = events.clone();
        thread::scope(|scope| {
            let server = scope.spawn(|| {
                let mut writer = MessageWriter {
                    buf: Vec::new(),
                    out,
                };
                let verify = |job: &VerifyJob| {
                    let gate = gate.lock().expect("one worker");
                    let _ = gate.0.send(job.revision);
                    loop {
                        if job.token.is_cancelled() {
                            return None;
                        }
                        match gate.1.recv_timeout(Duration::from_millis(5)) {
                            Ok(()) => break,
                            Err(mpsc::RecvTimeoutError::Timeout) => {}
                            Err(mpsc::RecvTimeoutError::Disconnected) => return None,
                        }
                    }
                    Some(Findings {
                        diags: vec![LspDiag {
                            start_line: 0,
                            start_char: 0,
                            end_line: 0,
                            end_char: 1,
                            severity: 1,
                            message: format!("revision {}", job.revision),
                        }],
                        ..Findings::default()
                    })
                };
                serve(
                    &opts,
                    RequestOrder::Interactive,
                    server_events,
                    inbox,
                    &mut writer,
                    &verify,
                )
            });
            let client = Client {
                events,
                output,
                started,
                release,
            };
            script(&client);
            server.join().expect("server thread")
        })
    }

    const URI: &str = "file:///tmp/bayleaf_lsp_server_test.dfy";

    #[test]
    fn requests_and_shutdown_are_answered_while_verification_runs() {
        let exit = with_server(Vec::new(), |client| {
            client.send(
                "textDocument/didOpen",
                None,
                open_params(URI, 1, "method A() {}\n"),
            );
            client.job_started();
            client.send("textDocument/documentSymbol", Some(1), doc_params(URI));
            assert_eq!(symbol_names(&client.recv()), ["A"]);
            // The request sees the new text, although its verification cannot have finished.
            client.send(
                "textDocument/didChange",
                None,
                change_params(URI, 2, "method B() {}\n"),
            );
            client.send("textDocument/documentSymbol", Some(2), doc_params(URI));
            assert_eq!(symbol_names(&client.recv()), ["B"]);
            client.stop();
        });
        assert_eq!(exit, ExitValue::Success);
    }

    #[test]
    fn a_newer_version_cancels_the_running_one_and_only_it_is_published() {
        with_server(Vec::new(), |client| {
            client.send(
                "textDocument/didOpen",
                None,
                open_params(URI, 1, "method A() {}\n"),
            );
            assert_eq!(client.job_started(), 0);
            client.send(
                "textDocument/didChange",
                None,
                change_params(URI, 2, "method B() {}\n"),
            );
            // Nobody released job 0, so job 1 can start only because job 0 was cancelled.
            assert_eq!(client.job_started(), 1);
            client.release.send(()).expect("release");
            assert_eq!(client.recv_publish(), (2, vec!["revision 1".to_owned()]));
            client.stop();
        });
    }

    #[test]
    fn queued_changes_collapse_but_not_across_a_request() {
        let other = "file:///tmp/bayleaf_lsp_server_other.dfy";
        let change = |v: i64, text: &str| {
            message("textDocument/didChange", None, change_params(URI, v, text))
        };
        let queued = vec![
            message(
                "textDocument/didOpen",
                None,
                open_params(URI, 1, "method A() {}\n"),
            ),
            change(2, "method B() {}\n"),
            // Another document in between does not matter.
            message(
                "textDocument/didOpen",
                None,
                open_params(other, 1, "method {"),
            ),
            change(3, "method C() {}\n"),
            message("textDocument/documentSymbol", Some(1), doc_params(URI)),
            change(4, "method D() {}\n"),
            change(5, "method E() {}\n"),
        ];
        with_server(queued, |client| {
            // Analyses in order: other (0, rejected), version 3 (1), version 5 (2).
            let (version, diags) = client.recv_publish();
            assert_eq!(version, 1);
            assert!(!diags.is_empty(), "syntax error of the other document");
            assert_eq!(symbol_names(&client.recv()), ["C"]);
            assert_eq!(client.job_started(), 1);
            assert_eq!(client.job_started(), 2);
            client.release.send(()).expect("release");
            assert_eq!(client.recv_publish(), (5, vec!["revision 2".to_owned()]));
            client.stop();
        });
    }

    #[test]
    fn close_drops_running_and_pending_work() {
        let other = "file:///tmp/bayleaf_lsp_server_other.dfy";
        with_server(Vec::new(), |client| {
            for uri in [URI, other] {
                client.send(
                    "textDocument/didOpen",
                    None,
                    open_params(uri, 1, "method A() {}\n"),
                );
            }
            assert_eq!(client.job_started(), 0);
            for uri in [other, URI] {
                client.send("textDocument/didClose", None, doc_params(uri));
                assert_eq!(method_of(&client.recv()), "textDocument/publishDiagnostics");
            }
            // Job 1 was pending and must never start.
            client.send(
                "textDocument/didOpen",
                None,
                open_params(URI, 7, "method B() {}\n"),
            );
            assert_eq!(client.job_started(), 2);
            client.release.send(()).expect("release");
            assert_eq!(client.recv_publish(), (7, vec!["revision 2".to_owned()]));
            client.stop();
        });
    }

    #[test]
    fn exit_without_shutdown_ends_a_running_verification() {
        let exit = with_server(Vec::new(), |client| {
            client.send(
                "textDocument/didOpen",
                None,
                open_params(URI, 1, "method A() {}\n"),
            );
            client.job_started();
            client.send("exit", None, Json::Null);
        });
        assert_eq!(exit, ExitValue::DafnyError);
    }

    #[test]
    fn save_verifies_again_only_when_an_input_changed() {
        struct TempDir(std::path::PathBuf);
        impl Drop for TempDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let guard =
            TempDir(std::env::temp_dir().join(format!("bayleaf_lsp_save_{}", std::process::id())));
        let dir = &guard.0;
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).expect("create dir");
        let include = dir.join("inc.dfy");
        fs::write(&include, "function F(): int { 1 }\n").expect("write include");
        let uri = format!("file://{}", dir.join("main.dfy").display());
        let text = "include \"inc.dfy\"\nmethod A() { assert F() == 1; }\n";
        with_server(Vec::new(), |client| {
            client.send("textDocument/didOpen", None, open_params(&uri, 3, text));
            assert_eq!(client.job_started(), 0);
            client.release.send(()).expect("release");
            let first = client.recv_publish();
            assert_eq!(first, (3, vec!["revision 0".to_owned()]));

            // The job number in the message shows that this is the stored result.
            client.send("textDocument/didSave", None, doc_params(&uri));
            assert_eq!(client.recv_publish(), first);

            fs::write(&include, "function F(): int { 2 }\n").expect("change include");
            client.send("textDocument/didSave", None, doc_params(&uri));
            assert_eq!(client.job_started(), 1);
            client.release.send(()).expect("release");
            assert_eq!(client.recv_publish(), (3, vec!["revision 1".to_owned()]));

            // A missing include is an error that a later save can clear.
            fs::remove_file(&include).expect("remove include");
            client.send("textDocument/didSave", None, doc_params(&uri));
            assert_eq!(client.recv_publish().1.len(), 1);
            fs::write(&include, "function F(): int { 1 }\n").expect("restore include");
            client.send("textDocument/didSave", None, doc_params(&uri));
            assert_eq!(client.job_started(), 3);
            client.release.send(()).expect("release");
            assert_eq!(client.recv_publish(), (3, vec!["revision 3".to_owned()]));
            client.stop();
        });
    }
}
