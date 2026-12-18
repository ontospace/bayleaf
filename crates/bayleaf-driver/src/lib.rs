mod audit;
mod codegen;
mod complexity;
mod experimental;
mod format;

pub use format::format_dafny_source;

use std::fs;
use std::io::{self, Read as _, Write as _};
use std::path::{Path, PathBuf};

use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, LogFormatKind, LogMemberOutcome, LogMemberResult,
    SourceFile, SourceMap, format_parse_error_summary, format_resolve_error_summary,
    format_resolve_success_summary, format_verify_summary, parse_cli_args, write_csv_log,
    write_text_log, write_trx_log,
};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{SolverVerdict, Z3Status, solve_vcs_detailed};
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::generate_vcs;

const DAFNY_COMPAT_VERSION: &str = "4.11.0";

const HELP_TEXT: &str = "\
Description:
  bayleaf — pure-Rust drop-in compatible Dafny toolchain (Dafny 4.11.0 parity target)

Usage:
  dafny [command] [options] [[--] <additional arguments>...]

Options:
  --version        Show version information
  -?, -h, --help   Show help and usage information

Commands:
  resolve <file>             Only check for parse and type resolution errors.
  verify <file>              Verify the program.
  build <file>               Produce an executable binary or a library.
  run <file>                 Run the program.
  translate                  Translate Dafny sources to a target language.
  format <file>              Format the dafny file in-place.
  audit <file>               Report soundness issues.
  measure-complexity <file>  Measure verification proof complexity across seeds.
  server                     Start the Dafny language server.
  test <file>                Execute {:test} methods.
  doc <file>                 Generate documentation.
  generate-tests <file>      Generate unit tests from counterexamples.
  find-dead-code <file>      Detect unreachable branches and assertions.
  merge-coverage-reports     Merge multiple coverage report files.
";

/// Run the CLI pipeline with explicit args (excluding argv[0]).
pub fn run<I, S>(args: I) -> ExitValue
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut stdout = io::stdout().lock();
    let opts = match parse_cli_args(args) {
        Ok(o) => o,
        Err(e) => {
            let _ = stdout.write_all(e.message.as_bytes());
            return e.exit;
        }
    };

    run_with_options(&opts, None, &mut stdout)
}

/// Run the pipeline using pre-parsed options and optional in-memory stdin buffer (useful for tests).
pub fn run_with_options(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    match opts.command {
        Command::Version => {
            let _ = writeln!(stdout, "{DAFNY_COMPAT_VERSION}");
            ExitValue::Success
        }
        Command::Help => {
            let _ = stdout.write_all(HELP_TEXT.as_bytes());
            ExitValue::Success
        }
        Command::Resolve | Command::Verify => run_resolve_or_verify(opts, stdin_override, stdout),
        Command::Translate | Command::Build | Command::Run | Command::Test => {
            codegen::run_codegen(opts, stdin_override, stdout)
        }
        Command::Format => format::run_format(opts, stdin_override, stdout),
        Command::Audit => audit::run_audit(opts, stdin_override, stdout),
        Command::MeasureComplexity => {
            complexity::run_measure_complexity(opts, stdin_override, stdout)
        }
        Command::Server => bayleaf_lsp::run_stdio_server(opts),
        Command::Doc => experimental::run_doc(opts, stdin_override, stdout),
        Command::GenerateTests => experimental::run_generate_tests(opts, stdin_override, stdout),
        Command::FindDeadCode => experimental::run_find_dead_code(opts, stdin_override, stdout),
        Command::MergeCoverageReports => experimental::run_merge_coverage_reports(opts, stdout),
    }
}

#[allow(clippy::too_many_lines)]
fn run_resolve_or_verify(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if opts.command == Command::Verify
        && let Err(cli_err) = opts.validate()
    {
        let _ = stdout.write_all(cli_err.message.as_bytes());
        return cli_err.exit;
    }

    if opts.standard_libraries && !opts.unicode_char {
        let _ = writeln!(
            stdout,
            "Error: --standard-libraries is not compatible with --unicode-char:false"
        );
        return ExitValue::DafnyError;
    }

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    let stdin_text = if let Some(s) = stdin_override {
        Some(s)
    } else if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return ExitValue::PreprocessingError;
        }
        Some(buf)
    } else {
        None
    };

    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| "<input>".to_owned(), SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        if let Some(exit) = loaded.exit_override {
            return exit;
        }
        let _ = stdout.write_all(
            format_parse_error_summary(loaded.diagnostics.len(), &primary_basename).as_bytes(),
        );
        return ExitValue::DafnyError;
    }

    let resolved = match resolve_units(&loaded.units, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            let _ = stdout
                .write_all(format_resolve_error_summary(diags.len(), &primary_basename).as_bytes());
            return ExitValue::DafnyError;
        }
    };

    if opts.command == Command::Resolve {
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
        return ExitValue::Success;
    }

    if opts.no_verify {
        let _ = stdout.write_all(format_verify_summary(0, 0).as_bytes());
        return ExitValue::Success;
    }

    let rewritten = match rewrite_program(&resolved, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            return ExitValue::DafnyError;
        }
    };

    verify_rewritten_program(&rewritten, &sources, &primary_basename, opts, stdout)
}

#[allow(clippy::too_many_lines)]
pub(crate) fn verify_rewritten_program(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let boogie = translate_to_boogie(rewritten, opts);
    if let Some(bprint_path) = &opts.bprint {
        let _ = write_text_file(bprint_path, &format_boogie_program(&boogie));
    }

    let vcs = generate_vcs(&boogie, opts, sources);
    let report = solve_vcs_detailed(&vcs, opts);
    let _ = SolverVerdict::Unsat;

    let mut verified_count = 0_usize;
    let mut error_count = 0_usize;
    let mut log_members = Vec::with_capacity(vcs.len());

    for (vc, res) in vcs.iter().zip(report.results.iter()) {
        let assertions_desc: Vec<String> = vc
            .assertions
            .iter()
            .map(|a| {
                sources.get(a.span.file).map_or_else(
                    || a.message.clone(),
                    |f| {
                        let lc = f.line_col(a.span.start);
                        format!(
                            "{}({},{}): {}",
                            f.basename(),
                            lc.line,
                            lc.col_one_based,
                            a.message
                        )
                    },
                )
            })
            .collect();

        let outcome = match res.status {
            Z3Status::Unsat => {
                verified_count += 1;
                LogMemberOutcome::Correct
            }
            Z3Status::Sat => {
                let indices: Vec<usize> = if res.failing_assertions.is_empty() {
                    (0..vc.assertions.len().min(1)).collect()
                } else {
                    res.failing_assertions.clone()
                };
                for idx in indices {
                    if let Some(meta) = vc.assertions.get(idx) {
                        error_count += 1;
                        let mut diag = Diagnostic::error(meta.span, meta.message.clone());
                        if let Some(rel) = meta.related {
                            diag = diag.with_related(rel, "related location");
                        }
                        let rendered = diag.render(
                            sources,
                            opts.use_basename_for_filename,
                            opts.show_snippets,
                        );
                        let _ = stdout.write_all(rendered.as_bytes());
                    }
                }
                if error_count == 0 {
                    error_count += 1;
                    let diag = Diagnostic::error(vc.span, "verification failed");
                    let _ = stdout.write_all(
                        diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                            .as_bytes(),
                    );
                }
                if opts.extract_counterexample
                    && let Some(ce) = &res.counterexample
                {
                    let _ = stdout.write_all(ce.as_bytes());
                }
                LogMemberOutcome::Errors
            }
            Z3Status::TimedOut => {
                error_count += 1;
                let diag = Diagnostic::error(vc.span, "Verification timed out");
                let _ = stdout.write_all(
                    diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                        .as_bytes(),
                );
                LogMemberOutcome::TimedOut
            }
            Z3Status::OutOfResource => {
                error_count += 1;
                let diag = Diagnostic::error(vc.span, "Verification out of resource");
                let _ = stdout.write_all(
                    diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                        .as_bytes(),
                );
                LogMemberOutcome::OutOfResource
            }
            Z3Status::Unknown => {
                error_count += 1;
                let msg = res
                    .error_detail
                    .clone()
                    .unwrap_or_else(|| "Verification inconclusive".to_owned());
                let diag = Diagnostic::error(vc.span, msg);
                let _ = stdout.write_all(
                    diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                        .as_bytes(),
                );
                LogMemberOutcome::Inconclusive
            }
        };

        log_members.push(LogMemberResult {
            name: vc.member_name.clone(),
            kind: vc.kind.to_owned(),
            outcome,
            duration_micros: res.duration_micros,
            resource_count: res.resource_count,
            assertions: assertions_desc,
        });
    }

    for spec in &opts.log_format {
        let default_ext = match spec.kind {
            LogFormatKind::Text => "txt",
            LogFormatKind::Csv => "csv",
            LogFormatKind::Trx => "trx",
        };
        let path = spec
            .log_file_name
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("{primary_basename}.{default_ext}")));
        let _ = match spec.kind {
            LogFormatKind::Text => write_text_log(&path, &log_members),
            LogFormatKind::Csv => write_csv_log(&path, &log_members),
            LogFormatKind::Trx => write_trx_log(&path, &log_members),
        };
    }

    let _ = stdout.write_all(format_verify_summary(verified_count, error_count).as_bytes());
    if error_count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    }
}

fn write_text_file(path: &Path, text: &str) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, text)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn resolve_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
        let mut args = vec!["resolve", "--stdin"];
        args.extend_from_slice(extra_flags);
        let opts = parse_cli_args(args).expect("parse opts");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
        (exit, String::from_utf8_lossy(&out).into_owned())
    }

    fn verify_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
        let mut args = vec!["verify", "--no-cache", "--stdin"];
        args.extend_from_slice(extra_flags);
        let opts = parse_cli_args(args).expect("parse opts");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
        (exit, String::from_utf8_lossy(&out).into_owned())
    }

    #[test]
    fn verifies_valid_and_rejects_invalid_arithmetic() {
        let valid = r"
function Abs(x: int): nat {
  if x < 0 then -x else x
}
lemma AbsNonNeg(x: int)
  ensures Abs(x) >= 0
{}
";
        let (exit, out) = verify_src(valid, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");

        let invalid = r"
function BadAbs(x: int): nat {
  x
}
";
        let (bad_exit, bad_out) = verify_src(invalid, &[]);
        assert_eq!(bad_exit, ExitValue::VerificationError, "out={bad_out}");
    }

    #[test]
    fn verifies_recursive_string_trim_and_nat_to_string() {
        let src = r#"
predicate IsJSWhitespace(c: char) {
  c == ' ' || c == '\t' || c == '\n'
}
function StringTrimLeft(s: string): string
  ensures |StringTrimLeft(s)| <= |s|
  decreases |s|
{
  if |s| == 0 then ""
  else if IsJSWhitespace(s[0]) then StringTrimLeft(s[1..])
  else s
}
function NatToString(n: nat): string
  decreases n
{
  var digit := ('0' as int + n % 10) as char;
  if n < 10 then [digit]
  else NatToString(n / 10) + [digit]
}
"#;
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_datatypes_match_loops_calc_and_collections() {
        let src = r#"
datatype Option<T> = None | Some(value: T)

function GetOr(o: Option<int>, d: int): int {
  match o {
    case None => d
    case Some(v) => v
  }
}

method SumTo(n: nat) returns (s: nat)
  ensures s >= n
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s >= i
    decreases n - i
  {
    s := s + 1;
    i := i + 1;
  }
}

lemma CalcAndSets(a: set<int>, b: set<int>, x: int)
  requires x in a
  ensures x in (a + b)
{
  calc {
    x in a;
    ==> x in (a + b);
  }
}

method ForAndMap() {
  var m := map[1 := "a", 2 := "b"];
  assert 1 in m;
  assert m[1] == "a";
  for i := 0 to 5
    invariant 0 <= i <= 5
  {}
}
"#;
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn detects_broken_loop_invariant_and_oob_seq() {
        let bad_inv = r"
method M(n: nat) {
  var i := 0;
  while i < n
    invariant i < n
    decreases n - i
  {
    i := i + 1;
  }
}
";
        let (exit1, out1) = verify_src(bad_inv, &[]);
        assert_eq!(exit1, ExitValue::VerificationError, "out1={out1}");

        let bad_seq = r"
function Head(s: seq<int>): int {
  s[0]
}
";
        let (exit2, out2) = verify_src(bad_seq, &[]);
        assert_eq!(exit2, ExitValue::VerificationError, "out2={out2}");
    }

    #[test]
    fn distinguishes_utf16_vs_unicode_scalar_strings() {
        let src = r#"
lemma EmojiLen()
  ensures |"😀"| == 2
{}
"#;
        let (utf16_exit, out1) = verify_src(src, &["--unicode-char:false", "--allow-deprecation"]);
        assert_eq!(utf16_exit, ExitValue::Success, "out1={out1}");

        let (scalar_exit, out2) = verify_src(src, &["--unicode-char:true"]);
        assert_eq!(scalar_exit, ExitValue::VerificationError, "out2={out2}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn verifies_phase2_literals_lambdas_poly_and_seqs() {
        let src = r"
datatype Option<T> = None | Some(value: T)
datatype Pair = Pair(a: int, b: int)

function {:axiom} OrElse<T>(opt: Option<T>, fallback: T): T

function PickPair(opt: Option<seq<Pair>>): seq<Pair>
{
  OrElse(opt, [])
}

function StringFromCharCode(n: int): string
  requires 0 <= n < 0xD800
  ensures |StringFromCharCode(n)| == 1
  ensures (StringFromCharCode(n)[0] as int) == n
{
  [n as char]
}

lemma ThousandLiteral()
  ensures 1_000 + 24 == 1024
{}

function MakePair(xs: seq<int>, k: int, offset: int): Pair
  requires 0 <= offset < |xs|
{
  Pair(xs[offset], k)
}

method LambdaCaptureSeqAndDt(xs: seq<int>, p: Pair) returns (res: int -> Pair)
  requires |xs| > 0
  ensures res(0).a == xs[0]
{
  var k := p.b;
  return (x: int) => MakePair(xs, k + x, 0);
}

method SeqContainsAppendTakeDrop(xs: seq<int>, v: int)
  requires |xs| >= 2
{
  var a := xs + [v];
  assert v in a;
  var head := xs[..1];
  assert xs[0] in head;
  var tail := xs[1..];
  assert xs[1] in tail;
  assert xs[0..|xs|] == xs;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_phase2_arith_triggers_and_loop_break() {
        let src = r"
function JSRem(a: int, b: int): int
  requires b != 0
{
  var r := (if a < 0 then -a else a) % (if b < 0 then -b else b);
  if a < 0 then -r else r
}

lemma JSRemArrowUp(count: int)
  requires count > 0
  ensures JSRem((count - 1) + count + (-1), count) == (if count > 1 then count - 2 else 0)
{}

function NatToString(n: nat): string
  decreases n
{
  var digit := ('0' as int + n % 10) as char;
  if n < 10 then [digit]
  else NatToString(n / 10) + [digit]
}

function PadTwo(n: nat): string {
  var s := NatToString(n);
  if |s| < 2 then ['0'] + s else s
}

lemma PadTwoChecks()
  ensures PadTwo(42) == ['4', '2']
{}

function IsSpace(c: char): bool { c == ' ' }

function LeadingSpaces(s: string): nat
  decreases |s|
{
  if |s| == 0 || !IsSpace(s[0]) then 0 else 1 + LeadingSpaces(s[1..])
}

lemma LeadingSpacesEnsures(s: string)
  ensures 0 <= LeadingSpaces(s) <= |s|
  ensures forall k: int :: 0 <= k < LeadingSpaces(s) ==> IsSpace(s[k])
{}

method OffsetSuffixAndBreak(word: string, suffix: string) returns (cut: int)
  ensures 0 <= cut <= |word|
{
  var ok := |suffix| <= |word|;
  if ok {
    var start := |word| - |suffix|;
    var k := 0;
    while k < |suffix|
      invariant 0 <= k <= |suffix|
      invariant forall j: int :: 0 <= j < k ==> word[start + j] == suffix[j]
    {
      if word[start + k] != suffix[k] {
        break;
      }
      k := k + 1;
    }
    if k == |suffix| {
      assert forall m: int :: 0 <= m < |suffix| ==> word[(|word| - |suffix|) + m] == suffix[m];
    }
  }
  cut := |word|;
  var i := 0;
  while i < |word|
    invariant 0 <= i <= |word|
  {
    if word[i] == ',' {
      cut := i;
      break;
    }
    i := i + 1;
  }
  var slice := word[0..cut];
  assert |slice| == cut;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_circular_function_postcondition_self_call() {
        let bad = r"
function BadPost(x: int): int
  ensures BadPost(x) > x
{
  x
}
";
        let (exit, out) = verify_src(bad, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn verifies_stdlib_seq_filter_nonzero_count() {
        let src = r"
datatype Item = Item(id: string, ok: bool)

function KeepOk(items: seq<Item>): seq<Item>
{
  Std.Collections.Seq.Filter((x: Item) => x.ok, items)
}

lemma KeepOkSound(items: seq<Item>)
  ensures forall k: int :: 0 <= k < |KeepOk(items)| ==> KeepOk(items)[k].ok
{}
";
        let (exit, out) = verify_src(src, &["--standard-libraries"]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
        assert!(out.contains("verified, 0 errors"), "out={out}");
        assert!(!out.contains("0 verified, 0 errors"), "out={out}");
    }

    #[test]
    fn verifies_seq_datatype_decreases_via_seq_rank() {
        let src = r"
datatype FlowStep = Story(uid: string) | Group(steps: seq<FlowStep>)

method CollectUids(steps: seq<FlowStep>) returns (res: seq<string>)
  decreases steps
{
  var out: seq<string> := [];
  var i := 0;
  while i < |steps|
    invariant 0 <= i <= |steps|
  {
    var step := steps[i];
    match step {
      case Story(u) => out := out + [u];
      case Group(inner) =>
        var sub := CollectUids(inner);
        out := out + sub;
    }
    i := i + 1;
  }
  return out;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_lemma_induction_selects_explicit_decreases_param() {
        let src = r"
function PrefixEq(a: seq<int>, b: seq<int>, n: int): bool
  requires 0 <= n <= |a| && n <= |b|
  decreases n
{
  n == 0 || (PrefixEq(a, b, n - 1) && a[n - 1] == b[n - 1])
}

lemma PrefixEqSpec(a: seq<int>, b: seq<int>, n: int)
  requires 0 <= n <= |a| && n <= |b|
  ensures PrefixEq(a, b, n) <==> forall k: int :: 0 <= k < n ==> a[k] == b[k]
{}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn resolves_opaque_type_refinement_inherited_consts() {
        let src = r"
abstract module A {
  type Ty {
    const c: nat
    method M(x: nat) returns (r: nat)
      ensures r == x
  }
}
module OpaqueType refines A {
  type Ty ... {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
module Datatype refines A {
  datatype Ty = Make(w: int) {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
module Trait refines A {
  trait Ty {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
";
        let (exit, out) = resolve_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn resolves_sibling_refinements_without_opaque_subst_collision() {
        let src = r"
abstract module Order {
  type T(==)
}
module CharOrder refines Order {
  type T = char
}
module CharSetOrder refines Order {
  type T = set<char>
}
abstract module PrintSet {
  import O : Order
  method Print(s: set<O.T>) {
    var elem: O.T :| elem in s;
    PrintElem(elem);
  }
  method PrintElem(e: O.T)
}
module CharPrinter refines PrintSet {
  import O = CharOrder
  method PrintElem(e: O.T) { print e; }
}
module CharSetPrinter refines PrintSet {
  import O = CharSetOrder
  import P = CharPrinter
  method PrintElem(e: O.T) { P.Print(e); }
}
method Main(S: set<set<char>>) {
  CharSetPrinter.Print(S);
}
";
        let (exit, out) = resolve_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn resolves_generic_collection_newtype_subtraction_and_slicing() {
        let src = r"
newtype BoolSet<X> = s: set<X> | true
newtype IntSeq<X> = s: seq<X> | true

method Test(t: BoolSet<bool>, arr: array<int>)
  requires t != {} && arr.Length >= 2
{
  var b :| b in t;
  var t': BoolSet<bool> := t - {b};
  var s: IntSeq<int> := arr[..2];
}
";
        let (exit, out) = resolve_src(src, &["--general-newtypes"]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_naked_recursive_fn_in_assert_requires() {
        let src = r"
ghost function fact(n: int): int
  requires n >= 0
{
  if n == 0 then 1 else (assert fact.requires(n - 1); n * fact(n - 1))
}
";
        let (exit, out) = resolve_src(src, &[]);
        assert_eq!(exit, ExitValue::DafnyError, "out={out}");
        assert!(
            out.contains("cannot use naked function in recursive setting"),
            "out={out}"
        );
    }

    #[test]
    fn resolves_non_ghost_assign_in_opaque_block() {
        let src = r"
method Foo() returns (x: int)
  ensures x > 3
{
  x := 1;
  opaque ensures x > 2 {
    x := x + 2;
  }
  x := x + 1;
}
";
        let (exit, out) = resolve_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_unannotated_negative_local_compared_with_seq_len() {
        let src = r"
method FindLast(s: seq<int>, target: int) returns (res: int)
  ensures -1 <= res < |s|
  ensures res >= 0 ==> s[res] == target
{
  var found := -1;
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant -1 <= found < i
    invariant found >= 0 ==> s[found] == target
  {
    if s[i] == target {
      found := i;
    }
    i := i + 1;
  }
  return found;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn verifies_split_here_focus_and_filter_position() {
        let src = r"
method Focused(x: int) {
  assert false;
  assert {:focus} x == x;
}

method BadOther(x: int) {
  assert x != x;
}

method Splitted(x: int)
  requires x >= 0
{
  assert {:split_here} x >= 0;
  assert x + 1 >= 1;
}
";
        // Focus ignores failing unfocused assertion in Focused; filter-position selects Focused+Splitted only.
        let (exit, out) = verify_src(
            src,
            &["--filter-position:2-5", "--boogie:/vcsSplitOnEveryAssert"],
        );
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn extracts_counterexample_on_failing_vc() {
        let src = r"
method FailModel(x: int) {
  assert x > 10;
}
";
        let (exit, out) = verify_src(src, &["--extract-counterexample"]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
        assert!(out.contains("Counterexample:"), "out={out}");
    }

    #[test]
    fn verifies_class_ctor_field_old_fresh_unchanged_and_modifies() {
        let src_ok = r"
class Counter {
  var count: int
  constructor (init: int)
    ensures count == init
  {
    count := init;
  }
  method Inc()
    modifies this
    ensures count == old(count) + 1
  {
    count := count + 1;
  }
}

method UseCounter(other: Counter) returns (c: Counter)
  requires other.count == 10
  ensures fresh(c) && c.count == 6
  ensures unchanged(other) && other.count == 10
{
  c := new Counter(5);
  var local := new Counter(20);
  c.Inc();
  assert unchanged(other);
  assert local.count == 20;
}
";
        let (exit_ok, out_ok) = verify_src(src_ok, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "out={out_ok}");

        let src_bad_mod = r"
class Boxed {
  var val: int
}

method BadWrite(b: Boxed) {
  b.val := 42;
}
";
        let (exit_bad, out_bad) = verify_src(src_bad_mod, &[]);
        assert_eq!(exit_bad, ExitValue::VerificationError, "out={out_bad}");
    }

    #[test]
    fn verifies_array_alloc_index_assign_and_slice() {
        let src = r"
method ArrayOps()
{
  var a := new int[3](i => i + 1);
  assert a.Length == 3;
  assert a[0] == 1 && a[2] == 3;
  a[1] := 42;
  assert a[1] == 42;
  var s := a[..2];
  assert |s| == 2 && s[0] == 1 && s[1] == 42;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_tuple_return_type() {
        let src = r"
method Pair() returns (r: (int, int))
  ensures r.0 == 0 && r.1 == 0
{
  return (0, 0);
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_scientific_and_trailing_dot_reals() {
        let src = r"
method RealLiterals()
{
  assert 1.23e2 == 123.0;
  assert 5e-1 == 0.5;
  assert 1_000. == 1000.0;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_set_comprehension_over_class_field() {
        let src = r"
class Holder {
  var elems: set<int>
  constructor() ensures elems == {1, 2} { elems := {1, 2}; }
  function CopyElems(): set<int>
    reads this
  {
    set x | x in this.elems
  }
}
method CheckHolder()
{
  var h := new Holder();
  var s := h.CopyElems();
  assert 1 in s && 2 in s;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_assume_with_wf_violation() {
        let src = r"
method AssumeDivZero(x: int)
{
  assume 10 / x == 1;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn rejects_newtype_arithmetic_overflow() {
        let src = r"
newtype int32 = x | -2147483648 <= x < 2147483648
method NewtypeOverflow(a: int32, b: int32) returns (c: int32)
{
  c := a + b;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn verifies_generic_datatype_mutual_decreases() {
        let src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Expr = Num(n: int) | Add(args: List<Expr>)

function Eval(e: Expr): int
  decreases e
{
  match e
  case Num(n) => n
  case Add(args) => EvalList(args)
}

function EvalList(es: List<Expr>): int
  decreases es
{
  match es
  case Nil => 0
  case Cons(h, t) => Eval(h) + EvalList(t)
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_datatype_member_discriminator() {
        let src = r"
datatype Res = Ok(v: int) | Err {
  predicate IsErr() { Err? }
  function GetOrZero(): int {
    if Err? then 0 else v
  }
}
method CheckRes()
{
  var r := Ok(7);
  assert !r.IsErr();
  assert r.GetOrZero() == 7;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_tuple_unpacking_and_map_items() {
        let src = r"
function MakePair(): (int, int) { (4, 5) }
method CheckTupleAndMap()
{
  var (a, b) := MakePair();
  assert a == 4 && b == 5;
  var m := map[4 := 5];
  assert (4, 5) in m.Items;
  var d :=
    var (x, y) := MakePair();
    x + y;
  assert d == 9;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_expr_let_such_that() {
        let src = r"
ghost function PickPositive(): int {
  var x :| 0 < x <= 5; x
}
method CheckPick()
{
  var y := PickPositive();
  assert 0 < y <= 5;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_nat_set_comprehension_and_term_map_values() {
        let src = r"
method CheckSetComp()
{
  var s: set<nat> := set n: nat | n in [-1, 2, 3];
  assert 2 in s && -1 !in s;
  var m := map[1 := 10, 2 := 20];
  assert (set x | x in m :: m[x]) == m.Values;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_mutual_datatype_seq_decreases() {
        let src = r"
datatype Tree = Leaf | Branch(kids: seq<Tree>)

ghost function TreeSize(t: Tree): int
{
  match t
  case Leaf => 1
  case Branch(kids) => 1 + KidsSize(kids)
}

ghost function KidsSize(ks: seq<Tree>): int
{
  if |ks| == 0 then 0 else TreeSize(ks[0]) + KidsSize(ks[1..])
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_uninhabited_subset_default_witness() {
        let src = r"
type Empty = x: int | false
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn rejects_non_exhaustive_match_expr() {
        let src = r"
function BadMatch(x: int): int {
  match x { case 0 => 1 }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn rejects_nondeterministic_if_case_failure() {
        let src = r"
method BadIfCase(x: int) returns (y: int)
  ensures y > 0
{
  if {
    case x >= 0 => y := 1;
    case x <= 0 => y := -1;
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn rejects_bodyless_trait_method_wf_violation() {
        let src = r"
trait BadTrait {
  method M(x: int)
    requires match x { case 0 => true }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn verifies_bitvector_ops_and_rejects_bad_bv0_cast() {
        let ok_src = r"
method BitvecOps(a: bv32, b: bv32) {
  var c := a + b;
  var d := (a & b) | (a ^ !b);
  var s1 := a << 2;
  var s2 := a >> 1;
  assert a <= a + 0;
  var i: int := (5 as bv32) as int;
  assert i == 5;
  var z: bv0 := 0 as bv0;
  assert z as int == 0;
  assert s1 == s1 && s2 == s2 && c == c && d == d;
}
";
        let (exit_ok, out_ok) = verify_src(ok_src, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

        let bad_src = r"
method BadBv0(x: int) returns (b: bv0) {
  b := x as bv0;
}
";
        let (exit_bad, out_bad) = verify_src(bad_src, &[]);
        assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");
    }

    #[test]
    fn verifies_multi_binder_set_comprehension() {
        let src = r"
class Holder {
  var Repr: set<object>
}
method MultiSetComp(s: set<Holder>, x: Holder, o: object)
  requires x in s && o in x.Repr
{
  var u := set obj, b | b in s && obj in b.Repr :: obj;
  assert o in u;
  assert forall y | y in u :: exists b :: b in s && y in b.Repr;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_twostate_predicate() {
        let src = r"
class Counter {
  var x: int
}
twostate predicate Increased(c: Counter)
  reads c
{
  c.x > old(c.x)
}
method Inc(c: Counter)
  modifies c
  ensures Increased(c)
{
  c.x := c.x + 1;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_codatatype_and_coinductive_predicate_wf() {
        let src = r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Up(n: int): Stream<int>
{
  Cons(n, Up(n + 1))
}

greatest predicate Pos(s: Stream<int>)
{
  s.head > 0 && Pos(s.tail)
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn enforces_function_reads_clause_wf() {
        let bad_src = r"
class Cell {
  var x: int
}
function BadRead(c: Cell): int {
  c.x
}
";
        let (exit_bad, out_bad) = verify_src(bad_src, &[]);
        assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");

        let ok_src = r"
class Cell {
  var x: int
}
function GoodRead(c: Cell): int
  reads c
{
  c.x
}
";
        let (exit_ok, out_ok) = verify_src(ok_src, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");
    }

    #[test]
    fn verifies_unnamed_multi_ctor_datatype_fields() {
        let src = r"
datatype Tree<T> = Leaf(T) | Node(Tree, Tree)
datatype AExp = V(string) | Plus(AExp, AExp)

ghost function Size<T>(t: Tree<T>): nat {
  match t
  case Leaf(_) => 1
  case Node(l, r) => 1 + Size(l) + Size(r)
}

ghost function Leaves(e: AExp): nat {
  match e
  case V(_) => 1
  case Plus(a, b) => Leaves(a) + Leaves(b)
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_static_predicate_called_from_instance_predicate() {
        let src = r"
class Node {
  var vals: seq<int>
  static ghost predicate NonEmpty(s: seq<int>) {
    |s| > 0
  }
  ghost predicate Valid()
    reads this
  {
    NonEmpty(vals)
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_while_case_loop_with_decreases() {
        let src = r"
method RunWhileCase(init: bool) {
  var g := init;
  while
    decreases g
  {
    case false =>
    case g => g := false;
  }
  assert !g;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_loop_decreases_with_inferred_local_types() {
        let src = r"
method Jug() {
  var x, y, z;
  while x > 0 && y > 0 && z > 0
    decreases x < y, z
  {
    if y > x {
      y := z;
      x := *;
      z := x - 1;
    } else {
      z := z - 1;
      x := *;
      y := x - 1;
    }
  }
}
";
        let (exit, out) = verify_src(src, &["--relax-definite-assignment"]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_return_new_object_allocation() {
        let src = r"
class Box {
  var x: int
  constructor Init(v: int)
    ensures x == v
  {
    x := v;
  }
}
method MakeBox(v: int) returns (b: Box)
  ensures b.x == v
{
  return new Box.Init(v);
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_datatype_structural_lt_and_container_ranks() {
        let src = r"
datatype Expr = Leaf(int) | Node(seq<Expr>)
datatype SetWrap = SW(set<SetWrap>)
datatype MSetWrap = MW(multiset<MSetWrap>)

lemma ChildLt(p: Expr, q: seq<Expr>, c: Expr)
  requires p == Node(q) && c in q
  ensures c < p
{}

lemma Ranks(a: SetWrap, b: MSetWrap)
  ensures a != SW({a})
  ensures b != MW(multiset{b})
{}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_bv_real_cast_and_datatype_instance_const() {
        let src = r"
datatype T = T(f: map<nat, nat>) {
  const Keys := f.Keys
}
newtype b7 = x | 0 <= x < 2000 as bv16 as real as int

lemma Check(v: b7)
  ensures 0 <= v < 2000
{}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn verifies_autocontracts_class_without_explicit_reads() {
        let src = r"
class {:autocontracts} Box {
  var x: int
  ghost predicate Valid() {
    x >= 0
  }
  constructor()
    ensures x == 0
  {
    x := 0;
  }
  method Inc()
    ensures x == old(x) + 1
  {
    x := x + 1;
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_set_emptiness_such_that_and_newtype_box_roundtrip() {
        let src = r"
newtype T1 = nat
method PickFromSets(s: set<int>, t: set<T1>)
  requires s != {} && t != {}
{
  var x: int :| x in s;
  var y: T1 :| y in t;
  assert x in s && y in t;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_map_identity_update_and_empty_multiset_equality() {
        let src = r"
datatype State = State(m: map<int, bool>)
lemma MapAndMultiset(s: State, a: multiset<int>, b: multiset<int>)
  requires 42 in s.m
  requires a == multiset(s.m.Keys) && |b| == 0
  requires s.m == map[] && |a| == 0
{
  var s' := s.(m := s.m[42 := s.m[42]]);
  assert s' == s;
  assert a == b;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn verifies_total_arrow_requires_and_fn_handle_trigger() {
        let src = r"
lemma {:axiom} ExtLaw(x: int, f: int -> int)
  requires forall y :: f.requires(y)
  ensures forall y :: f(y) + x == f(x) + y

ghost function Identity(z: int): int { z }

lemma TestHandle(v: int, w: int)
{
  ExtLaw(w, Identity);
  assert Identity(v) + w == Identity(w) + v;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn initializes_assumption_bool_variables_to_true() {
        let src = r"
method AssumptionVars(x: int) {
  ghost var {:assumption} a0: bool;
  ghost var {:assumption} a1: bool, a2: bool, {:assumption} a3: bool;
  assert a0 && a1 && a3;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_empty_decreases_self_recursion() {
        let src = r"
lemma NonTerm(f: int -> int) {
  NonTerm(f);
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn rejects_trait_override_with_wider_frames() {
        let mod_src = r"
trait T {
  method M()
}
class C extends T {
  method M()
    modifies this
}
";
        let (exit_m, out_m) = verify_src(mod_src, &[]);
        assert_eq!(exit_m, ExitValue::VerificationError, "mod out={out_m}");

        let reads_src = r"
trait T {
  ghost predicate P()
}
class C extends T {
  ghost predicate P()
    reads this
  { true }
}
";
        let (exit_r, out_r) = verify_src(reads_src, &[]);
        assert_eq!(exit_r, ExitValue::VerificationError, "reads out={out_r}");
    }

    #[test]
    fn verifies_mutual_rec_assume_unfolding() {
        let src = r"
ghost predicate R1(x: int, y: int) { x > 0 ==> R2(x - 1) }
ghost predicate R2(x: int) { exists y :: R1(x, y) }

lemma CheckAssumeFuel(x: int)
{
  assume R2(x);
  assert exists y :: R1(x, y);
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_datatype_member_default_this_decreases() {
        let src = r"
datatype Nat = Zero | Succ(prev: Nat) {
  function ToInt(): int {
    if Zero? then 0 else 1 + prev.ToInt()
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_datatype_method_explicit_decreases_on_updated_receiver() {
        let src = r"
datatype Step = Step(clock: nat) {
  method Run()
    decreases clock
  {
    if clock > 0 {
      this.(clock := clock - 1).Run();
    }
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_class_predicate_reads_repr_subset_decreases() {
        let src = r"
class Node {
  var next: Node?
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr &&
    (next != null ==>
      next in Repr &&
      next.Repr <= Repr &&
      this !in next.Repr &&
      next.Valid())
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_guarded_corecursion_with_explicit_decreases() {
        let src = r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Next(s: Stream<int>, P: int -> bool): nat

function Filter(s: Stream<int>, P: int -> bool): Stream<int>
  decreases Next(s, P)
{
  if P(s.head) then
    Cons(s.head, Filter(s.tail, P))
  else if Next(s.tail, P) < Next(s, P) then
    Filter(s.tail, P)
  else
    Cons(s.head, Filter(s.tail, P))
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_unequal_length_mutual_decreases_with_top_padding() {
        let src = r"
lemma M(x: nat)
  decreases x
{
  if x > 0 {
    MPrime(x - 1, 1);
  }
}

lemma MPrime(x: nat, k: nat)
  decreases x, k
{
  if k > 0 {
    MPrime(x, k - 1);
  } else if x > 0 {
    M(x - 1);
  }
}

ghost function EmptyReadsMutual(n: nat): int
  reads {}
{
  if n == 0 then 0 else EmptyReadsHelper(n, 1)
}

ghost function EmptyReadsHelper(n: nat, k: nat): int
  reads {}
{
  if k > 0 then EmptyReadsHelper(n, k - 1) else if n > 0 then EmptyReadsMutual(n - 1) else 0
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn rejects_arrow_typed_field_application_without_precondition() {
        let src = r"
class Ref<A(0)> {
  var val: A
}

method BadArrowField() {
  var r := new Ref<int --> bool>;
  assert r.val(0);
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    }

    #[test]
    fn verifies_and_enforces_stmtexpr_and_general_arrow_reads_in_fn() {
        let ok_src = r"
lemma HelperPos(x: int)
  requires x > 0
  ensures x + 1 > 1
{}

ghost function UseStmtExpr(x: int, f: int -> int): int
  requires x > 0
  ensures UseStmtExpr(x, f) > x - f(x) + 1 || true
{
  HelperPos(x);
  assert x + 1 > 1;
  f(x)
}
";
        let (exit_ok, out_ok) = verify_src(ok_src, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

        let bad_reads_src = r"
ghost function BadGeneralArrow(f: int ~> int, x: int): int {
  assert true;
  f(x)
}
";
        let (exit_bad_r, out_bad_r) = verify_src(bad_reads_src, &[]);
        assert_eq!(
            exit_bad_r,
            ExitValue::VerificationError,
            "bad reads out={out_bad_r}"
        );

        let bad_partial_src = r"
ghost function BadPartialArrow(f: int --> int, x: int): int {
  assert true;
  f(x)
}
";
        let (exit_bad_p, out_bad_p) = verify_src(bad_partial_src, &[]);
        assert_eq!(
            exit_bad_p,
            ExitValue::VerificationError,
            "bad partial out={out_bad_p}"
        );
    }

    #[test]
    fn verifies_trait_override_with_inherited_const_repr() {
        let src = r"
trait Spec<U> extends object {
  ghost const Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
}

class Impl<T> extends Spec<T> {
  constructor ()
    ensures Valid()
  {
    Repr := {this};
  }

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr
  }
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_generic_trait_tuple_field_read() {
        let src = r"
trait Tr<X(0)> extends object {
  var w: X
}

class Cl<Y(0)> extends Tr<(Y, Y)> {}

lemma ReadTraitTupleField(c: Cl<int>) {
  var x := c.w;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_and_bounds_checks_multidim_array2() {
        let src = r"
method FillRow(m: array2<int>)
  requires m.Length0 > 0 && m.Length1 > 1
  modifies m
{
  m[0, 0] := 10;
  m[0, 1] := 20;
  assert m[0, 0] == 10 && m[0, 1] == 20;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");

        let bad_oob = r"
method BadSecondDim(m: array2<int>)
  requires m.Length0 > 0
  modifies m
{
  m[0, 0] := 10;
}
";
        let (exit_bad, out_bad) = verify_src(bad_oob, &[]);
        assert_eq!(
            exit_bad,
            ExitValue::VerificationError,
            "bad oob out={out_bad}"
        );
    }

    #[test]
    fn verifies_and_rejects_assert_by_stmtexpr_in_fn() {
        let bad_src = r"
ghost predicate UnprovedProp(x: int)

ghost function UnprovedAssertBy(): (i: int)
  ensures UnprovedProp(i)
{
  assert UnprovedProp(12) by {}
  12
}
";
        let (exit_bad, out_bad) = verify_src(bad_src, &[]);
        assert_eq!(
            exit_bad,
            ExitValue::VerificationError,
            "bad assert-by out={out_bad}"
        );

        let ok_src = r"
ghost predicate ProvedProp(x: int)

lemma ProveIt()
  ensures ProvedProp(12)
{
  assume ProvedProp(12);
}

ghost function ProvedAssertBy(): (i: int)
  ensures ProvedProp(i)
{
  assert ProvedProp(12) by {
    ProveIt();
  }
  12
}
";
        let (exit_ok, out_ok) = verify_src(ok_src, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "ok assert-by out={out_ok}");
    }

    #[test]
    fn verifies_reveal_call_syntax_in_lemma_and_stmtexpr_and_rejects_unrevealed() {
        let ok_src = r"
ghost opaque function OpaqueId(i: int): int { i }

lemma TestRevealInLemma() {
  assert 1 == OpaqueId(1) by { reveal OpaqueId(); }
  assert 1 == OpaqueId(1);
}

ghost function TestRevealInFn(): (r: int)
  ensures r == 37
{
  var x := OpaqueId(37);
  assert x == 37 by { reveal OpaqueId(); }
  x
}
";
        let (exit_ok, out_ok) = verify_src(ok_src, &[]);
        assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

        let bad_src = r"
ghost opaque function HiddenFn(i: int): int { i }

lemma MissingReveal() {
  assert 1 == HiddenFn(1);
}
";
        let (exit_bad, out_bad) = verify_src(bad_src, &[]);
        assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");
    }

    #[test]
    fn verifies_parallel_array_swap_and_rejects_duplicate_lhs_distinct_rhs() {
        let swap_src = r"
method Swap(a: array<int>, i: nat, j: nat)
  requires i < a.Length && j < a.Length
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
{
  a[i], a[j] := a[j], a[i];
}
";
        let (exit_swap, out_swap) = verify_src(swap_src, &[]);
        assert_eq!(exit_swap, ExitValue::Success, "swap out={out_swap}");

        let dup_local_src = r"
method DupLocal(t0: int, t1: int) {
  var a: int := 0;
  a, a := t0, t1;
}
";
        let (exit_dl, out_dl) = verify_src(dup_local_src, &[]);
        assert_eq!(
            exit_dl,
            ExitValue::VerificationError,
            "dup local out={out_dl}"
        );

        let dup_arr_src = r"
method DupArr(a: array<int>, i: nat, j: nat)
  requires i < a.Length && j < a.Length
  modifies a
{
  a[i], a[j] := 1, 2;
}
";
        let (exit_arr, out_arr) = verify_src(dup_arr_src, &[]);
        assert_eq!(
            exit_arr,
            ExitValue::VerificationError,
            "dup arr out={out_arr}"
        );
    }

    #[test]
    fn preserves_generic_codatatype_destructor_type_constraint() {
        let src = r"
codatatype CoList<T> = CoNil | CoCons(hd: T, tl: CoList<T>)

ghost function StepFlatten(m: CoList<CoList<int>>): CoList<int> {
  match m
  case CoNil => CoNil
  case CoCons(s, n) =>
    match s
    case CoNil => StepFlatten(n)
    case CoCons(x, xs) => CoCons(x, StepFlatten(n))
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn verifies_trait_function_dynamic_dispatch_via_dtype() {
        let src = r"
trait BaseT {
  ghost function F(): nat
}

class SubC extends BaseT {
  constructor () {}
  ghost function F(): nat { 42 }
}

method TestDynamicDispatch() {
  var c := new SubC();
  assert c.F() == 42;
  var g: BaseT := c;
  assert g.F() == 42;
}
";
        let (exit, out) = verify_src(src, &[]);
        assert_eq!(exit, ExitValue::Success, "out={out}");
    }

    #[test]
    fn format_preserves_comments_verbatim_strings_and_is_idempotent() {
        let messy = r#"
method   Test(x: int) returns (y: int)
requires x > 0
ensures y >= x
{
  /* outer /* nested { } */ comment */
  var s := @"multi
  { line }
    verbatim ""quote""";
  var c := '{';
    if x > 1 {
  y := x + 1; // trailing } comment
    } else {
        y := x;
  }
}
"#;
        let once = format_dafny_source(messy);
        let twice = format_dafny_source(&once);
        assert_eq!(once, twice, "formatter must be idempotent:\n{once}");
        assert!(once.contains("  requires x > 0\n  ensures y >= x\n"));
        assert!(once.contains("    verbatim \"\"quote\"\"\""));
        assert!(once.contains("  /* outer /* nested { } */ comment */"));
        assert!(once.contains("  } else {\n    y := x;\n  }"));

        let dir = std::env::temp_dir().join(format!("bayleaf_fmt_test_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let file = dir.join("sample.dfy");
        fs::write(&file, messy).expect("write messy");
        let file_s = file.to_string_lossy().into_owned();

        // --check on unformatted file exits with DafnyError (2).
        let opts_check_bad =
            parse_cli_args(["format", "--check", &file_s]).expect("parse format check");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts_check_bad, None, &mut out),
            ExitValue::DafnyError
        );

        // --print writes formatted output without modifying disk file.
        let opts_print = parse_cli_args(["format", "--print", &file_s]).expect("parse print");
        let mut print_out = Vec::new();
        assert_eq!(
            run_with_options(&opts_print, None, &mut print_out),
            ExitValue::Success
        );
        assert_eq!(String::from_utf8_lossy(&print_out), once);
        assert_eq!(fs::read_to_string(&file).expect("read"), messy);

        // In-place format updates disk file; subsequent --check passes with Success (0).
        let opts_inplace = parse_cli_args(["format", &file_s]).expect("parse inplace");
        let mut empty_out = Vec::new();
        assert_eq!(
            run_with_options(&opts_inplace, None, &mut empty_out),
            ExitValue::Success
        );
        assert_eq!(fs::read_to_string(&file).expect("read formatted"), once);
        assert_eq!(
            run_with_options(&opts_check_bad, None, &mut empty_out),
            ExitValue::Success
        );

        // Invalid syntax fails safely without modifying the file.
        let broken = "method Broken( { {";
        fs::write(&file, broken).expect("write broken");
        assert_eq!(
            run_with_options(&opts_inplace, None, &mut empty_out),
            ExitValue::DafnyError
        );
        assert_eq!(fs::read_to_string(&file).expect("preserved"), broken);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_reports_assumptions_axioms_and_excludes_trait_stubs() {
        let src = r"
trait Printable {
  method Render() returns (s: string)
    ensures |s| >= 0
}

method {:axiom} TrustedAxiom(x: int)
  ensures x == x

method {:extern} ExternalCall(x: int)
  ensures x > 0

method {:verify false} UncheckedMethod() {
  assume false;
}

method DivergingLoop(n: int)
  decreases *
{
  var x: int :| assume x > 0;
  while true
    decreases *
  {
    break;
  }
}

lemma BodylessLemma(x: int)
  ensures x == x

method FreeEnsure(x: int) returns (y: int)
  free ensures y == x
{
  y := x;
}
";
        let opts = parse_cli_args(["audit", "--stdin"]).expect("parse audit");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success
        );
        let txt = String::from_utf8_lossy(&out);
        assert!(txt.contains("[Axiom] TrustedAxiom"), "txt={txt}");
        assert!(txt.contains("[Extern] ExternalCall"), "txt={txt}");
        assert!(txt.contains("[Unverified] UncheckedMethod"), "txt={txt}");
        assert!(
            txt.contains("[AssumeStatement] UncheckedMethod"),
            "txt={txt}"
        );
        assert!(txt.contains("[NonTermination] DivergingLoop"), "txt={txt}");
        assert!(txt.contains("[AssumeStatement] DivergingLoop"), "txt={txt}");
        assert!(
            txt.contains("[BodylessWithPostcondition] BodylessLemma"),
            "txt={txt}"
        );
        assert!(txt.contains("[FreeClause] FreeEnsure"), "txt={txt}");
        assert!(
            !txt.contains("Printable.Render"),
            "trait abstract stub must not be flagged: {txt}"
        );

        let md_opts = parse_cli_args(["audit", "--report-format:markdown", "--stdin"])
            .expect("parse md audit");
        let mut md_out = Vec::new();
        assert_eq!(
            run_with_options(&md_opts, Some(src.to_owned()), &mut md_out),
            ExitValue::Success
        );
        let md = String::from_utf8_lossy(&md_out);
        assert!(md.contains("# Dafny Audit Report"));
        assert!(md.contains("| Location | Symbol | Issue | Description | Mitigation |"));

        let html_file =
            std::env::temp_dir().join(format!("bayleaf_audit_{}.html", std::process::id()));
        let html_arg = html_file.to_string_lossy().into_owned();
        let html_opts = parse_cli_args([
            "audit",
            "/reportFormat:html",
            &format!("/reportFile:{html_arg}"),
            "--stdin",
        ])
        .expect("parse html audit");
        let mut html_out = Vec::new();
        assert_eq!(
            run_with_options(&html_opts, Some(src.to_owned()), &mut html_out),
            ExitValue::Success
        );
        let html = fs::read_to_string(&html_file).expect("read html audit");
        assert!(html.contains("<table>"));
        assert!(html.contains("TrustedAxiom"));
        let _ = fs::remove_file(&html_file);
    }

    #[test]
    fn measure_complexity_and_legacy_flags_work_end_to_end() {
        let valid = r"
lemma Simple(x: int)
  ensures x + 1 > x
{}
";
        let opts = parse_cli_args(["measure-complexity", "--iterations:3", "--stdin"])
            .expect("parse complexity");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(valid.to_owned()), &mut out),
            ExitValue::Success
        );
        let report = String::from_utf8_lossy(&out);
        assert!(report.contains("Complexity report (3 iterations):"));
        assert!(report.contains("passed 3/3"));

        let rlimit_opts = parse_cli_args([
            "measure-complexity",
            "--iterations:1",
            "--max-resource-count:1",
            "--stdin",
        ])
        .expect("parse rlimit complexity");
        let mut rl_out = Vec::new();
        assert_eq!(
            run_with_options(&rlimit_opts, Some(valid.to_owned()), &mut rl_out),
            ExitValue::VerificationError
        );
        assert!(
            String::from_utf8_lossy(&rl_out).contains("exceeded --max-resource-count"),
            "out={}",
            String::from_utf8_lossy(&rl_out)
        );

        let invalid = r"
lemma Bad(x: int)
  ensures x > 0
{}
";
        let (no_verify_exit, no_verify_out) =
            verify_src(invalid, &["/dafnyVerify:0", "/randomSeed:7"]);
        assert_eq!(no_verify_exit, ExitValue::Success);
        assert!(no_verify_out.contains("0 verified, 0 errors"));
    }

    #[test]
    fn fuzz_smoke_pipeline_500_cases() {
        const SEEDS: [&str; 6] = [
            "method M(x: int) returns (y: int) requires x >= 0 ensures y > x { y := x + 1; }",
            "datatype List<T> = Nil | Cons(head: T, tail: List<T>)",
            "function F(s: seq<int>): nat decreases |s| { if |s| == 0 then 0 else 1 + F(s[1..]) }",
            "class Box { var v: int constructor(x: int) { v := x; } }",
            "lemma L(m: map<int, int>) requires 1 in m ensures m[1] == m[1] {}",
            "module Mod { export provides A type A = x: int | x >= 0 }",
        ];
        const TOKENS: [&str; 12] = [
            "method ",
            "lemma ",
            "requires ",
            "ensures ",
            "{ ",
            "} ",
            "( ",
            ") ",
            "int ",
            "=> ",
            "\"str\" ",
            "/* c */ ",
        ];
        let mut rng: u64 = 0x5EED_CAFE_1234_5678;
        let opts = DafnyOptions::default();

        for case_idx in 0..500_usize {
            rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let src = if case_idx % 2 == 0 {
                let mut base = SEEDS[case_idx % SEEDS.len()].as_bytes().to_vec();
                if !base.is_empty() {
                    let pos =
                        usize::try_from(rng % u64::try_from(base.len()).unwrap_or(1)).unwrap_or(0);
                    let kind = rng % 4;
                    if kind == 0 {
                        base.remove(pos);
                    } else if kind == 1 {
                        base[pos] = b' ';
                    } else if kind == 2 && pos < base.len() {
                        base.insert(pos, b';');
                    }
                }
                String::from_utf8_lossy(&base).into_owned()
            } else {
                let mut soup = String::new();
                let count = usize::try_from((rng >> 8) % 18 + 1).unwrap_or(4);
                for _ in 0..count {
                    rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                    let tidx =
                        usize::try_from((rng >> 16) % u64::try_from(TOKENS.len()).unwrap_or(1))
                            .unwrap_or(0);
                    soup.push_str(TOKENS[tidx]);
                }
                soup
            };

            let mut sources = SourceMap::new();
            let file_id = sources.add_file("fuzz_smoke.dfy", true, src.clone());
            let (tokens, lex_diags) = bayleaf_syntax::lex(file_id, &src, opts.unicode_char);
            let (program, parse_diags) = bayleaf_syntax::parse(file_id, &tokens, &opts);
            let once = format_dafny_source(&src);
            let twice = format_dafny_source(&once);
            assert_eq!(
                once, twice,
                "formatter idempotence failed on case {case_idx}"
            );

            if lex_diags.is_empty() && parse_diags.is_empty() {
                let unit = bayleaf_syntax::LoadedUnit {
                    file_id,
                    path: PathBuf::from("fuzz_smoke.dfy"),
                    is_root: true,
                    is_library: false,
                    program,
                };
                if let Ok(resolved) = resolve_units(&[unit], &opts)
                    && let Ok(rewritten) = rewrite_program(&resolved, &opts)
                {
                    let boogie = translate_to_boogie(&rewritten, &opts);
                    let _ = generate_vcs(&boogie, &opts, &sources);
                }
            }
        }
    }

    #[test]
    fn codegen_translate_emits_all_six_targets() {
        let src = r#"
datatype Option<T> = None | Some(value: T)

function Double(x: int): int {
  x * 2
}

method Main() {
  var o := Some(Double(21));
  print "val=", o, "\n";
}
"#;
        let dir = std::env::temp_dir().join(format!("bayleaf_cg_tr_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let in_file = dir.join("prog.dfy");
        fs::write(&in_file, src).expect("write prog.dfy");
        let in_s = in_file.to_string_lossy().into_owned();

        for (target, ext, marker) in [
            ("rs", "rs", "fn Double"),
            ("js", "js", "function Double"),
            ("py", "py", "def Double"),
            ("go", "go", "func Double"),
            ("cs", "cs", "BigInteger Double"),
            ("java", "java", "public static BigInteger Double"),
        ] {
            let out_file = dir.join(format!("out_{target}.{ext}"));
            let out_s = out_file.to_string_lossy().into_owned();
            let opts = parse_cli_args(["translate", target, "--no-verify", "-o", &out_s, &in_s])
                .expect("parse translate");
            let mut out = Vec::new();
            assert_eq!(
                run_with_options(&opts, None, &mut out),
                ExitValue::Success,
                "translate {target} failed: {}",
                String::from_utf8_lossy(&out)
            );
            let code = fs::read_to_string(&out_file).expect("read translated code");
            assert!(
                code.contains(marker),
                "target {target} missing '{marker}' in:\n{code}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn codegen_run_executes_identically_on_rs_js_py_java() {
        let src = r#"
function Fib(n: nat): nat
  decreases n
{
  if n < 2 then n else Fib(n - 1) + Fib(n - 2)
}

function FastSum(n: nat): nat
  ensures FastSum(n) == n * (n + 1) / 2
{
  n * (n + 1) / 2
} by method {
  var acc := 0;
  var i := 1;
  while i <= n {
    acc := acc + i;
    i := i + 1;
  }
  return acc;
}

class Counter {
  var count: int
  method Inc(delta: int)
    modifies this
  {
    count := count + delta;
  }
}

method Main() {
  print "Hello, Dafny! ", true, " ", -7 / 3, " ", -7 % 3, "\n";
  print "Fib(7)=", Fib(7), " Sum(5)=", FastSum(5), "\n";
  var c := new Counter;
  c.Inc(10);
  c.Inc(5);
  print "Counter=", c.count, "\n";
  var arr := new int[3](_ => 4);
  arr[1] := 9;
  print "Arr=", arr[0], ",", arr[1], ",", arr.Length, "\n";
}
"#;
        let expected = "Hello, Dafny! true -3 2\nFib(7)=13 Sum(5)=15\nCounter=15\nArr=4,9,3\n";

        for target in ["rs", "js", "py", "java"] {
            let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
                .expect("parse run");
            let mut out = Vec::new();
            let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
            let out_s = String::from_utf8_lossy(&out);
            assert_eq!(exit, ExitValue::Success, "target={target}, out={out_s}");
            assert_eq!(out_s, expected, "target={target}");
        }

        // Datatype + match + collections parity across rs, js, py
        let dt_src = r#"
datatype Boxed<T> = Empty | Full(val: T)

method Main() {
  var x := Full(42);
  var y: int := match x case Empty => 0 case Full(v) => v + 1;
  var s := [10, 20, 30];
  var t := {1, 2, 2};
  var m := map[7 := 77];
  print y, " ", x.Full?, " ", x.val, " ", |s|, " ", s[1], " ", |t|, " ", m[7], "\n";
}
"#;
        for target in ["rs", "js", "py"] {
            let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
                .expect("parse dt run");
            let mut out = Vec::new();
            let exit = run_with_options(&opts, Some(dt_src.to_owned()), &mut out);
            let out_s = String::from_utf8_lossy(&out);
            assert_eq!(exit, ExitValue::Success, "target={target}, out={out_s}");
            assert_eq!(out_s, "43 true 42 3 20 2 77\n", "target={target}");
        }
    }

    #[test]
    fn codegen_expect_failure_and_verify_gate() {
        let expect_src = r#"
method Main() {
  expect 1 + 1 == 3, "math broke";
}
"#;
        for target in ["rs", "js"] {
            let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
                .expect("parse expect");
            let mut out = Vec::new();
            let exit = run_with_options(&opts, Some(expect_src.to_owned()), &mut out);
            let out_s = String::from_utf8_lossy(&out);
            assert_eq!(exit, ExitValue::DafnyError, "target={target}, out={out_s}");
            assert!(out_s.contains("math broke"), "target={target}, out={out_s}");
        }

        let bad_verify_src = r#"
method Main()
  ensures false
{
  print "should not run\n";
}
"#;
        let opts_verify =
            parse_cli_args(["run", "--no-cache", "--target", "rs", "--stdin"]).expect("parse");
        let mut v_out = Vec::new();
        assert_eq!(
            run_with_options(&opts_verify, Some(bad_verify_src.to_owned()), &mut v_out),
            ExitValue::VerificationError
        );
        assert!(
            !String::from_utf8_lossy(&v_out).contains("should not run"),
            "must abort before execution on verification failure"
        );
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn codegen_build_and_test_command() {
        let prog_src = r#"
method Main() {
  print "Built OK!\n";
}
"#;
        let dir = std::env::temp_dir().join(format!("bayleaf_cg_bin_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let dfy_path = dir.join("hello.dfy");
        let bin_path = dir.join("hello_bin");
        fs::write(&dfy_path, prog_src).expect("write hello.dfy");

        let opts_build = parse_cli_args([
            "build",
            "--no-verify",
            "-t",
            "rs",
            "-o",
            &bin_path.to_string_lossy(),
            &dfy_path.to_string_lossy(),
        ])
        .expect("parse build");
        let mut build_out = Vec::new();
        assert_eq!(
            run_with_options(&opts_build, None, &mut build_out),
            ExitValue::Success,
            "build out={}",
            String::from_utf8_lossy(&build_out)
        );
        let run_out = std::process::Command::new(&bin_path)
            .output()
            .expect("exec built binary");
        assert!(run_out.status.success());
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "Built OK!\n");
        let _ = fs::remove_dir_all(&dir);

        let test_src = r#"
method {:test} PassingTest() {
  expect 2 + 2 == 4;
}

method {:test} FailingTest() {
  expect 2 + 2 == 5, "bad sum";
}
"#;
        for target in ["rs", "js"] {
            let pass_only = parse_cli_args([
                "test",
                "--no-verify",
                "-t",
                target,
                "--filter-symbol",
                "Passing",
                "--stdin",
            ])
            .expect("parse filtered test");
            let mut pass_out = Vec::new();
            assert_eq!(
                run_with_options(&pass_only, Some(test_src.to_owned()), &mut pass_out),
                ExitValue::Success,
                "target={target}, out={}",
                String::from_utf8_lossy(&pass_out)
            );
            let ps = String::from_utf8_lossy(&pass_out);
            assert!(ps.contains("PASS PassingTest"), "out={ps}");
            assert!(ps.contains("1 passed, 0 failed"), "out={ps}");

            let all_tests = parse_cli_args(["test", "--no-verify", "-t", target, "--stdin"])
                .expect("parse all tests");
            let mut fail_out = Vec::new();
            assert_eq!(
                run_with_options(&all_tests, Some(test_src.to_owned()), &mut fail_out),
                ExitValue::DafnyError
            );
            let fs_out = String::from_utf8_lossy(&fail_out);
            assert!(fs_out.contains("FAIL FailingTest"), "out={fs_out}");
            assert!(fs_out.contains("1 passed, 1 failed"), "out={fs_out}");
        }
    }

    #[test]
    fn experimental_doc_generates_markdown_and_html() {
        let src = r"
/// A pair of values.
datatype Pair<A, B> = Pair(first: A, second: B)

/// Increment an integer by one.
function Inc(x: int): int
  ensures Inc(x) == x + 1
{
  x + 1
}
";
        let md_opts = parse_cli_args(["doc", "--stdin"]).expect("parse doc md");
        let mut md_out = Vec::new();
        assert_eq!(
            run_with_options(&md_opts, Some(src.to_owned()), &mut md_out),
            ExitValue::Success
        );
        let md = String::from_utf8_lossy(&md_out);
        assert!(md.contains("Increment an integer by one."), "md={md}");
        assert!(md.contains("**Pair**"), "md={md}");
        assert!(md.contains("`Inc`"), "md={md}");

        let html_opts =
            parse_cli_args(["doc", "--report-format:html", "--stdin"]).expect("parse doc html");
        let mut html_out = Vec::new();
        assert_eq!(
            run_with_options(&html_opts, Some(src.to_owned()), &mut html_out),
            ExitValue::Success
        );
        let html = String::from_utf8_lossy(&html_out);
        assert!(html.contains("<!DOCTYPE html>"), "html={html}");
        assert!(html.contains("Inc"), "html={html}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn experimental_generate_tests_emits_parseable_dafny_tests() {
        let src = r"
function Add(a: int, b: int): int { a + b }
method Echo(s: string) returns (out: string) { out := s; }
";
        let opts = parse_cli_args(["generate-tests", "--stdin"]).expect("parse gen-tests");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success
        );
        let gen_s = String::from_utf8_lossy(&out).into_owned();
        assert!(gen_s.contains("method {:test}"), "gen={gen_s}");
        assert!(gen_s.contains("Add("), "gen={gen_s}");
        assert!(gen_s.contains("Echo("), "gen={gen_s}");

        let mut sources = SourceMap::new();
        let fid = sources.add_file("gen.dfy", true, gen_s.clone());
        let (toks, lex_d) = bayleaf_syntax::lex(fid, &gen_s, true);
        let (_, parse_d) = bayleaf_syntax::parse(fid, &toks, &DafnyOptions::default());
        assert!(lex_d.is_empty(), "lex={lex_d:?}");
        assert!(parse_d.is_empty(), "parse={parse_d:?}");
    }

    #[test]
    fn experimental_find_dead_code_detects_unreachable_and_vacuous() {
        let src = r"
method Unreachable(x: int) returns (y: int) {
  y := x;
  return;
  y := x + 1;
}

method DeadBranch(x: int) {
  if false {
    print x;
  }
}

method Vacuous(x: int)
  requires x > 0 && x < 0
{
}
";
        let opts =
            parse_cli_args(["find-dead-code", "--no-cache", "--stdin"]).expect("parse dead code");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success
        );
        let s = String::from_utf8_lossy(&out);
        assert!(s.contains("Unreachable statement"), "out={s}");
        assert!(s.contains("Unreachable then-branch"), "out={s}");
        assert!(
            s.contains("Precondition of `Vacuous` is unsatisfiable"),
            "out={s}"
        );
        assert!(
            s.contains("Dead code analysis complete: 3 finding(s)."),
            "out={s}"
        );
    }

    #[test]
    fn experimental_merge_coverage_reports_merges_csvs() {
        let dir = std::env::temp_dir().join(format!("bayleaf_cov_merge_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let f1 = dir.join("c1.csv");
        let f2 = dir.join("c2.csv");
        let out_file = dir.join("merged.csv");
        fs::write(&f1, "Location,Hits\nfoo.dfy:10,2\nfoo.dfy:20,0\n").expect("write c1");
        fs::write(&f2, "Location,Hits\nfoo.dfy:10,3\nfoo.dfy:30,1\n").expect("write c2");

        let opts = parse_cli_args([
            "merge-coverage-reports",
            "-o",
            &out_file.to_string_lossy(),
            &f1.to_string_lossy(),
            &f2.to_string_lossy(),
        ])
        .expect("parse merge");
        let mut out = Vec::new();
        assert_eq!(run_with_options(&opts, None, &mut out), ExitValue::Success);
        let merged = fs::read_to_string(&out_file).expect("read merged");
        assert!(merged.contains("Location,Hits"), "merged={merged}");
        assert!(merged.contains("foo.dfy:10,5"), "merged={merged}");
        assert!(merged.contains("foo.dfy:20,0"), "merged={merged}");
        assert!(merged.contains("foo.dfy:30,1"), "merged={merged}");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn track1_callable_datatype_field_and_seqgen_dedup() {
        let src = r"
type FnAlias<T> = T -> int
datatype BoxFn<T> = BoxFn(apply: FnAlias<T>) {
  function Call(x: T): int { apply(x) }
}
datatype Opt<T> = None | Some(val: T)
function FilterSome<T>(xs: seq<Opt<T>>): seq<T> {
  if |xs| == 0 then [] else (if xs[0].Some? then [xs[0].val] else []) + FilterSome(xs[1..])
}
datatype In = In(keep: bool, n: int)
datatype Out = Out(n: int)
function Pick(items: seq<In>): seq<Out> {
  FilterSome(seq(|items|, i requires 0 <= i < |items| => if items[i].keep then Some(Out(items[i].n)) else None))
}
";
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out)
        );
    }

    #[test]
    fn track1_multiset_append_comm_and_monotonic_loop_counter() {
        let src = r"
lemma PermConcat(xs: seq<int>, ys: seq<int>)
  ensures multiset(xs + ys) == multiset(ys + xs)
{}
method CountPos(n: nat) returns (res: int)
  ensures res >= 0
{
  var count := 0;
  var i := 0;
  while i < n
    invariant i <= n
  {
    if i % 2 == 0 {
      count := count + 1;
    }
    i := i + 1;
  }
  return count;
}
";
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out)
        );
    }

    #[test]
    fn track1_ground_cancall_in_let_exists_and_utf16_surrogates() {
        let src_exists = r"
function Indices(n: nat): seq<int>
  ensures |Indices(n)| == n
  ensures forall k :: 0 <= k < n <==> k in Indices(n)
{
  if n == 0 then [] else Indices(n - 1) + [n - 1]
}
function HasOne(): bool {
  var xs := [7, 7];
  exists k :: k in Indices(|xs|) && k == 1
}
lemma CheckHasOne()
  ensures HasOne()
{
  assert 1 in Indices(2);
}
";
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src_exists.to_owned()), &mut out),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out)
        );

        let src_utf16 = r#"
lemma EmojiUnits()
  ensures |"\uD83D\uDE00"| == 2
  ensures ("\uD83D\uDE00"[0] as int) == 55357
  ensures ('\uDE00' as int) == 56832
{}
"#;
        let opts_u16 = parse_cli_args([
            "verify",
            "--no-cache",
            "--unicode-char:false",
            "--allow-deprecation",
            "--stdin",
        ])
        .expect("parse utf16");
        let mut out_u16 = Vec::new();
        assert_eq!(
            run_with_options(&opts_u16, Some(src_utf16.to_owned()), &mut out_u16),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out_u16)
        );
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn track1_sort_by_multitrigger_over_apply_wrapper() {
        let src = r"
function {:axiom} SortBy<T(==,!new)>(s: seq<T>, cmp: (T, T) -> int): seq<T>
  requires forall a: T, b: T :: cmp(a, b) <= 0 || cmp(b, a) <= 0
  requires forall a: T, b: T, c: T :: cmp(a, b) <= 0 && cmp(b, c) <= 0 ==> cmp(a, c) <= 0
  ensures |SortBy(s, cmp)| == |s|
  ensures forall i: int, j: int :: 0 <= i <= j < |SortBy(s, cmp)| ==> cmp(SortBy(s, cmp)[i], SortBy(s, cmp)[j]) <= 0

datatype Item = Item(k: int)

method SortItems(input: seq<Item>) returns (res: seq<Item>)
  ensures |res| == |input|
  ensures forall i: nat :: i + 1 < |res| ==> res[i].k <= res[i + 1].k
{
  res := SortBy(input, (a: Item, b: Item) => a.k - b.k);
}
";
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out)
        );
    }

    #[test]
    fn track2_export_refinement_and_reads_visibility() {
        let src_ok = r"
abstract module A {
  export Spec provides f, T
  export Body reveals f, T
  type T
  ghost function f(): T
}
module A2 refines A {
  export Spec ... reveals T
  export Body ... extends Spec
  type T = int
  ghost function f(): T { 0 }
}
module Client {
  import X = A2`Spec
  ghost function Use(): int { X.f() + 1 }
}
";
        let opts = parse_cli_args(["resolve", "--no-cache", "--stdin"]).expect("parse");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src_ok.to_owned()), &mut out),
            ExitValue::Success,
            "out={}",
            String::from_utf8_lossy(&out)
        );

        let src_err = r"
module FarAway {
  export provides T reveals U
  type T(==) = object
  type U = T
}
module Client {
  import FarAway
  function F(t: FarAway.U): int
    reads t
}
";
        let mut out_err = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src_err.to_owned()), &mut out_err),
            ExitValue::DafnyError,
            "out={}",
            String::from_utf8_lossy(&out_err)
        );
    }

    #[test]
    fn track2_refinement_modifications_and_variance_and_overrides() {
        let opts = parse_cli_args(["resolve", "--no-cache", "--stdin"]).expect("parse");
        let assert_err = |src: &str, label: &str| {
            let mut out = Vec::new();
            assert_eq!(
                run_with_options(&opts, Some(src.to_owned()), &mut out),
                ExitValue::DafnyError,
                "{label}: out={}",
                String::from_utf8_lossy(&out)
            );
        };

        assert_err(
            r"
abstract module R1 {
  class C {
    var f: int
    method M(y: int) returns (r: int) modifies this { var t := y; }
  }
}
module R2 refines R1 {
  class C ... {
    method M ... { ...; t := 1; r := 2; f := 3; }
  }
}
",
            "refinement modification check",
        );

        assert_err(
            r"
trait Trait<Y> { }
datatype Bad<+X> extends Trait<X> = Value
",
            "trait variance extends check",
        );

        assert_err(
            r"
class Cell {}
trait Tr { function F(): Cell }
class Cl extends Tr { function F(): Cell? { null } }
",
            "override return widening",
        );

        assert_err(
            r"
module M { datatype D = D(int) }
abstract module A { import X: M }
abstract module B { import X: M }
abstract module C {
  import A
  import B
  method Test() {
    var a: A.X.D := A.X.D(0);
    var b: B.X.D := a;
  }
}
",
            "isolated abstract imports",
        );

        assert_err(
            r"
method M() {
  assert [] == [[]];
}
",
            "underspecified empty collection equality",
        );

        assert_err(
            r"
datatype D = D(o: object)
class C {}
method M(d: D) {
  match d
  case D(c: C) =>
}
",
            "pattern downcast in legacy resolver",
        );
    }

    fn assert_verify_ok(extra_args: &[&str], src: &str, label: &str) {
        let mut args = vec!["verify", "--no-cache"];
        args.extend_from_slice(extra_args);
        args.push("--stdin");
        let opts = parse_cli_args(args).expect("parse verify args");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::Success,
            "{label}: out={}",
            String::from_utf8_lossy(&out)
        );
    }

    fn assert_verify_err(extra_args: &[&str], src: &str, label: &str) {
        let mut args = vec!["verify", "--no-cache"];
        args.extend_from_slice(extra_args);
        args.push("--stdin");
        let opts = parse_cli_args(args).expect("parse verify args");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::VerificationError,
            "{label}: out={}",
            String::from_utf8_lossy(&out)
        );
    }

    #[test]
    fn wave1_smt_regressions_calls_and_ordinals() {
        assert_verify_ok(
            &[],
            r"
class C {
  static function S(x: int): int requires x >= 0 { x }
  method M(x: int) returns (y: int) requires x >= 0 ensures y == x { y := S(x); }
}
",
            "static function #canCall",
        );

        assert_verify_ok(
            &[],
            r"
method Select<T>(s: seq<T>) returns (r: seq<T>) ensures r == s { r := s; }
method Test<T>(s1: seq<T>, s2: seq<T>) {
  var r1, r2: seq<T>;
  r1 := Select(s1);
  r2 := Select(s2);
  assert r1 == s1 && r2 == s2;
}
",
            "multi-var method output inference",
        );

        assert_verify_ok(
            &[],
            r"
datatype Opt<T> = None | Some(v: T)
function Return<T>(x: T): Opt<T> { Some(x) }
function Apply<A, B>(x: A, f: A -> B): B { f(x) }
lemma Test(x: int) {
  assert Apply(x, Return) == Some(x);
}
",
            "first-class function value without 0-arg canCall",
        );

        assert_verify_ok(
            &[],
            r"
lemma Test(o: ORDINAL) {
  if o.IsLimit {
    assert o.Offset == 0;
    assert !o.IsNat || o == 0;
  }
}
",
            "ORDINAL IsLimit IsNat Offset",
        );

        assert_verify_ok(
            &[],
            r"
function Sum(n: nat): int {
  if n == 0 then 0 else ((x: int) => x + Sum(n - 1))(1)
}
lemma Test() {
  assert Sum(2) == 2;
}
",
            "recursive function with lambda $ly capture",
        );
    }

    #[test]
    fn wave1_smt_regressions_defaults_and_bind() {
        assert_verify_ok(
            &[],
            r"
datatype Cell = Cell(x: int := 3)
abstract module A {
  function Def(): int
  method Foo(x: int := Def()) returns (r: int) ensures r == x { r := x; }
}
module B refines A {
  function Def(): int { 9 }
}
function FnDef(a: int, b: int := a + 1): int { b }
method Main() {
  var c := Cell();
  var r := B.Foo();
  assert c.x == 3 && r == 9 && FnDef(5) == 6;
}
",
            "default parameters and refined module defaults",
        );

        assert_verify_ok(
            &[],
            r"
ghost function F(x: int): int {
  assert true by {
    var y: int;
    if z :| 0 <= z < 2 {
      assert z >= 0;
    }
    if
    case b: bool :| true =>
      assert true || b;
  }
  x
}
lemma G() {
  if z :| 0 <= z < 2 {
    assert z < 2;
  }
}
",
            "StmtExpr uninit var and guard_vars",
        );

        assert_verify_ok(
            &[],
            r#"
datatype Result<T> = Success(value: T) | Failure(err: string)
{
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): Result<U> requires Failure? { Failure(err) }
  function Extract(): T requires Success? { value }
}
class Box<T> {
  const s: seq<T>
  constructor(s: seq<T>) { this.s := s; }
  method Read() returns (r: Result<seq<T>>)
    ensures r.Success? ==> |r.value| >= 1
  {
    if |s| >= 1 { return Success(s); }
    return Failure("empty");
  }
}
method Use() returns (r: Result<int>) {
  var b := new Box([10, 20]);
  var nums: seq<int> :- b.Read();
  return Success(nums[0]);
}
"#,
            "bind-or-return with class instance const",
        );
    }

    #[test]
    fn wave1_smt_regressions_traits_bv_and_rank() {
        assert_verify_ok(
            &[],
            r"
datatype Wrap = Wrap(base: int) {
  function Add(x: int): int { base + x }
}
lemma Test(w: Wrap) {
  var f: int -> int := w.Add;
  assert f(2) == w.base + 2;
}
",
            "datatype member function value",
        );

        assert_verify_ok(
            &["--type-system-refresh:true", "--general-traits=datatype"],
            r"
trait Parent {}
datatype Rec extends Parent = Rec(x: int)
trait Tr<A> {
  function Self(): A
}
class Impl extends Tr<Impl> {
  function Self(): Impl { this }
}
lemma Test(p: Rec, c: Impl) {
  var parent: Parent := p;
  var tr: Tr<Impl> := c;
  assert parent is Rec && (parent as Rec) == p && c.Self() == c && c == tr;
}
",
            "non-ref trait extended by datatype and trait override boxing",
        );

        assert_verify_ok(
            &[],
            r"
newtype B = x: bv8 | !x != 0 witness 0
lemma Test(a: B) {
  assert !a != 0;
}
",
            "bitvector complement in newtype constraint",
        );

        assert_verify_ok(
            &[],
            r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
lemma Test<T>(xs: List<T>) {
  assert (Nil < xs) <==> (xs > Nil);
}
",
            "generic datatype rank ordering",
        );

        assert_verify_ok(
            &[],
            r"
trait Tr {
  const w: int := 7
}
class C extends Tr {}
lemma Test(c: C) {
  assert c.w == 7;
}
",
            "trait non-static const",
        );
    }

    #[test]
    fn wave2a_alloc_and_soundness_regressions() {
        assert_verify_ok(
            &[],
            r"
class A { predicate Valid() { true } }
datatype B = B(a: A) {
  predicate Valid() reads a { a.Valid() }
}
class C {
  var a: A
  predicate Valid() reads this, this`a { a.Valid() }
  twostate predicate OldOk() reads this, a { old(a.Valid()) && a.Valid() }
}
method MakeB(a: A) returns (b: B)
  requires a.Valid()
  ensures b.Valid()
{
  b := B(a);
}
",
            "datatype alloc + reads this`field + old reads clearing",
        );

        assert_verify_ok(
            &[],
            r"
datatype Status = Failure | Success {
  function IsFailure(): bool { Failure? }
  function PropagateFailure(): Status { this }
}
method Check(ok: bool) returns (r: Status)
  ensures ok ==> !r.Failure?
  ensures !ok ==> r.Failure?
{
  r := if ok then Success else Failure;
}
method GoodAssert() { :- assert Check(true); }
method GoodAssume() { :- assume Check(false); assert false; }
",
            "elephant :- assert/assume valid",
        );

        assert_verify_err(
            &[],
            r"
datatype Status = Failure | Success {
  function IsFailure(): bool { Failure? }
  function PropagateFailure(): Status { this }
}
method Check(ok: bool) returns (r: Status) { r := if ok then Success else Failure; }
method BadAssert() { :- assert Check(false); }
",
            "elephant :- assert rejects failing check",
        );

        assert_verify_err(
            &[],
            r"
function BadSeq(a: seq<int>): seq<int> { seq(|a|, i => a[i]) }
",
            "seq comprehension rejects unguarded lambda index",
        );

        assert_verify_ok(
            &[],
            r"
function GoodSeq(a: seq<int>): seq<int> { seq(|a|, i requires 0 <= i < |a| => a[i]) }
",
            "seq comprehension accepts guarded lambda index",
        );
    }

    #[test]
    fn wave2a_trait_const_and_type_regressions() {
        assert_verify_err(
            &[],
            r"
class C {
  var x: int
  method M() returns (f: () ~> int) modifies this {
    x := 5;
    f := () => 5 / x;
  }
}
",
            "lambda without reads clause rejects heap read",
        );

        assert_verify_err(
            &[],
            r"
datatype G = G(v: nat)
function q(): G { var v: nat :| true; G(v) }
",
            "compilable let-such-that rejects non-unique witness",
        );

        assert_verify_err(
            &[],
            r"
lemma L(x: int) requires X: x == 1 { assert x == 1; }
",
            "labeled requires stays hidden until revealed",
        );

        assert_verify_ok(
            &[],
            r"
lemma L(x: int) requires X: x == 1 { reveal X; assert x == 1; }
",
            "labeled requires succeeds after reveal",
        );

        assert_verify_err(
            &[],
            r"
method M() {
  var a := new nat[3](_ => 0);
  var b: array<int>;
  b := a;
}
",
            "invariant array element mismatch rejected",
        );

        assert_verify_ok(
            &[],
            r"
ghost predicate P(s: seq<int>)
ghost predicate Q(s: seq<int>) ensures Q(s) ==> P(s)
trait T extends object {
  ghost function F(x: int): int
    requires Q([x])
    reads if P([x]) then {} else {this}
}
class C extends T {
  const Repr: set<object>
  ghost function F(x: int): int
    requires P([x])
    reads if Q([x]) then {} else {this}
  {
    |Repr|
  }
}
abstract module A { newtype Pos = n: nat | n > 0 witness 1 }
module B refines A { newtype Pos ... { method Print() { print this; } } }
type SubSeq = s: seq<int> | |s| >= 0
method SliceAndDisplay(c: C, s: SubSeq) {
  var s2: seq<int> := s[..];
  var xs: seq<C?> := [c, null];
}
",
            "trait override + const field reads + refined newtype witness + slice + null display",
        );
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn wave2b_trait_heap_and_type_tag_regressions() {
        assert_verify_ok(
            &[],
            r"
class CC { static function GetEmpty<Y>(): seq<Y> { [] } }
type ParamSub<X> = s | s == CC.GetEmpty<X>()
method Q0() returns (b: array<ParamSub<real>>) {
  b := new ParamSub[2];
  var d: array := b;
}
",
            "same_invariant_ty allows on-demand parameterized subset ref assignment",
        );

        assert_verify_err(
            &[],
            r"
class Cell { var x: int }
method Alloc() returns (c: Cell) ensures fresh(c) { c := new Cell; }
method Caller(a: Cell) {
  var c := Alloc();
  assert a == c;
}
",
            "empty-modifies method call advances heap for fresh()",
        );

        assert_verify_ok(
            &["--reads-clauses-on-methods"],
            r"
function {:concurrent} PureAdd(x: int): int reads {} { x + 1 }
method {:concurrent} PureM(x: int) returns (y: int) reads {} modifies {} { y := x + 1; }
",
            "{:concurrent} accepts empty reads and modifies clauses",
        );

        assert_verify_err(
            &[],
            r"
class C { var x: int function {:concurrent} Bad(): int reads this { x } }
",
            "{:concurrent} rejects non-empty reads clause",
        );

        assert_verify_err(
            &[],
            r"
trait T extends object { function F(n: nat): int decreases n }
class C extends T { function F(n: nat): int decreases n + 1 { n } }
",
            "trait override rejects larger decreases measure",
        );

        assert_verify_err(
            &[],
            r"
type Empty = x: int | false witness *
trait Unimpl extends object { const c: Empty }
method Sound(o: object) ensures false {
  if o is Unimpl { var u := o as Unimpl; var x: Empty := u.c; }
}
",
            "unimplemented trait instance const cannot derive false",
        );

        assert_verify_err(
            &[],
            r"
function Pick<T>(): set<T>
lemma Bad<U>() { assert |Pick<int>()| == |Pick<bool>()|; }
",
            "polymorphic type tags distinguish instantiations",
        );

        assert_verify_ok(
            &[],
            r"
ghost function f<T>(s: seq<T>): seq<T>
ghost function g<T>(ss: seq<seq<T>>): seq<T>
lemma {:axiom} L<T>(s: seq<seq<T>>) ensures g(s) == g(f(s))
lemma Test(s: seq<seq<nat>>) { L(s); assert g(s) == g(f(s)); }
",
            "generic lemma call substitutes composite type tags",
        );
    }

    #[test]
    fn wave2b_determinism_defass_and_elephant_regressions() {
        assert_verify_err(
            &["--enforce-determinism"],
            r"
method BadArr(n: nat) { var a := new int[n]; }
",
            "--enforce-determinism rejects non-empty uninitialized array",
        );

        assert_verify_ok(
            &["--enforce-determinism"],
            r"
class C { var x: int constructor () { x := 1; } }
method GoodArr() { var a := new int[0]; var b := new int[3](_ => 0); }
",
            "--enforce-determinism accepts empty uninitialized array and initialized ctor",
        );

        assert_verify_err(
            &["--enforce-determinism"],
            r"
class C { var x: int var y: int constructor () { x := 1; } }
",
            "--enforce-determinism rejects unassigned field in constructor",
        );

        assert_verify_err(
            &[],
            r"
method UninitRead() returns (x: int) { var y: int; x := y; }
",
            "definite assignment rejects read of uninitialized local",
        );

        assert_verify_ok(
            &[],
            r"
method LoopPreserved(n: nat) returns (r: int) {
  var y: int;
  y := 0;
  var i := 0;
  while i < n { y := y + 1; i := i + 1; }
  r := y;
}
",
            "definite assignment preserves pre-loop initialization across while",
        );

        assert_verify_err(
            &["--relax-definite-assignment"],
            r"
datatype R<T> = Fail | Ok(v: T) {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): R<T> requires Fail? { this }
  function Extract(): T requires !Fail? { v }
}
class Cell { var data: int }
method M(c: Cell) returns (r: R<int>) modifies c ensures c.data == 1 { c.data := 1; r := Ok(5); }
method P() returns (r: R<int>) {
  var a := new int[10];
  var c := new Cell;
  a[c.data] :- M(c);
}
",
            "elephant :- hoists LHS index before call mutates it",
        );

        assert_verify_err(
            &["--relax-definite-assignment"],
            r"
datatype R<T> = Fail | Ok(v: T) {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): R<T> requires Fail? { this }
  function Extract(): T requires !Fail? { v }
}
method M() returns (r: R<int>, x: int, y: int) { r := Ok(1); x := 2; y := 3; }
method Dup() returns (r: R<int>) {
  var k: int; var i: int;
  i, i, k :- M();
}
",
            "elephant :- detects duplicate parallel LHS",
        );
    }

    #[test]
    fn wave2c_hof_domain_and_collection_regressions() {
        assert_verify_ok(
            &[],
            r"
function Inc(x: int): int { x + 1 }
method HofSeqAndHandle() {
  var s := seq(3, Inc);
  assert s[2] == 3;
  assert Inc == Inc;
}
method QuantDomain(s: set<int>)
  requires forall x <- s :: x > 0
{
  assert 0 !in s;
}
method LoopMapAndAssume(m: map<int, int>) {
  assert |m.Items| == |m|;
  var m2 := map k | k in {1, 2} :: k := k + 1;
  assert m2[1] == 2;
  var items := {1, 2};
  while items != {} {
    var x :| x in items;
    items := items - {x};
  }
  var a: int :| assume a > 10;
  assert a > 10;
}
",
            "HOF handle, <- domain, loop box roundtrip, non-lambda seq, Map#Items card, map comp, :| assume",
        );
    }

    #[test]
    fn wave2c_fresh_corec_and_allocated_regressions() {
        assert_verify_ok(
            &[],
            r"
class Node {
  ghost var Repr: set<object>
  constructor() ensures Repr == {this} { Repr := {this}; }
  method Expand() modifies this ensures fresh(Repr - old(Repr)) {
    var n := new Node();
    Repr := Repr + {n};
  }
}
function FilterPos(s: set<int>): set<int> { set x | x in s && x > 0 }
lemma InSetCompCheck(s: set<int>, y: int)
  requires y in FilterPos(s)
  ensures y > 0
{ }
codatatype Stream = SCons(head: int, tail: Stream)
function ConstStream(x: int): Stream { SCons(x, ConstStream(x)) }
trait PairConst<X> { const p: (int, X) }
class IntPair extends PairConst<int> { constructor() { p := (1, 2); } }
lemma CheckTraitConst(c: IntPair) ensures c.p == c.p { }
twostate predicate NoRefOk<X(!new), Y>(x: X, new y: Y)
  ensures old(allocated(x)) && allocated(y)
{ true }
",
            "fresh set diff, InSetComp, guarded corecursion, generic trait const WF, allocated/(!new)/twostate new",
        );

        assert_verify_err(
            &[],
            r"
class O { constructor() {} }
twostate predicate NeedOld(o: O) ensures old(allocated(o)) { true }
method BadCall() {
  var o := new O();
  assert NeedOld(o);
}
",
            "twostate predicate rejects newly allocated argument for non-new parameter",
        );
    }

    #[test]
    fn wave2d_forall_and_induction_regressions() {
        assert_verify_ok(
            &[],
            r"
ghost function Fib(n: nat): nat { if n < 2 then n else Fib(n - 2) + Fib(n - 1) }
lemma FibEven(n: nat) ensures Fib(n) % 2 == 0 <==> n % 3 == 0 {
  if n >= 2 { FibEven(n - 2); FibEven(n - 1); }
}
lemma FibAll() ensures forall n :: 0 <= n ==> (Fib(n) % 2 == 0 <==> n % 3 == 0) {
  forall n | 0 <= n { FibEven(n); }
}
lemma CalcForall(n: nat) ensures forall i :: 0 <= i < n ==> i + 0 == i {
  forall i | 0 <= i < n { calc { i + 0; i; } }
}
method ArrForall(n: nat) returns (a: array<int>)
  requires n >= 2
  ensures a.Length == n && forall i :: 0 <= i < n ==> a[i] == i
{
  a := new int[n](_ => 99);
  forall i | 0 <= i < n { a[i] := i; }
}
method Arr2DFrame() {
  var m := new int[3, 3];
  m[0, 0] := 7;
  var s := {0, 2};
  forall k | k in s { m[k, 1] := 0; }
  assert m[0, 1] == 0 && m[0, 0] == 7;
}
datatype List<T> = Nil | Cons(hd: T, tl: List<T>)
function App<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs case Nil => ys case Cons(h, t) => Cons(h, App(t, ys))
}
lemma QuantInd<T>(xs: List<T>)
  ensures App(xs, Nil) == xs
{
  assert forall ws: List<T> {:induction} :: App(ws, Nil) == ws;
}
lemma NegDec(x: int) requires x <= 0 ensures App(Cons(1, Nil), Nil) == Cons(1, Nil) decreases -x {
  var y := x + 1;
}
",
            "proof forall inference, aggregate heap forall, quantifier induction, and decreases -x induction",
        );
    }

    #[test]
    fn wave2d_multiset_tuple_destructure_and_lit_regressions() {
        assert_verify_ok(
            &[],
            r"
trait T { ghost function f(): nat }
class C extends T {
  constructor() {}
  ghost function f(): nat { 0 }
}
datatype Foo = Bar(x: int)
datatype L = Nil | Cons(h: int, t: L)
ghost function {:opaque} Hidden(): (int, int) { (5, 7) }
lemma TupEta(y: int, z: int) requires y == Hidden().0 && z == Hidden().1 ensures (y, z) == Hidden() {}
function Fact(n: nat): nat { if n == 0 then 1 else n * Fact(n - 1) }
function Fact6(n: nat): nat { Fact(n + 6) }
method CheckAll(xs: L) requires xs.Cons? {
  var c := new C();
  var g: T := c;
  assert c.f() == 0 && g.f() == 0;
  assert (var (Bar(a), b) := (Bar(1), 2); a + b) == 3;
  var Cons(h, t) := xs;
  assert Cons(h, t) == xs;
  var a: int;
  a :| a % 5 == 0 && a % 7 == 0;
  assert Fact6(0) == 720;
}
",
            "trait dtype, nested & multi-ctor destructuring, AssignSuchThat witness, tuple eta, Lit unrolling",
        );

        assert_verify_err(
            &[],
            r"
datatype List = Nil | Cons(head: int, tail: List)
ghost function BadZeroCtor(xs: List): int requires xs.Cons? {
  var Cons(h, Nil) := xs; h
}
",
            "rejects unsafe zero-arg constructor pattern in let destructuring",
        );

        assert_verify_err(
            &[],
            r"
datatype Option<A> = Some(val: A) | None
method BadVarPat() {
  var x: Option<int> := None;
  var Some(m) := x;
}
",
            "rejects unsafe constructor pattern in var destructuring",
        );
    }

    #[test]
    fn wave2e_coinduction_and_prefix_regressions() {
        assert_verify_ok(
            &[],
            r"
codatatype Stream<T> = Cons(hd: T, tl: Stream<T>)
ghost function Up(n: int): Stream<int> { Cons(n, Up(n + 1)) }
ghost function Inc(s: Stream<int>): Stream<int> { Cons(s.hd + 1, Inc(s.tl)) }
greatest predicate Pos(s: Stream<int>) { s.hd > 0 && Pos(s.tl) }
least predicate Natural(x: int) { x == 0 || Natural(x - 1) }

lemma {:induction false} UpK(k: nat, n: int)
  ensures Inc(Up(n)) ==#[k] Up(n + 1)
{
  if k != 0 { UpK(k - 1, n + 1); }
}

greatest lemma CoUp(n: int)
  ensures Inc(Up(n)) == Up(n + 1)
{
  CoUp(n + 1);
}

greatest lemma UpPos(n: int)
  requires n > 0
  ensures Pos(Up(n))
{}

least lemma NaturalIsNat(x: int)
  requires Natural(x)
  ensures 0 <= x
{}

least predicate OddA(x: int) { x == 1 || OddB(x + 1) }
least predicate OddB(x: int) { x == 2 || OddA(x + 1) }
least lemma MutualLeastA(x: int)
  requires OddA(x)
{
  if OddB(x + 1) {
    MutualLeastB(x + 1);
  }
}
least lemma MutualLeastB(x: int)
  requires OddB(x)
{
  if OddA(x + 1) {
    MutualLeastA(x + 1);
  }
}

greatest predicate CoA(x: int) { CoB(x + 1) }
greatest predicate CoB(x: int) { CoA(x + 1) }
greatest lemma MutualCoA(x: int)
  ensures CoA(x)
{
  MutualCoB(x + 1);
  assert CoB(x + 1);
}
greatest lemma MutualCoB(x: int)
  ensures CoB(x)
{
  MutualCoA(x + 1);
  assert CoA(x + 1);
}

datatype WrapTree = Node(children: Stream<WrapTree>)
ghost function BigTree(): WrapTree { Node(BigTrees()) }
ghost function BigTrees(): Stream<WrapTree>
  decreases 0
{
  Cons(BigTree(), BigTrees())
}
",
            "codatatype prefix equality, SCC focal greatest/least predicates, and guarded co-recursive constructors",
        );

        assert_verify_err(
            &[],
            r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)
ghost function VoraciousAdd(a: Stream<int>, b: Stream<int>): Stream<int> {
  Cons(a.head + b.head, VoraciousAdd(a.tail, b.tail))
}
ghost function BadFib(): Stream<int> {
  Cons(0, Cons(1, VoraciousAdd(BadFib(), BadFib())))
}
",
            "rejects unguarded corecursion through non-abstemious function",
        );
    }

    #[test]
    fn wave2e_lambda_canon_ctor_fresh_and_rank_regressions() {
        assert_verify_ok(
            &[],
            r"
datatype M<A> = Wrap(val: A)
function ApplyFn<A, B>(m: M<A>, f: A -> M<B>): M<B> {
  match m case Wrap(v) => f(v)
}
lemma AlphaEqGeneric<A, B>(m: M<A>, g: A -> M<B>)
  ensures ApplyFn(m, x => g(x)) == ApplyFn(m, y => g(y))
{
  assert ApplyFn(m, z => g(z)) == ApplyFn(m, w => g(w));
}

class Node {
  var Repr: set<Node>
  var nxt: Node?
  constructor Init()
    ensures fresh(this) && fresh(Repr) && this in Repr && nxt == null
  {
    nxt := null;
    Repr := {this};
  }
}
method AllocNode() returns (n: Node)
  ensures fresh(n)
{
  var region: set<Node>;
  n := new Node.Init();
  assert n !in region;
}

datatype Expr = Lit(n: int) | Sum(args: seq<Expr>)
function Eval(e: Expr): int
  decreases e
{
  match e
  case Lit(n) => n
  case Sum(xs) => EvalSeq(xs)
}
function EvalSeq(xs: seq<Expr>): int
  decreases xs
{
  if |xs| == 0 then 0 else Eval(xs[0]) + EvalSeq(xs[1..])
}

",
            "alpha-canonical lambda handles, constructor fresh(this)/VarDecl alloc, and Ty::Seq rank",
        );

        assert_verify_ok(
            &["--relax-definite-assignment"],
            r"
newtype PosNat = x | 0 <= x
method AutoInitZero<G(0)>() returns (r: G, fn1: nat -> bool, fn2: PosNat -> PosNat) {
  var g: G;
  var f1: nat -> bool;
  var f2: PosNat -> PosNat;
  r := g;
  fn1 := f1;
  fn2 := f2;
}
",
            "auto-init G(0), arrows, and witness-default newtype arrows under --relax-definite-assignment",
        );

        assert_verify_err(
            &["--relax-definite-assignment"],
            r"
method BadNonAutoInit<G>() returns (r: G) {
  var g: G;
  r := g;
}
",
            "non-auto-init G requires definite assignment even under --relax-definite-assignment",
        );

        assert_verify_err(
            &[],
            r"
trait Tr {}
datatype A = A(t: Tr)
method RejectHavocNonAutoInit() returns (r: A) {
  var a: A := *;
  r := a;
}
",
            "rejects definite-assignment bypass via havoc on non-auto-init datatype",
        );
    }

    #[test]
    fn wave2f_type_tags_quant_fuel_induction_older_regressions() {
        assert_verify_ok(
            &[],
            r"
datatype BoxVal<A> = BV(v: A)
function IdVal<A>(b: BoxVal<A>): BoxVal<A> { b }
function ApplyGeneric<A, B>(b: BoxVal<A>, f: BoxVal<A> -> BoxVal<B>): BoxVal<B> { f(b) }
lemma GenericHandleReuse<A>(b: BoxVal<A>)
  ensures ApplyGeneric(b, IdVal) == b
{}

ghost predicate RecP(x: int) { x <= 0 || RecP(x - 1) }
lemma QuantFuel(k: nat)
  requires forall i :: 0 <= i < k ==> RecP(i)
  ensures k == 0 || RecP(k - 1)
{}

ghost function SumN(n: nat, f: int -> int): int {
  if n == 0 then 0 else f(n - 1) + SumN(n - 1, f)
}
lemma LambdaCapNatVsInt(n: nat, n': nat, g: (int, int) -> int)
  requires n == n'
  ensures SumN(n, x => SumN(n', y => g(x, y))) == SumN(n, x => SumN(n, y => g(x, y)))
{}

codatatype Str<T> = Cons(hd: T, tl: Str<T>)
ghost function UpS(n: int): Str<int> { Cons(n, UpS(n + 1)) }
ghost function IncS(s: Str<int>): Str<int> { Cons(s.hd + 1, IncS(s.tl)) }
lemma AutoPrefixK(k: nat, n: int, nn: int)
  ensures nn == n + 1 ==> IncS(UpS(n)) ==#[k] UpS(nn)
{}

ghost predicate Bit(k: nat, n: nat) {
  if k == 0 then n % 2 == 1 else Bit(k - 1, n / 2)
}
lemma BitSizeEmpty(i: nat, n: nat)
  requires Bit(i, n)
  ensures i < n
{}

type Elem
ghost function PredE(a: Elem): bool
method Pick(s: seq<Elem>) returns (r: seq<Elem>)
  ensures forall e: Elem :: PredE(e) ==> multiset(s)[e] == multiset(r)[e]
  ensures forall e: Elem :: !PredE(e) ==> 0 == multiset(r)[e]
method CheckMultisetSeqOpaque(s: seq<Elem>) {
  var r1 := Pick(s);
  var r2 := Pick(s);
  assert multiset(r1) == multiset(r2);
}

ghost predicate GoodOlder<X>(older x: X, s: set<X>) { x in s }
",
            "structural type tags, quantifier fuel, nat/int lambda captures, prefix_k/empty multi-param induction, opaque seq multiset extensionality, valid older param",
        );

        assert_verify_err(
            &[],
            r"
ghost predicate BadOlder<X>(older x: X, s: set<X>) { true }
",
            "rejects unguarded older type parameter not proved allocated in older state",
        );
    }

    #[test]
    fn wave2f_refinement_arrow_canon_pos_assert_regressions() {
        assert_verify_ok(
            &[],
            r"
abstract module RefBase {
  function F(x: int): int
  lemma Prop(x: int)
    ensures F(x) >= 0
}
module RefImpl refines RefBase {
  function F(x: int): int { if x >= 0 then x else -x }
  lemma Prop(x: int) {}
  lemma CheckRefImpl(x: int) ensures F(x) >= 0 { Prop(x); }
}

ghost function SumK(n: nat, f: int -> int): int {
  if n == 0 then 0 else f(n - 1) + SumK(n - 1, f)
}
lemma DistK(n: nat, f: int -> int, g: int -> int)
  ensures SumK(n, x => f(x) + g(x)) == SumK(n, f) + SumK(n, g)
{}
lemma ArrowKindCanon(n: nat, g: (int, int) -> int) {
  var A := w => g(w, n);
  var B := w => SumK(n, y => g(w, y));
  DistK(n, A, B);
  assert SumK(n, x => A(x) + B(x)) == SumK(n, A) + SumK(n, B);
}

predicate IncSeq(s: seq<int>, n: nat)
  requires n <= |s|
{
  n < 2 || (s[n - 2] < s[n - 1] && IncSeq(s, n - 1))
}
method ExtendIncSeq(s: seq<int>, n: nat) returns (n': nat)
  requires n < |s|
  requires forall i :: 0 <= i < n ==> IncSeq(s, i)
  ensures n <= n' <= |s|
  ensures forall j :: 0 <= j < n' ==> IncSeq(s, j)
{
  if 2 <= n && s[n - 2] < s[n - 1] {
    n' := n + 1;
  } else {
    n' := n;
  }
}

datatype BagList = BLNil | BLCons(hd: int, tl: BagList)
ghost function BagCnt(z: int, l: BagList): nat {
  match l
  case BLNil => 0
  case BLCons(h, t) => (if z == h then 1 else 0) + BagCnt(z, t)
}
ghost predicate SameBag(a: BagList, b: BagList) {
  forall z :: BagCnt(z, a) == BagCnt(z, b)
}
lemma SameBagCons(x: int, a: BagList, b: BagList)
  requires SameBag(a, b)
{
  assert SameBag(BLCons(x, a), BLCons(x, b));
}
",
            "refinement specs without ellipsis, arrow-kind canonicalization, positive assertion lowering",
        );
    }

    #[test]
    fn wave2g_heap_init_multiset_lit_induction_older_regressions() {
        assert_verify_ok(
            &[],
            r"
class Cell {
  var nxt: Cell?
  method Init()
    modifies this
    ensures nxt == null
  {
    nxt := null;
  }
}
ghost function ReadNxt(c: Cell): Cell?
  reads c
{
  c.nxt
}
method CheckNewInitAndFieldAlloc() returns (r: Cell)
  ensures fresh(r) && r.nxt == null
{
  r := new Cell.Init();
  assert ReadNxt(r) == null;
}

lemma MultiSetCardUnion(ms: multiset<int>, x: int)
  ensures |ms + multiset{x}| == |ms| + 1
  ensures |ms - multiset{x}| <= |ms|
{}

ghost function Pow(b: int, n: nat): int {
  if n == 0 then 1 else b * Pow(b, n - 1)
}
lemma CheckNestedPow()
  ensures Pow(Pow(2, 3), 1 + Pow(2, 2)) == 32768
{}

datatype PathG = PEmpty | PExtend(PathG, Cell)
ghost predicate ReachVia(src: Cell, older p: PathG, dst: Cell, S: set<Cell>)
  reads S
  decreases p
{
  match p
  case PEmpty => src == dst
  case PExtend(prefix, n) => n in S && dst == n && ReachVia(src, prefix, n, S)
}
lemma OlderPathAlloc(src: Cell, p: PathG, dst: Cell, S: set<Cell>)
  requires ReachVia(src, p, dst, S)
  ensures match p case PEmpty => true case PExtend(_, n) => allocated(n)
{}
",
            "field read alloc axiom, legacy new C.Init(), MultiSet#Card axioms, nested ground IsLit call, older consequence axiom",
        );
    }

    #[test]
    fn wave2h_old_triggers_frame_anchor_defass_and_set_extensionality() {
        assert_verify_ok(
            &[],
            r"
method FlipPrefix(a: array<int>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[a.Length - 1 - i])
{
  var k := 0;
  while k < a.Length / 2
    invariant k <= a.Length / 2
    invariant forall i :: 0 <= i < k ==>
      a[i] == old(a[a.Length - 1 - i]) && old(a[i]) == a[a.Length - 1 - i]
    invariant forall i :: k <= i < a.Length - k ==> a[i] == old(a[i])
  {
    a[k], a[a.Length - 1 - k] := a[a.Length - 1 - k], a[k];
    k := k + 1;
  }
}

class LinkNode {
  var next: LinkNode?
  ghost var Nodes: set<LinkNode>
  ghost predicate Acyclic()
    reads *
    decreases Nodes
  {
    this in Nodes &&
    (next != null ==> next.Nodes <= Nodes && this !in next.Nodes && next.Acyclic())
  }
  constructor Prepend(tail: LinkNode?)
    requires tail == null || tail.Acyclic()
    ensures Acyclic()
  {
    next := tail;
    Nodes := if tail == null then {this} else {this} + tail.Nodes;
  }
}

method ExistentialGuardDefass(lo: int, hi: int) returns (m: int)
  requires lo < hi
{
  if y :| lo < y < hi {
    m := y;
  } else {
    m := lo;
  }
}

method SetNeqSkolem(Q: set<int>, x: int) returns (y: int)
  requires x in Q && Q != {x}
  ensures y in Q && y != x
{
  y :| y in Q - {x};
}
",
            "old() triggers, function frame anchor across fresh alloc, existential guard defass, Set#Equal Skolem witness",
        );
    }

    #[test]
    fn wave2i_generic_dt_consequence_set_diff_and_copy_mono() {
        assert_verify_ok(
            &[],
            r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Instr = Push(int) | Add
function Append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs
  case Nil => ys
  case Cons(x, rest) => Cons(x, Append(rest, ys))
}
function Exec(ii: List<Instr>, acc: int): int {
  match ii
  case Nil => acc
  case Cons(Push(k), rest) => Exec(rest, acc + k)
  case Cons(Add, rest) => Exec(rest, acc)
}
lemma ExecAppendLemma(xs: List<Instr>, ys: List<Instr>, acc: int)
  ensures Exec(Append(xs, ys), acc) == Exec(ys, Exec(xs, acc))
{}

method SetDiffLeftWitness(Q: set<int>, x: int) returns (y: int)
  requires x in Q && Q != {x}
{
  assert |Q - {x}| + 1 == |Q|;
  y :| y in Q - {x};
}

method MonotonicCopyFromBound(n: int) returns (b: int)
  requires n > 0
  ensures 0 <= b < n
{
  var a := 1;
  b := 0;
  while a < n
    invariant a <= n && b < a
    invariant b == 0 || a > 1
  {
    if a % 2 == 0 {
      a := a + 1;
    } else {
      b := a;
      a := a + 1;
    }
  }
}
",
            "generic dt specialized consequence, Set#Difference left membership, monotonic copy-from loop bound",
        );
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn wave2j_fdim_such_that_induction_autocontracts_and_refinement() {
        assert_verify_ok(
            &[],
            r"
class HeapBox {
  var n: int
  var a: array<int>
  constructor()
    ensures a.Length == 4 && n == 2
  {
    n := 2;
    a := new int[4];
  }
  method WriteAt(v: int)
    requires n == 2 && a.Length == 4
    modifies a
    ensures n == 2 && a[2] == v
  {
    a[n] := v;
  }
}

function Count<T(==)>(a: seq<T>, s: int, t: int, x: T): int
  requires 0 <= s <= t <= |a|
{
  if s == t then 0 else Count(a, s, t - 1, x) + if a[t - 1] == x then 1 else 0
}

lemma LemmaSplit<T>(a: seq<T>, s: int, t: int, u: int, x: T)
  requires 0 <= s <= t <= u <= |a|
  ensures Count(a, s, t, x) + Count(a, t, u, x) == Count(a, s, u, x)
{}

method PickFromExists<T(==)>(a: seq<T>)
{
  ghost var b := exists c :: Count(a, 0, |a|, c) > 0;
  ghost var w :| b ==> Count(a, 0, |a|, w) > 0;
}

class {:autocontracts} AutoBuf {
  var arr: array<int>
  var size: nat
  ghost predicate Valid() {
    size <= arr.Length
  }
  constructor()
    ensures size == 0
  {
    arr := new int[4](_ => 0);
    size := 0;
  }
  method Get(i: nat) returns (v: int)
    requires i < size
    ensures v == arr[i]
  {
    v := arr[i];
  }
  method Set(i: nat, v: int)
    requires i < size
    ensures arr[i] == v
  {
    arr[i] := v;
  }
}

module M0 {
  class Cell {
    var x: int
    ghost predicate Core() reads this { x >= 0 }
    ghost predicate Valid'() requires Core() reads this
    ghost predicate Valid() reads this { Core() && Valid'() }
    constructor() ensures Valid() { x := 0; new; assume Valid'(); }
  }
}

module M1 refines M0 {
  class Cell ... {
    var y: int
    ghost predicate Valid'... { y >= 0 }
    method Check() requires Valid() ensures x + y >= 0 {
      assert x >= 0 && y >= 0;
    }
  }
}
",
            "FDim field/array disjointness, AssignSuchThat quantifier fuel, Count Split lemma induction, autocontracts read/mut synthesis, refined class function cloning",
        );
    }

    #[test]
    fn wave2k_method_call_this_wrapper_fuel_ctor_refinement_and_widening() {
        assert_verify_ok(
            &[],
            r"
class Receiver {
  var last: int
  method Accept(x: int)
    modifies this
    ensures last == x
  {
    last := x;
  }
}

class Caller {
  var val: int
  var other: Receiver
  method Forward()
    requires other != null
    modifies other
    ensures other.last == val
  {
    other.Accept(val);
  }
}

function SumTo(a: seq<int>, hi: int): int
  requires 0 <= hi <= |a|
{
  if hi == 0 then 0 else SumTo(a, hi - 1) + a[hi - 1]
}

ghost predicate PosSum(a: seq<int>, hi: int)
  requires 0 <= hi <= |a|
{
  SumTo(a, hi) >= 0
}

method LoopWrapper(a: seq<int>)
  requires |a| > 0 && a[0] >= 0
{
  var i := 1;
  while i < |a|
    invariant 1 <= i <= |a|
    invariant PosSum(a, 1)
  {
    i := i + 1;
  }
}

module R0 {
  class Box {
    var x: int
    ghost predicate Valid'() reads this
    ghost predicate Valid() reads this { x >= 0 && Valid'() }
    constructor Init()
      ensures Valid()
    {
      x := 1;
      new;
      assume Valid'();
    }
  }
}

module R1 refines R0 {
  class Box ... {
    var flag: bool
    ghost predicate Valid'... { !flag ==> true }
    constructor Init...
    {
      flag := false;
      new;
      assert ...;
    }
  }
}

class Node {
  var next: Node?
  method Walk(limit: nat) {
    var p := this;
    var i := 0;
    while p != null && i < limit
      invariant 0 <= i <= limit
    {
      p := p.next;
      i := i + 1;
    }
  }
}

function AddRec(k: nat, l: nat): nat
  decreases l
{
  if l == 0 then k else 1 + AddRec(k, l - 1)
}

lemma AddRecLemma()
  ensures forall k: nat, l: nat {:induction} :: AddRec(k, l) == k + l
{
  assert forall k: nat, l: nat {:induction} :: AddRec(k, l) == k + l;
}
",
            "MethodCall cur_this order for args, non-recursive recursive-wrapper inlining, two-phase constructor & assert ... refinement, widened local propagation, lexicographic assert forall induction",
        );
    }

    #[test]
    fn wave2l_lit_unroll_ref_multiset_update_refinement_import_stmtexpr_targs_and_such_that() {
        assert_verify_ok(
            &[],
            r"
class ListNode<T> {
  ghost var repr: set<object>
  var val: T
  var next: ListNode?<T>
  ghost predicate Valid()
    reads this, repr
  {
    this in repr &&
    (next != null ==> next in repr && next.repr <= repr && this !in next.repr && next.Valid())
  }
  constructor Init(v: T, n: ListNode?<T>)
    requires n != null ==> n.Valid()
    ensures Valid() && fresh(repr - (if n == null then {} else n.repr))
  {
    val := v;
    next := n;
    if n == null { repr := {this}; } else { repr := {this} + n.repr; }
  }
}
abstract module Ord {
  type T
  predicate Leq(a: T, b: T)
  lemma Totality(a: T, b: T)
    ensures Leq(a, b) || Leq(b, a)
}
abstract module S {
  import O : Ord
  ghost predicate PairSorted(a: array<O.T>)
    requires a.Length == 2
    reads a
  { O.Leq(a[0], a[1]) }
  method SwapInt(a: array<int>)
    requires a.Length == 2
    modifies a
    ensures multiset(a[..]) == old(multiset(a[..]))
  {
    a[0], a[1] := a[1], a[0];
  }
  method Check(a: array<O.T>)
    requires a.Length == 2
    modifies a
    ensures PairSorted(a)
  {
    O.Totality(a[0], a[1]);
    if !O.Leq(a[0], a[1]) { a[0], a[1] := a[1], a[0]; }
  }
}
module ConcreteOrd refines Ord {
  type T = int
  predicate Leq ... { a <= b }
  lemma Totality ... { }
}
module Client {
  module ConcreteS refines S { import O = ConcreteOrd }
  method MainTest() {
    var a := new int[2];
    a[0] := 5;
    a[1] := 2;
    ConcreteS.SwapInt(a);
    ConcreteS.Check(a);
    assert ConcreteS.O.Leq(a[0], a[1]);
  }
}
ghost predicate IsTrue<T>(x: T)
lemma ProveTrue<T>(x: T)
  ensures IsTrue(x)
{ assume false; }
ghost function UseStmt<T>(x: T, n: nat): nat
  decreases n
{
  if n == 0 then (ProveTrue(x); assert IsTrue(x); 0)
  else (ProveTrue(x); assert IsTrue(x); 1 + UseStmt(x, n - 1))
}
ghost function FRec(n: nat): nat { if n == 0 then 0 else FRec(n - 1) }
lemma AssertForallFuel(k: nat)
  requires k > 0
  ensures FRec(k) == FRec(k - 1)
{
  assert forall x: nat :: 0 < x ==> FRec(x) == FRec(x - 1);
}
class DigitField {
  var 0_1_0: int
  method Set()
    modifies this
  {
    this.0_1_0 := 007;
    assert this.0_1_0 == 00_07.0_0 as int;
    var z: nat :| true;
    assert 0 <= z;
  }
}
",
            "Ref literal-unroll loop prevention, MultiSet Seq#Update axiom, refining import module member cloning, StmtExpr type_args & assert forall fuel, numeric field & leading-zero real & trivial nat SuchThat",
        );
    }

    #[test]
    fn wave2m_calc_implies_opaque_multiset_prefix_targs_nonlit_ctor_and_rlimit() {
        assert_verify_ok(
            &[],
            r"
ghost predicate PredA(x: int)
ghost predicate PredB(x: int)
lemma AtoB(x: int) requires PredA(x) ensures PredB(x) { assume PredB(x); }
lemma CheckCalc(x: int) requires PredA(x) ensures PredB(x) {
  calc {
    PredA(x);
  ==> { AtoB(x); }
    PredB(x);
  }
}
abstract module MOrd {
  type T
  predicate Leq(a: T, b: T)
  lemma Totality(a: T, b: T) ensures Leq(a, b) || Leq(b, a)
}
abstract module MSort {
  import O : MOrd
  ghost predicate PairOk(a: array<O.T>) requires a.Length == 2 reads a { O.Leq(a[0], a[1]) }
  method Sort2(a: array<O.T>)
    requires a.Length == 2
    modifies a
    ensures PairOk(a)
    ensures multiset(a[..]) == old(multiset(a[..]))
  {
    O.Totality(a[0], a[1]);
    if !O.Leq(a[0], a[1]) { a[0], a[1] := a[1], a[0]; }
  }
}
module COrd refines MOrd {
  type T = int
  predicate Leq ... { a <= b }
  lemma Totality ... { }
}
module CClient {
  module CS refines MSort { import O = COrd }
  method Main2() {
    var a := new int[2];
    a[0] := 5;
    a[1] := 2;
    assert a[..] == [5, 2];
    CS.Sort2(a);
    assert CS.O.Leq(a[0], a[1]);
    assert a[..] == [2, 5];
  }
}
datatype MyList<T> = MyNil | MyCons(hd: T, tl: MyList)
ghost function mconcat(xs: MyList, ys: MyList): MyList {
  match xs case MyNil => ys case MyCons(h, t) => MyCons(h, mconcat(t, ys))
}
ghost function FPrefix<A, B>(xs: MyList): MyList<A> { xs }
lemma AssocLemma<A>(xs: MyList, ys: MyList) {
  assert forall a: MyList<A>, b, c {:induction} :: mconcat(a, mconcat(b, c)) == mconcat(mconcat(a, b), c);
}
",
            "calc ==> premise in hints, Box_Opaque roundtrip + MultiSet bottom-up trigger, omitted type-arg prefix matching, filtered assert forall induction",
        );
    }

    #[test]
    fn wave2m_nonlit_ctor_and_seq_display_manual_triggers() {
        assert_verify_ok(
            &["--manual-triggers"],
            r"
datatype ExprTree = Leaf(int) | Node(seq<ExprTree>)
ghost function SubstExpr(e: ExprTree, v: int): ExprTree decreases e {
  match e case Leaf(_) => Leaf(v) case Node(cs) => Node(SubstSeq(e, cs, v))
}
ghost function SubstSeq(ghost p: ExprTree, q: seq<ExprTree>, v: int): seq<ExprTree>
  requires forall a :: a in q ==> a < p
  decreases p, q
{
  if q == [] then [] else SubstSeq(p, q[..|q|-1], v) + [SubstExpr(q[|q|-1], v)]
}
lemma LemmaSeqTree(p: ExprTree, q: seq<ExprTree>, v: int)
  requires forall a :: a in q ==> a < p
  ensures |SubstSeq(p, q, v)| == |q|
  ensures forall k :: 0 <= k < |q| ==> SubstSeq(p, q, v)[k] == SubstExpr(q[k], v)
{
  if q != [] { LemmaSeqTree(p, q[..|q|-1], v); }
}
lemma TheoremTree(e: ExprTree, v: int)
  ensures SubstExpr(SubstExpr(e, v), v) == SubstExpr(e, v)
{
  match e
  case Leaf(_) =>
  case Node(cs) =>
    var s1 := SubstSeq(e, cs, v);
    LemmaSeqTree(e, cs, v);
    var e1 := SubstExpr(e, v);
    var s2 := SubstSeq(e1, s1, v);
    LemmaSeqTree(e1, s1, v);
    var i := 0;
    while i < |cs|
      invariant 0 <= i <= |cs|
      invariant forall k :: 0 <= k < i ==> s2[k] == s1[k]
    {
      TheoremTree(cs[i], v);
      i := i + 1;
    }
    assert s1 == s2;
}
",
            "non-literal DatatypeCtor/SeqDisplay Lit* gating avoids infinite unrolling on SubstExpr/SubstSeq",
        );
    }

    #[test]
    fn wave2n_alt_loop_nonneg_countdown() {
        assert_verify_ok(
            &[],
            r"
method Countdown(a: nat, b: nat) returns (r: int)
{
  var n := a;
  var m := b;
  while
    invariant 0 <= n && 0 <= m
    decreases n, m
  {
    case 0 < n => n := n - 1;
    case n == 0 && 0 < m => m := m - 1;
  }
  r := n + m;
  assert r == 0;
}
",
            "AltLoop non-negative countdown preserves 0 <= var invariant",
        );
    }

    #[test]
    fn wave2n_generic_iterator_movenext_copy() {
        assert_verify_ok(
            &[],
            r"
iterator Iter<T(0)>(s: seq<T>) yields (x: T)
  yield ensures |xs| <= |s| && x == s[|xs| - 1] && xs == s[..|xs|]
  ensures xs == s
{
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant xs == s[..i]
  {
    x := s[i];
    yield;
    assert xs == s[..i + 1];
    i := i + 1;
  }
}
method CopySeq<T(0)>(s: seq<T>) returns (res: seq<T>)
  ensures res == s
{
  var it := new Iter(s);
  res := [];
  while true
    invariant it.Valid()
    invariant |it.xs| <= |s|
    invariant it.xs == s[..|it.xs|]
    invariant res == it.xs
    decreases |s| - |it.xs|
  {
    var more := it.MoveNext();
    if !more { break; }
    res := res + [it.x];
  }
}
",
            "generic iterator constructor and MoveNext contract preserve immutable params and history",
        );
    }

    #[test]
    fn wave2n_dijkstra_arith_lift_and_no_split_trigger_rejection() {
        assert_verify_ok(
            &[],
            r"
ghost function f(n: nat): nat
lemma DijkstraStep(a: nat)
  requires forall m: nat :: f(f(m)) < f(m + 1)
  ensures f(a) <= f(f(a)) || f(f(a)) < f(a + 1)
{
}
",
            "matching-loop arith lifting lifts m + 1 so Dijkstra-style quantifier verifies quickly",
        );
        assert_verify_err(
            &[],
            r"
ghost predicate P(x: int)
ghost predicate R(x: int)
ghost function g(x: int): int
lemma NoSplitRejectsLoop(a: int)
  requires P(a)
  requires forall x {:split false} :: P(x) ==> P(g(x)) && R(x)
  ensures exists y :: R(y)
{
}
",
            "{:split false} + matching-loop rejection avoids unsoundly picking looping {P(x)}",
        );
    }

    #[test]
    fn wave2n_tautology_assert_seed_and_calc_explies_wf() {
        assert_verify_ok(
            &[],
            r"
ghost predicate P(i: int)
ghost predicate Q(i: int)
lemma ExistsSeed()
  requires P(0)
  ensures exists i {:split false} {:matchinglooprewrite false} :: P(i) || (Q(i) ==> P(i + 1))
{
  assert Q(0) || !Q(0);
}
",
            "tautological assert Q(0) || !Q(0) seeds E-graph ground term so {Q(i)} triggers",
        );
        assert_verify_ok(
            &[],
            r"
ghost function f(n: nat): nat
lemma Ping(j: nat, n: nat)
  requires forall m: nat :: f(f(m)) < f(m + 1)
  ensures j <= n ==> j <= f(n)
{
  if 0 < j {
    calc {
      j <= f(n);
    ==
      j - 1 < f(n);
    <==
      j - 1 <= f(f(n - 1)) && 1 <= n;
    <== { Ping(j - 1, f(n - 1)); }
      j - 1 <= f(n - 1) && 1 <= n;
    <== { Ping(j - 1, n - 1); }
      j - 1 <= n - 1 && 1 <= n;
    ==
      j <= n;
    }
  }
}
",
            "calc <== assumes premise WF like upstream Dafny so Dijkstra Ping verifies cleanly",
        );
    }

    #[test]
    fn wave2o_codatatype_wrapped_dt_and_subset_type_tag() {
        assert_verify_ok(
            &[],
            r"
codatatype Stream<T> = Nil | Cons(head: T, tail: Stream<T>)
datatype Tree = Node(children: Stream<Tree>)
ghost function SkinnyTree(): Tree {
  Node(Cons(SkinnyTree(), Nil))
}
greatest predicate NeverEnds<S>(s: Stream<S>) {
  match s case Nil => false case Cons(_, tail) => NeverEnds(tail)
}
ghost function MakeNatStream(n: nat): Stream<nat> {
  Cons(n, MakeNatStream(n + 1))
}
ghost function NatHeadIntTail(n: nat, tail: Stream<int>): Stream<int> {
  Cons(n, tail)
}
greatest lemma CheckCoHelper(n: nat)
  ensures NeverEnds(MakeNatStream(n))
{
  CheckCoHelper(n + 1);
}
lemma CheckCoAndSubset(n: nat)
  ensures NeverEnds(MakeNatStream(n))
{
  CheckCoHelper(n);
}
lemma CalcEqAssumeWf(s: seq<int>, n: int)
  requires 0 <= n < |s|
{
  calc {
    s[n] == s[n];
    true;
  }
}
",
            "datatype wrapping codatatype ctor allows corecursive SkinnyTree and subset type tags match base type",
        );
    }

    #[test]
    fn wave2o_induction3_forall_and_lambda_subset_canon() {
        assert_verify_ok(
            &["--induction=3"],
            r"
datatype List<A> = Nil | Cons(head: A, tail: List<A>)
ghost function F32(b: int, a: int): int { 3 * b + 2 * a }
function FoldL<A, B>(f: (B, A) -> B, b: B, xs: List<A>): B {
  match xs case Nil => b case Cons(h, t) => FoldL(f, f(b, h), t)
}
lemma FoldLAssertForall(xs: List<int>) {
  assert forall ys: List<int>, b: int :: b % 2 == 0 ==> FoldL(F32, b, ys) % 2 == 0;
}
lemma FoldLEnsuresForall()
  ensures forall ys: List<int>, b: int :: b % 2 == 0 ==> FoldL(F32, b, ys) % 2 == 0
{
}
lemma FoldLLambdaSubsetCanon(xs: List<int>)
{
  var incInt: (int, int) -> int := (b, _) => b + 1;
  var incNat: (nat, int) -> nat := (b, _) => b + 1;
  assert forall ys: List<int>, b: nat :: FoldL(incInt, b, ys) == FoldL(incNat, b, ys) by {
  }
}
",
            "--induction=3 quantifies non-inductive accumulators in assert/ensures forall and erases subset types in lambda canon",
        );
    }

    #[test]
    fn wave2o_field_read_trigger_and_set_lex_decreases() {
        assert_verify_ok(
            &[],
            r"
class Node {
  var visited: nat
  var children: seq<Node?>
}
method WalkSet(S: set<Node>, root: Node)
  requires root in S
  requires forall n :: n in S ==> n.visited <= |n.children|
  modifies S
{
  var rem := S;
  while rem != {}
    invariant rem <= S
    invariant forall n :: n in S ==> n.visited <= |n.children|
    decreases rem, 0
  {
    var x :| x in rem;
    rem := rem - {x};
  }
}
",
            "FieldRead triggers instantiate class field quantifiers and set eq_expr works in lex decreases",
        );
    }

    #[test]
    fn wave2o_multistage_skeleton_refinement() {
        assert_verify_ok(
            &[],
            r"
abstract module M0 {
  method CountDown(n: int) returns (r: int)
    requires n >= 0
    ensures r == 0
    decreases *
  {
    var x := n;
    while x > 0
      invariant x >= 0
      decreases *
    {
      if x > 1 {
        x := x - 1;
      } else {
        x := x - 1;
      }
      assume x >= 0;
    }
    assume x == 0;
    r := x;
  }
}

abstract module M1 refines M0 {
  method CountDown...
  {
    ...;
    while ...
    {
      if ... {
      } else {
      }
      assert ...;
    }
    assume ...;
    ...;
  }
}

module M2 refines M1 {
  method CountDown...
    decreases true
  {
    ...;
    while ...
      decreases x
    {
      if ... {
      } else {
      }
      assert ...;
    }
    assert ...;
    ...;
  }
}
",
            "multi-stage skeleton refinement preserves empty if-else branches, assume/assert refinement, and concrete decreases over decreases *",
        );
    }

    #[test]
    fn wave2o_zero_arg_arrow_function_call() {
        assert_verify_ok(
            &[],
            r"
ghost function ConstZero(): int -> int { n => 0 }

ghost function ApplyFn(f: int -> int, x: int): int { f(x) }

lemma TestConstZero()
  ensures ConstZero()(42) == 0
  ensures ApplyFn(ConstZero(), 5) == 0
{
}
",
            "zero-arg arrow-returning function call emits direct call rather than first-class function handle",
        );
    }

    #[test]
    fn wave2o_refined_class_field_shared_with_parent_predicate() {
        assert_verify_ok(
            &[],
            r"
abstract module M0 {
  class Node {
    var x: int
  }

  ghost predicate Pos(n: Node)
    reads n
  {
    n.x > 0
  }
}

module M1 refines M0 {
  class Node ... {
    ghost var tag: int
  }

  method Check(n: Node)
    modifies n
  {
    n.x := 1;
    assert Pos(n);
  }
}
",
            "refined class shares inherited field Boogie name with parent module predicate",
        );
    }

    #[test]
    fn wave2o_member_fn_self_postcondition_soundness() {
        assert_verify_err(
            &[],
            r"
class C {
  ghost predicate Q(x: int)
    ensures Q(x) ==> x < 60
  {
    true
  }
}
",
            "member predicate postcondition referencing implicit `this` must not prove itself circularly",
        );
    }

    #[test]
    fn wave2o_distinct_subset_type_tags() {
        assert_verify_err(
            &[],
            r"
ghost function f<X(0)>(): X
{
  var x: X :| true;
  x
}
type low_int = t | 0 <= t < 256
type high_int = t | 1000 <= t < 2000 witness 1000
method TestDistinct()
{
  var x: int := f();
  var y: low_int := f<low_int>();
  assert x == y;
}
",
            "distinct subset type arguments keep distinct Boogie type tags",
        );
    }

    #[test]
    fn wave2o_seq_index_no_matching_loop_field_trigger() {
        assert_verify_ok(
            &[],
            r"
class Node {
  var children: seq<Node>
  var childrenVisited: int
}

method CheckStack(s: seq<Node>)
  modifies set n | n in s
  requires forall k :: 0 <= k < |s| ==> 0 <= s[k].childrenVisited < |s[k].children|
  requires forall k {:matchinglooprewrite false} :: 0 < k < |s| ==>
    s[k].children[s[k].childrenVisited] == s[k - 1]
{
  if |s| > 1 {
    assert s[1].children[s[1].childrenVisited] == s[0];
    assume forall k {:matchinglooprewrite false} :: 0 <= k < |s| - 1 ==>
      old(s[k].children)[s[k].childrenVisited] == s[k + 1];
    assert old(s[0].children)[s[0].childrenVisited] == s[1];
  }
}
",
            "quantifier with {:matchinglooprewrite false} avoids Seq#Index matching loop via field trigger",
        );
    }

    #[test]
    fn wave2p_calc_eq_then_neq_contradiction() {
        assert_verify_ok(
            &[],
            r"
ghost function f(s: seq<int>): seq<int> { [] }
lemma CalcNeq(a: seq<int>)
  requires |a| == 1 && a == f(a)
  ensures a == []
{
  calc {
    a;
  ==
    f(a);
  ==
    [];
  !=
    a;
  }
}
",
            "calc chain with == steps ending in != concludes LHS != RHS",
        );
    }

    #[test]
    fn wave2p_induction3_comm_add_dual_fuel() {
        assert_verify_ok(
            &["--induction=3"],
            r"
datatype Nat = Zero | Suc(Nat)

function add(x: Nat, y: Nat): Nat {
  match x
  case Zero => y
  case Suc(x') => Suc(add(x', y))
}

function add_alt(x: Nat, y: Nat): Nat {
  match y
  case Zero => x
  case Suc(y') => Suc(add_alt(x, y'))
}

lemma CommAdd()
  ensures forall m, n :: add(m, n) == add(n, m)
{
  assert forall m, n :: add(m, n) == add(n, m);
}
",
            "assert forall induction=3 proves commutativity via dual-fuel lexicographic IH",
        );
    }

    #[test]
    fn wave2p_nonlinear_mul_mod_congruence() {
        assert_verify_ok(
            &[],
            r"
lemma ModProp(n: int, k: int, base: int)
  requires 2 <= base
  ensures (n + base * k) % base == n % base

lemma CalcNonlinearMod(x: int, a1: int, base: int)
  requires 2 <= base && -base < x < 0
  ensures (x + base * a1) % base == x + base
{
  var a1m := a1 - 1;
  calc {
    (x + base * a1) % base;
  == { assert base * a1 == base + base * a1m; }
    ((x + base) + base * a1m) % base;
  == { ModProp(x + base, a1m, base); }
    (x + base) % base;
  ==
    x + base;
  }
}
",
            "nonlinear mul/mod lowering via Mul/Mod helpers solves modular calc fast",
        );
    }

    #[test]
    fn wave2q_manual_triggers_synth_lemma_ih() {
        assert_verify_ok(
            &["--manual-triggers"],
            r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

ghost function multiset_of<T>(xs: List<T>): multiset<T> {
  match xs
  case Nil => multiset{}
  case Cons(a, ys) => multiset{a} + multiset_of(ys)
}

ghost function append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs
  case Nil => ys
  case Cons(a, xs') => Cons(a, append(xs', ys))
}

function merge(xs: List<int>, ys: List<int>): List<int> {
  match xs
  case Nil => ys
  case Cons(a, xs') =>
    match ys
    case Nil => xs
    case Cons(b, ys') =>
      if a <= b then Cons(a, merge(xs', ys)) else Cons(b, merge(xs, ys'))
}

ghost predicate sorted(xs: List<int>) {
  match xs
  case Nil => true
  case Cons(a, ys) =>
    (forall y :: y in multiset_of(ys) ==> a <= y) && sorted(ys)
}

ghost function filter(g: int, xs: List<int>): List<int> {
  match xs
  case Nil => Nil
  case Cons(b, ys) => if g == b then Cons(b, filter(g, ys)) else filter(g, ys)
}

lemma append_Nil(xs: List<int>)
  ensures append(xs, Nil) == xs
{
}

lemma sorted_merge(xs: List<int>, ys: List<int>)
  requires sorted(xs) && sorted(ys)
  ensures sorted(merge(xs, ys))
{
}

lemma filter_append_notBelow(g: int, b: int, xs: List<int>, ys: List<int>)
  requires sorted(xs)
  requires xs.Cons? ==> !(xs.head <= b)
  ensures filter(g, Cons(b, append(xs, ys))) == filter(g, append(xs, Cons(b, ys)))
{
}

lemma stable_merge(g: int, xs: List<int>, ys: List<int>)
  requires sorted(xs)
  ensures filter(g, merge(xs, ys)) == filter(g, append(xs, ys))
{
  match xs {
    case Nil =>
    case Cons(a, xs') =>
      match ys {
        case Nil =>
          append_Nil(xs);
        case Cons(b, ys') =>
          if a <= b {
          } else {
            stable_merge(g, xs, ys');
            filter_append_notBelow(g, b, xs, ys');
          }
      }
  }
}
",
            "manual-triggers synthesizes triggers for compiler IHs, MultiSet#Union membership, and empty-if branching lemmas",
        );
    }

    #[test]
    fn wave2q_explicit_decreases_expr_lemma_induction() {
        assert_verify_ok(
            &["--manual-triggers"],
            r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

ghost function length<T>(xs: List<T>): nat {
  match xs
  case Nil => 0
  case Cons(_, ys) => 1 + length(ys)
}

function reduce(xs: List<int>): int {
  match xs
  case Nil => 0
  case Cons(h, t) => h + reduce(t)
}

function step(xs: List<int>): List<int>
  requires xs.Cons? && xs.tail.Cons?
  ensures length(step(xs)) < length(xs)
  ensures step(xs).Cons?
  ensures reduce(step(xs)) == reduce(xs)
{
  Cons(xs.head + xs.tail.head, xs.tail.tail)
}

function fold_steps(xs: List<int>): int
  requires xs.Cons?
  decreases length(xs)
{
  if xs.tail == Nil then xs.head else fold_steps(step(xs))
}

lemma fold_steps_sum(xs: List<int>)
  requires xs.Cons?
  ensures fold_steps(xs) == reduce(xs)
  decreases length(xs)
{
  if xs.tail != Nil {
    assert length(step(xs)) < length(xs);
  }
}
",
            "lemma with explicit decreases expr like decreases length(xs) synthesizes well-founded IH",
        );
    }

    #[test]
    fn wave2q_ordinal_limit_and_least_predicate_lemma() {
        assert_verify_ok(
            &["--manual-triggers"],
            r"
datatype com = Skip | Seq(com, com)

least predicate reaches(c: com, s: int, t: int) {
  match c
  case Skip => s == t
  case Seq(c0, c1) => exists m :: reaches(c0, s, m) && reaches(c1, m, t)
}

lemma LimitWitness(k: ORDINAL, c: com, s: int, t: int)
  requires k.IsLimit && 0 < k && reaches#[k](c, s, t)
  ensures exists m :: m < k && reaches#[m](c, s, t)
{
}

lemma NotLimitOffsetPos(k: ORDINAL)
  requires !k.IsLimit
  ensures k.Offset > 0
{
}

least lemma ReachesIdentity(c: com, s: int, t: int)
  requires reaches(c, s, t)
  ensures c == Skip ==> s == t
{
}

lemma ReachesDetAux(k: ORDINAL, k': ORDINAL, c: com, s: int, t: int, t': int)
  requires reaches#[k](c, s, t) && reaches#[k'](c, s, t')
  ensures t == t'
{
}
",
            "ORD#IsLimit equivalence, limit-ordinal least predicate witness, least lemma IH, and ORDINAL auto-induction",
        );
    }

    #[test]
    fn wave2q_existential_map_semi_associativity() {
        assert_verify_ok(
            &["--manual-triggers"],
            r"
datatype com = Skip | Seq(com, com)
type state = map<string, int>

least predicate big_step(c: com, s: state, t: state) {
  match c
  case Skip => s == t
  case Seq(c0, c1) => exists s' :: big_step(c0, s, s') && big_step(c1, s', t)
}

lemma SemiAssociativity(c0: com, c1: com, c2: com, s: state, t: state)
  ensures big_step(Seq(Seq(c0, c1), c2), s, t) == big_step(Seq(c0, Seq(c1, c2)), s, t)
{
}
",
            "$IsMap existential quantifier binder guard enables E-matching for Seq semi-associativity over maps",
        );
    }

    #[test]
    fn wave2q_map_comprehension_quantifier_guard() {
        assert_verify_ok(
            &[],
            r"
ghost function M1(f: map<int, bool>, i: int): bool

ghost function M2(f: map<int, bool>, i: int): bool
{
  M1(map j | j in f :: f[j], i)
}

lemma L(f: map<int, bool>, i: int)
  requires i in f
  requires M2(f, i)
  requires forall j: int, f: map<int, bool> :: M1(f, j) == (j in f && f[j])
{
  assert f[i];
}
",
            "map comprehension establishes $IsMap closure so quantified map axioms still instantiate",
        );
    }
}
