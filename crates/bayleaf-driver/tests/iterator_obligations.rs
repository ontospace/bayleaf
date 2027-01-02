//! Public verification of iterator bodies, including the checks that the
//! pinned Dafny verifier misses in a refinement. See KNOWN_BUGS.md.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

const EMPTY: &str = r#"iterator It() yields (y: int)
  ensures false
{
}

method Main() {
  var it := new It();
  var more := it.MoveNext();
  assert more;
  print more, "\n";
}
"#;

const REFINED: &str = r#"abstract module A {
  iterator I() yields (x: int)
}

module B refines A {
  iterator I ...
  {
    assert 1 == 2;
    yield 5;
  }

  method Main() {
    var it := new I();
    var more := it.MoveNext();
    if more { print it.x, "\n"; }
  }
}
"#;

const LEGACY: &[&str] = &[
    "--type-system-refresh=false",
    "--general-traits=legacy",
    "--general-newtypes=false",
];

fn check(source: &str, flags: &[&str], verified: usize, error: Option<&str>) {
    let args = ["verify", "--no-cache", "--stdin", "--show-snippets:false"];
    let (exit, output) = cli(&[args.as_slice(), flags].concat(), Some(source));
    let (expected, errors, diagnostic) = error
        .map_or((ExitValue::Success, "0 errors", ""), |message| {
            (ExitValue::VerificationError, "1 error", message)
        });
    assert_eq!(exit, expected, "{output}");
    assert_eq!(
        output,
        format!(
            "{diagnostic}\nDafny program verifier finished with {verified} verified, {errors}\n"
        )
    );
}

#[test]
fn an_empty_body_must_establish_the_contract_used_by_move_next() {
    for flags in [LEGACY, &[][..]] {
        check(
            EMPTY,
            flags,
            2,
            Some(
                "<stdin>(3,0): Error: a postcondition could not be proved on this return path\n\
             <stdin>(2,10): Related location: this is the postcondition that could not be proved\n",
            ),
        );
    }
    let contract = EMPTY.replace("ensures false", "yield ensures false\n  ensures |ys| == 0");
    check(
        &contract,
        &[],
        2,
        Some("<stdin>(10,2): Error: assertion could not be proved\n"),
    );
    let valid = contract.replace("assert more;", "assert !more;");
    check(&valid, &[], 3, None);
    check(&valid, &["--isolate-assertions"], 6, None);
}

#[test]
fn the_implicit_exit_uses_only_the_opening_brace() {
    let source = "iterator E() yields (q:int) ensures |qs| != 0 {}\n";
    let (exit, text) = cli(&["verify", "--stdin", "--no-cache"], Some(source));
    assert_eq!(exit, ExitValue::VerificationError, "{text}");
    assert_eq!(
        text,
        "<stdin>(1,46): Error: a postcondition could not be proved on this return path
  |
1 | iterator E() yields (q:int) ensures |qs| != 0 {}
  |                                               ^

<stdin>(1,41): Related location: this is the postcondition that could not be proved
  |
1 | iterator E() yields (q:int) ensures |qs| != 0 {}
  |                                          ^^


Dafny program verifier finished with 1 verified, 1 error
"
    );
}

#[test]
fn a_new_body_is_checked_even_with_a_copied_signature() {
    let valid = REFINED.replace("1 == 2", "1 == 1");
    let error = "<stdin>(8,4): Error: assertion could not be proved\n";
    for (flags, count) in [
        (&[][..], 2),
        (LEGACY, 2),
        (&["--isolate-assertions"][..], 5),
        (&["--filter-symbol=B.I"][..], 0),
    ] {
        check(REFINED, flags, count, Some(error));
        check(&valid, flags, count, None);
    }
    check(REFINED, &["--filter-symbol=B.Main"], 1, None);
}

#[test]
fn an_inherited_signature_does_not_hide_a_successful_body_from_the_log() {
    let file = std::env::temp_dir().join(format!("bayleaf-iterator-{}.txt", std::process::id()));
    let format = format!("text;LogFileName={}", file.display());
    let valid = REFINED.replace("1 == 2", "1 == 1");
    check(&valid, &["--log-format", &format], 2, None);
    let log = std::fs::read_to_string(&file).expect("verification log");
    std::fs::remove_file(file).expect("clean verification log");
    let (_, task) = log
        .split_once("Results for B.I (correctness)")
        .expect("refining implementation");
    let batch = task.split("Results for").next().expect("first report");
    assert!(batch.contains("Overall outcome: Correct"), "{log}");
    assert!(
        batch.contains("<stdin>(8,5): assertion could not be proved"),
        "{log}"
    );
}

#[test]
fn the_first_body_in_a_chain_must_establish_both_inherited_contracts() {
    let valid = "abstract module Foundation {
  iterator Values(n:int) yields (x:int) requires n >= 0 yield ensures x == n
}
abstract module Layer refines Foundation {
  iterator Values ... ensures |xs| == 1
}
module Final refines Layer {
  iterator Values ... { yield n; }
}
";
    check(valid, &[], 1, None);
    check(
        &valid.replace("yield n;", "yield n + 1;"),
        &[],
        1,
        Some(
            "<stdin>(8,24): Error: possible violation of yield-ensures condition\n\
         <stdin>(2,72): Related location: this is the yield ensures that could not be proved\n",
        ),
    );
    check(
        &valid.replace("== 1", "== 2"),
        &[],
        1,
        Some(
            "<stdin>(8,22): Error: a postcondition could not be proved on this return path\n\
         <stdin>(5,35): Related location: this is the postcondition that could not be proved\n",
        ),
    );
}

#[test]
fn a_new_yield_postcondition_must_hold_at_an_inherited_yield() {
    let source = "abstract module A {
  iterator I() yields (x: int) { yield 1; }
}
module B refines A {
  iterator I ... yield ensures x == 2
}
";
    check(
        source,
        &[],
        2,
        Some(
            "<stdin>(2,33): Error: possible violation of yield-ensures condition\n\
         <stdin>(5,33): Related location: this is the yield ensures that could not be proved\n\
         <stdin>(4,7): Related location: refining module\n",
        ),
    );
    check(&source.replace("== 2", "== 1"), &[], 2, None);
}

#[test]
fn move_next_checks_the_whole_frame_as_one_obligation() {
    let valid = "iterator Values() yields (n:int) { yield 3; }
method Complete(xs: Values)
  requires xs.Valid()
  modifies xs, xs._new, xs._modifies
{
  var more := xs.MoveNext();
}
";
    let flags = &["--isolate-assertions"];
    check(valid, flags, 8, None);
    for part in [", xs._new", ", xs._modifies"] {
        check(
            &valid.replace(part, ""),
            flags,
            6,
            Some(
                "<stdin>(6,25): Error: modified object in call could not be proved to be in the current modifies clause\n",
            ),
        );
    }
}

#[test]
fn run_reports_the_new_body_and_preserves_implicit_return_diagnostics() {
    let args = ["run", "--target:py", "--stdin", "--no-cache"];
    let (exit, text) = cli(&args, Some(REFINED));
    assert_eq!(exit, ExitValue::VerificationError, "{text}");
    assert_eq!(
        text,
        "<stdin>(8,4): Error: assertion could not be proved
  |
8 |     assert 1 == 2;
  |     ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
"
    );
    let (exit, text) = cli(&args, Some(EMPTY));
    assert_eq!(exit, ExitValue::VerificationError, "{text}");
    assert_eq!(
        text,
        "<stdin>(3,0): Error: a postcondition could not be proved on this return path
No Dafny location information, so snippet can't be generated.
<stdin>(2,10): Related location: this is the postcondition that could not be proved
  |
2 |   ensures false
  |           ^^^^^


Dafny program verifier finished with 2 verified, 1 error
"
    );
    let explicit = "method Main() ensures false { return; }";
    let (exit, text) = cli(&args, Some(explicit));
    assert_eq!(exit, ExitValue::VerificationError, "{text}");
    assert!(
        text.contains("1 | method Main() ensures false { return; }"),
        "{text}"
    );
    assert!(!text.contains("No Dafny location information"), "{text}");
    let valid = REFINED.replace("1 == 2", "1 == 1");
    let (exit, text) = cli(&args, Some(&valid));
    assert_eq!(exit, ExitValue::Success, "{text}");
    assert_eq!(
        text,
        "\nDafny program verifier finished with 3 verified, 0 errors\n5\n"
    );
}
