//! Diagnostics for allocation and iterator statements in both type systems.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(src: &str, legacy: bool, exit: ExitValue, expected: &str) {
    let mut args = vec!["verify", "--no-cache", "--stdin", "--show-snippets:false"];
    if legacy {
        args.extend([
            "--type-system-refresh:false",
            "--general-newtypes:false",
            "--general-traits=legacy",
        ]);
    }
    let options = parse_cli_args(args).expect("options");
    let mut out = Vec::new();
    let actual = run_with_options(&options, Some(src.to_owned()), &mut out);
    let text = String::from_utf8(out).expect("output");
    assert_eq!(actual, exit, "{text}");
    assert_eq!(text, expected);
}

#[test]
fn omitted_required_parameters_preserve_the_constructor_and_the_default() {
    let source =
        "class C { constructor (p: int, q: int := 1) {} }\nmethod Calls() { var c := new C(); }";
    check(
        source,
        false,
        ExitValue::DafnyError,
        "<stdin>(2,26): Error: wrong number of arguments (constructor '_ctor' expects at least 1, got 0)\n1 resolution/type errors detected in <stdin>\n",
    );
    check(
        source,
        true,
        ExitValue::DafnyError,
        "<stdin>(2,26): Error: wrong number of arguments (got 0, but constructor '_ctor' expects at least 1: (p: int, q: int))\n1 resolution/type errors detected in <stdin>\n",
    );
}

#[test]
fn yield_and_return_are_checked_in_their_enclosing_iterator() {
    check(
        "iterator Wrong() yields (n: nat) { yield true; }
iterator Missing() { yield 1; }
iterator Stop() { return; }",
        false,
        ExitValue::DafnyError,
        "<stdin>(1,41): Error: boolean literal used as if it had type int
<stdin>(2,21): Error: number of yield parameters does not match declaration (found 1, expected 0)
<stdin>(3,18): Error: return statement is allowed only in method
3 resolution/type errors detected in <stdin>
",
    );
}

#[test]
fn valid_yield_and_allocation_preserve_their_proofs() {
    check(
        "method Good() {
  var a := new int[1];
  assert a.Length == 1;
}
iterator Empty() yields (n: nat) { yield 1; }",
        false,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
}
