//! A collection display checks its elements, then the conversion to the declared type.
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str, expected: ExitValue, text: &str) {
    for isolated in ["--isolate-assertions:false", "--isolate-assertions:true"] {
        let options = parse_cli_args([
            "verify",
            "--stdin",
            "--no-cache",
            "--show-snippets:false",
            isolated,
        ])
        .expect("verification options");
        let mut out = Vec::new();
        let result = run_with_options(&options, Some(source.to_owned()), &mut out);
        let output = String::from_utf8(out).expect("diagnostics");
        assert_eq!(result, expected, "{source}\n{output}");
        assert_eq!(output, text, "{source} {isolated}");
    }
}

#[test]
fn ordinary_displays_do_not_need_a_boxing_proof() {
    verify(
        "const Values := {2, 3, 5}\nconst Vowels: set<char> := {'a','i'}\nconst Symbols: iset<int> := iset{1, 2}\n",
        ExitValue::Success,
        "\nDafny program verifier finished with 0 verified, 0 errors\n",
    );
    verify(
        "const Values: set<int> := {1, 3 / 0}\n",
        ExitValue::VerificationError,
        "<stdin>(1,32): Error: possible division by zero\n\nDafny program verifier finished with 0 verified, 1 error\n",
    );
}

#[test]
fn a_numeric_display_checks_all_elements_in_one_conversion() {
    verify(
        "const Values: set<nat> := {1, 2}\n",
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    verify(
        "const Values: set<nat> := {1, -2}\n",
        ExitValue::VerificationError,
        "<stdin>(1,26): Error: value of expression (of type 'set<int>') is not known to be an instance of type 'set<nat>'\n\nDafny program verifier finished with 0 verified, 1 error\n",
    );
}
