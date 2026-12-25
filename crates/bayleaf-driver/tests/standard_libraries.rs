//! Programs that use the standard libraries. The expected results are those of Dafny.

mod audit_support;

use audit_support::check_with;

/// The library has replaceable modules. Their types have code only in the replacing modules.
#[test]
fn run_with_the_standard_libraries() {
    let src = r#"import opened Std.Wrappers
import Std.Collections.Seq
method Main() {
  var o: Option<int> := Some(3);
  print o, " ", Seq.Reverse([1, 2, 3]), "\n";
}
"#;
    let expected = "Wrappers.Option.Some(3) [3, 2, 1]\n";
    check_with(
        &["js", "py", "go"],
        &["--standard-libraries"],
        src,
        expected,
    );
}
