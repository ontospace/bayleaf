//! Verification and source locations checked against the pinned Dafny CLI.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

#[test]
fn an_open_type_argument_follows_a_later_nullable_assignment() {
    let source = r"class Link {
  var tail: Link?
  constructor () { tail := null; }
  function Pass<T>(item: T): T { item }
  function Wrap<T>(item: T): seq<T> { [item] }
  method InferBeforeWrite() {
    var head := this;
    var result := Wrap(Pass(head));
    head := tail;
  }
  method UseNullableValue()
    requires tail == null
  {
    var source := this;
    source := tail;
    var result := Wrap(Pass(source));
    assert result[0] == null;
  }
  method ExplicitGuarded(arg: Link?) {
    if arg != null {
      var result := Pass<Link>(arg);
    }
  }
  method ExplicitUnguarded(arg: Link?) {
    var result := Pass<Link>(arg);
  }
  method NonNullDestination(arg: Link?) {
    var result: Link := Pass(arg);
  }
}
";
    let (exit, output) = cli(
        &["verify", "--stdin", "--no-cache", "--show-snippets:false"],
        Some(source),
    );
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    let nonnull = "value of expression (of type 'Link?') is not known to be an instance of type 'Link', because it could not be proved to be non-null";
    assert_eq!(
        output,
        format!(
            "<stdin>(25,29): Error: {nonnull}\n<stdin>(28,28): Error: {nonnull}\n\nDafny program verifier finished with 2 verified, 2 errors\n"
        )
    );
}

#[test]
fn a_while_termination_check_uses_the_keyword_range() {
    let source = r"method Bad(n:int) {
  var i := n;
  while i > 0 decreases i { i := i + 1; }
}
method Good(n:int) {
  var i := n;
  while i > 0 decreases i { i := i - 1; }
}
method BadInferred(n:int) {
  var i := n;
  while i > 0 { i := i + 1; }
}
method Alternative(n:int) {
  var i := n;
  while decreases i { case i > 0 => i := i + 1; }
}
method Unbounded() {
  for i := 0 to * decreases i { }
}
";
    let expected = r"<stdin>(3,2): Error: decreases expression could not be proved to decrease
  |
3 |   while i > 0 decreases i { i := i + 1; }
  |   ^^^^^

<stdin>(11,2): Error: cannot prove termination; try supplying a decreases clause for the loop
   |
11 |   while i > 0 { i := i + 1; }
   |   ^^^^^

<stdin>(15,2): Error: decreases expression could not be proved to decrease
   |
15 |   while decreases i { case i > 0 => i := i + 1; }
   |   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

<stdin>(18,2): Error: decreases expression could not be proved to decrease
   |
18 |   for i := 0 to * decreases i { }
   |   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^


Dafny program verifier finished with 1 verified, 4 errors
";
    let (exit, output) = cli(
        &["verify", "--stdin", "--no-cache", "--show-snippets:true"],
        Some(source),
    );
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert_eq!(output, expected);
}
