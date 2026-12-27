//! Findings of the bug audit in the parser (package WP-30). The expected diagnostics are those
//! of Dafny 4.11.0.
#![allow(
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::literal_string_with_formatting_args
)]

use std::fmt::Write as _;
use std::fs;
use std::sync::atomic::{AtomicU32, Ordering};

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

/// What Dafny does with a program. A diagnostic starts at its `(line,column)`.
enum Verdict {
    /// The parser reports exactly these errors and warnings.
    Rejected(&'static [&'static str]),
    /// The program parses with these warnings of the parser, and they fail the command.
    Warned(&'static [&'static str]),
    /// The program resolves without a diagnostic.
    Accepted,
    /// The program parses; what the resolver says is not the subject here.
    Parsed,
}
use Verdict::{Accepted, Parsed, Rejected, Warned};

fn run(args: &[&str], src: &str) -> (ExitValue, String) {
    let mut full = args.to_vec();
    if !full.iter().any(|a| a.contains("general-traits")) {
        full.push("--general-traits=legacy");
    }
    if !full.iter().any(|a| a.contains("type-system-refresh")) {
        full.push("--type-system-refresh=false");
    }
    if !full.iter().any(|a| a.contains("general-newtypes")) {
        full.push("--general-newtypes=false");
    }
    let opts = parse_cli_args(&full).unwrap();
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8(out).unwrap())
}

/// The first line of each error and warning, without the file name.
fn diagnostics(out: &str) -> Vec<&str> {
    out.lines()
        .filter(|line| line.contains("): Error: ") || line.contains("): Warning: "))
        .map(|line| line.trim_start_matches(|c| c != '('))
        .collect()
}

fn check(cases: &[(&str, Verdict)]) {
    let mut wrong = String::new();
    for (src, verdict) in cases {
        // The files that Dafny checked end with a line end.
        let (exit, out) = run(&["resolve", "--stdin"], &format!("{src}\n"));
        let found = diagnostics(&out);
        let has_parse_errors = out.contains(" parse errors detected in ");
        let ok = match verdict {
            Rejected(expected) => {
                let errors = expected.iter().filter(|d| d.contains("): Error: ")).count();
                found == *expected
                    && out.contains(&format!("{errors} parse errors detected in "))
                    && exit == ExitValue::DafnyError
            }
            Warned(expected) => {
                expected.iter().all(|d| found.contains(d))
                    && !has_parse_errors
                    && exit == ExitValue::DafnyError
            }
            Accepted => found.is_empty() && exit == ExitValue::Success,
            Parsed => !has_parse_errors,
        };
        if !ok {
            let _ = writeln!(wrong, "--- {src}\n{out}(exit {exit:?})");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// A method and a variable with the name `hide`.
#[test]
fn bug_d_047_hide_calls_are_verified() {
    let args = ["verify", "--no-cache", "--stdin"];
    let (exit, out) = run(
        &args,
        "method hide() requires false {}\nmethod M() {\n  hide();\n}\n",
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    let (exit, out) = run(&args, "method M() { var hide := 1; hide := 2; }\n");
    assert_eq!(exit, ExitValue::Success, "{out}");
}

#[test]
fn warnings_are_silenced_by_their_options() {
    let src = "method N()\n  ensures true;\n{}\n";
    let warning = "(2,14): Warning: deprecated style: a semi-colon is not needed here";
    let (exit, out) = run(&["resolve", "--stdin"], src);
    assert_eq!(diagnostics(&out), [warning]);
    assert_eq!(exit, ExitValue::DafnyError);
    let (exit, out) = run(&["resolve", "--stdin", "--allow-warnings"], src);
    assert_eq!(diagnostics(&out), [warning]);
    assert_eq!(exit, ExitValue::Success);
    let (exit, out) = run(&["resolve", "--stdin", "--allow-deprecation"], src);
    assert_eq!(diagnostics(&out), [] as [&str; 0]);
    assert_eq!(exit, ExitValue::Success);
}

/// Illegal declaration modifiers.
#[test]
fn bug_d_043_illegal_modifiers() {
    check(&[
        (
            r"abstract const c1 := 1
static const c2 := 1
opaque const c3 := 1
ghost const c4 := 1
replaceable const c5 := 1
abstract function f1(): int { 1 }
static function f2(): int { 1 }
ghost function f3(): int { 1 }
opaque function f4(): int { 1 }
abstract predicate p1() { true }
static predicate p2() { true }
ghost least predicate p3() { true }
abstract greatest predicate p4() { true }
static least predicate p5() { true }
opaque least predicate p6() { true }
ghost twostate function t1(): int { 1 }
abstract twostate predicate t2() { true }
ghost function b1(): int { 1 } by method { return 1; }
ghost predicate b2() { true } by method { return true; }
abstract function b3(): int { 1 } by method { return 1; }
abstract method m1() {}
ghost method m2() {}
static method m3() {}
opaque method m4() {}
ghost lemma l1() {}
abstract lemma l2() {}
opaque lemma l3() {}
static lemma l4() {}
ghost least lemma l5() {}
opaque greatest lemma l6() {}
ghost twostate lemma l7() {}
replaceable twostate lemma l8() {}",
            Rejected(&[
                "(1,0): Error: a field cannot be declared 'abstract'",
                "(2,0): Warning: module-level const declarations are always non-instance, so the 'static' keyword is not allowed here",
                "(5,0): Error: a field cannot be declared 'replaceable'",
                "(6,0): Error: a function cannot be declared 'abstract'",
                "(7,0): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
                "(10,0): Error: a predicate cannot be declared 'abstract'",
                "(11,0): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
                "(12,0): Error: a least function cannot be declared 'ghost' (it is 'ghost' by default)",
                "(13,0): Error: a greatest function cannot be declared 'abstract'",
                "(14,0): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
                "(16,0): Error: a twostate function cannot be declared 'ghost' (it is 'ghost' by default)",
                "(17,0): Error: a twostate predicate cannot be declared 'abstract'",
                "(18,0): Error: a function-by-method has a ghost function body and a non-ghost method body; a function-by-method declaration does not use the 'ghost' keyword.",
                "(19,0): Error: a predicate-by-method has a ghost function body and a non-ghost method body; a predicate-by-method declaration does not use the 'ghost' keyword.",
                "(20,0): Error: a function-by-method cannot be declared 'abstract'",
                "(21,0): Error: a method cannot be declared 'abstract'",
                "(23,0): Warning: module-level methods are always non-instance, so the 'static' keyword is not allowed here",
                "(24,0): Error: a method cannot be declared 'opaque'",
                "(25,0): Error: a lemma cannot be declared 'ghost' (it is 'ghost' by default)",
                "(26,0): Error: a lemma cannot be declared 'abstract'",
                "(27,0): Error: a lemma cannot be declared 'opaque'",
                "(28,0): Warning: module-level methods are always non-instance, so the 'static' keyword is not allowed here",
                "(29,0): Error: a least lemma cannot be declared 'ghost' (it is 'ghost' by default)",
                "(30,0): Error: a greatest lemma cannot be declared 'opaque'",
                "(31,0): Error: a two-state lemma cannot be declared 'ghost' (it is 'ghost' by default)",
                "(32,0): Error: a two-state lemma cannot be declared 'replaceable'",
            ]),
        ),
        (
            r"class K {
  static var a: int
  opaque var b: int
  ghost var c: int
  abstract var d: int
  ghost static var e: int
  static const f := 1
  opaque const g := 1
  ghost const h := 1
  abstract const i := 1
  static constructor A() {}
  opaque constructor B() {}
  ghost constructor C() {}
  abstract constructor () {}
  static method m() {}
  static function n(): int { 1 }
  abstract function o(): int { 1 }
  opaque method p() {}
  static lemma q() {}
  static ghost opaque function r(): int { 1 }
}
trait Tr {
  constructor () {}
  static constructor X() {}
}
datatype D = D {
  constructor () {}
  abstract method m() {}
}
constructor Z() {}",
            Rejected(&[
                "(2,2): Error: a field cannot be declared 'static'",
                "(3,2): Error: a field cannot be declared 'opaque'",
                "(5,2): Error: a field cannot be declared 'abstract'",
                "(6,8): Error: a field cannot be declared 'static'",
                "(10,2): Error: a field cannot be declared 'abstract'",
                "(11,2): Error: a constructor cannot be declared 'static'",
                "(12,2): Error: a constructor cannot be declared 'opaque'",
                "(14,2): Error: a constructor cannot be declared 'abstract'",
                "(17,2): Error: a function cannot be declared 'abstract'",
                "(18,2): Error: a method cannot be declared 'opaque'",
                "(24,2): Error: a constructor cannot be declared 'static'",
                "(27,2): Error: constructors are allowed only in classes",
                "(27,14): Error: a method must be given a name (expecting identifier)",
                "(28,2): Error: a method cannot be declared 'abstract'",
                "(30,0): Error: constructors are allowed only in classes",
            ]),
        ),
        (
            r"ghost ghost method N() {}
static static function f(): int { 1 }
abstract abstract module M {}
opaque opaque ghost opaque function g(): int { 1 }
replaceable replaceable module R {}
ghost ghost ghost class C { ghost ghost var x: int }",
            Rejected(&[
                "(1,6): Error: Duplicate declaration modifier: ghost",
                "(2,7): Error: Duplicate declaration modifier: static",
                "(2,7): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
                "(3,9): Error: Duplicate declaration modifier: abstract",
                "(4,7): Error: Duplicate declaration modifier: opaque",
                "(4,20): Error: Duplicate declaration modifier: opaque",
                "(5,12): Error: Duplicate declaration modifier: replaceable",
                "(6,6): Error: Duplicate declaration modifier: ghost",
                "(6,12): Error: Duplicate declaration modifier: ghost",
                "(6,12): Error: a class cannot be declared 'ghost'",
                "(6,34): Error: Duplicate declaration modifier: ghost",
            ]),
        ),
        (
            "static static method N() {}",
            Rejected(&[
                "(1,7): Error: Duplicate declaration modifier: static",
                "(1,7): Warning: module-level methods are always non-instance, so the 'static' keyword is not allowed here",
            ]),
        ),
        (
            "class C { static static method N() {} ghost static ghost const c := 1 }",
            Rejected(&[
                "(1,17): Error: Duplicate declaration modifier: static",
                "(1,51): Error: Duplicate declaration modifier: ghost",
            ]),
        ),
        (
            "static function f(): int { 1 }",
            Warned(&[
                "(1,0): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
            ]),
        ),
        (
            "static method f() { }",
            Warned(&[
                "(1,0): Warning: module-level methods are always non-instance, so the 'static' keyword is not allowed here",
            ]),
        ),
        (
            "static const f := 1",
            Warned(&[
                "(1,0): Warning: module-level const declarations are always non-instance, so the 'static' keyword is not allowed here",
            ]),
        ),
        (
            "static class C {}",
            Rejected(&["(1,0): Error: a class cannot be declared 'static'"]),
        ),
        (
            "abstract method M() {}",
            Rejected(&["(1,0): Error: a method cannot be declared 'abstract'"]),
        ),
        (
            "least function f(x: int): bool { f(x + 1) }",
            Rejected(&["(1,6): Error: predicate expected"]),
        ),
        (
            "least method f(x: int) { }",
            Rejected(&["(1,6): Error: predicate expected"]),
        ),
        (
            "greatest function f(x: int): bool { f(x + 1) }",
            Rejected(&["(1,9): Error: predicate expected"]),
        ),
        (
            "greatest method f(x: int) { }",
            Rejected(&["(1,9): Error: predicate expected"]),
        ),
        (
            "inductive method f(x: int) { }",
            Rejected(&[
                "(1,0): Warning: the old keyword phrase 'inductive predicate' has been renamed to 'least predicate'",
                "(1,10): Error: predicate expected",
            ]),
        ),
        (
            "inductive function f(x: int): bool { true }",
            Rejected(&[
                "(1,0): Warning: the old keyword phrase 'inductive predicate' has been renamed to 'least predicate'",
                "(1,10): Error: predicate expected",
            ]),
        ),
        ("inductive predicate f(x: int) { true }", Parsed),
        (
            r"inductive predicate g(x: int) { true }
inductive lemma f(x: int) { }",
            Parsed,
        ),
        (
            "twostate method f(x: int) { }",
            Rejected(&[
                "(1,9): Error: lemma expected",
                "(1,9): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "twostate class C { }",
            Rejected(&[
                "(1,9): Error: lemma expected",
                "(1,9): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "least class C { }",
            Rejected(&["(1,6): Error: predicate expected"]),
        ),
        (
            r"method A() {}
greatest class C { }
method B() {}",
            Rejected(&["(2,9): Error: predicate expected"]),
        ),
        (
            "inductive class C { }",
            Rejected(&[
                "(1,0): Warning: the old keyword phrase 'inductive predicate' has been renamed to 'least predicate'",
                "(1,10): Error: predicate expected",
            ]),
        ),
        (
            "twostate least predicate P() { true }",
            Rejected(&["(1,9): Error: lemma expected"]),
        ),
        (
            "class C { twostate constructor () {} }",
            Rejected(&[
                "(1,19): Error: lemma expected",
                "(1,19): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "least const c := 1",
            Rejected(&["(1,6): Error: predicate expected"]),
        ),
        (
            "least ghost predicate c() { true }",
            Rejected(&["(1,6): Error: predicate expected"]),
        ),
        (
            "twostate opaque function c(): int { 1 }",
            Rejected(&[
                "(1,9): Error: lemma expected",
                "(1,9): Warning: opaque is deprecated as an identifier. It will soon become a reserved word. Use a different name.",
            ]),
        ),
        ("copredicate P(x: int) { true }", Parsed),
        (
            r"greatest predicate P(x: int) { true }
colemma L(x: int) ensures P(x) { }",
            Parsed,
        ),
        (
            "ghost static copredicate P(x: int) { true }",
            Rejected(&[
                "(1,6): Warning: module-level functions are always non-instance, so the 'static' keyword is not allowed here",
                "(1,13): Warning: the old keyword 'copredicate' has been renamed to the keyword phrase 'greatest predicate'",
                "(1,0): Error: a greatest function cannot be declared 'ghost' (it is 'ghost' by default)",
            ]),
        ),
        (
            r"greatest predicate P(x: int) { true }
abstract ghost colemma L(x: int) ensures P(x) { }",
            Rejected(&[
                "(2,15): Warning: the old keyword 'colemma' has been renamed to the keyword phrase 'greatest lemma'",
                "(2,0): Error: a greatest lemma cannot be declared 'abstract'",
                "(2,9): Error: a greatest lemma cannot be declared 'ghost' (it is 'ghost' by default)",
            ]),
        ),
        (
            "var x: int",
            Rejected(&[
                "(1,0): Error: fields are not allowed to be declared at the module level; instead, wrap the field in a 'class' declaration",
            ]),
        ),
        (
            "ghost static var x: int",
            Rejected(&[
                "(1,13): Error: fields are not allowed to be declared at the module level; instead, wrap the field in a 'class' declaration",
            ]),
        ),
        ("ghost", Rejected(&["(2,0): Error: invalid TopDecl"])),
        ("ghost 3", Rejected(&["(1,6): Error: invalid TopDecl"])),
        (
            "module M { ghost }",
            Rejected(&["(1,17): Error: invalid TopDecl"]),
        ),
        (
            "module M { @Axiom }",
            Rejected(&["(1,18): Error: invalid TopDecl"]),
        ),
        (
            r"module A {}
ghost import A",
            Parsed,
        ),
        (
            "module A { static abstract export provides f \n function f(): int { 1 } }",
            Parsed,
        ),
        (
            "ghost ghost iterator I() {}",
            Rejected(&[
                "(1,6): Error: Duplicate declaration modifier: ghost",
                "(1,6): Error: an iterator cannot be declared 'ghost'",
            ]),
        ),
        (
            r#"module {:options "--function-syntax:3"} M {
  ghost function f(): int { 1 }
  ghost predicate g() { true }
  ghost function method h(): int { 1 }
  ghost predicate method k() { true }
}"#,
            Rejected(&[
                "(2,2): Error: a function cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)",
                "(3,2): Error: a predicate cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)",
                "(4,2): Error: a function cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)",
                "(5,2): Error: a predicate cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)",
            ]),
        ),
        (
            r"function method h(): int { 1 }
predicate method k() { true }
ghost function method h1(): int { 1 }
twostate function method h2(): int { 1 }
twostate predicate method k2() { true }
function method h3(): int { 1 } by method { return 1; }
twostate function h4(): int { 1 } by method { return 1; }
least predicate h5() { true } by method { return true; }",
            Rejected(&[
                "(1,0): Error: the phrase 'function method' is not allowed when using --function-syntax:4; to declare a compiled function, use just 'function'",
                "(2,0): Error: the phrase 'predicate method' is not allowed when using --function-syntax:4; to declare a compiled predicate, use just 'predicate'",
                "(3,6): Error: the phrase 'function method' is not allowed when using --function-syntax:4; to declare a compiled function, use just 'function'",
                "(4,18): Error: a twostate function is supported only as ghost, not as a compiled function",
                "(5,19): Error: a twostate predicate is supported only as ghost, not as a compiled predicate",
                "(6,9): Error: to use a 'by method' implementation with a function, declare 'h3' using 'function', not 'function method'",
                "(7,34): Error: a 'by method' implementation is not allowed on a twostate function",
                "(8,30): Error: a 'by method' implementation is not allowed on an extreme predicate",
            ]),
        ),
        (
            r"abstract module M { ghost opaque function f(): int { 1 } }
replaceable module R { }
class C { static ghost method N() {} ghost constructor X() {} constructor () {} opaque static ghost const c := 1  static least predicate P() {true} static twostate lemma L() {} ghost static function g(): int { 2 } static opaque ghost predicate h() { true } }
trait T { ghost var x: int static lemma l() {} static method m() {} }
greatest predicate Q() { true }
function k(): int { 1 } by method { return 1; }
opaque function k2(): int { 1 } by method { return 1; }",
            Parsed,
        ),
    ]);
}

/// Declarations without a mandatory part.
#[test]
fn bug_d_044_missing_mandatory_parts() {
    check(&[
        (
            "class C { var f }",
            Rejected(&["(1,14): Error: a mutable field must be declared with a type"]),
        ),
        (
            "class C { var f, g: int var h }",
            Rejected(&[
                "(1,14): Error: a mutable field must be declared with a type",
                "(1,28): Error: a mutable field must be declared with a type",
            ]),
        ),
        (
            "class C { var f: int := 3 }",
            Rejected(&["(1,21): Error: a mutable field may not have an initializer"]),
        ),
        (
            "class C { var f := 3 }",
            Rejected(&[
                "(1,14): Error: a mutable field must be declared with a type",
                "(1,16): Error: a mutable field may not have an initializer",
            ]),
        ),
        (
            "const c",
            Rejected(&["(1,6): Error: a const declaration must have a type or a RHS value"]),
        ),
        (
            "class C { const c const d: int ghost const e method M() {} }",
            Rejected(&[
                "(1,16): Error: a const declaration must have a type or a RHS value",
                "(1,43): Error: a const declaration must have a type or a RHS value",
            ]),
        ),
        (
            "const c = 3",
            Rejected(&["(1,8): Error: a const field should be initialized using ':=', not '='"]),
        ),
        (
            r"const
method M() {}",
            Rejected(&["(2,0): Error: expected an identifier after 'const' and any attributes"]),
        ),
        (
            "const c := ",
            Rejected(&["(2,0): Error: invalid UnaryExpression"]),
        ),
        (
            "const c;",
            Rejected(&[
                "(1,6): Error: a const declaration must have a type or a RHS value",
                "(1,7): Warning: deprecated style: a semi-colon is not needed here",
            ]),
        ),
        (
            "method M(x) {}",
            Rejected(&["(1,10): Error: colon expected"]),
        ),
        (
            "method M(x: int, y) {}",
            Rejected(&["(1,18): Error: colon expected"]),
        ),
        (
            "function M(x): int { 1 }",
            Rejected(&["(1,12): Error: colon expected"]),
        ),
        (
            "lemma M(x, y: int) {}",
            Rejected(&["(1,9): Error: colon expected"]),
        ),
        (
            "method M() returns (x) {}",
            Rejected(&["(1,21): Error: colon expected"]),
        ),
        (
            "iterator I(x) {}",
            Rejected(&["(1,12): Error: colon expected"]),
        ),
        (
            "iterator I() yields (x) {}",
            Rejected(&["(1,22): Error: colon expected"]),
        ),
        (
            "predicate P(x) { true }",
            Rejected(&["(1,13): Error: colon expected"]),
        ),
        (
            "class C { constructor (x) {} }",
            Rejected(&["(1,24): Error: colon expected"]),
        ),
        (
            "method M(x := 3) {}",
            Rejected(&["(1,11): Error: colon expected"]),
        ),
        (
            "twostate function M(new x): int { 1 }",
            Rejected(&["(1,25): Error: colon expected"]),
        ),
        (
            r"method M(x) {}
method N(x) {}",
            Rejected(&[
                "(1,10): Error: colon expected",
                "(2,10): Error: colon expected",
            ]),
        ),
        (
            "datatype D {}",
            Rejected(&["(1,11): Error: invalid DatatypeDecl"]),
        ),
        (
            r"datatype D
method M() {}",
            Rejected(&["(2,0): Error: invalid DatatypeDecl"]),
        ),
        (
            r"datatype D =
method M() {}",
            Rejected(&["(2,0): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "datatype D = {}",
            Rejected(&["(1,13): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "codatatype D<T> { method M() {} }",
            Rejected(&["(1,16): Error: invalid DatatypeDecl"]),
        ),
        (
            "datatype D",
            Rejected(&["(2,0): Error: invalid DatatypeDecl"]),
        ),
        (
            "datatype D = |",
            Rejected(&["(2,0): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "datatype D extends object",
            Rejected(&[
                "(1,11): Error: datatype extending traits is not yet enabled by default; use --general-traits=datatype to enable it",
                "(2,0): Error: invalid DatatypeDecl",
            ]),
        ),
        (
            "datatype D = A |",
            Rejected(&["(2,0): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "datatype D = ... A",
            Rejected(&[
                "(1,13): Error: in refining a datatype, the '...' replaces the '=' token and everything up to a left brace starting the declaration of the body; only members of the body may be changed in a datatype refinement",
            ]),
        ),
        (
            "datatype D = = A",
            Rejected(&["(1,13): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            r"datatype D {}
method M() ensures 1 == 2 { var d: D; }",
            Rejected(&["(1,11): Error: invalid DatatypeDecl"]),
        ),
        (
            "newtype N",
            Rejected(&["(2,0): Error: invalid NewtypeDecl"]),
        ),
        (
            "newtype N {}",
            Rejected(&["(1,10): Error: invalid NewtypeDecl"]),
        ),
        (
            "newtype N =",
            Rejected(&["(2,0): Error: invalid NewtypeDecl"]),
        ),
        (
            r"newtype N
method M() {}",
            Rejected(&["(2,0): Error: invalid NewtypeDecl"]),
        ),
        (
            "newtype N = x: int",
            Rejected(&["(2,0): Error: verticalbar expected"]),
        ),
        (
            "newtype N = ... int",
            Rejected(&[
                "(1,12): Error: in refining a newtype, the '...' replaces the '=' token and everything up to the left brace starting the declaration of the newtype body (if any); a newtype refinement may not change the base type of the newtype",
            ]),
        ),
        (
            "type T =",
            Rejected(&["(2,0): Error: invalid SynonymTypeDecl"]),
        ),
        (
            "type T = x: int",
            Rejected(&["(2,0): Error: verticalbar expected"]),
        ),
        (
            "type T = \nmethod M() {}",
            Rejected(&["(2,0): Error: invalid SynonymTypeDecl"]),
        ),
        ("function F()", Rejected(&["(2,0): Error: colon expected"])),
        (
            "function F() { 1 }",
            Rejected(&["(1,13): Error: colon expected"]),
        ),
        (
            r"function F()
  requires true
{ 1 }",
            Rejected(&["(2,2): Error: colon expected"]),
        ),
        (
            "twostate function F() { 1 }",
            Rejected(&["(1,22): Error: colon expected"]),
        ),
        (
            r"abstract module A { function F(): int }
module B refines A { function F ... (x: int): int { 1 } }",
            Rejected(&["(2,36): Error: this symbol not expected in FunctionSpec"]),
        ),
        (
            "function F(): (r: int { 1 }",
            Rejected(&["(1,22): Error: closeparen expected"]),
        ),
        (
            "predicate P(): int { true }",
            Rejected(&[
                "(1,15): Error: predicates do not have an explicitly declared return type; it is always bool. Unless you want to name the result: ': (result: bool)'",
            ]),
        ),
        (
            "predicate P(): bool { true }",
            Rejected(&[
                "(1,15): Error: predicates do not have an explicitly declared return type; it is always bool. Unless you want to name the result: ': (result: bool)'",
            ]),
        ),
        (
            "predicate P(): (r: int) { true }",
            Rejected(&["(1,19): Error: predicate return type should be bool, got int"]),
        ),
        (
            "least predicate P(): bool { true }",
            Rejected(&[
                "(1,21): Error: least predicates do not have an explicitly declared return type; it is always bool. Unless you want to name the result: ': (result: bool)'",
            ]),
        ),
        (
            r"twostate predicate P(): bool { true }
greatest predicate Q(): (r: nat) { true }",
            Rejected(&[
                "(1,24): Error: predicates do not have an explicitly declared return type; it is always bool. Unless you want to name the result: ': (result: bool)'",
                "(2,28): Error: greatest predicate return type should be bool, got nat",
            ]),
        ),
        (
            "method M {}",
            Rejected(&["(1,9): Error: invalid MethodDecl"]),
        ),
        (
            "method () {}",
            Rejected(&["(1,7): Error: a method must be given a name (expecting identifier)"]),
        ),
        (
            "lemma {}",
            Rejected(&[
                "(1,6): Error: a method must be given a name (expecting identifier)",
                "(1,6): Error: invalid MethodDecl",
            ]),
        ),
        (
            "function (): int { 1 }",
            Rejected(&["(1,9): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "class C { constructor () returns (x: int) {} }",
            Rejected(&["(1,25): Error: constructors cannot have out-parameters"]),
        ),
        ("class C", Rejected(&["(2,0): Error: lbrace expected"])),
        (
            r"class C
method M() {}",
            Rejected(&["(2,0): Error: this symbol not expected in ClassDecl"]),
        ),
        (
            r"trait C
method M() {}",
            Rejected(&[
                "(2,0): Error: lbrace expected",
                "(3,0): Error: rbrace expected",
            ]),
        ),
        (
            r"module M
method N() {}",
            Rejected(&["(2,0): Error: this symbol not expected in ModuleDefinition"]),
        ),
        (
            r"method M[nat]() {}
lemma L[ORDINAL]() {}
predicate P[nat]() { true }",
            Rejected(&[
                "(1,8): Error: type of _k can only be specified for least and greatest lemmas",
                "(2,7): Error: type of _k can only be specified for least and greatest lemmas",
                "(3,11): Error: a formal [ ] declaration is only allowed for least and greatest predicates",
            ]),
        ),
        (
            "least predicate P[int]() { true }",
            Rejected(&["(1,18): Error: invalid KType"]),
        ),
        (
            "function P[nat](): int { 1 }",
            Rejected(&["(1,10): Error: invalid FunctionDecl"]),
        ),
        (
            r"ghost function F(ghost x: int): int { 1 }
ghost method M(ghost x: int) returns (ghost y: int) {}
lemma L(ghost x: int) {}
least predicate P(ghost x: int) { true }
method N(new x: int) returns (new y: int, older z: int, nameonly w: int) {}
function G(new x: int, older y: object): int { 1 }
function H(): (ghost r: int) { 1 }",
            Rejected(&[
                "(1,17): Error: formal cannot be declared 'ghost' in this context",
                "(2,15): Error: formal cannot be declared 'ghost' in this context",
                "(2,38): Error: formal cannot be declared 'ghost' in this context",
                "(3,8): Error: formal cannot be declared 'ghost' in this context",
                "(4,18): Error: formal cannot be declared 'ghost' in this context",
                "(5,9): Error: formal cannot be declared 'new' in this context",
                "(5,30): Error: formal cannot be declared 'new' in this context",
                "(5,42): Error: formal cannot be declared 'older' in this context",
                "(5,56): Error: formal cannot be declared 'nameonly' in this context",
                "(6,11): Error: formal cannot be declared 'new' in this context",
                "(7,15): Error: formal cannot be declared 'ghost' in this context",
            ]),
        ),
        (
            "method M() returns (x: int := 3) {}",
            Rejected(&["(1,27): Error: out-parameters cannot have default-value expressions"]),
        ),
        (
            "method M(x: int,) {}",
            Rejected(&["(1,16): Error: invalid Ident"]),
        ),
        (
            "datatype D = A(x: int, y: nat, int, nameonly z: int, ghost w: int, nameonly int)",
            Rejected(&[
                "(1,67): Error: use of the 'nameonly' modifier must be accompanied with a parameter name",
            ]),
        ),
        (
            "datatype D = A(seq<int>: int)",
            Rejected(&["(1,15): Error: invalid formal-parameter name in datatype constructor"]),
        ),
        (
            "datatype D = A(x := 3)",
            Rejected(&["(1,17): Error: closeparen expected"]),
        ),
        (
            r"abstract module A {
  type T
  type T2
  datatype D = X | Y
  newtype N = int
  class C { const k: int var f: int method M(x: int) returns (y: int) function F(x: int): int predicate P() }
  trait Tr { method M() }
  const c: int
  method M(x: int)
  lemma L(x: int)
  function F(x: int): int
  least predicate LP(x: int) { true }
  iterator I(x: int) yields (y: int)
}
module B refines A {
  type T ... { }
  type T2 = int
  datatype D ... { method Q() {} }
  newtype N ... { method Q() {} }
  class C ... { const k ... := 3 method M ... { y := 3; } function F ... { 3 } predicate P ... { true } }
  trait Tr ... { }
  const c ... := 3
  method M ... { }
  lemma L ... { }
  function F ... { 3 }
  iterator I ... { }
}",
            Parsed,
        ),
        (
            "const a := 1\nconst b: int := 3\nconst c: nat\nconst 1: int := 3\nclass C { var f: int, g: bool const d: int constructor () {} constructor A(x: int) {} var 7: int }\ndatatype D = | A | B(int) | C(x: int, y: int := 3) | 5(a: int)\ndatatype E<T> = E(T) { const z := 3 }\ncodatatype S = Cons(head: int, tail: S)\nnewtype N = int\nnewtype M = x | x >= 0\nnewtype P = x: int | x >= 0 witness 3 { method Q() {} }\ntype T1\ntype T2(==)\ntype T3(0,!new)<A> \ntype T4 { method M() }\ntype T5 = x: int | x > 0 witness 1\ntype T6 = int\npredicate Pr(): (r: bool) { true }\nfunction Fr(): (r: int) { 3 }\nfunction Ft(): (int, int) { (3, 3) }",
            Parsed,
        ),
        (
            "method M() { forall x: int ensures true := 3; }",
            Rejected(&["(1,40): Error: rbrace expected"]),
        ),
        (
            "method M() { label a: assert true; label b: ) }",
            Rejected(&["(1,44): Error: invalid LabeledStmt"]),
        ),
        (
            "method M() { while true { break int; } }",
            Rejected(&["(1,32): Error: invalid BreakOrContinueStmt"]),
        ),
        (
            "method M() { while true { continue int; } }",
            Rejected(&["(1,35): Error: this symbol not expected in BreakOrContinueStmt"]),
        ),
    ]);
}

/// Specification clauses that the declaration or statement does not permit.
#[test]
fn bug_d_045_clauses_in_the_wrong_context() {
    check(&[
        (
            "function F(): int ensures true modifies {} { 0 }",
            Rejected(&["(1,31): Error: this symbol not expected in Dafny"]),
        ),
        (
            "function F(): int invariant true { 0 }",
            Rejected(&["(1,18): Error: this symbol not expected in FunctionSpec"]),
        ),
        (
            "function F(): int yield ensures true { 0 }",
            Rejected(&["(1,18): Error: this symbol not expected in FunctionSpec"]),
        ),
        (
            "predicate F() modifies {} { true }",
            Rejected(&[
                "(1,14): Error: this symbol not expected in FunctionSpec",
                "(1,24): Error: invalid UnaryExpression",
            ]),
        ),
        (
            "twostate function F(): int modifies {} { 0 }",
            Rejected(&[
                "(1,27): Error: this symbol not expected in FunctionSpec",
                "(1,37): Error: invalid UnaryExpression",
            ]),
        ),
        (
            "least predicate F(x: int) decreases x { true }",
            Rejected(&[
                "(1,26): Error: 'decreases' clauses are meaningless for least and greatest predicates, so they are not allowed",
            ]),
        ),
        (
            "least predicate F(x: int) modifies {} { true }",
            Rejected(&[
                "(1,26): Error: this symbol not expected in FunctionSpec",
                "(1,36): Error: invalid UnaryExpression",
            ]),
        ),
        (
            "method M() invariant false {}",
            Rejected(&["(1,11): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "method M() \n  ensures true\n  invariant false\n  ensures true\n{}\nmethod N() {}",
            Rejected(&["(3,2): Error: this symbol not expected in Dafny"]),
        ),
        (
            "method M() yield ensures true {}",
            Rejected(&["(1,11): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "method M() free ensures true {}",
            Rejected(&["(1,11): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "lemma M() invariant false {}",
            Rejected(&["(1,10): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "class C { constructor () invariant false {} }",
            Rejected(&["(1,25): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "iterator I() invariant false {}",
            Rejected(&["(1,13): Error: this symbol not expected in IteratorSpec"]),
        ),
        (
            "iterator I() yield reads {} {}",
            Rejected(&["(1,19): Error: invalid IteratorSpec"]),
        ),
        (
            "iterator I() yield modifies {} {}",
            Rejected(&["(1,19): Error: invalid IteratorSpec"]),
        ),
        (
            "method M() { var i := 0; while i < 3 ensures false { i := i + 1; } }",
            Rejected(&["(1,37): Error: invalid WhileStmt"]),
        ),
        (
            "method M() { var i := 0; while i < 3 requires false { i := i + 1; } }",
            Rejected(&["(1,37): Error: invalid WhileStmt"]),
        ),
        (
            "method M() { var i := 0; while i < 3 reads {} { i := i + 1; } }",
            Rejected(&["(1,37): Error: invalid WhileStmt"]),
        ),
        (
            "method M() { var i := 0; while i < 3 invariant true ensures false { i := i + 1; } }",
            Rejected(&["(1,52): Error: invalid WhileStmt"]),
        ),
        (
            "method M() { var i := 0; while i < 3 yield ensures false { i := i + 1; } }",
            Rejected(&["(1,43): Error: semicolon expected"]),
        ),
        (
            "method M() { var i := 0; while ensures false { case i < 3 => i := i + 1; } }",
            Rejected(&["(1,31): Error: invalid WhileStmt"]),
        ),
        (
            "method M() { var i := 0; while invariant true ensures false { case i < 3 => i := i + 1; } }",
            Rejected(&["(1,46): Error: invalid AlternativeBlock"]),
        ),
        (
            "method M() { for i := 0 to 3 ensures false { } }",
            Rejected(&["(1,29): Error: invalid ForLoopStmt"]),
        ),
        (
            "method M() { for i := 0 to 3 requires false { } }",
            Rejected(&["(1,29): Error: invalid ForLoopStmt"]),
        ),
        (
            "method M() { for i := 0 to 3 invariant true requires false { } }",
            Rejected(&["(1,44): Error: invalid ForLoopStmt"]),
        ),
        (
            "method M() { opaque requires true { } }",
            Rejected(&["(1,20): Error: lbrace expected"]),
        ),
        (
            "method M() { opaque ensures true invariant true { } }",
            Rejected(&["(1,33): Error: lbrace expected"]),
        ),
        (
            "method M() { opaque decreases 3 { } }",
            Rejected(&["(1,20): Error: lbrace expected"]),
        ),
        (
            "method M() { var f := (x: int) ensures true => x; }",
            Rejected(&["(1,31): Error: darrow expected"]),
        ),
        (
            "method M() { var f := (x: int) requires true modifies {} => x; }",
            Rejected(&["(1,45): Error: darrow expected"]),
        ),
        (
            "method M() { var f := x requires x > 0 decreases x => x; }",
            Rejected(&["(1,39): Error: darrow expected"]),
        ),
        (
            "method M() { var f := (x: int) invariant true => x; }",
            Rejected(&["(1,31): Error: darrow expected"]),
        ),
        (
            "method M() { var f := (x: int) requires x > 0; => x; }",
            Rejected(&["(1,45): Error: darrow expected"]),
        ),
        (
            "method M() { var f := (x: int) reads {}; => x; }",
            Warned(&["(1,39): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
        (
            "method M() { var f := (x: int) requires L: x > 0 => x; }",
            Rejected(&["(1,41): Error: darrow expected"]),
        ),
        (
            "method M() { var f := (x: int) requires {:foo} x > 0 => x; }",
            Rejected(&[
                "(1,40): Error: invalid UnaryExpression",
                "(1,47): Error: this symbol not expected in VarDeclStatement",
            ]),
        ),
        (
            "method M() { forall x: int requires true { } }",
            Rejected(&["(1,27): Error: rbrace expected"]),
        ),
        (
            "method M() { forall x: int | x > 0 ensures true invariant true { } }",
            Rejected(&["(1,48): Error: rbrace expected"]),
        ),
        (
            "method {:axiom} M() \n  invariant false\nmethod N() {}",
            Rejected(&["(2,2): Error: this symbol not expected in MethodSpec"]),
        ),
        (
            "function F(): int decreases * { 1 }",
            Rejected(&["(1,28): Error: A '*' expression is not allowed here"]),
        ),
        (
            r"ghost method M() decreases * { }
lemma L() decreases * { }",
            Rejected(&[
                "(1,27): Error: A '*' expression is not allowed here",
                "(2,20): Error: A '*' expression is not allowed here",
            ]),
        ),
        (
            "method M() decreases *, 3 { }",
            Rejected(&[
                "(1,24): Error: A 'decreases' clause that contains '*' is not allowed to contain any other expressions",
            ]),
        ),
        (
            "function F(): int reads *, {} { 1 }",
            Rejected(&[
                "(1,24): Error: A 'reads' clause that contains '*' is not allowed to contain any other expressions",
            ]),
        ),
        (
            r"iterator I() reads * { }
iterator J() decreases * { }",
            Rejected(&[
                "(1,19): Error: A '*' frame expression is not permitted here",
                "(2,23): Error: A '*' expression is not allowed here",
            ]),
        ),
        (
            "method M() modifies * { }",
            Rejected(&["(1,20): Error: invalid FrameExpression"]),
        ),
        (
            "class C { var x: int constructor () modifies this { } constructor A() modifies this, {} { } method N() modifies this {} }",
            Warned(&[
                "(1,45): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,79): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            "class C { var x: int constructor () modifies `x { } constructor B() modifies this`x { } }",
            Warned(&[
                "(1,46): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,77): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            r"class C { var x: int
method N(z: int) requires z > 0 ensures true modifies this reads this decreases z {}
method N2(z: int) requires lbl: z > 0 ensures {:foo} true modifies this`x decreases * {}
function F(z: int): int requires z > 0 reads this ensures true decreases z { 1 }
function F2(z: int): int requires lbl: z > 0 reads * { 1 } }
iterator I() yields (u: int) requires true ensures true yield requires true yield ensures true reads {} modifies {} decreases 3 { }
method L(free: int) decreases * { var i := 0; while i < 3 invariant i <= 3 decreases 3 - i modifies {} { i := i + 1; }
  while true decreases * { break; }
  for j := 0 to 3 invariant true { }
  while invariant true decreases 3 - i { case i < 3 => i := i + 1; }
  forall x: int ensures true { }
  opaque ensures true modifies {} { }
  var f := (x: int) requires x > 0 reads {} requires x > 1 => x;
  var g := x requires x > 0 => x + 1;
  var h: int -> int := x => x;
}",
            Parsed,
        ),
        (
            "class C { var x: int constructor(c: C) modifies {this} { } constructor B(c: C) modifies {this, c} { } constructor E(c: C) modifies {c, this} { } }",
            Warned(&[
                "(1,49): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,89): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,135): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            "class C { var x: int constructor(c: C) modifies this`x { } constructor B(c: C) modifies {this}`x { } constructor D(c: C) modifies (this)`x { } }",
            Warned(&[
                "(1,48): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,89): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            "class C { var x: int constructor(c: C) modifies (this) { } constructor B(c: C) modifies ({this}) { } constructor D(c: C) modifies iset{this}, {this} + {c} { } }",
            Warned(&[
                "(1,135): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            "class C { var x: int constructor(c: C) modifies [this] { } constructor B(c: C) modifies multiset{this} { } constructor D(c: C) modifies c, {}, {this,this} { } }",
            Warned(&[
                "(1,144): Warning: constructors no longer need 'this' to be listed in modifies clauses",
                "(1,149): Warning: constructors no longer need 'this' to be listed in modifies clauses",
            ]),
        ),
        (
            "method M(c: object) modifies c { modify c }",
            Rejected(&["(1,42): Error: invalid ModifyStmt"]),
        ),
        (
            "method M(c: object) modifies c { modify c requires; var x := 1; }",
            Rejected(&["(1,50): Error: invalid UnaryExpression"]),
        ),
        (
            "method M(c: object) modifies c { modify c var x := 1; }",
            Rejected(&["(1,42): Error: invalid ModifyStmt"]),
        ),
        (
            "method M() { forall x: int requires true { } }",
            Rejected(&["(1,27): Error: rbrace expected"]),
        ),
        (
            "method M() { while true",
            Rejected(&["(2,0): Error: invalid WhileStmt"]),
        ),
        (
            "method M(b: bool) { while b invariant true var x := 1; for i := 0 to 3 assert true; while b }",
            Parsed,
        ),
        (
            "method M(b: bool) { if b { } while b else { } }",
            Rejected(&["(1,37): Error: invalid WhileStmt"]),
        ),
    ]);
}

/// A semicolon after a clause or declaration is a warning, which fails the command.
#[test]
fn bug_d_046_deprecated_semicolons() {
    check(&[
        (
            "method N(x: int) requires x > 0; {}",
            Warned(&["(1,31): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
        (
            "method N() ensures true; {}",
            Warned(&["(1,23): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
        (
            r"class C { var x: int; const y: int := 3; const z: int;
method N(x: int) requires x > 0; ensures true; modifies this; reads this; decreases x; {}
function F(x: int): int requires x > 0; reads this; ensures true; decreases x; { 1 } }
iterator I() requires true; ensures true; yield requires true; yield ensures true; reads {}; modifies {}; decreases 3; { }
method L() { var i := 0; while i < 3 invariant i <= 3; decreases 3 - i; modifies {}; { i := i + 1; }
  for j := 0 to 3 invariant true; { }
  forall x: int ensures true; { }
  opaque ensures true; modifies {}; { }
}
const k: int := 3;",
            Warned(&[
                "(1,20): Warning: deprecated style: a semi-colon is not needed here",
                "(1,39): Warning: deprecated style: a semi-colon is not needed here",
                "(1,53): Warning: deprecated style: a semi-colon is not needed here",
                "(2,31): Warning: deprecated style: a semi-colon is not needed here",
                "(2,45): Warning: deprecated style: a semi-colon is not needed here",
                "(2,60): Warning: deprecated style: a semi-colon is not needed here",
                "(2,72): Warning: deprecated style: a semi-colon is not needed here",
                "(2,85): Warning: deprecated style: a semi-colon is not needed here",
                "(3,38): Warning: deprecated style: a semi-colon is not needed here",
                "(3,50): Warning: deprecated style: a semi-colon is not needed here",
                "(3,64): Warning: deprecated style: a semi-colon is not needed here",
                "(3,77): Warning: deprecated style: a semi-colon is not needed here",
                "(4,26): Warning: deprecated style: a semi-colon is not needed here",
                "(4,40): Warning: deprecated style: a semi-colon is not needed here",
                "(4,61): Warning: deprecated style: a semi-colon is not needed here",
                "(4,81): Warning: deprecated style: a semi-colon is not needed here",
                "(4,91): Warning: deprecated style: a semi-colon is not needed here",
                "(4,104): Warning: deprecated style: a semi-colon is not needed here",
                "(4,117): Warning: deprecated style: a semi-colon is not needed here",
                "(5,53): Warning: deprecated style: a semi-colon is not needed here",
                "(5,70): Warning: deprecated style: a semi-colon is not needed here",
                "(5,83): Warning: deprecated style: a semi-colon is not needed here",
                "(6,32): Warning: deprecated style: a semi-colon is not needed here",
                "(7,28): Warning: deprecated style: a semi-colon is not needed here",
                "(8,21): Warning: deprecated style: a semi-colon is not needed here",
                "(8,34): Warning: deprecated style: a semi-colon is not needed here",
                "(10,17): Warning: deprecated style: a semi-colon is not needed here",
            ]),
        ),
        (
            "method L() { var i := 0; while i < 3 invariant i <= 3; { i := i + 1; } }",
            Warned(&["(1,53): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
        (
            "method N() ensures true;; {}",
            Rejected(&[
                "(1,23): Warning: deprecated style: a semi-colon is not needed here",
                "(1,24): Error: this symbol not expected in Dafny",
            ]),
        ),
        (
            "method L() { forall x: int ensures true; }",
            Warned(&["(1,39): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
        (
            "method L() { forall x: int | x > 0 ; }",
            Rejected(&["(1,35): Error: rbrace expected"]),
        ),
        (
            "datatype D = A;",
            Rejected(&["(1,14): Error: this symbol not expected in Dafny"]),
        ),
        (
            "type T = int;",
            Rejected(&["(1,12): Error: this symbol not expected in Dafny"]),
        ),
        (
            "type T;",
            Rejected(&["(1,6): Error: this symbol not expected in Dafny"]),
        ),
        (
            "newtype T = int;",
            Rejected(&["(1,15): Error: this symbol not expected in Dafny"]),
        ),
        (
            r"module A {}
import A;",
            Rejected(&["(2,8): Error: this symbol not expected in Dafny"]),
        ),
        (
            "module A { export provides f; function f(): int { 1 } }",
            Rejected(&["(1,28): Error: rbrace expected"]),
        ),
        (
            r"method N() ensures true
; {}",
            Warned(&["(2,0): Warning: deprecated style: a semi-colon is not needed here"]),
        ),
    ]);
}

/// Comparison chains.
#[test]
fn bug_d_024_comparison_chains() {
    check(&[
        (
            "method M(a: int) returns (b: bool) { b := 0 < a > 3; }",
            Rejected(&[
                "(1,48): Error: this operator chain cannot continue with a descending operator",
            ]),
        ),
        (
            "method M(a: int) returns (b: bool) { b := a != 4 != 3; }",
            Rejected(&["(1,49): Error: a chain cannot have more than one != operator"]),
        ),
        (
            r"method M(a: int, s: set<int>) returns (b: bool) {
  b := 0 < a > 3;
  b := 0 > a < 3;
  b := 0 <= a >= 3;
  b := a != 4 != 3;
  b := a == 4 != 3 == 2;
  b := a == 4 != 3 != 2;
  b := a in s == true;
  b := a in s != true;
  b := s !! s !! s;
  b := s !! s == s;
  b := s !! s != s;
  b := s == s !! s;
  b := s !! s < s;
  b := s !! s > s;
  b := a == 3 in s;
  b := a < 3 in s;
  b := a < 3 !in s;
  b := a in s in {s};
  b := a in s < s;
  b := a < 3 == 4 < 5;
  b := a < 3 == 4 > 5;
  b := a < 3 != 4 < 5;
  b := a == 3 < 4 > 5;
  b := a == 3 > 4 < 5;
  b := a > 3 > 4 < 5 < 6 != 7 != 8;
}",
            Rejected(&[
                "(2,13): Error: this operator chain cannot continue with a descending operator",
                "(3,13): Error: this operator chain cannot continue with an ascending operator",
                "(4,14): Error: this operator chain cannot continue with a descending operator",
                "(5,14): Error: a chain cannot have more than one != operator",
                "(7,19): Error: a chain cannot have more than one != operator",
                "(8,14): Error: chaining not allowed from the previous operator",
                "(9,14): Error: this operator cannot continue this chain",
                "(11,14): Error: chaining not allowed from the previous operator",
                "(12,14): Error: this operator cannot continue this chain",
                "(13,14): Error: can only chain disjoint (!!) with itself",
                "(14,14): Error: this operator chain cannot continue with an ascending operator",
                "(15,14): Error: this operator chain cannot continue with a descending operator",
                "(16,14): Error: this operator cannot be part of a chain",
                "(17,13): Error: this operator cannot be part of a chain",
                "(18,13): Error: this operator cannot be part of a chain",
                "(19,14): Error: this operator cannot be part of a chain",
                "(20,14): Error: this operator chain cannot continue with an ascending operator",
                "(22,18): Error: this operator chain cannot continue with a descending operator",
                "(24,18): Error: this operator chain cannot continue with a descending operator",
                "(25,18): Error: this operator chain cannot continue with an ascending operator",
                "(26,17): Error: this operator chain cannot continue with an ascending operator",
                "(26,21): Error: this operator chain cannot continue with an ascending operator",
                "(26,25): Error: this operator cannot continue this chain",
                "(26,30): Error: a chain cannot have more than one != operator",
            ]),
        ),
        (
            r"codatatype S = Cons(head: int, tail: S)
lemma L(a: S, b: S, c: S, k: nat) requires a ==#[k] b ==#[k] c { }
lemma L2(a: S, b: S, c: S, k: nat) requires a ==#[k] b !=#[k] c { }",
            Parsed,
        ),
        (
            r"codatatype S = Cons(head: int, tail: S)
lemma L3(a: S, b: S, c: S, k: nat) requires a !=#[k] b !=#[k] c { }
lemma L4(a: S, b: S, c: S, k: nat) requires a ==#[k] b == c { }
lemma L5(a: S, b: S, c: S, k: nat) requires a == b ==#[k] c { }",
            Rejected(&["(2,55): Error: a chain cannot have more than one != operator"]),
        ),
        (
            "method M(s: set<int>) returns (b: bool) { b := s ! s; }",
            Rejected(&["(1,49): Error: invalid relational operator"]),
        ),
        (
            "method M(s: set<int>) returns (b: bool) { b := s ! ! s; }",
            Rejected(&[
                r#"(1,49): Error: invalid relational operator (perhaps you intended "!!" with no intervening whitespace?)"#,
            ]),
        ),
        (
            "function F(x: int): bool { (x decreases to x decreases to x) }",
            Parsed,
        ),
        (
            r"function F(x: int): bool { x decreases to x }
method M(x: int) { assert x nonincreases to x; assert (x, x nonincreases to x, x); }",
            Parsed,
        ),
    ]);
}

/// `==>` and `<==` in one expression.
#[test]
fn bug_d_025_implies_and_explies() {
    check(&[
        (
            "method M(a: bool, b: bool, c: bool) { assert a ==> b <== c || true; }",
            Rejected(&[
                "(1,53): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bool, b: bool, c: bool) { assert a <== b ==> c; }",
            Rejected(&[
                "(1,53): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bool, b: bool, c: bool) { assert a <== b <== c ==> a ==> b <== c; }",
            Rejected(&[
                "(1,59): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bool, b: bool, c: bool) { assert a ==> b ==> c <== a <== b ==> c; assert a ==> b <== c; }",
            Rejected(&[
                "(1,59): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
                "(1,65): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
                "(1,93): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bool, b: bool, c: bool) requires a ==> b <== c { assert a ==> (b <== c); }",
            Rejected(&[
                "(1,53): Error: Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bool, b: bool, c: bool) { assert a ==> b <==> c <== a; assert (a ==> b) <== c; }",
            Parsed,
        ),
        (
            "method M(a: bool, b: bool, c: bool) { assert a && b || c; assert && a || b; assert a || b && c || a && b; }",
            Rejected(&[
                "(1,52): Error: Ambiguous use of && and ||. Use parentheses to disambiguate.",
                "(1,70): Error: Ambiguous use of && and ||. Use parentheses to disambiguate.",
                "(1,90): Error: Ambiguous use of && and ||. Use parentheses to disambiguate.",
                "(1,100): Error: Ambiguous use of && and ||. Use parentheses to disambiguate.",
            ]),
        ),
    ]);
}

/// `&`, `|` and `^` in one expression.
#[test]
fn bug_d_026_bitwise_operators() {
    check(&[
        (
            "method M(a: bv8, b: bv8) { var x := a & b | a; }",
            Rejected(&[
                "(1,42): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bv8, b: bv8) { var x := a ^ b & a; }",
            Rejected(&[
                "(1,42): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bv8, b: bv8) { var x := a ^ b & a | b ^ a; var y := a & (b | a); var z := a | b | a & b & a; }",
            Rejected(&[
                "(1,42): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
                "(1,96): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bv8, b: bv8) { var x := a & a & a | b; var s := set z: bv8 | z & a | z < 3; }",
            Rejected(&[
                "(1,46): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
                "(1,79): Error: Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
            ]),
        ),
        (
            "method M(a: bv8, b: bv8) { var x := !a & b; var y := a as bv8 | b as bv8; }",
            Parsed,
        ),
    ]);
}

/// Underscores, exponents and dots in numbers.
#[test]
fn bug_d_027_numeric_literals() {
    check(&[
        (
            "method M() { var r := 1__0; assert r == 10; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 0x1__0; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1_; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 0x1_; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 0x_1; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0__1; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0_; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1._0; }",
            Rejected(&["(1,24): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0e1__0; }",
            Rejected(&["(1,27): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0e1_; }",
            Rejected(&["(1,27): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0e_1; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1_.0; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1a; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 0x; }",
            Rejected(&["(1,23): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 0x1g; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0e+3; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M() { var r := 1.0e; }",
            Rejected(&["(1,25): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M(s: seq<int>) requires |s| > 5 { var r := s[1..2]; var q := s[1_0/10..]; }",
            Parsed,
        ),
        (
            "method M() { var r := 1.; var s := .5; var t := . 5; var u := 1 .; }",
            Rejected(&[
                "(1,48): Error: invalid real literal (no whitespace allowed after leading dot)",
                "(1,62): Error: invalid real literal (no whitespace allowed before trailing dot)",
            ]),
        ),
        (
            "method M(t: ((int,int),int)) { var r := t.0.1; var s := t.0.0 + 1; }",
            Parsed,
        ),
        (
            "method M() { assert 1__0 == 1; }",
            Rejected(&[
                "(1,20): Error: expected either 'by' or a semicolon following the assert expression",
                "(1,25): Error: invalid AssignStatement",
            ]),
        ),
        (
            "method M() { var x := -1_000; var y := 0xAB_CD; var z := 1_2_3; }",
            Parsed,
        ),
    ]);
}

/// Arrow types with a tuple as the only parameter.
#[test]
fn bug_d_036_tuple_arrows() {
    check(&[
        (
            "function F(f: ((int,int)) -> int): int { f((1,2)) }",
            Parsed,
        ),
        (
            r"function F(f: ((int,int)) -> int): int { f((1,2)) }
function F2(f: (((int,int))) -> int): int { f((1,2)) }
function F3(f: ((int,int)) --> int): int requires f.requires((1,2)) { f((1,2)) }
function F4(f: ((int,int)) ~> int): int requires f.requires((1,2)) reads f.reads { f((1,2)) }
function F5(f: (int,int) -> int): int { f(1,2) }
function F6(f: () -> int): int { f() }
function F7(f: (()) -> int): int { f(()) }
function F8(f: (int) -> int): int { f(3) }
function F9(f: ((int)) -> int): int { f(3) }
function F10(f: ((int, int), int) -> int): int { f((3,4),5) }
function F11(f: ((int,int)) -> ((int,int)) -> int): int { f((1,2))((3,4)) }
function F12(f: ((int -> int)) -> int): int { f((x: int) => x) }
function F13(f: (int -> int) -> int): int { f((x: int) => x) }
function F14(f: ((int,int) -> int) -> int): int { f((x: int, y: int) => x) }
function F15(f: seq<((int,int)) -> int>): int { |f| }
type A<T> = ((T,T)) -> T",
            Parsed,
        ),
        (
            r"function F(f: ((ghost int, int)) -> int): int { f((ghost 1,2)) }
function G(f: ((ghost int)) -> int): int { 3 }",
            Parsed,
        ),
        (
            "function F(f: (ghost int, int) -> int): int { 3 }",
            Rejected(&["(1,15): Error: arrow-type arguments may not be declared as 'ghost'"]),
        ),
        (
            "function F(f: (ghost int) -> int): int { 3 }",
            Rejected(&["(1,15): Error: arrow-type arguments may not be declared as 'ghost'"]),
        ),
        (
            "function F(f: (int,) -> int): int { 3 }",
            Rejected(&["(1,19): Error: invalid TypeAndToken"]),
        ),
        (
            "method M(f: ((int,int)) -> int) { var g := f as ((int,int)) -> int; var h := f is ((int,int)) -> int; }",
            Parsed,
        ),
    ]);
}

/// Several expressions in a statement without an assignment.
#[test]
fn bug_d_042_comma_expression_statements() {
    check(&[
        (
            r"method F() {}
method G() requires false {}
method M() { F(), G(); }",
            Rejected(&["(3,21): Error: invalid AssignStatement"]),
        ),
        (
            r"method F() {}
method M() { F(), assert_undefined(); }",
            Rejected(&["(2,36): Error: invalid AssignStatement"]),
        ),
        (
            r"method F() {}
method M() { F(), F(), F(); }",
            Rejected(&["(2,26): Error: invalid AssignStatement"]),
        ),
        (
            r"method F() {}
method M() { F(), F() by { } }",
            Rejected(&["(2,22): Error: invalid AssignStatement"]),
        ),
        (
            r"method F() {}
method M() { F(), F() {:foo}; }",
            Rejected(&["(2,22): Error: invalid AssignStatement"]),
        ),
        (
            r"method F() {}
method M() { F() }",
            Rejected(&["(2,13): Error: missing semicolon at end of statement"]),
        ),
        (
            r"method F() {}
method M() { F(), F() }",
            Rejected(&["(2,22): Error: invalid AssignStatement"]),
        ),
        ("method M() { var x := 1; x; }", Parsed),
        (
            "method M() { var x := 1; x, x; }",
            Rejected(&["(1,29): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x := 1; x: int := 3; }",
            Rejected(&[
                "(1,25): Error: invalid statement beginning here (is a 'label' keyword missing? or a 'const' or 'var' keyword?)",
                "(1,28): Error: rbrace expected",
            ]),
        ),
    ]);
}

/// `hide` is a statement only in front of `*` or a name.
#[test]
fn bug_d_047_hide_as_a_name() {
    check(&[
        ("method M() { var hide := 1; hide := 2; }", Parsed),
        (
            r"method hide() requires false {}
method M() { hide(); }",
            Parsed,
        ),
        (
            r"method hide(x: int) requires x > 0 {}
method M() { hide(0); }",
            Parsed,
        ),
        (
            r"method hide(x: int) requires x > 0 {}
method M() { hide(1); }",
            Parsed,
        ),
        (
            r"opaque function f(): int { 3 }
opaque function g(): int { 3 }
method {:isolate_assertions} M() { hide *; reveal f; hide f, g; reveal f, g; hide g; reveal *; }",
            Parsed,
        ),
        (
            r"opaque function f(): int { 3 }
method {:isolate_assertions} M() { hide f(); }",
            Parsed,
        ),
        (
            r"opaque function f(): int { 3 }
function {:isolate_assertions} g(): int { hide *; reveal f; hide f; 3 }",
            Parsed,
        ),
        (
            r"opaque function f(): int { 3 }
method {:isolate_assertions} M() { var x := hide *; 3; var y := (hide f; 4); }",
            Parsed,
        ),
        (
            "method M(a: array<int>) requires a.Length > 3 modifies a { var hide := a; hide[0] := 3; }",
            Parsed,
        ),
        (
            r"class C { var f: int }
method M(hide: C) modifies hide { hide.f := 3; }",
            Rejected(&[
                "(2,39): Error: invalid Dec",
                "(2,38): Error: invalid real literal (no whitespace allowed after leading dot)",
                "(2,38): Error: incorrectly formatted number",
            ]),
        ),
        (
            "method M() { var hide, b := 1, 2; hide, b := 2, 3; b, hide := 1, 2; }",
            Parsed,
        ),
        ("method M() { hide; }", Parsed),
        (
            "method M() { hide 3; }",
            Rejected(&[
                "(1,13): Error: missing semicolon at end of statement",
                "(1,19): Error: invalid Suffix",
            ]),
        ),
        (
            r"opaque function least(): int { 3 }
method {:isolate_assertions} M() { hide least; }",
            Rejected(&["(2,35): Error: missing semicolon at end of statement"]),
        ),
        (
            "method M() { hide nat; }",
            Rejected(&["(1,18): Error: invalid NameSegment"]),
        ),
        (
            "method M(a: int) { hide a int; }",
            Rejected(&["(1,26): Error: invalid NameSegment"]),
        ),
    ]);
}

/// A set comprehension with more than one variable needs a term.
#[test]
fn bug_b_020_set_comprehension_terms() {
    check(&[
        (
            "method M() { var s := set x: int, y: int | 0 <= x < 3 && 0 <= y < 3; }",
            Rejected(&[
                "(1,66): Error: a set comprehension with more than one bound variable must have a term expression",
            ]),
        ),
        (
            "ghost function F(): iset<int> { iset x: int, y: int | 0 <= x < 3 && 0 <= y < 3 }",
            Rejected(&[
                "(1,77): Error: a set comprehension with more than one bound variable must have a term expression",
            ]),
        ),
        (
            r"ghost function F(): iset<int> { iset x: int, y: int }
ghost function F1(): set<int> { set x <- {1}, y <- {2} }
ghost function F2(): set<int> { set x <- {1}, y <- {2} :: x + y }
ghost function F3(): iset<int> { iset x: int, y: int | x > y :: x }
ghost function F4(): set<int> { set x: int, y: int | x in {1} && y in {2} }
ghost function F5(): iset<int> { iset x: int | x > 3 }",
            Rejected(&[
                "(1,48): Error: a set comprehension with more than one bound variable must have a term expression",
                "(2,53): Error: a set comprehension with more than one bound variable must have a term expression",
                "(5,72): Error: a set comprehension with more than one bound variable must have a term expression",
            ]),
        ),
        (
            r"ghost function F(): imap<int, int> { imap x: int, y: int | 0 <= x < 3 && 0 <= y < 3 :: 3 }
ghost function F1(): imap<int, int> { imap x: int, y: int | 0 <= x < 3 && 0 <= y < 3 :: x := 3 }
ghost function F2(): map<int, int> { map x <- {1}, y <- {2} :: x }",
            Rejected(&[
                "(1,87): Error: a map comprehension with more than one bound variable must have a term expression of the form 'Expr := Expr'",
                "(3,63): Error: a map comprehension with more than one bound variable must have a term expression of the form 'Expr := Expr'",
            ]),
        ),
    ]);
}

/// Targets of assignments.
#[test]
fn bug_b_053_assignment_targets() {
    check(&[
        (
            "method M() { var reveal := 1; reveal := 2; }",
            Rejected(&["(1,37): Error: invalid RevealStmt"]),
        ),
        (
            r"opaque function f(): int { 3 }
method {:isolate_assertions} M() { reveal; }",
            Rejected(&["(2,41): Error: invalid RevealStmt"]),
        ),
        (
            "method {:isolate_assertions} M() { hide *, f; }",
            Rejected(&["(1,41): Error: semicolon expected"]),
        ),
        (
            r"module A { opaque function f(): int { 3 } }
method {:isolate_assertions} M() { hide A.f; reveal A.f; reveal A.f(); }",
            Parsed,
        ),
        (
            r"function reveal(x: int): int { x }
method M() { var y := reveal(3); }",
            Rejected(&["(2,33): Error: invalid UnaryExpression"]),
        ),
        (
            "method M() { var x := 1; x + 1 := 5; }",
            Rejected(&["(1,27): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x := 1; 5 := x; }",
            Rejected(&["(1,27): Error: invalid Suffix"]),
        ),
        (
            "method M() { 5; }",
            Rejected(&["(1,14): Error: invalid Suffix"]),
        ),
        (
            "method M() { var x := 1; (x) := 5; }",
            Rejected(&["(1,29): Error: invalid Suffix"]),
        ),
        (
            r"function f(): int { 1 }
method M() { f() := 5; }",
            Parsed,
        ),
        (
            "class C { method M() { this := null; } }",
            Rejected(&["(1,28): Error: invalid Suffix"]),
        ),
        (
            "method M() { var x := 1; -x := 5; }",
            Rejected(&["(1,25): Error: rbrace expected"]),
        ),
        (
            "method M() { !true; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M() { var x := 1; x == 5; }",
            Rejected(&["(1,27): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x := true; x && x := true; }",
            Rejected(&["(1,30): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x, y := 1, 2; x, y + 1 := 5, 6; }",
            Rejected(&["(1,36): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x, y := 1, 2; x, 3 := 5, 6; }",
            Rejected(&["(1,36): Error: invalid Suffix"]),
        ),
        (
            "method M() { var x := 1; x + 1 :| true; }",
            Rejected(&["(1,27): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x := 1; (if true then x else x) := 3; }",
            Rejected(&["(1,49): Error: invalid Suffix"]),
        ),
        (
            "method M() { [1,2] := 3; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M() { [1,2][0] := 3; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M() { {1} := 3; }",
            Rejected(&[
                "(1,15): Error: invalid Suffix",
                "(1,14): Error: missing semicolon at end of statement",
            ]),
        ),
        (
            "method M() { map[1 := 2] := 3; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M(s: seq<int>) { |s| := 3; }",
            Rejected(&["(1,28): Error: invalid Suffix"]),
        ),
        (
            "class C { var x: int method M() modifies this { old(x) := 3; this.x := 4; (this).x := 5; } }",
            Rejected(&["(1,55): Error: invalid Suffix"]),
        ),
        (
            "class C { var x: int method M() modifies this { old(this).x := 3; } }",
            Parsed,
        ),
        (
            "method M() { x => x := 3; }",
            Rejected(&["(1,15): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { exists x :: true; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        ("method M() { _ := 3; }", Parsed),
        (
            "method M() { var x := 1; x as int := 3; }",
            Rejected(&["(1,27): Error: invalid AssignStatement"]),
        ),
        (
            r#"method M() { "a" := 3; }"#,
            Rejected(&["(1,17): Error: invalid Suffix"]),
        ),
        (
            "method M() { int := 3; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M() { ... := 3; }",
            Rejected(&[
                "(1,17): Error: semicolon expected",
                "(1,13): Warning: the ... refinement feature in statements is deprecated",
            ]),
        ),
        (
            "method M(s: set<int>) { var x := 1; x in s := 3; }",
            Rejected(&["(1,38): Error: invalid AssignStatement"]),
        ),
        (
            "method M(s: seq<int>, a: array<int>) requires a.Length > 1 modifies a { a[0] := 1; s[0] := 1; a[0..1] := 1; }",
            Parsed,
        ),
        (
            "method M(a: int, b: int) { a >= b; }",
            Rejected(&["(1,29): Error: invalid AssignStatement"]),
        ),
        (
            "method M(a: int, b: int) { a < b; a<int> := 3; }",
            Rejected(&["(1,29): Error: invalid AssignStatement"]),
        ),
        (
            "method M() { var x := 1; x + 1 := 5; x + 2 := 5; }",
            Rejected(&["(1,27): Error: invalid AssignStatement"]),
        ),
        (
            r"class C { var f: int var g: C? }
function id<T>(x: T): T { x }
method T(a: array<int>, b: array2<int>, c: C) returns (r: int, s: int) requires a.Length > 3 && b.Length0 > 3 && b.Length1 > 3 modifies a, b, c {
 a[0] := 1; b[0,1] := 2; c.f := 3; r, s := 1, 2; r, c.f := s, r; (c).f := 4; a[0], a[1] := 1, 2;
 id(c).f := 3; id<C>(c).f := 4; r :| r > 0; r, s :| r > s; forall i | 0 <= i < 3 { a[i] := i; }
 if c.g != null { c.g.f := 3; (if true then c else c).f := 3; }
}
method Call() returns (a: int, b: int) { a, b := 1, 2; }
method Q() returns (r: int) { var a, b := Call(); r, b := Call(); var _, x := Call(); }",
            Parsed,
        ),
    ]);
}

/// Text that is not a token, and tokens that cannot follow a name.
#[test]
fn malformed_tokens_and_names() {
    check(&[
        (
            r#"method M() { var s := "abc; var y := 1;
  var z := 2; }"#,
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            r#"method M() { var s := "abc
}"#,
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            r#"method M() { var s := "a\qb"; var y := 1; }"#,
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            r#"method M() { var s := "a\u12b"; }"#,
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            r#"method M() { var s := "\u1234"; var c := '\u0041'; }"#,
            Rejected(&[
                r"(1,22): Error: \u escape sequences are not permitted when Unicode chars are enabled",
                r"(1,41): Error: \u escape sequences are not permitted when Unicode chars are enabled",
            ]),
        ),
        (
            r#"method M() { var s := "\U{110000}"; var t := "\U{D800}"; var u := "\U{}"; }"#,
            Rejected(&[
                r"(1,22): Error: \U{X..X} escape sequence must be less than 0x110000",
                r"(1,45): Error: \U{X..X} escape sequence must not be a surrogate",
                "(1,66): Error: invalid Rhs",
            ]),
        ),
        (
            r"method M() { var c := '\U{110000}'; var d := '\U{1234567}'; }",
            Rejected(&[
                r"(1,22): Error: \U{X..X} escape sequence must be less than 0x110000",
                r"(1,45): Error: \U{X..X} escape sequence must have at most six hex digits",
            ]),
        ),
        ("method M() { var c := 'ab'; }", Parsed),
        ("method M() { var c := ''; }", Parsed),
        (
            "method M() { var c := '$; }",
            Rejected(&["(1,23): Error: invalid NameSegment"]),
        ),
        (
            r"method M() { var c := '\q'; }",
            Rejected(&["(1,23): Error: invalid NameSegment"]),
        ),
        (
            "method M() { var c := 1 $ 2; }",
            Rejected(&["(1,24): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "$ method M() { }",
            Rejected(&["(1,0): Error: this symbol not expected in Dafny"]),
        ),
        (
            "method M() { $ }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "method M() { var c := $; }",
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            r#"method M() { var s := @"abc; }"#,
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        ("method M() { } /* abc", Accepted),
        (
            "method M() { /* abc",
            Rejected(&["(2,0): Error: rbrace expected"]),
        ),
        (
            "method M() { var é := 1; }",
            Rejected(&["(1,17): Error: invalid Ident"]),
        ),
        (
            r#"method M() { var s := "é€😀"; var c := '😀'; assert |s| == 3; }"#,
            Accepted,
        ),
        (
            r"method M() { var s := \x; }",
            Rejected(&["(1,22): Error: invalid Rhs"]),
        ),
        (
            "method M(a: int) { var b := a = 3; var c := a int; var d := a.x int; }",
            Rejected(&[
                "(1,30): Error: invalid NameSegment",
                "(1,46): Error: invalid NameSegment",
                "(1,64): Error: invalid Suffix",
            ]),
        ),
        (
            "method M(a: int) { var b := a -> 3; }",
            Rejected(&["(1,30): Error: invalid NameSegment"]),
        ),
        (
            "method M(a: int) { var b := a.x = 3; var c := (a) = 3; var d := 3 = a; }",
            Rejected(&[
                "(1,32): Error: invalid Suffix",
                "(1,50): Error: this symbol not expected in VarDeclStatement",
                "(1,66): Error: this symbol not expected in VarDeclStatement",
            ]),
        ),
        (
            "method M(a: int) { assert a string; assert a returns; assert a 3; assert a array; assert a bv3; }",
            Rejected(&["(1,28): Error: invalid NameSegment"]),
        ),
        (
            "method M(a: int) { var b := match a case 1 => 2 = 3; }",
            Rejected(&["(1,48): Error: this symbol not expected in VarDeclStatement"]),
        ),
        (
            "method M(a: int) { var b := a",
            Rejected(&["(2,0): Error: invalid VarDeclStatement"]),
        ),
        ("method M() { var x := 1; }  method N() {}", Accepted),
        ("method M() { var x := 1; }", Accepted),
    ]);
}

// Findings of the review of the first version of this change.

#[test]
fn review_any_keyword_can_name_an_attribute() {
    check(&[
        (
            r"method {:abstract} m0() {}
method {:allocated} m1() {}
method {:allows} m2() {}
method {:as} m3() {}
method {:assert} m4() {}
method {:assigned} m5() {}
method {:assume} m6() {}
method {:bool} m7() {}
method {:break} m8() {}
method {:by} m9() {}
method {:calc} m10() {}
method {:case} m11() {}
method {:char} m12() {}
method {:class} m13() {}
method {:codatatype} m14() {}
method {:const} m15() {}
method {:constructor} m16() {}
method {:continue} m17() {}
method {:datatype} m18() {}
method {:decreases} m19() {}
method {:else} m20() {}
method {:ensures} m21() {}
method {:exists} m22() {}
method {:expect} m23() {}
method {:export} m24() {}
method {:extends} m25() {}
method {:false} m26() {}
method {:forall} m27() {}
method {:fresh} m28() {}
method {:function} m29() {}
method {:ghost} m30() {}
method {:greatest} m31() {}
method {:hide} m32() {}
method {:if} m33() {}
method {:imap} m34() {}
method {:import} m35() {}
method {:in} m36() {}
method {:include} m37() {}
method {:int} m38() {}
method {:invariant} m39() {}
method {:is} m40() {}
method {:iset} m41() {}
method {:iterator} m42() {}
method {:label} m43() {}
method {:least} m44() {}
method {:lemma} m45() {}
method {:map} m46() {}
method {:match} m47() {}
method {:method} m48() {}
method {:modifies} m49() {}
method {:modify} m50() {}
method {:module} m51() {}
method {:multiset} m52() {}
method {:nameonly} m53() {}
method {:nat} m54() {}
method {:new} m55() {}
method {:newtype} m56() {}
method {:nonincreases} m57() {}
method {:null} m58() {}
method {:object} m59() {}
method {:object?} m60() {}
method {:old} m61() {}
method {:older} m62() {}
method {:opaque} m63() {}
method {:opened} m64() {}
method {:ORDINAL} m65() {}
method {:predicate} m66() {}
method {:print} m67() {}
method {:provides} m68() {}
method {:reads} m69() {}
method {:real} m70() {}
method {:refines} m71() {}
method {:replaceable} m72() {}
method {:requires} m73() {}
method {:return} m74() {}
method {:returns} m75() {}
method {:reveal} m76() {}
method {:reveals} m77() {}
method {:seq} m78() {}
method {:set} m79() {}
method {:static} m80() {}
method {:string} m81() {}
method {:then} m82() {}
method {:this} m83() {}
method {:to} m84() {}
method {:trait} m85() {}
method {:true} m86() {}
method {:twostate} m87() {}
method {:type} m88() {}
method {:unchanged} m89() {}
method {:var} m90() {}
method {:while} m91() {}
method {:witness} m92() {}
method {:yield} m93() {}
method {:yields} m94() {}",
            Accepted,
        ),
        ("method {:seq 1, 2} {:assert} m() {}", Accepted),
        (
            "method {:array2} m() {}",
            Rejected(&[
                "(1,9): Error: invalid Ident",
                "(1,9): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "method {:bv8} m() {}",
            Rejected(&[
                "(1,9): Error: invalid Ident",
                "(1,9): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "method {:_x} m() {}",
            Rejected(&["(1,9): Error: cannot declare identifier beginning with underscore"]),
        ),
        (
            "method {:!in} m() {}",
            Rejected(&[
                "(1,9): Error: invalid Ident",
                "(1,9): Error: a method must be given a name (expecting identifier)",
            ]),
        ),
        (
            "method {:3} m() {}",
            Rejected(&["(1,9): Error: invalid Ident"]),
        ),
    ]);
}

#[test]
fn review_collection_types_check_their_type_argument_count() {
    check(&[
        (
            r"method m(x: map<int>) {}
method n(x: map<int,int,int>) {}
method o(x: set<int,int>) {}
method p(x: seq<int,bool>) {}
method q(x: iset<int,int>) {}
method r(x: multiset<int,int>) {}
method s(x: imap<int>) {}
method t(x: seq<set<int,int>,int>) {}",
            Rejected(&[
                "(1,15): Error: map type expects two type arguments",
                "(2,15): Error: map type expects two type arguments",
                "(3,15): Error: set type expects only one type argument",
                "(4,15): Error: seq type expects only one type argument",
                "(5,16): Error: iset type expects only one type argument",
                "(6,20): Error: multiset type expects only one type argument",
                "(7,16): Error: imap type expects two type arguments",
                "(8,19): Error: set type expects only one type argument",
                "(8,15): Error: seq type expects only one type argument",
            ]),
        ),
        (
            r"method m() { var b := 3 is map<int>; var x: seq < int , int >; }
datatype D = C(set<int,int>)",
            Rejected(&[
                "(1,30): Error: map type expects two type arguments",
                "(1,48): Error: seq type expects only one type argument",
                "(2,18): Error: set type expects only one type argument",
            ]),
        ),
        (
            "method m() { var a := new map<int>[3]; }",
            Rejected(&["(1,29): Error: map type expects two type arguments"]),
        ),
        (
            r"method m(a: map<int,int>, b: imap<int,int>, c: set<int>, d: iset<int>, e: multiset<int>, f: seq<int>) {}
method n() { var a: map := map[1 := 2]; var b: set := {1}; var c: seq := [1]; }
function f(seq0: int, a: int, b: int): bool { seq0 < a && a > b }",
            Accepted,
        ),
    ]);
}

#[test]
fn review_type_sizes_have_a_limit() {
    check(&[
        (
            "const a: bv2147483648 := 0",
            Rejected(&["(1,9): Error: sorry, bitvectors that wide (2147483648) are not supported"]),
        ),
        (
            "const a: array2147483648<int>",
            Rejected(&[
                "(1,9): Error: sorry, arrays of that many dimensions (2147483648) are not supported",
            ]),
        ),
        (
            "method m() { var b: bv99999999999; }",
            Rejected(&[
                "(1,20): Error: sorry, bitvectors that wide (99999999999) are not supported",
            ]),
        ),
        (
            r"ghost const c: bv2147483647
ghost const d: bv0",
            Accepted,
        ),
    ]);
}

#[test]
fn review_replaceable_is_a_keyword() {
    check(&[
        (
            "const replaceable: int",
            Rejected(&[
                "(1,6): Error: expected an identifier after 'const' and any attributes",
                "(1,17): Error: invalid TopDecl",
            ]),
        ),
        (
            "method replaceable() {}",
            Rejected(&[
                "(1,7): Error: a method must be given a name (expecting identifier)",
                "(1,7): Error: invalid MethodDecl",
            ]),
        ),
        (
            "function f(replaceable: int): int { 1 }",
            Rejected(&["(1,11): Error: closeparen expected"]),
        ),
        (
            "method m() { var replaceable := 3; }",
            Rejected(&["(1,17): Error: invalid Ident"]),
        ),
        (
            "method m() { replaceable := 4; }",
            Rejected(&["(1,13): Error: rbrace expected"]),
        ),
        (
            "const a := replaceable",
            Rejected(&["(1,11): Error: invalid UnaryExpression"]),
        ),
        (
            "const a: replaceable",
            Rejected(&["(1,9): Error: invalid TypeAndToken"]),
        ),
        (
            "const a := x.replaceable",
            Rejected(&["(1,13): Error: invalid Suffix"]),
        ),
        (
            r"module replaceable {}
import A = replaceable",
            Rejected(&[
                "(1,7): Error: invalid Ident",
                "(2,11): Error: invalid Ident",
            ]),
        ),
        (
            r"replaceable module A { method m() }
module B replaces A { method m() {} }
const replaceable2 := 1",
            Accepted,
        ),
    ]);
}

#[test]
fn review_hexadecimal_numbers_are_not_names() {
    check(&[
        (
            "method m() { label 0x3: {} }",
            Rejected(&[
                "(1,19): Error: invalid NoUSIdentOrDigits",
                "(1,19): Error: invalid statement beginning here (is a 'label' keyword missing? or a 'const' or 'var' keyword?)",
            ]),
        ),
        (
            "function 0x3(): int { 1 }",
            Rejected(&["(1,9): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "method 0x3() {}",
            Rejected(&[
                "(1,7): Error: a method must be given a name (expecting identifier)",
                "(1,7): Error: invalid MethodDecl",
            ]),
        ),
        (
            "datatype D = 0x1 | 2",
            Rejected(&["(1,13): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "const c := (0x0 := 3)",
            Rejected(&["(1,16): Error: closeparen expected"]),
        ),
        (
            "const c := d.(0x0 := 3)",
            Rejected(&["(1,14): Error: invalid NoUSIdentOrDigits"]),
        ),
        (
            "const c := a.0x0",
            Rejected(&["(1,13): Error: invalid Suffix"]),
        ),
        (
            "method m() { assert 0x3: true; }",
            Rejected(&["(1,23): Error: invalid AssertStmt"]),
        ),
        (
            "method m() { break 0x3; }",
            Rejected(&["(1,19): Error: invalid BreakOrContinueStmt"]),
        ),
        (
            "datatype D = D(0x3: int)",
            Rejected(&["(1,15): Error: closeparen expected"]),
        ),
        (
            "export 0x1 provides *",
            Rejected(&[
                "(1,0): Error: There is no point to an export declaration at the top level",
                "(1,7): Error: this symbol not expected in Dafny",
            ]),
        ),
        (
            r"method m() { label 3: {} label 1_0: {} }
function 7(): int { 0x10 }",
            Accepted,
        ),
    ]);
}

#[test]
fn review_top_level_export_is_reported_at_its_name() {
    check(&[
        (
            r"export E provides x
const x := 1",
            Rejected(&[
                "(1,7): Error: There is no point to an export declaration at the top level",
            ]),
        ),
        (
            r"export provides x
const x := 1",
            Rejected(&[
                "(1,0): Error: There is no point to an export declaration at the top level",
            ]),
        ),
        (
            r"export
  E
  provides x
const x := 1",
            Rejected(&[
                "(2,2): Error: There is no point to an export declaration at the top level",
            ]),
        ),
        ("module M { export E provides x const x := 1 }", Accepted),
    ]);
}

#[test]
fn review_at_attributes_take_an_expression() {
    check(&[
        (
            "@if method m() {}",
            Rejected(&["(1,4): Error: invalid IfExpression"]),
        ),
        (
            "@seq method m() {}",
            Rejected(&["(1,5): Error: openparen expected"]),
        ),
        (
            "@ method m() {}",
            Rejected(&["(1,2): Error: invalid UnaryExpression"]),
        ),
        (
            "@x => 1 method m() {}",
            Rejected(&["(1,3): Error: invalid TopDecl"]),
        ),
        (
            "@Axiom(1 method m() {}",
            Rejected(&["(1,9): Error: closeparen expected"]),
        ),
        ("@Axiom<int> method m()", Accepted),
        (
            r"@Axiom()
method m()
@Axiom @Compile(false)
function f(): int
@Compile(false)@Axiom
function g(): int",
            Accepted,
        ),
    ]);
}

#[test]
fn review_tick_tick_tick_is_two_tokens() {
    check(&[
        (
            "const c := '''",
            Rejected(&["(1,13): Error: this symbol not expected in Dafny"]),
        ),
        (
            r"const c := ''' + 1
const d := 'a'",
            Rejected(&["(1,13): Error: this symbol not expected in Dafny"]),
        ),
        (
            r"const c := '\''
const d := 'a'
const '''' := 1
const a'''b := 1",
            Accepted,
        ),
    ]);
}

#[test]
fn review_options_attribute_takes_only_two_options() {
    check(&[
        (
            r#"module {:options "--allow-warnings"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --allow-warnings unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--unicode-char:false"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --unicode-char unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option false unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "/allocated:3"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option /allocated:3 unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3 unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "/allocated:3:true"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option /allocated:3:true unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3:true unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "-allocated:3"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option -allocated unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3 unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "-functionSyntax"} M {}"#,
            Rejected(&[r#"(1,9): Error: "-functionSyntax" expects 1 argument"#]),
        ),
        (
            r#"module {:options "/functionSyntax:5"} M {}"#,
            Rejected(&[r#"(1,9): Error: Invalid argument "5" to option functionSyntax"#]),
        ),
        (
            r#"module {:options "--functionSyntax:3"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --functionSyntax unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3 unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--function-syntax:3 --bogus"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --function-syntax unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3 --bogus unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--function-syntax:3", "/quantifierSyntax:3"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --function-syntax unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option 3 unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--function-syntax"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --function-syntax unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "functionSyntax:3"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option functionSyntax:3 unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--general-traits:datatype"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option --general-traits unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option datatype unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            "module {:options 3} M {}",
            Rejected(&["(1,17): Error: argument to :options attribute must be a literal string"]),
        ),
        (
            r#"module {:options "x", 3} M {}"#,
            Rejected(&[
                "(1,22): Error: argument to :options attribute must be a literal string",
                "(1,22): Error: argument to :options attribute must be a literal string",
                "(1,9): Error: Option x unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"module {:options "--function-syntax:3", 3} M {}"#,
            Rejected(&[
                "(1,40): Error: argument to :options attribute must be a literal string",
                "(1,40): Error: argument to :options attribute must be a literal string",
            ]),
        ),
        (
            r#"module {:options "/quantifierSyntax:9"} M {}"#,
            Rejected(&[r#"(1,9): Error: Invalid argument "9" to option quantifierSyntax"#]),
        ),
        (
            r#"module {:options "-:x"} M {}"#,
            Rejected(&[
                "(1,9): Error: Option - unrecognized or unsupported in ':options' attributes.",
                "(1,9): Error: Option x unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            r#"@Options("--bogus") module M {}"#,
            Rejected(&[
                "(1,0): Error: Option --bogus unrecognized or unsupported in ':options' attributes.",
            ]),
        ),
        (
            "@Options(3) module M {}",
            Rejected(&["(1,9): Error: argument to :options attribute must be a literal string"]),
        ),
        (
            r#"module {:options "--function-syntax 3"} M0 { function method f(): int { 1 } }
module {:options "--function-syntax=3"} M1 { function method f(): int { 1 } }
module {:options "--function-syntax", "3"} M2 { function method f(): int { 1 } }
module {:options "/functionSyntax:3", "/quantifierSyntax:3"} M3 { function method f(): int { 1 } }
module {:options  "--quantifier-syntax:4 --function-syntax:3"} M4 { function method f(): int { 1 } }
module {:options "--function-syntax:4 --function-syntax:3"} M5 { function method f(): int { 1 } }
module {:options @"--function-syntax:3"} M6 { function method f(): int { 1 } }
module {:options ""} N {}
module {:options} O {}
@Options("--function-syntax:3") module P { function method f(): int { 1 } }"#,
            Accepted,
        ),
    ]);
}

/// Run `command` on a file with these bytes, in a new directory that is removed again.
fn run_on_file(command: &[&str], bytes: &[u8]) -> (ExitValue, String) {
    let (exit, out, _) = run_and_read_back(command, bytes);
    (exit, out)
}

/// Like [`run_on_file`], with the bytes of the file after the command.
fn run_and_read_back(command: &[&str], bytes: &[u8]) -> (ExitValue, String, Vec<u8>) {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    static SEQ: AtomicU32 = AtomicU32::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let guard =
        TempDir(std::env::temp_dir().join(format!("bayleaf_wp30_{}_{seq}", std::process::id())));
    let dir = &guard.0;
    fs::create_dir_all(dir).unwrap();
    let path = dir.join("a.dfy");
    fs::write(&path, bytes).unwrap();
    let output = dir.join("out");
    let paths = [path.to_str().unwrap(), "--output", output.to_str().unwrap()];
    let has_output = matches!(command.first(), Some(&("translate" | "build")));
    let args = [command, if has_output { &paths } else { &paths[..1] }].concat();
    let opts = parse_cli_args(&args).unwrap();
    let mut out = Vec::new();
    let exit = run_with_options(&opts, None, &mut out);
    let after = fs::read(&path).unwrap();
    (exit, String::from_utf8(out).unwrap(), after)
}

#[test]
fn review_warnings_stop_the_compilation() {
    let aborted = "Translation was aborted because warnings were found and --allow-warnings was not specified";
    let src = b"const x: int := 1;\nmethod {:test} Main() {}\n";
    for command in [
        &["run"][..],
        &["run", "--no-verify"],
        &["build"],
        &["translate", "py"],
        &["test"],
    ] {
        let (exit, out) = run_on_file(command, src);
        assert_eq!(exit, ExitValue::CompileError, "{command:?}: {out}");
        assert!(out.contains(aborted), "{command:?}: {out}");
    }
    // A failed proof comes first.
    let failing = b"const x: int := 1;\nmethod Main() { assert false; }\n";
    let (exit, out) = run_on_file(&["run", "--no-cache"], failing);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(!out.contains(aborted), "{out}");
    for flag in ["--allow-warnings", "--allow-deprecation"] {
        let (exit, out) = run_on_file(&["translate", "py", flag], src);
        assert_eq!(exit, ExitValue::Success, "{out}");
    }
}

#[test]
fn review_warnings_fail_measure_complexity() {
    let src = b"const x: int := 1;\n";
    let (exit, out) = run_on_file(&["measure-complexity"], src);
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    assert!(
        out.ends_with(
            "Compilation failed because warnings were found and --allow-warnings is false\n"
        ),
        "{out}"
    );
    let (exit, out) = run_on_file(&["measure-complexity", "--allow-warnings"], src);
    assert_eq!(exit, ExitValue::Success, "{out}");
}

#[test]
fn review_file_encodings() {
    let utf16 = |to_bytes: fn(u16) -> [u8; 2]| -> Vec<u8> {
        "\u{FEFF}const x: int := @@\n"
            .encode_utf16()
            .flat_map(to_bytes)
            .collect()
    };
    let error = ["(1,16): Error: invalid UnaryExpression"];
    for bytes in [
        "\u{FEFF}const x: int := @@\n".as_bytes().to_vec(),
        utf16(u16::to_le_bytes),
        utf16(u16::to_be_bytes),
    ] {
        let (exit, out) = run_on_file(&["resolve"], &bytes);
        assert_eq!(diagnostics(&out), error, "{bytes:?}");
        assert_eq!(exit, ExitValue::DafnyError);
        assert!(!out.contains('\u{FEFF}'), "{out}");
    }
    let (exit, out) = run_on_file(&["resolve"], b"// \xE9\nconst x: int := 1\n");
    assert_eq!(exit, ExitValue::Success, "{out}");
    let (_, out) = run_on_file(&["resolve"], b"const s: int := \"\xE9\xF0\x9F\x98\"; @@\n");
    assert_eq!(
        diagnostics(&out),
        [
            "(1,20): Warning: deprecated style: a semi-colon is not needed here",
            "(1,23): Error: invalid UnaryExpression",
        ]
    );
}

#[test]
fn review_format_removes_a_byte_order_mark_only_with_another_change() {
    let formatted = "method A() {\n  var x := 1;\n}\n";
    let with_mark = ["\u{FEFF}", formatted].concat();
    let (exit, out, after) = run_and_read_back(&["format"], with_mark.as_bytes());
    assert_eq!(exit, ExitValue::Success, "{out}");
    assert_eq!(after, with_mark.as_bytes());
    let changed = "\u{FEFF}method A() {\nvar x := 1;\n}\n".as_bytes();
    let (exit, out, after) = run_and_read_back(&["format"], changed);
    assert_eq!(exit, ExitValue::Success, "{out}");
    assert_eq!(after, formatted.as_bytes());
    let (_, out) = run_on_file(&["format", "--print"], with_mark.as_bytes());
    assert_eq!(out, formatted);
}

#[test]
fn review_code_point_escapes_without_unicode_chars() {
    let src = "const a := '\\U{1F600}'\nconst b := '\u{1F600}'\n";
    let (exit, out) = run(&["resolve", "--stdin", "--unicode-char:false"], src);
    assert_eq!(
        diagnostics(&out),
        [
            "(1,11): Error: \\U escape sequences are not permitted when Unicode chars are disabled",
            "(2,11): Error: too many characters in character literal",
        ]
    );
    assert_eq!(exit, ExitValue::DafnyError);
}

/// Dafny accepts 1000 of each and overflows its stack at 3000.
#[test]
fn review_long_chains_are_accepted_and_very_long_ones_do_not_overflow() {
    const LIMIT_ERROR: &str = "nesting exceeds parser depth limit";
    let body =
        |prefix: &str, n: usize| format!("function f(): int {{\n{}1\n}}\n", prefix.repeat(n));
    let sources = move |n: usize| {
        [
            format!("const c := {}true\n", "true ==> ".repeat(n)),
            format!("const c := {}true\n", "! ".repeat(n)),
            format!("const c := {}1\n", "- ".repeat(n)),
            body("var x := 1;\n", n),
            body("assert true;\n", n),
            body("if true then 1 else ", n),
            body("var x := 1; assert x == 1;\n", n / 2),
        ]
    };
    let check_chains = move || {
        for src in sources(1000) {
            let (exit, out) = run(&["resolve", "--allow-warnings", "--stdin"], &src);
            assert_eq!(exit, ExitValue::Success, "{src:.200}: {out:.500}");
        }
        for src in sources(100_000) {
            let (exit, out) = run(&["resolve", "--stdin"], &src);
            assert_eq!(exit, ExitValue::DafnyError, "{src:.200}");
            assert_eq!(out.matches("): Error: ").count(), 1, "{src:.200}");
            assert!(out.contains(LIMIT_ERROR), "{src:.200}");
        }
    };
    // The frames of a test build are larger than those of the released program.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(check_chains)
        .unwrap()
        .join()
        .unwrap();
}
