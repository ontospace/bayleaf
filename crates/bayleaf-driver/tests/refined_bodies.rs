//! Members of a refining module that leave out the body, or a part of it. The expected results are
//! those of Dafny 4.11.0.

mod audit_support;

use audit_support::{ALL, check, cli, run_target};
use bayleaf_core::ExitValue;

const BASE: &str = "abstract module A {
  method P() returns (r: int) { r := 8; }
  function F(): int { 7 }
  class C {
    var x: int
    constructor () { x := 1; }
    constructor I() { x := 2; }
    method Q() returns (r: int) modifies this { x := x + 1; r := 8; }
    function G(): int { 9 }
  }
}
";

fn verify(name: &str, src: &str) -> (ExitValue, String) {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let guard = TempDir(
        std::env::temp_dir().join(format!("bayleaf_refined_{name}_{}", std::process::id())),
    );
    let dir = &guard.0;
    std::fs::create_dir_all(dir).expect("create folder");
    let file = dir.join("t.dfy");
    std::fs::write(&file, src).expect("write source");
    let file = file.to_string_lossy();
    cli(
        &["verify", "--no-cache", "--use-basename-for-filename", &file],
        None,
    )
}

#[test]
fn members_of_classes_have_the_inherited_body() {
    let src = format!(
        "{BASE}module B refines A {{
  method P() returns (r: int) ensures r == 8
  function F(): int ensures F() == 7
  class C ... {{
    constructor () ensures x == 1
    constructor I() ensures x == 2
    method Q() returns (r: int) ensures r == 8 && x == old(x) + 1
    function G(): int ensures G() == 9
  }}
}}
method Main() {{
  var c := new B.C();
  var q := c.Q();
  var d := new B.C.I();
  var p := B.P();
  print c.x, d.x, q, p, c.G(), B.F(), \"\\n\";
}}
"
    );
    check(ALL, &src, "228897\n");
}

#[test]
fn members_of_each_kind_of_type_have_the_inherited_body() {
    let src = r#"abstract module A {
  datatype D = X(n: int) { const k: int := 4 function F(): int { n } method M() returns (r: int) { r := n + 1; } method N() returns (r: int) { r := 5; } }
  newtype I = x: int | 0 <= x < 100 { function F(): int { 3 } method M() returns (r: int) { r := 4; } }
  trait T { function F(): int { 6 } method M() returns (r: int) { r := 7; } method Z() returns (r: int) }
  class C { const c: int := 8 static method S() returns (r: int) { r := 9; } }
}
module B refines A {
  datatype D ... { function F(): int ensures F() == n method M() returns (r: int) ensures r == n + 1 }
  newtype I ... { function F(): int ensures F() == 3 method M() returns (r: int) ensures r == 4 }
  trait T ... { function F(): int ensures F() == 6 method M() returns (r: int) ensures r == 7 }
  class C ... { static method S() returns (r: int) ensures r == 9 }
  class U extends T { constructor () {} method Z() returns (r: int) { r := 1; } }
}
method Main() {
  var d := B.X(2); var a := d.M(); var b := d.N(); print d.F(), a, b, d.k, " ";
  var i: B.I := 5; var c := i.M(); print i.F(), c, " ";
  var u := new B.U(); var e := u.M(); var f := u.Z(); print u.F(), e, f, " ";
  var s := B.C.S(); print s, "\n";
}
"#;
    check(ALL, src, "2354 34 671 9\n");
}

/// Dafny puts an implicit `...;` at the end of a refining body.
#[test]
fn a_refining_body_comes_before_the_inherited_body() {
    let src = r#"abstract module A { class C { var x: int constructor () { x := 1; } constructor I() { x := 2; } method M() { print "a"; } } method P() { print "p"; } }
module B refines A { class C ... { constructor () { print "k"; } constructor I() { print "i"; } method M() { print "b"; } } method P() { print "q"; } }
method Main() { var c := new B.C(); var d := new B.C.I(); c.M(); B.P(); print c.x, d.x; }
"#;
    check(ALL, src, "kibaqp12");
}

#[test]
fn the_parts_of_a_constructor_merge_separately() {
    let src = r#"module A { class C { var x: int constructor I() { print "a"; x := 1; new; print "b"; } constructor J() { print "c"; x := 2; } } }
module B refines A { class C ... { var y: int constructor I ... { print "1"; y := 1; new; print "2"; } constructor J ... { print "3"; new; print "4"; } } }
module D refines A { class C ... { constructor I ... { print "5"; } } }
method Main() { var c := new B.C.I(); print " "; var d := new B.C.J(); print " "; var e := new D.C.I(); }
"#;
    check(ALL, src, "1a2b 3c4 5ab");
}

/// An inherited method calls the members of the refining class.
#[test]
fn an_inherited_method_uses_the_refined_members() {
    let src = r#"abstract module A { class C { var n: int constructor () { n := 1; } function F(): int method M() { print F(), n; } method K() { M(); } function H(): int { F() + 1 } } }
module B refines A { class C ... { function F(): int { 3 } } }
module D refines A { class C ... { function F(): int { 4 } method M ... { print "d"; } } }
method Main() { var c := new B.C(); c.M(); c.K(); print c.H(); var d := new D.C(); d.K(); print d.H(); }
"#;
    check(ALL, src, "31314d415");
}

/// The specification of an inherited method names the predicate of the refining class, and Dafny
/// verifies the method only once.
#[test]
fn a_client_can_call_inherited_methods() {
    let src = "abstract module A {
  class C {
    var n: nat
    predicate Valid() reads this { n % 2 == 0 && Custom() }
    predicate Custom() reads this
    constructor () ensures n == 0 { n := 0; }
    method Inc() requires Valid() modifies this ensures n == old(n) + 2 { n := n + 2; }
    method Get() returns (r: nat) requires Valid() ensures r == n { r := n - 1; }
  }
}
module B refines A { class C ... { predicate Custom() { n < 100 } } }
method Main() { var c := new B.C(); c.Inc(); c.Inc(); var r := c.Get(); assert r == 4; }
";
    let (exit, out) = verify("client", src);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(out.matches(": Error: ").count(), 2, "{out}");
}

/// The proofs of these members were missing.
#[test]
fn a_refining_member_of_a_class_is_verified() {
    let src = format!(
        "{BASE}module B refines A {{ method P() returns (r: int) ensures r == 3 }}
module D refines A {{ class C ... {{ method Q() returns (r: int) ensures r == 3 }} }}
module E refines A {{ class C ... {{ method Q ... ensures r == 3 }} }}
module G refines A {{ class C ... {{ function G(): int ensures G() == 10 }} }}
module H refines A {{ class C ... {{ constructor () ensures x == 5 }} }}
"
    );
    let (exit, out) = verify("proofs", &src);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    let errors = out.matches("a postcondition could not be proved").count();
    assert_eq!(errors, 5, "{out}");
}

const LOOP: &str = "abstract module A {
  method P() returns (x: int) { x := 0; while x < 3 invariant x <= 3 { x := x + 1; } }
}
";

#[test]
fn a_loop_template_replaces_the_inherited_loop() {
    // With the loop two times, the second one would have no effect on the output of `x`.
    let src = format!(
        "{LOOP}module B refines A {{
  method P ... ensures x == 3 {{ ...; while ... invariant 0 <= x ... print x; ...; }}
}}
method Main() {{ var y := B.P(); print y, \"\\n\"; }}
"
    );
    for target in ALL {
        let (exit, out) = run_target(target, &[], &src);
        assert_eq!(exit, ExitValue::Success, "{target}: {out}");
        // The warnings about `...` come first.
        assert_eq!(out.lines().last(), Some("33"), "{target}: {out}");
    }
}

/// The errors of a program that does not resolve.
fn error(name: &str, src: &str) -> String {
    let (exit, out) = verify(name, src);
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    let errors = out.lines().filter(|l| l.contains(": Error: "));
    errors.map(str::to_owned).collect::<Vec<_>>().join("\n")
}

#[test]
fn a_type_that_is_declared_again_needs_the_refining_notation() {
    let src = "module A { class C { } trait T { } datatype D = X newtype N = int type S class K { } }
module B refines A { class C { } trait T { } datatype D = X newtype N = int class S { } datatype K = Y }
";
    let expected = [(27, 'C'), (39, 'T'), (54, 'D'), (68, 'N'), (97, 'K')].map(|(col, name)| {
        format!("t.dfy(2,{col}): Error: to redeclare and refine declaration '{name}' from module 'A', you must use the refining (`...`) notation")
    });
    assert_eq!(error("again", src), expected.join("\n"));
}

#[test]
fn a_loop_template_needs_the_inherited_loop() {
    let src = format!(
        "{LOOP}module B refines A {{\n  method P ... {{ ...; while ... invariant 0 <= x\n  }}\n}}\n"
    );
    assert_eq!(
        error("body", &src),
        "t.dfy(5,22): Error: while template must have a body if the inherited while statement does"
    );
    let src = "method P(x: int) { while x < 3 ...\n}\n";
    assert_eq!(
        error("outside", src),
        "t.dfy(1,19): Error: skeleton statements are allowed only in refining methods"
    );
    let src = "abstract module A { method P(x: int) { print x; } }
module B refines A { method P ... { while ... ... } }
";
    assert_eq!(
        error("other", src),
        "t.dfy(2,36): Error: while-statement template does not match inherited statement"
    );
}
