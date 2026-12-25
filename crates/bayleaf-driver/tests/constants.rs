//! Constants of classes and traits in instance members. The expected results are those of Dafny.

mod audit_support;

use audit_support::{ALL, check};

#[test]
fn run_static_constant_in_an_instance_method() {
    let src = r#"class C { static const k: int := 3 const j: int static function F(): int { k + 1 } constructor () { j := 8; } method S() { print j, k, this.k, F(); } }
method Main() { var c := new C(); c.S(); print c.k; }
"#;
    check(ALL, src, "83343");
}

#[test]
fn run_constant_of_a_trait_in_a_class() {
    let src = r#"trait T { const k: int := 5 const j: int }
class C extends T { constructor () { j := 6; } method P() { print k, j, this.k; } }
method Main() { var c := new C(); c.P(); print c.k, c.j; var t: T := c; print t.k, t.j; }
"#;
    check(ALL, src, "5655656");
}
