//! Static constants of a class in its instance members. The expected results are those of Dafny.

mod audit_support;

use audit_support::{ALL, check};

#[test]
fn run_static_constant_in_an_instance_method() {
    let src = r#"class C { static const k: int := 3 const j: int static function F(): int { k + 1 } constructor () { j := 8; } method S() { print j, k, this.k, F(); } }
method Main() { var c := new C(); c.S(); print c.k; }
"#;
    check(ALL, src, "83343");
}
