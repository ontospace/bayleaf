//! A numeric subset on the result of an inferred generic call is a
//! verification obligation at the destination. It must not change the
//! arguments that the callee accepts.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

fn check(source: &str, legacy: bool, expected: &str) {
    let mut args = vec![
        "verify",
        "--stdin",
        "--no-cache",
        "--show-snippets:false",
        "--cores:1",
    ];
    if legacy {
        args.extend([
            "--type-system-refresh:false",
            "--general-newtypes:false",
            "--general-traits:legacy",
        ]);
    }
    let (exit, out) = cli(&args, Some(source));
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(out, expected);
}

#[test]
fn a_subset_does_not_force_the_arguments_to_have_the_result_type() {
    let source = "type N = x: int | x >= 0 witness 0
type R = x: real | x >= 0.0 witness 0.0
method Id<T>(x:T) returns(y:T) ensures x == y { y:=x; }
function First<T>(x:T, y:T): T { x }
method Second<T>(x:T, y:T) returns(z:T) ensures y == z { z:=y; }
method BadF() { var n: nat := First(-1, 0); }
method GoodF() { var n: nat := First(0, -1); }
method BadM() { var n: nat := Second(0, -1); }
method GoodM() { var n: nat := Second(-1, 0); }
method ExplicitF() { var n: nat := First<nat>(0, -1); }
method ExplicitM() { var n: nat := Second<nat>(-1, 0); }
method RealBad() { var n: R := Id(-1.0); }
method RealGood() { var n: R := Second(-1.0, 1.0); }
method RealExplicit() { var n: R := Second<R>(-1.0, 1.0); }
method SignedF() { var n: nat := First(-(1), 0); }
method SignedM() { var n: N := Id(-1); }
method VarM(n:nat) { var m: nat := Second(-1, n); }
method VarF(n:nat) { var m: nat := First(n, -1); }
method VarInt(x:int) { var m:nat := First(0, x); }
method IdBad(x:int) { var m:nat := Id(x); }
method Dead() { var x: N := -1; }
method Widen() { var x:int := -1; }
method Star() { var x:nat := -(1+1); }
";
    for legacy in [false, true] {
        let mut expected = String::new();
        let mut expect = |line, column, ty: &str| {
            use std::fmt::Write as _;
            writeln!(
                expected,
                "<stdin>({line},{column}): Error: value does not satisfy the subset constraints of '{ty}'"
            )
            .expect("diagnostic");
        };
        expect(6, 35, "nat");
        expect(8, 20, "nat");
        expect(10, 49, "nat");
        expect(11, 47, "nat");
        expect(12, 23, "R");
        expect(14, 46, "R");
        expect(15, 38, "nat");
        expect(16, 23, "N");
        if legacy {
            // A declared natural number can still supply the exact argument
            // type in the legacy resolver, even alongside a literal.
            expect(17, 42, "nat");
            expect(18, 44, "nat");
        }
        expect(20, 26, "nat");
        expect(21, 28, "N");
        expect(23, 29, "nat");
        expected.push_str(if legacy {
            "\nDafny program verifier finished with 8 verified, 13 errors\n"
        } else {
            "\nDafny program verifier finished with 10 verified, 11 errors\n"
        });
        check(source, legacy, &expected);
    }
}

#[test]
fn reassignment_preserves_the_destination_check_and_bitvector_context() {
    let source = "method Pick<T>(x:T, y:T) returns(z:T) ensures y == z { z:=y; }
function Keep<T>(x:T, y:T): T { x }
method Good() { var n: nat; n := Pick(-1, 0); assert n == 0; }
method Bad() { var n: nat; n := Pick(0, -1); }
method Guard() { var n:nat := Keep(0, -1); assert n == 1; }
method Explicit() { var n:nat := Keep<nat>(0, -1); }
method Bit() { var t:bv8 := Keep(2, 0); assert t == 2; }
";
    let expected = "<stdin>(4,27): Error: value does not satisfy the subset constraints of 'nat'
<stdin>(5,43): Error: assertion could not be proved
<stdin>(6,46): Error: value does not satisfy the subset constraints of 'nat'

Dafny program verifier finished with 3 verified, 3 errors
";
    for legacy in [false, true] {
        check(source, legacy, expected);
    }
}
