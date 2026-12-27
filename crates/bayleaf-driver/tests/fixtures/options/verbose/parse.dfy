method _m(_a: int) { var _b := 3; var f := (_c: int) => 1; }
method P(a: bool, b: bool, c: bool) { assert a ==> b <== c; assert a <== b ==> c; }
method S() { var s := seq<int, int>(3, i => i); var r := 1.; var q := . 5; }
type A = array99999999999<int>
type B = bv99999999999
@Foo @Bar method T() { }
function method G(): int { 1 }
predicate method H() { true }
ghost ghost method D() { }
module M refines { }
