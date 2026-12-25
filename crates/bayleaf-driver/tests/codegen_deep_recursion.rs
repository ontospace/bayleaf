//! Deep recursion, compared with Dafny 4.11.0.

mod audit_support;

use audit_support::{ALL, MANAGED, check};

/// Dafny gives these functions an accumulator, so their depth has no limit.
#[test]
fn accumulators() {
    check(
        ALL,
        r#"datatype L = Nil | Cons(h: int, t: L) {
  function Len(): nat { match this case Nil => 0 case Cons(_, t) => 1 + t.Len() }
}
function Up(n: nat): L { Mk(n, Nil) }
function Mk(n: nat, l: L): L { if n == 0 then l else Mk(n - 1, Cons(n, l)) }
function Cnt(n: nat): int { if n == 0 then 0 else 2 + Cnt(n - 1) }
function SubL(n: nat): int { if n == 0 then 100 else SubL(n - 1) - n }
function Fac(n: nat): int { if n == 0 then 1 else n * Fac(n - 1) }
function FacR(n: nat): int { if n == 0 then 1 else FacR(n - 1) * n }
function Lt(n: nat): seq<int> { if n == 0 then [100] else [n] + Lt(n - 1) }
function Rt(n: nat): seq<int> { if n == 0 then [100] else Rt(n - 1) + [n] }
function St(n: nat): string { if n == 0 then "." else "a" + St(n - 1) }
function Se(n: nat): set<int> { if n == 0 then {7} else {n % 3} + Se(n - 1) }
function Df(n: nat): set<int> { if n == 0 then {7, 1, 2, 9} else Df(n - 1) - {n} }
function Ms(n: nat): multiset<int> { if n == 0 then multiset{} else multiset{n % 2} + Ms(n - 1) }
function Re(n: nat): real { if n == 0 then 0.5 else 1.5 + Re(n - 1) }
function Mix(n: nat, k: int): int {
  if n == 0 then k else var m := n - 1; if n % 2 == 0 then Mix(m, k + 1) else assert n > 0; 3 + Mix(m, k)
}
function Gen<T>(n: nat, t: T): seq<T> { if n == 0 then [] else [t] + Gen(n - 1, t) }
function Tl(n: nat): int { if n == 0 then 5 else assert true; Tl(n - 1) }
newtype u32 = x: int | 0 <= x < 0x1_0000_0000
function Nt(n: nat): u32 { if n == 0 then 1 else 2 + Nt(n - 1) }
type Even = x: int | x % 2 == 0
function Ev(n: nat): Even { if n == 0 then 4 else 2 + Ev(n - 1) }
class C { var v: int constructor () { v := 3; }
  function F(n: nat): int reads this { if n == 0 then v else v + F(n - 1) }
  static function S(n: nat, ghost g: int): int { if n == 0 then 0 else 1 + S(n - 1, g + 1) }
}
trait T { const d: int function H(n: nat): int { if n == 0 then d else H(n - 1) + d } }
class I extends T { constructor () { d := 2; } }
method Main() {
  print Cnt(100000), " ", SubL(100000), " ", Fac(20), " ", FacR(10), " ", |Lt(3000)|, Lt(4), Rt(4), St(5), "\n";
  print Se(50000) == {7, 0, 1, 2}, Df(5) == {7, 9}, Ms(50000)[1], " ", Re(3), " ", Mix(100000, 1), " ", Gen(3, 'x'), Tl(100000), "\n";
  var c := new C(); var i := new I();
  print Nt(100000), " ", Ev(100000), " ", c.F(100000), " ", C.S(100000, 0), " ", (i as T).H(100000), " ", i.H(3), " ", Up(50000).Len(), "\n";
  var f := Cnt; print f(3), "\n";
}
"#,
        "200000 -5000049900 2432902008176640000 3628800 3001[4, 3, 2, 1, 100][100, 1, 2, 3, 4]aaaaa.\ntruetrue25000 5.0 200001 xxx5\n200001 200004 300003 100000 200002 8 50000\n6\n",
    );
}

/// These functions look similar, but Dafny does not change them. The results must stay correct.
#[test]
fn functions_without_accumulators() {
    check(
        ALL,
        r#"
function Two(n: nat): int { if n == 0 then 1 else 2 + (3 + Two(n - 1)) }
function Both(n: nat): int { if n == 0 then 1 else Both(n - 1) + Both(n - 1) }
function Swap(n: nat): seq<int> { if n == 0 then [] else if n % 2 == 0 then [n] + Swap(n - 1) else Swap(n - 1) + [n] }
function Minus(n: nat): int { if n == 0 then 1 else n - Minus(n - 1) }
function Bits(n: nat): bv8 { if n == 0 then 1 else 200 + Bits(n - 1) }
function Even(n: nat): int { if n == 0 then 1 else 2 + Odd(n - 1) }
function Odd(n: nat): int { if n == 0 then 0 else 1 + Even(n - 1) }
function Mixed(n: nat): int { if n == 0 then 1 else if n % 2 == 0 then 3 * Mixed(n - 1) else 2 + Mixed(n - 1) }
method Main() { print Two(4), Both(4), Swap(5), Minus(5), " ", Bits(3), " ", Even(5), " ", Mixed(5), "\n"; }
"#,
        "2116[4, 2, 1, 3, 5]2 89 8 35\n",
    );
}

/// Dafny's Rust program passes a depth of 50000 on its default stack.
#[test]
fn rust_has_a_large_stack() {
    check(
        &["rs"],
        r#"
function H(x: int): int { x + 1 }
function Dp(n: nat): int { if n == 0 then 0 else H(Dp(n - 1)) }
method Main() { print Dp(100000), "\n"; }
"#,
        "100000\n",
    );
}

/// `nat`, and members of datatypes and traits.
#[test]
fn accumulators_in_members() {
    check(
        MANAGED,
        r#"
datatype L = Nil | Cons(h: int, t: L) { function Len(): nat { match this case Nil => 0 case Cons(_, t) => 1 + t.Len() } }
function Up(n: nat, l: L): L { if n == 0 then l else Up(n - 1, Cons(n, l)) }
function N(l: L): nat { if l.Nil? then 0 else 1 + N(l.t) }
method Main() { print Up(60000, Nil).Len(), " ", N(Up(60000, Nil)), "\n"; }
"#,
        "60000 60000\n",
    );
}
