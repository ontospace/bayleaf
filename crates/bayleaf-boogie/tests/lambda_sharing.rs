//! Equal lambda expressions share one function, so that the solver sees equal values.

use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;

/// The postcondition of a recursive call has the lambda of the lemma's own postcondition.
#[test]
fn a_recursive_call_of_a_generic_lemma_shares_its_lambda() {
    let src = r"
datatype L<T> = N | C(h: T, t: L<T>)
ghost predicate P<A, B>(h: A -> L<B>)
ghost function Id<A>(a: L<A>): L<A> { a }
lemma R<A, B>(f: A -> L<B>, n: nat)
  ensures P((x: A) => Id(f(x)))
{
  if n > 0 { R(f, n - 1); } else { assume P((x: A) => Id(f(x))); }
}
";
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = rewrite_program(&resolved, &opts);
    let bpl = format_boogie_program(&translate_to_boogie(&rewritten, &opts));
    let lambdas = bpl
        .lines()
        .filter(|l| l.starts_with("function LambdaHandle_") && !l.contains("#canCall"))
        .count();
    assert_eq!(lambdas, 1);
}

/// Set and map comprehensions share one symbol across a method call (`fuel = None`) and an
/// inlined predicate assertion (`fuel = two_fuel()`), as in `dafny4/Regression19.dfy`.
#[test]
fn comprehensions_share_symbols_across_default_fuel() {
    let src = r"
ghost predicate ViaSetComprehension(s: set<int>) {
  |set q | q in s && q == 5| != 0
}
ghost predicate ViaMapComprehension(s: set<int>) {
  |(map q | q in s && q == 5 :: true).Keys| != 0
}
lemma NonemptySet(x: int, s: set<int>)
  requires x in s
  ensures |s| != 0
{}
lemma NonemptyMap(x: int, m: map<int, bool>)
  requires x in m.Keys
  ensures |m| != 0
{}
method M(s: set<int>)
  requires s == {5}
{
  NonemptySet(5, set q | q in s && q == 5);
  assert ViaSetComprehension(s);
  NonemptyMap(5, map q | q in s && q == 5 :: true);
  assert ViaMapComprehension(s);
}
";
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = rewrite_program(&resolved, &opts);
    let bpl = format_boogie_program(&translate_to_boogie(&rewritten, &opts));
    let set_comps = bpl
        .lines()
        .filter(|l| l.starts_with("function Comp_") && l.ends_with(": [Box]bool;"))
        .count();
    let map_comps = bpl
        .lines()
        .filter(|l| l.starts_with("function Comp_") && l.ends_with(": Map;"))
        .count();
    assert_eq!(set_comps, 1, "expected 1 set Comp symbol:\n{bpl}");
    assert_eq!(map_comps, 1, "expected 1 map Comp symbol:\n{bpl}");
}
