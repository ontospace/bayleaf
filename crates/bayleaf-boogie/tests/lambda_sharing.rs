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
