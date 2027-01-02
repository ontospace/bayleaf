//! Quantified well-formedness checks often repeat exactly the guard that
//! permits an access. Eliminate conjunctions inside one binder, then
//! instantiate complete display domains. Leave the remaining checks to Z3.

use std::borrow::Cow;

use bayleaf_boogie::{BBinOp, BoogieExpr};

#[path = "wp_display.rs"]
mod display;

/// Keep the quantified input until WP generation has determined whether
/// this is a local definedness check. Such a check must never become a
/// hypothesis for the next assertion merely because we expanded it.
pub fn for_solver(expr: &BoogieExpr) -> Cow<'_, BoogieExpr> {
    let reduced = reduce(expr);
    display::instantiate(reduced).map_or(Cow::Borrowed(reduced), Cow::Owned)
}

fn reduce(expr: &BoogieExpr) -> &BoogieExpr {
    if let BoogieExpr::Quant {
        is_forall: true,
        body,
        ..
    } = expr
        && entailed(body, &mut Vec::new())
    {
        &BoogieExpr::BoolLit(true)
    } else {
        expr
    }
}

fn entailed<'a>(term: &'a BoogieExpr, guards: &mut Vec<&'a BoogieExpr>) -> bool {
    match term {
        BoogieExpr::BoolLit(true) => true,
        BoogieExpr::Binary(BBinOp::Implies, guard, consequence) => {
            guards.push(guard);
            let proved = entailed(consequence, guards);
            guards.pop();
            proved
        }
        BoogieExpr::Binary(BBinOp::And, a, b) => entailed(a, guards) && entailed(b, guards),
        // In particular, never descend through a binder with facts from
        // outside it. A quantifier or let can shadow any of those names.
        _ => guards.iter().any(|guard| has_conjunct(guard, term)),
    }
}

fn has_conjunct(guard: &BoogieExpr, term: &BoogieExpr) -> bool {
    match (guard, term) {
        (BoogieExpr::Binary(BBinOp::And, a, b), _) => {
            has_conjunct(a, term) || has_conjunct(b, term)
        }
        (BoogieExpr::Binary(BBinOp::Le, a, b), BoogieExpr::Binary(BBinOp::Le, c, d)) => {
            integer_literal(a) == integer_literal(c) && b == d
        }
        _ => guard == term,
    }
}

// The Boogie prelude gives LitInt the identity axiom. The source lower
// bound uses the marker, while generated range checks use the plain numeral.
fn integer_literal(term: &BoogieExpr) -> &BoogieExpr {
    if let BoogieExpr::App(name, args) = term
        && name == "LitInt"
        && let [n @ BoogieExpr::IntLit(_)] = args.as_slice()
    {
        n
    } else {
        term
    }
}

#[cfg(test)]
mod tests {
    use bayleaf_boogie::BoogieSort;

    use super::*;

    fn forall(body: BoogieExpr) -> BoogieExpr {
        BoogieExpr::forall(
            vec![("i".to_owned(), BoogieSort::Int)],
            Vec::new(),
            None,
            body,
        )
    }

    #[test]
    fn bounds_require_the_same_index_length_and_strictness() {
        let index = || BoogieExpr::var("i");
        let upper = |op, end| BoogieExpr::bin(op, index(), BoogieExpr::var(end));
        let lower = |n| BoogieExpr::bin(BBinOp::Le, n, index());
        let guard = BoogieExpr::and(
            lower(BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)])),
            upper(BBinOp::Lt, "n"),
        );
        let check = |limit| {
            forall(BoogieExpr::implies(
                guard.clone(),
                BoogieExpr::and(lower(BoogieExpr::int(0)), limit),
            ))
        };
        assert_eq!(
            reduce(&check(upper(BBinOp::Lt, "n"))),
            &BoogieExpr::BoolLit(true)
        );
        for limit in [
            upper(BBinOp::Lt, "m"),
            BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("j"), BoogieExpr::var("n")),
            lower(BoogieExpr::int(1)),
        ] {
            let expr = check(limit);
            assert_eq!(reduce(&expr), &expr);
        }
        let inclusive = forall(BoogieExpr::implies(
            upper(BBinOp::Le, "n"),
            upper(BBinOp::Lt, "n"),
        ));
        assert_eq!(reduce(&inclusive), &inclusive);
    }

    #[test]
    fn facts_do_not_leak_to_other_branches_or_shadowed_binders() {
        let p = BoogieExpr::app("P", vec![BoogieExpr::var("i")]);
        let q = BoogieExpr::app("Q", vec![BoogieExpr::var("i")]);
        let own = BoogieExpr::implies(p.clone(), p.clone());
        let proven = forall(BoogieExpr::implies(q.clone(), own.clone()));
        assert_eq!(reduce(&proven), &BoogieExpr::BoolLit(true));
        for body in [
            BoogieExpr::and(own, p.clone()),
            BoogieExpr::implies(BoogieExpr::or(p.clone(), q), p.clone()),
            BoogieExpr::implies(p.clone(), forall(p.clone())),
            BoogieExpr::implies(
                p.clone(),
                BoogieExpr::Let(vec![("i".to_owned(), BoogieExpr::int(0))], Box::new(p)),
            ),
        ] {
            let expr = forall(body);
            assert_eq!(reduce(&expr), &expr);
        }
    }
}
