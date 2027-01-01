//! Ground instances of quantified loop facts.

use crate::ir::ast::{BBinOp, BoogieExpr as Expr, BoogieSort};
use crate::lower::expr::boogie_expr_mentions_var as mentions;

/// Instantiating an invariant at its lower bound can be necessary after
/// matching-loop rewriting. For example, a trigger on both a[i] and a[j],
/// with j == i - 1, cannot fire at the first index when the predecessor read
/// is guarded by i > start. Keep every guard in this instance, including the
/// upper bound: there need not be a first element yet.
pub(super) fn lower_bound_instance(fact: &Expr) -> Option<Expr> {
    let Expr::Quant {
        is_forall: true,
        vars,
        body,
        ..
    } = fact
    else {
        return None;
    };
    let ((index, BoogieSort::Int), others) = vars.split_first()? else {
        return None;
    };
    if others.is_empty() {
        return None;
    }
    let mut guards = Vec::new();
    let mut rest = &**body;
    while let Expr::Binary(BBinOp::Implies, guard, next) = rest {
        conjuncts(guard, &mut guards);
        rest = next;
    }
    let start = guards.iter().find_map(|guard| {
        let Expr::Binary(op, left, right) = guard else {
            return None;
        };
        let (bound, var) = match op {
            BBinOp::Le | BBinOp::Lt => (left, right),
            BBinOp::Ge | BBinOp::Gt => (right, left),
            _ => return None,
        };
        if !matches!(&**var, Expr::Var(v) if v == index)
            || vars.iter().any(|(v, _)| mentions(bound, v))
        {
            return None;
        }
        Some(if matches!(op, BBinOp::Lt | BBinOp::Gt) {
            Expr::bin(BBinOp::Add, (**bound).clone(), Expr::int(1))
        } else {
            (**bound).clone()
        })
    })?;

    // Bind the other indices to the terms lifted out of array reads. Keep
    // the nested lets so each term sees the chosen value of the first index.
    let mut derived = Vec::new();
    for (name, _) in others {
        let value = guards.iter().find_map(|guard| {
            let Expr::Binary(BBinOp::Eq, left, right) = guard else {
                return None;
            };
            (matches!(&**left, Expr::Var(v) if v == name)
                && mentions(right, index)
                && !others.iter().any(|(v, _)| mentions(right, v)))
            .then(|| (**right).clone())
        })?;
        derived.push((name.clone(), value));
    }
    Some(Expr::Let(
        vec![(index.clone(), start)],
        Box::new(Expr::Let(derived, body.clone())),
    ))
}

fn conjuncts<'a>(guard: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary(BBinOp::And, left, right) = guard {
        conjuncts(left, out);
        conjuncts(right, out);
    } else {
        out.push(guard);
    }
}
