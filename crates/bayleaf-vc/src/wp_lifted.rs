//! Ground instances for matching-loop rewrites with lifted indices.

use std::collections::HashSet;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieExpr as Expr, BoogieSort};

/// The slice tells us how Boogie uses a checked universal. A purely
/// negative occurrence introduces a tuple of witnesses. Expose the first
/// guarded instance of the preceding lifted fact to match that tuple.
/// If the check also supplies a premise for a continuation, the positive
/// and negative occurrences share a quantifier. Instantiate both premises
/// at their point of use, after the check, leaving the assertion intact.
///
/// Every added term is a consequence of a retained universal. A step from
/// another branch might be unreachable, so its instance must be guarded
/// by that step, even inside a later assumption.
pub(super) fn instantiate(defs: &mut [(String, Expr)]) {
    let mut previous: Option<(usize, Expr)> = None;
    let mut pending = Vec::new();
    for (i, (_, def)) in defs.iter().enumerate() {
        let Expr::Binary(BBinOp::And, reach, rhs) = def else {
            continue;
        };
        let Expr::Unary(BUnOp::Not, check) = rhs.as_ref() else {
            if let Some(instance) = lower_bound_instance(rhs) {
                previous = Some((i, instance));
            }
            continue;
        };
        let Some((prior, fact)) = &previous else {
            continue;
        };
        let Some(instance) = lower_bound_instance(check) else {
            continue;
        };
        if let Some((_, Expr::Binary(BBinOp::And, next_reach, next))) = defs.get(i + 1)
            && next_reach == reach
            && next == check
        {
            let guarded = Expr::implies(Expr::var(&defs[*prior].0), fact.clone());
            pending.push((i + 1, Expr::and(instance, guarded)));
        } else {
            pending.push((*prior, fact.clone()));
        }
    }
    for (i, instance) in pending {
        if let Expr::Binary(BBinOp::And, _, premise) = &mut defs[i].1 {
            **premise = Expr::and((**premise).clone(), instance);
        }
    }
}

fn mentions(expr: &Expr, name: &str) -> bool {
    let mut free = HashSet::new();
    super::collect_expr_vars(expr, &mut Vec::new(), &mut free);
    free.contains(name)
}

/// Instantiating an invariant at its lower bound can be necessary after
/// matching-loop rewriting. For example, a trigger on both a[i] and a[j],
/// with j == i - 1, cannot fire at the first index when the predecessor read
/// is guarded by i > start. Keep every guard in this instance, including the
/// upper bound: there need not be a first element yet.
fn lower_bound_instance(fact: &Expr) -> Option<Expr> {
    let Expr::Quant {
        is_forall: true,
        vars,
        triggers,
        body,
        ..
    } = fact
    else {
        return None;
    };
    let ((index, BoogieSort::Int), others) = vars.split_first()? else {
        return None;
    };
    // Generated well-formedness conditions can reuse the same index
    // equalities. Only a multi-pattern needs the missing predecessor term.
    if others.is_empty() || !triggers.iter().any(|group| group.len() > 1) {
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
