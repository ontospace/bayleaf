//! Ground universally closed checks over finite integer displays.
//! Membership of every binder in a display makes the Cartesian product
//! complete. Keep every residual condition and all explicit triggers.

use bayleaf_boogie::{BBinOp, BUnOp, BoogieExpr as Expr, BoogieSort};

fn unbox(e: &Expr) -> Option<&Expr> {
    if let Expr::App(f, args) = e
        && f == "Box_Int"
        && let [v] = args.as_slice()
    {
        return Some(v);
    }
    None
}

/// An alternative must name a value of the enclosing scope. In particular,
/// a range such as x in {x, 0} is not an enumeration.
fn independent(e: &Expr, vars: &[(String, BoogieSort)]) -> bool {
    match e {
        Expr::Var(v) => vars.iter().all(|(name, _)| name != v),
        Expr::IntLit(_) => true,
        Expr::Unary(BUnOp::Neg, v) => independent(v, vars),
        Expr::App(f, args) if f == "LitInt" && args.len() == 1 => independent(&args[0], vars),
        _ => false,
    }
}

fn display<'a>(mut set: &'a Expr, vars: &[(String, BoogieSort)]) -> Option<Vec<&'a Expr>> {
    let mut elems = Vec::new();
    while let Expr::App(f, args) = set {
        match (f.as_str(), &args[..]) {
            ("Set#Empty", []) => return Some(elems),
            ("LitSet", [inner]) => set = inner,
            ("Set#UnionOne", [inner, key]) => {
                let elem = unbox(key)?;
                if !independent(elem, vars) {
                    return None;
                }
                elems.push(elem);
                set = inner;
            }
            _ => return None,
        }
    }
    None
}

/// Only a required, positive conjunct can define a domain. Keep every
/// other predicate, including repeated constraints on the same binder.
fn domains<'a>(
    guard: &'a Expr,
    vars: &[(String, BoogieSort)],
    choices: &mut [Option<Vec<&'a Expr>>],
    rest: &mut Vec<&'a Expr>,
) {
    if let Expr::Binary(BBinOp::And, left, right) = guard {
        domains(left, vars, choices, rest);
        domains(right, vars, choices, rest);
    } else if let Expr::Select(set, key) = guard
        && let Some(Expr::Var(name)) = unbox(key)
        && let Some(i) = vars.iter().position(|(v, _)| v == name)
        && choices[i].is_none()
        && let Some(elems) = display(set, vars)
    {
        choices[i] = Some(elems);
    } else {
        rest.push(guard);
    }
}

fn conjunction(checks: &mut [Expr]) -> Expr {
    match checks {
        [] => Expr::BoolLit(true),
        [e] => std::mem::replace(e, Expr::BoolLit(true)),
        _ => {
            let (l, r) = checks.split_at_mut(checks.len() / 2);
            Expr::and(conjunction(l), conjunction(r))
        }
    }
}

pub(super) fn instantiate(expr: &Expr) -> Option<Expr> {
    let Expr::Quant {
        is_forall: true,
        vars,
        triggers,
        body,
        ..
    } = expr
    else {
        return None;
    };
    if !triggers.is_empty() || vars.is_empty() || vars.iter().any(|(_, s)| *s != BoogieSort::Int) {
        return None;
    }
    let Expr::Binary(BBinOp::Implies, guard, conclusion) = &**body else {
        return None;
    };
    let mut choices = vec![None; vars.len()];
    let mut rest = Vec::new();
    domains(guard, vars, &mut choices, &mut rest);
    let choices: Vec<_> = choices.into_iter().collect::<Option<_>>()?;
    if choices.iter().any(Vec::is_empty) {
        return Some(Expr::BoolLit(true));
    }
    let tuples = choices
        .iter()
        .try_fold(1usize, |n, xs| n.checked_mul(xs.len()))?;
    // Avoid exponential growth. The displays alone have at least these
    // nodes (empty, union, box, value). If there are more tuples than
    // nodes, keep the original quantifier with all its triggers.
    let nodes = choices.iter().map(|xs| 1 + 3 * xs.len()).sum::<usize>();
    if tuples > nodes {
        return None;
    }
    let remaining = rest
        .into_iter()
        .cloned()
        .fold(Expr::BoolLit(true), Expr::and);
    let predicate = Expr::implies(remaining, (**conclusion).clone());
    let mut cases = Vec::with_capacity(tuples);
    for mut index in 0..tuples {
        let mut bindings = Vec::with_capacity(vars.len());
        for ((v, _), alternatives) in vars.iter().zip(&choices) {
            let value = alternatives[index % alternatives.len()];
            bindings.push((v.clone(), value.clone()));
            index /= alternatives.len();
        }
        cases.push(Expr::Let(bindings, Box::new(predicate.clone())));
    }
    Some(conjunction(&mut cases))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn boxed(e: Expr) -> Expr {
        Expr::app("Box_Int", vec![e])
    }

    fn member(v: Expr) -> Expr {
        let set = Expr::app(
            "Set#UnionOne",
            vec![Expr::app("Set#Empty", vec![]), boxed(v)],
        );
        Expr::Select(Box::new(set), Box::new(boxed(Expr::var("i"))))
    }

    fn guarded(guard: Expr, triggers: Vec<Vec<Expr>>) -> Expr {
        Expr::forall(
            vec![("i".to_owned(), BoogieSort::Int)],
            triggers,
            None,
            Expr::implies(guard, Expr::app("P", vec![Expr::var("i")])),
        )
    }

    #[test]
    fn only_required_independent_displays_can_replace_binders() {
        let domain = member(Expr::var("a"));
        let p = Expr::app("P", vec![Expr::var("i")]);
        assert!(matches!(
            instantiate(&guarded(domain.clone(), vec![])),
            Some(Expr::Let(..))
        ));
        for q in [
            guarded(member(Expr::var("i")), vec![]),
            guarded(Expr::or(domain.clone(), p.clone()), vec![]),
            guarded(domain, vec![vec![p]]),
        ] {
            assert_eq!(instantiate(&q), None);
        }
    }
}
