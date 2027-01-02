//! Ground instances for explicit requirements about indexed elements.

use crate::ir::ast::{BBinOp, BoogieCmd, BoogieExpr as Expr, BoogieSort};

fn premise(command: &BoogieCmd) -> Option<&Expr> {
    match command {
        BoogieCmd::Assume(fact) | BoogieCmd::TrackedAssume(_, fact) => Some(fact),
        _ => None,
    }
}

fn bounds<'a>(fact: &'a Expr, out: &mut Vec<(&'a Expr, &'a Expr)>) {
    let Expr::Binary(op, left, right) = fact else {
        return;
    };
    let (index, length) = match op {
        BBinOp::Lt => (left.as_ref(), right.as_ref()),
        BBinOp::Gt => (right.as_ref(), left.as_ref()),
        BBinOp::And => {
            bounds(left, out);
            bounds(right, out);
            return;
        }
        _ => return,
    };
    if let Expr::App(name, args) = length
        && name == "Seq#Length"
        && let [sequence] = args.as_slice()
        && !out.contains(&(sequence, index))
    {
        out.push((sequence, index));
    }
}

fn instances(fact: &Expr, bounds: &[(&Expr, &Expr)], out: &mut Vec<Expr>) {
    if let Expr::Binary(BBinOp::And, left, right) = fact {
        instances(left, bounds, out);
        instances(right, bounds, out);
    } else if let Expr::Quant {
        is_forall: true,
        vars,
        triggers,
        body,
        ..
    } = fact
        && let [(binder, BoogieSort::Int)] = vars.as_slice()
    {
        for &(sequence, index) in bounds {
            if triggers.iter().any(|group| {
                matches!(group.as_slice(),
                [Expr::App(op,args)] if op=="Seq#Index"
                && matches!(args.as_slice(), [s,Expr::Var(k)] if s == sequence && k == binder))
            }) {
                out.push(Expr::Let(
                    vec![(binder.clone(), index.clone())],
                    body.clone(),
                ));
            }
        }
    }
}

/// For a requirement `i < |s|`, a contractual universal over `s[k]`
/// can be needed at `i` even when the body calls a recursive helper
/// and never selects that element directly. Keep the universal and
/// instantiate its entire body, including its own domain and guard.
/// Attach each consequence to the original premise so tracking, labels
/// and path conditions retain exactly the same scope.
pub(super) fn instantiate(commands: &mut [BoogieCmd], requires: &[usize]) {
    let mut endpoints = Vec::new();
    for &position in requires {
        if let Some(fact) = premise(&commands[position]) {
            bounds(fact, &mut endpoints);
        }
    }
    if endpoints.is_empty() {
        return;
    }
    let mut pending = Vec::new();
    for &position in requires {
        if let Some(fact) = premise(&commands[position]) {
            let mut facts = Vec::new();
            instances(fact, &endpoints, &mut facts);
            if !facts.is_empty() {
                pending.push((position, facts));
            }
        }
    }
    for (position, facts) in pending {
        if let BoogieCmd::Assume(fact) | BoogieCmd::TrackedAssume(_, fact) = &mut commands[position]
        {
            let original = std::mem::replace(fact, Expr::BoolLit(true));
            *fact = facts.into_iter().fold(original, Expr::and);
        }
    }
}
