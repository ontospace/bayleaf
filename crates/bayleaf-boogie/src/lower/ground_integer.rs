//! Instantiate a transparent integer definition at a closed argument tuple.
//!
//! The robust arithmetic solver avoids false proofs on wide integers, but
//! matching thousands of recursive unfoldings in SMT is unreliable. Reduce
//! the defining equations instead. This pass sees only the call, never the
//! claim about its result. No contract is used to compute a value.
//!
//! Failure to reduce (including a resource limit) leaves the ordinary VC
//! unchanged. A separate stack keeps the host stack independent of recursion.

use bayleaf_resolve::{
    DefId, FunctionHir, LocalId, Ty, TypedDecreases, TypedExpr, TypedExprKind as E, VarDeclHir,
};
use bayleaf_syntax::{BinOp, FunctionKind, UnOp};

use super::{LowerCtx, WIDE_NUMERAL_DIGITS, big_int::BigInt};
use crate::ir::ast::{BUnOp, BoogieExpr};

// Bounds on optional compiler work, not on the integers in the source language.
const MAX_DIGITS: usize = 4096;
const MAX_STEPS: usize = 100_000;
const MAX_WORK: usize = 1 << 24;

fn literal(arg: &BoogieExpr) -> Option<(&str, bool)> {
    let BoogieExpr::App(name, args) = arg else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    if name != "LitInt" {
        return None;
    }
    match inner {
        BoogieExpr::IntLit(n) => Some((n, false)),
        BoogieExpr::Unary(BUnOp::Neg, e) => match e.as_ref() {
            BoogieExpr::IntLit(n) => Some((n, true)),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn unfold<'a>(
    ctx: &LowerCtx<'a>,
    f: &'a FunctionHir,
    args: &[BoogieExpr],
) -> Option<BoogieExpr> {
    if ctx.opts.disable_nonlinear_arithmetic
        || ctx.contains_hide
        || ctx.checking_result.is_some()
        || ctx.def_rec_scc.is_some()
        || args.len() != f.params.len()
        || args.len() > MAX_STEPS
        || !args
            .iter()
            .any(|arg| literal(arg).is_some_and(|(n, _)| n.len() >= WIDE_NUMERAL_DIGITS))
    {
        return None;
    }
    let method = ctx.methods_by_id.get(&ctx.active_method?)?;
    if method.module_path != f.module_path
        || method.is_included
        || method.verify_disabled
        || method.is_axiom
        || method.auto_reveal_depth.is_some()
        || ctx.prog.program.has_fuel_scope(method.span)
    {
        return None;
    }
    let mut machine = Machine {
        module: &f.module_path,
        pending: vec![Step::Call(f)],
        values: Vec::new(),
        frames: Vec::new(),
        work: MAX_WORK,
        recurred: false,
    };
    for arg in args {
        let (digits, negative) = literal(arg)?;
        let n = parse(digits)?;
        machine.push(Value::Int(if negative { n.neg() } else { n }))?;
    }
    let n = machine.run(ctx)?;
    let magnitude = BoogieExpr::IntLit(n.abs().to_string());
    Some(if n.is_negative() {
        BoogieExpr::Unary(BUnOp::Neg, Box::new(magnitude))
    } else {
        magnitude
    })
}

fn parse(digits: &str) -> Option<BigInt> {
    (digits.len() <= MAX_DIGITS).then_some(())?;
    BigInt::parse(digits)
}

#[derive(Clone)]
enum Value {
    Int(BigInt),
    Bool(bool),
}

impl Value {
    fn check(&self, ty: &Ty) -> Option<()> {
        match (self, ty) {
            (Self::Int(_), Ty::Int) | (Self::Bool(_), Ty::Bool) => Some(()),
            (Self::Int(n), Ty::Nat) if !n.is_negative() => Some(()),
            _ => None,
        }
    }
}

struct Frame {
    id: DefId,
    locals: Vec<(LocalId, Value)>,
}

impl Frame {
    fn lookup(&self, id: LocalId) -> Option<&Value> {
        self.locals
            .iter()
            .rev()
            .find(|(key, _)| *key == id)
            .map(|(_, value)| value)
    }

    fn bind(&mut self, var: &VarDeclHir, value: Value) -> Option<()> {
        value.check(&var.ty)?;
        self.locals.push((var.id, value));
        Some(())
    }

    fn decreases_from(&self, parent: &Self, f: &FunctionHir) -> Option<()> {
        let [TypedDecreases::Expr(measure)] = f.decreases.as_slice() else {
            return None;
        };
        let E::Local(id, _) = measure.kind else {
            return None;
        };
        let Value::Int(before) = parent.lookup(id)? else {
            return None;
        };
        let Value::Int(after) = self.lookup(id)? else {
            return None;
        };
        (f.is_recursive && f.has_explicit_decreases && !after.is_negative() && after < before)
            .then_some(())
    }
}

enum Step<'a> {
    Eval(&'a TypedExpr),
    Unary(UnOp),
    Right(BinOp, &'a TypedExpr),
    Binary(BinOp),
    Choose(&'a TypedExpr, &'a TypedExpr),
    Bind(&'a VarDeclHir),
    Unbind,
    Call(&'a FunctionHir),
    Require,
    Return(&'a Ty),
}

struct Machine<'a> {
    module: &'a [String],
    pending: Vec<Step<'a>>,
    values: Vec<Value>,
    frames: Vec<Frame>,
    work: usize,
    recurred: bool,
}

impl<'a> Machine<'a> {
    fn push(&mut self, value: Value) -> Option<()> {
        if let Value::Int(n) = &value {
            let limbs = n.limb_count();
            if limbs > MAX_DIGITS.div_ceil(9) {
                return None;
            }
            self.work = self.work.checked_sub(limbs)?;
        }
        self.values.push(value);
        Some(())
    }

    fn run(mut self, ctx: &LowerCtx<'a>) -> Option<BigInt> {
        for _ in 0..MAX_STEPS {
            let Some(step) = self.pending.pop() else {
                let Value::Int(result) = self.values.pop()? else {
                    return None;
                };
                return (self.recurred && self.frames.is_empty() && self.values.is_empty())
                    .then_some(result);
            };
            match step {
                Step::Eval(e) => self.eval(ctx, e)?,
                Step::Unary(op) => {
                    let result = match (op, self.values.pop()?) {
                        (UnOp::Neg, Value::Int(n)) => Value::Int(n.neg()),
                        (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
                        _ => return None,
                    };
                    self.push(result)?;
                }
                Step::Right(op, rhs) => {
                    match (op, self.values.last()?) {
                        (BinOp::And, Value::Bool(false)) | (BinOp::Or, Value::Bool(true)) => {
                            continue;
                        }
                        (BinOp::And | BinOp::Or, Value::Bool(_)) => {
                            self.values.pop()?;
                        }
                        _ => self.pending.push(Step::Binary(op)),
                    }
                    self.pending.push(Step::Eval(rhs));
                }
                Step::Binary(op) => self.binary(op)?,
                Step::Choose(yes, no) => {
                    let Value::Bool(take) = self.values.pop()? else {
                        return None;
                    };
                    self.pending.push(Step::Eval(if take { yes } else { no }));
                }
                Step::Bind(var) => self.frames.last_mut()?.bind(var, self.values.pop()?)?,
                Step::Unbind => {
                    self.frames.last_mut()?.locals.pop()?;
                }
                Step::Call(f) => self.call(ctx, f)?,
                Step::Require => {
                    if !matches!(self.values.pop()?, Value::Bool(true)) {
                        return None;
                    }
                }
                Step::Return(ty) => {
                    self.values.last()?.check(ty)?;
                    self.frames.pop()?;
                }
            }
        }
        None
    }

    fn eval(&mut self, ctx: &LowerCtx<'a>, e: &'a TypedExpr) -> Option<()> {
        if !matches!(e.ty, Ty::Int | Ty::Nat | Ty::Bool) {
            return None;
        }
        match &e.kind {
            E::IntLit(n) => self.push(Value::Int(parse(n)?))?,
            E::BoolLit(b) => self.push(Value::Bool(*b))?,
            E::Local(id, _) => self.push(self.frames.last()?.lookup(*id)?.clone())?,
            E::Unary { op, expr } => self.pending.extend([Step::Unary(*op), Step::Eval(expr)]),
            E::Binary { op, left, right } => self
                .pending
                .extend([Step::Right(*op, right), Step::Eval(left)]),
            E::If {
                cond,
                then_branch,
                else_branch,
            } => self
                .pending
                .extend([Step::Choose(then_branch, else_branch), Step::Eval(cond)]),
            E::Let {
                vars,
                rhs,
                is_such_that: false,
                body,
                ..
            } => {
                let ([var], [value]) = (vars.as_slice(), rhs.as_slice()) else {
                    return None;
                };
                self.pending.extend([
                    Step::Unbind,
                    Step::Eval(body),
                    Step::Bind(var),
                    Step::Eval(value),
                ]);
            }
            E::FunctionCall {
                func,
                args,
                prefix_k: None,
                receiver: None,
                at_label: None,
                owner_args,
                type_args,
            } if type_args.is_empty() && owner_args.is_empty() => {
                let f = ctx.functions_by_id.get(func).copied()?;
                if args.len() != f.params.len() || args.len() + self.pending.len() > MAX_STEPS {
                    return None;
                }
                self.work = self.work.checked_sub(args.len())?;
                self.pending.push(Step::Call(f));
                self.pending.extend(args.iter().rev().map(Step::Eval));
            }
            _ => return None,
        }
        Some(())
    }

    fn call(&mut self, ctx: &LowerCtx<'a>, f: &'a FunctionHir) -> Option<()> {
        if ctx.fn_is_reveal_guarded(f)
            || f.module_path != self.module
            || ctx.prog.program.has_fuel_scope(f.span)
            || f.is_axiom
            || f.verify_disabled
            || f.is_included
            || 2 * f.requires.len() + self.pending.len() > MAX_STEPS
            || f.fuel.is_some()
            || f.auto_reveal_depth.is_some()
            || f.by_method.is_some()
            || f.this_param.is_some()
            || f.enclosing_datatype.is_some()
            || !f.type_params.is_empty()
            || ctx.heap_funcs.contains(&f.id)
            || !f.reads.is_empty()
            || f.reads_star
            || f.reads_star_star
            || !matches!(f.return_ty, Ty::Int | Ty::Nat)
            || !matches!(
                f.kind,
                FunctionKind::Function | FunctionKind::FunctionMethod
            )
        {
            return None;
        }
        let mut frame = Frame {
            id: f.id,
            locals: Vec::new(),
        };
        let start = self.values.len().checked_sub(f.params.len())?;
        for (var, value) in f.params.iter().zip(self.values.drain(start..)) {
            frame.bind(var, value)?;
        }
        // Only direct recursion with a checked, strictly descending natural
        // measure is supported. Mutual recursion takes the regular SMT path.
        if let Some(parent) = self.frames.iter().rev().find(|p| p.id == f.id) {
            if self.frames.last()?.id != f.id {
                return None;
            }
            frame.decreases_from(parent, f)?;
            self.recurred = true;
        }
        self.frames.push(frame);
        self.pending
            .extend([Step::Return(&f.return_ty), Step::Eval(f.body.as_ref()?)]);
        self.work = self.work.checked_sub(f.requires.len())?;
        for pre in f.requires.iter().rev() {
            self.pending.extend([Step::Require, Step::Eval(&pre.expr)]);
        }
        Some(())
    }

    fn binary(&mut self, op: BinOp) -> Option<()> {
        let right = self.values.pop()?;
        let left = self.values.pop()?;
        let (x, y) = match (left, right) {
            (Value::Int(x), Value::Int(y)) => (x, y),
            (Value::Bool(x), Value::Bool(y)) => {
                return self.push(Value::Bool(match op {
                    BinOp::Eq => x == y,
                    BinOp::Neq => x != y,
                    _ => return None,
                }));
            }
            _ => return None,
        };
        let cost = match op {
            BinOp::Div | BinOp::Mod if y.limb_count() > 1 => 32 * x.limb_count() * y.limb_count(),
            BinOp::Mul => x.limb_count() * y.limb_count(),
            _ => x.limb_count().max(y.limb_count()),
        };
        self.work = self.work.checked_sub(cost)?;
        self.push(match op {
            BinOp::Add => Value::Int(x.add(&y)),
            BinOp::Sub => Value::Int(x.sub(&y)),
            BinOp::Mul => Value::Int(x.mul(&y)),
            BinOp::Div => Value::Int(x.div_mod(&y)?.0),
            BinOp::Mod => Value::Int(x.div_mod(&y)?.1),
            BinOp::Eq => Value::Bool(x == y),
            BinOp::Neq => Value::Bool(x != y),
            BinOp::Lt => Value::Bool(x < y),
            BinOp::Gt => Value::Bool(x > y),
            BinOp::Le => Value::Bool(x <= y),
            BinOp::Ge => Value::Bool(x >= y),
            _ => return None,
        })
    }
}
