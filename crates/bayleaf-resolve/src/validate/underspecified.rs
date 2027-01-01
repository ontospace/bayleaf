//! Reports types that nothing in the program determines.
//!
//! This resolver leaves a type variable open in some programs where Dafny finds the type. Thus an
//! open type variable is not sufficient for an error. [`Uses`] first collects the type variables
//! that occur in a position that can determine a type, and those never give an error.

use super::constructor_variables;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use bayleaf_core::{FastHashMap, Span};
use bayleaf_syntax::BinOp;

use super::visitor::{HirVisitor, walk_expr, walk_stmt};
use crate::model::hir::{
    TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmt,
    TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::model::unify::TypeUnifier;
use crate::passes::decl_resolve::PendingUnits;
use crate::passes::expr_resolve::resolve_failed_ty;
use crate::passes::mismatch::{inferred, without_numbers};

/// The errors for underspecified types, which Dafny gives only when there is no other error.
#[must_use]
pub fn underspecified_types(ctx: &ResolverCtx, pending: &PendingUnits) -> Vec<(Span, String)> {
    if !ctx.diagnostics.is_empty() || !ctx.unifier.has_open_proxies() {
        return Vec::new();
    }
    let program = &ctx.program;
    let mut uses = Uses {
        ctx,
        unifier: &ctx.unifier,
        determined: HashSet::new(),
        open_cache: RefCell::new(FastHashMap::default()),
        open_constructors: HashSet::new(),
    };
    uses.visit_program();
    let mut checker = Checker {
        ctx,
        unifier: &ctx.unifier,
        assign_ops: &ctx.assign_ops,
        refresh: ctx.type_system_refresh,
        determined: uses.determined,
        reported: HashSet::new(),
        errors: Vec::new(),
    };
    for c in &program.consts {
        if !c.is_included && c.init.is_some() && checker.is_open(&c.ty) {
            let of = checker.of_type(&c.ty);
            let name = (pending.consts.iter())
                .find(|decl| decl.id == c.id)
                .map_or(c.span, |decl| decl.decl.name.span);
            checker.report(
                name,
                &c.ty,
                format!("the type{of} of this const is underspecified"),
            );
        }
    }
    for f in &program.functions {
        if f.is_included {
            continue;
        }
        if let Some(body) = &f.body {
            checker.visit_expr(body);
        }
        for stmt in f.by_method.iter().flatten() {
            checker.visit_stmt(stmt);
        }
    }
    for m in &program.methods {
        if m.is_included {
            continue;
        }
        for stmt in m.body.iter().flatten() {
            checker.visit_stmt(stmt);
        }
    }
    // Prefer the declaration diagnostic when a comparison shares its
    // unresolved type arguments with a variable.
    checker.errors.extend(constructor_variables::errors(
        ctx,
        uses.open_constructors,
        checker.reported,
    ));
    checker.errors
}

struct Checker<'a> {
    ctx: &'a ResolverCtx,
    unifier: &'a TypeUnifier,
    assign_ops: &'a HashMap<Span, Span>,
    refresh: bool,
    determined: HashSet<u32>,
    /// The type variables with an error.
    reported: HashSet<u32>,
    errors: Vec<(Span, String)>,
}

fn mentions(ty: &Ty, param: u32) -> bool {
    if matches!(ty, Ty::TypeParam { id, .. } if *id == param) {
        return true;
    }
    let mut found = false;
    ty.for_each_child(&mut |child| {
        if !found {
            found = mentions(child, param);
        }
    });
    found
}

/// Collects the type variables that occur where a type can be determined.
struct Uses<'a> {
    ctx: &'a ResolverCtx,
    unifier: &'a TypeUnifier,
    determined: HashSet<u32>,
    open_cache: RefCell<FastHashMap<u32, bool>>,
    open_constructors: HashSet<Span>,
}

impl Uses<'_> {
    fn is_open_cached(&self, ty: &Ty) -> bool {
        if let Ty::Proxy(id) = ty {
            if let Some(&cached) = self.open_cache.borrow().get(id) {
                return cached;
            }
            let open = match self.unifier.resolve(ty) {
                Ty::Proxy(root) => !self.unifier.is_numeric_proxy(root),
                resolved => self.is_open_cached(&resolved),
            };
            self.open_cache.borrow_mut().insert(*id, open);
            return open;
        }
        let mut open = false;
        ty.for_each_child(&mut |child| {
            if !open {
                open = self.is_open_cached(child);
            }
        });
        open
    }

    fn open_vars(&self, ty: &Ty) -> HashSet<u32> {
        if !self.is_open_cached(ty) {
            return HashSet::new();
        }
        self.unifier.open_variables(ty)
    }

    fn visit_program(&mut self) {
        for c in &self.ctx.program.consts {
            if c.is_included {
                continue;
            }
            if let Some(init) = &c.init {
                self.value(init, &c.ty);
            }
        }
        for f in &self.ctx.program.functions {
            if f.is_included {
                continue;
            }
            self.signature(f.params.iter());
            self.determine(&f.return_ty);
            for expr in f
                .requires
                .iter()
                .chain(&f.ensures)
                .map(|clause| &clause.expr)
            {
                self.visit_expr(expr);
            }
            f.reads
                .iter()
                .chain(&f.body)
                .for_each(|e| self.visit_expr(e));
            f.by_method
                .iter()
                .flatten()
                .for_each(|s| self.visit_stmt(s));
        }
        for m in &self.ctx.program.methods {
            if m.is_included {
                continue;
            }
            self.signature(m.params.iter().chain(&m.returns));
            for expr in m
                .requires
                .iter()
                .chain(&m.ensures)
                .map(|clause| &clause.expr)
            {
                self.visit_expr(expr);
            }
            for e in &m.reads {
                self.visit_expr(e);
            }
            for s in m.body.iter().flatten() {
                self.visit_stmt(s);
            }
        }
    }

    fn signature<'t>(&mut self, params: impl Iterator<Item = &'t VarDeclHir>) {
        for param in params {
            self.determine(&param.ty);
            if let Some(default) = &param.default {
                self.visit_expr(default);
            }
        }
    }

    fn determine(&mut self, ty: &Ty) {
        if self.is_open_cached(ty) {
            self.determined.extend(self.unifier.open_variables(ty));
        }
    }

    /// The types must have the same type variables. If not, one of them gives the other its type.
    fn same(&mut self, a: &Ty, b: &Ty) {
        let a_open = self.is_open_cached(a);
        let b_open = self.is_open_cached(b);
        if !a_open && !b_open {
            return;
        }
        if self.open_vars(a) != self.open_vars(b) {
            if a_open {
                self.determine(a);
            }
            if b_open {
                self.determine(b);
            }
        }
    }

    /// A value for a variable, an element or an operand of type `target`.
    fn value(&mut self, expr: &TypedExpr, target: &Ty) {
        self.same(&expr.ty, target);
        self.neutral(expr);
    }

    /// The type arguments of a call. A type parameter in a parameter gets its type from the
    /// argument.
    fn type_args(&mut self, params: &[TypeParamHir], args: &[Ty], formals: &[VarDeclHir]) {
        // An omitted type argument in a signature is a type parameter.
        let is_known = params.len() == args.len()
            && !params.iter().any(|param| param.name.starts_with('_'))
            && (formals.iter()).all(|f| !self.is_open_cached(&f.ty));
        for (index, arg) in args.iter().enumerate() {
            let is_free = is_known
                && params.get(index).is_some_and(|param| {
                    formals.iter().all(|formal| !mentions(&formal.ty, param.id))
                });
            if !is_free {
                self.determine(arg);
            }
        }
    }

    /// The results of a call must get their open types from its type arguments.
    fn results<'t>(&mut self, results: impl Iterator<Item = &'t Ty>, type_args: &[Ty]) {
        let mut known = HashSet::new();
        for ty in type_args {
            if self.is_open_cached(ty) {
                known.extend(self.unifier.open_variables(ty));
            }
        }
        for ty in results {
            if self.is_open_cached(ty) && !self.unifier.open_variables(ty).is_subset(&known) {
                self.determine(ty);
            }
        }
    }

    /// Visits an expression in a position that does not determine its type.
    fn neutral(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Local(..) => {}
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::MultiSetDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. } => match self.unifier.resolve(&expr.ty) {
                Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) => {
                    for e in elems {
                        self.value(e, &elem);
                    }
                }
                _ => self.visit_expr(expr),
            },
            TypedExprKind::MapDisplay { entries, .. } if entries.is_empty() => {}
            TypedExprKind::Binary {
                op: BinOp::Sub,
                left,
                right,
            } if matches!(
                self.unifier
                    .resolve(&left.ty)
                    .unwrap_newtype_and_subset_base(),
                Ty::Map(..) | Ty::IMap(..)
            ) =>
            {
                // Removing keys supplies no information about the range of a
                // map. In particular, `map[] - keys` still has a free value type.
                self.value(left, &expr.ty);
                self.neutral(right);
            }
            TypedExprKind::Tuple(elems) => match self.unifier.resolve(&expr.ty) {
                Ty::Tuple(types) if types.len() == elems.len() => {
                    elems
                        .iter()
                        .zip(&types)
                        .for_each(|(e, ty)| self.value(e, ty));
                }
                _ => self.visit_expr(expr),
            },
            TypedExprKind::DatatypeCtor { args, .. } if args.is_empty() => {}
            TypedExprKind::NewObject {
                class_id: Some(class),
                ctor_id: Some(ctor),
                type_args,
                args,
            } => {
                let class = self.ctx.class_decl(*class);
                let ctor = self.ctx.method(*ctor);
                if let (Some(class), Some(ctor)) = (class, ctor) {
                    let params: Vec<_> = (class.type_params.iter())
                        .chain(&ctor.type_params)
                        .cloned()
                        .collect();
                    self.type_args(&params, type_args, &ctor.params);
                    for arg in args {
                        self.visit_expr(arg);
                    }
                } else {
                    self.visit_expr(expr);
                }
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.value(then_branch, &expr.ty);
                self.value(else_branch, &expr.ty);
            }
            TypedExprKind::FunctionCall {
                func,
                type_args,
                receiver,
                prefix_k: None,
                args,
                ..
            } if let Some(f) = self.ctx.function(*func) => {
                self.type_args(&f.type_params, type_args, &f.params);
                self.results(std::iter::once(&expr.ty), type_args);
                for e in receiver.iter().map(|e| &**e).chain(args) {
                    self.visit_expr(e);
                }
            }
            _ => self.visit_expr(expr),
        }
    }

    /// Values for variables. A variable without a value of its own is determined elsewhere.
    fn values(&mut self, targets: &[&Ty], values: &[&TypedExpr]) {
        if targets.len() == values.len() {
            for (target, value) in targets.iter().zip(values) {
                self.value(value, target);
            }
        } else {
            for ty in targets {
                self.determine(ty);
            }
            for value in values {
                self.visit_expr(value);
            }
        }
    }

    fn assign(&mut self, targets: &[&Ty], rhs: &[TypedAssignRhs]) {
        if targets.len() != rhs.len() {
            for ty in targets {
                self.determine(ty);
            }
        }
        for (index, rhs) in rhs.iter().enumerate() {
            if let TypedAssignRhs::Expr(value) = rhs {
                match targets.get(index) {
                    Some(target) => self.value(value, target),
                    None => self.visit_expr(value),
                }
            }
        }
    }
}

/// The types of the targets, if each target is a local variable.
fn local_types(lhs: &[TypedAssignLhs]) -> Option<Vec<&Ty>> {
    (lhs.iter())
        .map(|lhs| match lhs {
            TypedAssignLhs::Local(_, _, ty, _) => Some(ty),
            _ => None,
        })
        .collect()
}

impl HirVisitor for Uses<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        // Equality can determine constructor arguments by unification. Rank
        // comparisons cannot. Record only the operands still open after solving.
        let mut operand = |e: &TypedExpr| {
            if matches!(e.kind, TypedExprKind::DatatypeCtor { .. }) && self.is_open_cached(&e.ty) {
                self.open_constructors.insert(e.span);
            }
        };
        match &expr.kind {
            TypedExprKind::Binary {
                op: BinOp::Lt | BinOp::Gt | BinOp::Eq | BinOp::Neq,
                left,
                right,
            } => {
                operand(left);
                operand(right);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                operand(first);
                for (_, next) in ops {
                    operand(next);
                }
            }
            _ => {}
        }
        self.determine(&expr.ty);
        match &expr.kind {
            TypedExprKind::Cardinality(operand) => return self.neutral(operand),
            TypedExprKind::Binary {
                op: BinOp::Lt | BinOp::Gt,
                left,
                right,
            } if matches!(left.ty, Ty::Datatype { .. })
                || matches!(right.ty, Ty::Datatype { .. }) =>
            {
                self.neutral(left);
                return self.neutral(right);
            }
            TypedExprKind::Binary {
                op: BinOp::Eq | BinOp::Neq,
                left,
                right,
            } => {
                self.value(left, &right.ty);
                return self.neutral(right);
            }
            TypedExprKind::Let {
                vars,
                rhs,
                body,
                is_such_that: false,
                ..
            } => {
                let targets: Vec<_> = vars.iter().map(|var| &var.ty).collect();
                self.values(&targets, &rhs.iter().collect::<Vec<_>>());
                return self.visit_expr(body);
            }
            TypedExprKind::Quantifier {
                range,
                body,
                triggers,
                ..
            } => {
                if let Some(e) = range {
                    self.visit_expr(e);
                }
                self.visit_expr(body);
                return triggers.iter().flatten().for_each(|e| self.neutral(e));
            }
            TypedExprKind::FunctionCall {
                func, type_args, ..
            } => match self.ctx.function(*func) {
                Some(f) => self.type_args(&f.type_params, type_args, &f.params),
                None => type_args.iter().for_each(|ty| self.determine(ty)),
            },
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        self.determine(&var.ty);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { init: None, .. } => {}
            TypedStmtKind::VarDecl {
                vars,
                init: Some(TypedVarInit::Assign(rhs)),
            } => {
                let targets: Vec<_> = vars.iter().map(|var| &var.ty).collect();
                self.assign(&targets, rhs);
            }
            TypedStmtKind::Assign { lhs, rhs } if local_types(lhs).is_some() => {
                self.assign(&local_types(lhs).unwrap_or_default(), rhs);
            }
            TypedStmtKind::Print(args) => args.iter().for_each(|arg| self.neutral(arg)),
            TypedStmtKind::MethodCall {
                method,
                type_args,
                receiver,
                prefix_k: None,
                args,
                outs,
                by_block: None,
                ..
            } if local_types(outs).is_some()
                && let Some(m) = self.ctx.method(*method) =>
            {
                self.type_args(&m.type_params, type_args, &m.params);
                for e in receiver.iter().chain(args) {
                    self.visit_expr(e);
                }
                self.results(local_types(outs).unwrap_or_default().into_iter(), type_args);
            }
            _ => {
                if let TypedStmtKind::Assign { lhs, .. }
                | TypedStmtKind::AssignSuchThat { lhs, .. }
                | TypedStmtKind::MethodCall { outs: lhs, .. } = &stmt.kind
                {
                    for lhs in lhs {
                        if let TypedAssignLhs::Local(_, _, ty, _) = lhs {
                            self.determine(ty);
                        }
                    }
                }
                walk_stmt(self, stmt);
            }
        }
    }
}

impl Checker<'_> {
    /// The type variables of a type that nothing determines.
    fn open(&self, ty: &Ty) -> HashSet<u32> {
        let mut open = self.unifier.open_variables(ty);
        if !open.is_disjoint(&self.determined) {
            open.clear();
        }
        open
    }

    fn is_open(&self, ty: &Ty) -> bool {
        !self.open(ty).is_empty()
    }

    fn is_new(&self, ty: &Ty) -> bool {
        self.open(ty).iter().any(|id| !self.reported.contains(id))
    }

    fn report(&mut self, span: Span, ty: &Ty, message: String) {
        self.reported.extend(self.open(ty));
        self.errors.push((span, message));
    }

    fn print(&self, ty: &Ty) -> String {
        fn number(ty: &Ty, seen: &mut Vec<u32>) -> Ty {
            match ty {
                Ty::Proxy(id) => {
                    let index = seen
                        .iter()
                        .position(|other| other == id)
                        .unwrap_or_else(|| {
                            seen.push(*id);
                            seen.len() - 1
                        });
                    Ty::Proxy(u32::try_from(index).unwrap_or(u32::MAX))
                }
                _ => ty.map_children(&mut |child| number(child, seen)),
            }
        }
        let ty = resolve_failed_ty(self.unifier, ty);
        number(&ty, &mut Vec::new()).to_string()
    }

    /// The new type system prints the type, unless it is only a type variable.
    fn of_type(&self, ty: &Ty) -> String {
        if self.refresh && !matches!(self.unifier.resolve(ty), Ty::Proxy(_)) {
            format!(" ('{}')", self.print(&inferred(&self.unifier.resolve(ty))))
        } else {
            String::new()
        }
    }

    fn type_args(&mut self, span: Span, params: &[TypeParamHir], args: &[Ty], what: &str) {
        for (param, arg) in params.iter().zip(args) {
            if self.is_open(arg) {
                let shown = if self.refresh {
                    self.print(arg)
                } else {
                    without_numbers(&self.print(arg))
                };
                let message = format!(
                    "type parameter '{}' (inferred to be '{shown}') {what} could not be determined",
                    param.name
                );
                self.report(span, arg, message);
            }
        }
    }

    fn method_call(&mut self, stmt: &TypedStmt, method: DefId, args: &[Ty], has_outs: bool) {
        let Some(method) = self.ctx.method(method) else {
            return;
        };
        let start = match self.assign_ops.get(&stmt.span) {
            Some(op) if has_outs => op.end + 1,
            _ => stmt.span.start,
        };
        let what = format!("to the method '{}'", method.name);
        let span = Span { start, ..stmt.span };
        self.type_args(span, &method.type_params, args, &what);
    }
}

impl HirVisitor for Checker<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, init } => {
                for var in vars {
                    if var.name.starts_with('_') || !self.is_open(&var.ty) {
                        continue;
                    }
                    let is_bare = matches!(self.unifier.resolve(&var.ty), Ty::Proxy(_));
                    let kind = if init.is_none() && is_bare {
                        "local variable"
                    } else {
                        "variable"
                    };
                    let of = self.of_type(&var.ty);
                    let message = format!("the type{of} of this {kind} is underspecified");
                    self.report(var.span, &var.ty, message);
                }
            }
            TypedStmtKind::MethodCall {
                method,
                type_args,
                outs,
                ..
            } => self.method_call(stmt, *method, type_args, !outs.is_empty()),
            TypedStmtKind::Print(args) => {
                for arg in args {
                    if self.is_new(&arg.ty) {
                        let of = self.of_type(&arg.ty);
                        let message = format!("the type{of} of this expression is underspecified");
                        self.report(arg.span, &arg.ty, message);
                    }
                }
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FunctionCall {
                func, type_args, ..
            } => {
                if let Some(function) = self.ctx.function(*func) {
                    let what = format!("in the function call to '{}'", function.name);
                    self.type_args(expr.span, &function.type_params, type_args, &what);
                }
            }
            TypedExprKind::NewObject {
                class_id: Some(class),
                ctor_id: Some(ctor),
                type_args,
                ..
            } => {
                let class = self.ctx.class_decl(*class);
                let ctor = self.ctx.method(*ctor);
                if let (Some(class), Some(ctor)) = (class, ctor) {
                    let name = match ctor.name.as_str() {
                        "constructor" => "_ctor",
                        name => name,
                    };
                    let what = format!("to the constructor '{name}'");
                    // After `new `.
                    let span = Span {
                        start: expr.span.start + 4,
                        ..expr.span
                    };
                    let params: Vec<_> = (class.type_params.iter())
                        .chain(&ctor.type_params)
                        .cloned()
                        .collect();
                    self.type_args(span, &params, type_args, &what);
                }
            }
            TypedExprKind::Let { vars, .. } if !self.refresh => {
                for var in vars {
                    if !var.name.starts_with('_') && self.is_open(&var.ty) {
                        let message = format!(
                            "the type of the bound variable '{}' could not be determined",
                            var.name
                        );
                        self.report(var.span, &var.ty, message);
                    }
                }
            }
            TypedExprKind::Let { vars: binders, .. }
            | TypedExprKind::Quantifier { binders, .. } => {
                for var in binders {
                    if !var.name.starts_with('_') && self.is_open(&var.ty) {
                        let of = self.of_type(&var.ty);
                        let message = format!(
                            "type of bound variable '{}' could not be determined{of}; please specify the type explicitly",
                            var.name
                        );
                        self.report(var.span, &var.ty, message);
                    }
                }
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}
