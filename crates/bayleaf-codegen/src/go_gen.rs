use std::collections::HashMap;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, TypedAssignLhs, TypedAssignRhs,
    TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::dast::{
    CompiledProgram, escape_char_lit, escape_string_lit, func_is_compiled, is_ghost_stmt,
    method_is_compiled, qual_type_name, sanitize_ident,
};

const GO_RESERVED: &[&str] = &[
    "break",
    "case",
    "chan",
    "const",
    "continue",
    "default",
    "defer",
    "else",
    "fallthrough",
    "for",
    "func",
    "go",
    "goto",
    "if",
    "import",
    "interface",
    "map",
    "package",
    "range",
    "return",
    "select",
    "struct",
    "switch",
    "type",
    "var",
    "true",
    "false",
    "nil",
    "iota",
];

struct GoCtx<'a> {
    cp: &'a CompiledProgram<'a>,
    type_names: HashMap<DefId, String>,
    fn_names: HashMap<DefId, String>,
    method_names: HashMap<DefId, String>,
    const_names: HashMap<DefId, String>,
    locals: HashMap<LocalId, String>,
    tmp_counter: usize,
    out: String,
    indent: usize,
}

impl<'a> GoCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            let full = qual_type_name(&d.module_path, &d.name);
            type_names.insert(d.id, sanitize_ident(&full, GO_RESERVED));
        }
        for c in &cp.program.classes {
            let full = qual_type_name(&c.module_path, &c.name);
            type_names.insert(c.id, sanitize_ident(&full, GO_RESERVED));
        }
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            fn_names.insert(f.id, sanitize_ident(&base, GO_RESERVED));
        }
        let mut method_names = HashMap::new();
        for m in &cp.program.methods {
            let base = if m.enclosing_datatype.is_some() {
                m.name.clone()
            } else {
                m.full_name.clone()
            };
            let clean = if base == "Main" {
                "DafnyMain".to_owned()
            } else {
                sanitize_ident(&base, GO_RESERVED)
            };
            method_names.insert(m.id, clean);
        }
        let mut const_names = HashMap::new();
        for c in &cp.program.consts {
            const_names.insert(c.id, sanitize_ident(&c.name, GO_RESERVED));
        }
        Self {
            cp,
            type_names,
            fn_names,
            method_names,
            const_names,
            locals: HashMap::new(),
            tmp_counter: 0,
            out: String::with_capacity(4096),
            indent: 0,
        }
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push('\t');
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn local_name(&mut self, var: &VarDeclHir) -> String {
        if let Some(existing) = self.locals.get(&var.id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, GO_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, GO_RESERVED), id.0))
    }

    fn ty_name(&self, id: DefId) -> String {
        self.type_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("DafnyType_{}", id.0))
    }

    fn fn_name(&self, id: DefId) -> String {
        self.fn_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafnyFn_{}", id.0))
    }

    fn method_name(&self, id: DefId) -> String {
        self.method_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafnyMethod_{}", id.0))
    }

    fn const_name(&self, id: DefId) -> String {
        self.const_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafnyConst_{}", id.0))
    }
}

const GO_PRELUDE: &str = r#"package main

import (
	"fmt"
	"math"
	"os"
)

func dafnyDiv(a int64, b int64) int64 {
	q := a / b
	r := a % b
	if r != 0 && ((r < 0) != (b < 0)) {
		return q - 1
	}
	return q
}

func dafnyMod(a int64, b int64) int64 {
	r := a % b
	if r < 0 {
		if b < 0 {
			return r - b
		}
		return r + b
	}
	return r
}

func dafnyPrint(args ...any) {
	for _, a := range args {
		fmt.Print(a)
	}
}

func dafnyExpect(cond bool, msg string) {
	if !cond {
		panic(msg)
	}
}
"#;

/// Emit a complete self-contained Go `package main` source file.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_go(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut ctx = GoCtx::new(cp);
    ctx.out.push_str(GO_PRELUDE);
    ctx.out.push('\n');

    for dt in &cp.program.datatypes {
        if !dt.is_codatatype {
            emit_datatype(&mut ctx, dt);
        }
    }
    for cls in &cp.program.classes {
        emit_class(&mut ctx, cls);
    }
    for c in &cp.program.consts {
        if !c.is_ghost && !c.is_included && c.enclosing_type.is_none() {
            emit_const(&mut ctx, c);
        }
    }
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && func_is_compiled(f) {
            emit_function(&mut ctx, f, None);
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && method_is_compiled(m) {
            emit_method(&mut ctx, m, None);
        }
    }

    ctx.line("func main() {");
    ctx.indent += 1;
    if opts.test_mode {
        ctx.line("passed, failed := 0, 0");
        for tm in ctx.cp.test_methods.clone() {
            let mname = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            ctx.line("func() {");
            ctx.indent += 1;
            ctx.line("defer func() {");
            ctx.line("if r := recover(); r != nil {");
            ctx.line(&format!("fmt.Printf(\"FAIL {label}: %v\\n\", r)"));
            ctx.line("failed++");
            ctx.line("}");
            ctx.line("}()");
            ctx.line(&format!("{mname}()"));
            ctx.line(&format!("fmt.Println(\"PASS {label}\")"));
            ctx.line("passed++");
            ctx.indent -= 1;
            ctx.line("}()");
        }
        ctx.line("fmt.Printf(\"Test summary: %d passed, %d failed\\n\", passed, failed)");
        ctx.line("if failed > 0 { os.Exit(1) }");
    } else if let Some(main_m) = ctx.cp.main_method {
        ctx.line(&format!("{}()", ctx.method_name(main_m.id)));
    } else {
        ctx.line("_ = os.Exit");
    }
    ctx.indent -= 1;
    ctx.line("}");
    Ok(ctx.out)
}

fn emit_datatype(ctx: &mut GoCtx<'_>, dt: &DatatypeHir) {
    let dt_name = ctx.ty_name(dt.id);
    ctx.line(&format!("type {dt_name} interface {{ is{dt_name}() }}"));
    for ctor in &dt.ctors {
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
        ctx.line(&format!("type {cname} struct {{"));
        ctx.indent += 1;
        for p in &ctor.params {
            if !p.is_ghost {
                let pname = sanitize_ident(&p.name, GO_RESERVED);
                let pty = go_ty(ctx, &p.ty);
                ctx.line(&format!("{pname} {pty}"));
            }
        }
        ctx.indent -= 1;
        ctx.line("}");
        ctx.line(&format!("func ({cname}) is{dt_name}() {{}}"));
    }
    ctx.out.push('\n');
}

fn emit_class(ctx: &mut GoCtx<'_>, cls: &ClassHir) {
    let cname = ctx.ty_name(cls.id);
    ctx.line(&format!("type {cname} struct {{"));
    ctx.indent += 1;
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, GO_RESERVED);
            let fty = go_ty(ctx, &fld.ty);
            ctx.line(&format!("{fname} {fty}"));
        }
    }
    ctx.indent -= 1;
    ctx.line("}");
    for fid in &cls.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            emit_function(ctx, f, Some(&cname));
        }
    }
    for mid in &cls.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
        {
            emit_method(ctx, m, Some(&cname));
        }
    }
    ctx.out.push('\n');
}

fn emit_const(ctx: &mut GoCtx<'_>, c: &ConstHir) {
    if let Some(init) = &c.init {
        let name = ctx.const_name(c.id);
        let ty = go_ty(ctx, &c.ty);
        let val = go_expr(ctx, init);
        ctx.line(&format!("var {name} {ty} = {val}"));
    }
}

fn emit_function(ctx: &mut GoCtx<'_>, f: &FunctionHir, owner: Option<&str>) {
    ctx.locals.clear();
    let fname = ctx.fn_name(f.id);
    let recv = owner
        .filter(|_| !f.is_static)
        .map_or_else(String::new, |o| format!("(this *{o}) "));
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", ctx.local_name(p), go_ty(ctx, &p.ty)))
        .collect();
    let rty = go_ty(ctx, &f.return_ty);
    ctx.line(&format!(
        "func {recv}{fname}({}) {rty} {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    if let Some(stmts) = &f.by_method {
        let rets: Vec<&VarDeclHir> = f.return_var.iter().collect();
        for rv in &rets {
            let rn = ctx.local_name(rv);
            let def = go_default(ctx, &rv.ty);
            ctx.line(&format!("{rn} := {def}"));
        }
        for s in stmts {
            emit_stmt(ctx, s, &rets);
        }
        if let Some(rv) = &f.return_var {
            let rn = ctx.local_name(rv);
            ctx.line(&format!("return {rn}"));
        }
    } else if let Some(body) = &f.body {
        let b = go_expr(ctx, body);
        ctx.line(&format!("return {b}"));
    } else {
        let def = go_default(ctx, &f.return_ty);
        ctx.line(&format!("return {def}"));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_method(ctx: &mut GoCtx<'_>, m: &MethodHir, owner: Option<&str>) {
    ctx.locals.clear();
    let mname = ctx.method_name(m.id);
    let recv = owner
        .filter(|_| !m.is_static)
        .map_or_else(String::new, |o| format!("(this *{o}) "));
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", ctx.local_name(p), go_ty(ctx, &p.ty)))
        .collect();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_sig = if rets.is_empty() {
        String::new()
    } else if rets.len() == 1 {
        format!(" {}", go_ty(ctx, &rets[0].ty))
    } else {
        let rs: Vec<String> = rets.iter().map(|r| go_ty(ctx, &r.ty)).collect();
        format!(" ({})", rs.join(", "))
    };
    ctx.line(&format!(
        "func {recv}{mname}({}){ret_sig} {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    for r in &rets {
        let rn = ctx.local_name(r);
        let def = go_default(ctx, &r.ty);
        ctx.line(&format!("{rn} := {def}"));
        ctx.line(&format!("_ = {rn}"));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(ctx, s, &rets);
        }
    }
    if !rets.is_empty() {
        let rs: Vec<String> = rets.iter().map(|r| ctx.local_name(r)).collect();
        ctx.line(&format!("return {}", rs.join(", ")));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

#[allow(clippy::too_many_lines)]
fn emit_stmt(ctx: &mut GoCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
    if is_ghost_stmt(stmt) {
        return;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            ctx.line("{");
            ctx.indent += 1;
            for s in stmts {
                emit_stmt(ctx, s, ret_vars);
            }
            ctx.indent -= 1;
            ctx.line("}");
        }
        TypedStmtKind::VarDecl { vars, init } => {
            let exec: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
            if let Some(TypedVarInit::Assign(rhss)) = init
                && exec.len() == rhss.len()
            {
                for (v, r) in exec.iter().zip(rhss.iter()) {
                    let vn = ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => go_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => go_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("var {vn} {} = {rs}", go_ty(ctx, &v.ty)));
                    ctx.line(&format!("_ = {vn}"));
                }
            } else {
                for v in exec {
                    let vn = ctx.local_name(v);
                    let def = go_default(ctx, &v.ty);
                    ctx.line(&format!("var {vn} {} = {def}", go_ty(ctx, &v.ty)));
                    ctx.line(&format!("_ = {vn}"));
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut tmps = Vec::with_capacity(rhs.len());
            for (i, r) in rhs.iter().enumerate() {
                let tmp = format!("_rhs_{}_{}", ctx.tmp_counter, i);
                let rs = match r {
                    TypedAssignRhs::Expr(e) => go_expr(ctx, e),
                    TypedAssignRhs::Havoc(_) => "nil".to_owned(),
                };
                ctx.line(&format!("{tmp} := {rs}"));
                tmps.push(tmp);
            }
            ctx.tmp_counter += 1;
            for (l, t) in lhs.iter().zip(tmps.iter()) {
                emit_single_lhs_assign(ctx, l, t);
            }
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => {
            let mname = ctx.method_name(*method);
            let m_hir = ctx.cp.methods.get(method).copied();
            let cargs: Vec<String> = args
                .iter()
                .enumerate()
                .filter(|(i, _)| m_hir.is_none_or(|m| m.params.get(*i).is_none_or(|p| !p.is_ghost)))
                .map(|(_, a)| go_expr(ctx, a))
                .collect();
            let call = if let Some(recv) = receiver
                && m_hir.is_some_and(|m| !m.is_static)
            {
                format!("{}.{mname}({})", go_expr(ctx, recv), cargs.join(", "))
            } else {
                format!("{mname}({})", cargs.join(", "))
            };
            if outs.is_empty() {
                ctx.line(&call);
            } else {
                let tmps: Vec<String> = (0..outs.len())
                    .map(|i| format!("_call_{}_{i}", ctx.tmp_counter))
                    .collect();
                ctx.tmp_counter += 1;
                ctx.line(&format!("{} := {call}", tmps.join(", ")));
                for (l, t) in outs.iter().zip(tmps.iter()) {
                    emit_single_lhs_assign(ctx, l, t);
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = go_expr(ctx, e);
            ctx.line(&format!("_ = {es}"));
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| go_expr(ctx, c));
            ctx.line(&format!("if {cs} {{"));
            ctx.indent += 1;
            for s in then_branch {
                emit_stmt(ctx, s, ret_vars);
            }
            ctx.indent -= 1;
            if let Some(el) = else_branch {
                ctx.line("} else {");
                ctx.indent += 1;
                emit_stmt(ctx, el, ret_vars);
                ctx.indent -= 1;
            }
            ctx.line("}");
        }
        TypedStmtKind::IfCase { cases } => {
            for (idx, (g, body, _)) in cases.iter().enumerate() {
                let kw = if idx == 0 { "if" } else { "} else if" };
                let gs = go_expr(ctx, g);
                ctx.line(&format!("{kw} {gs} {{"));
                ctx.indent += 1;
                for s in body {
                    emit_stmt(ctx, s, ret_vars);
                }
                ctx.indent -= 1;
            }
            if !cases.is_empty() {
                ctx.line("}");
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| go_expr(ctx, c));
            ctx.line(&format!("for {cs} {{"));
            ctx.indent += 1;
            if let Some(b) = body {
                for s in b {
                    emit_stmt(ctx, s, ret_vars);
                }
            }
            ctx.indent -= 1;
            ctx.line("}");
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let vn = ctx.local_name(var);
            let ss = go_expr(ctx, start);
            ctx.line(&format!("var {vn} int64 = {ss}"));
            if let Some(end_e) = end {
                let lim = format!("_end_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                let es = go_expr(ctx, end_e);
                ctx.line(&format!("{lim} := {es}"));
                if *dir == ForDir::To {
                    ctx.line(&format!("for ; {vn} < {lim}; {vn}++ {{"));
                } else {
                    ctx.line(&format!("for ; {vn} > {lim}; {{"));
                    ctx.line(&format!("\t{vn}--"));
                }
                ctx.indent += 1;
                if let Some(b) = body {
                    for s in b {
                        emit_stmt(ctx, s, ret_vars);
                    }
                }
                ctx.indent -= 1;
                ctx.line("}");
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            let es = go_expr(ctx, expr);
            let ms = msg.as_ref().map_or_else(
                || "\"expectation violation\"".to_owned(),
                |m| format!("fmt.Sprint({})", go_expr(ctx, m)),
            );
            ctx.line(&format!("dafnyExpect({es}, {ms})"));
        }
        TypedStmtKind::Return { values } => {
            if values.is_empty() {
                if ret_vars.is_empty() {
                    ctx.line("return");
                } else {
                    let rs: Vec<String> = ret_vars.iter().map(|r| ctx.local_name(r)).collect();
                    ctx.line(&format!("return {}", rs.join(", ")));
                }
            } else {
                let vs: Vec<String> = values.iter().map(|v| go_expr(ctx, v)).collect();
                ctx.line(&format!("return {}", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { .. } => ctx.line("break"),
        TypedStmtKind::Continue { .. } => ctx.line("continue"),
        TypedStmtKind::Label { stmt, .. } => emit_stmt(ctx, stmt, ret_vars),
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| go_expr(ctx, a)).collect();
            ctx.line(&format!("dafnyPrint({})", ps.join(", ")));
        }
        TypedStmtKind::Match { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => {}
    }
}

fn emit_single_lhs_assign(ctx: &mut GoCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            ctx.line(&format!("{} = {val}", ctx.lookup_local(*id, name)));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = go_expr(ctx, receiver);
            let fn_s = sanitize_ident(field, GO_RESERVED);
            ctx.line(&format!("{rs}.{fn_s} = {val}"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = go_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| go_expr(ctx, i));
            ctx.line(&format!("{rs}[{i0}] = {val}"));
        }
    }
}

fn go_ty(ctx: &GoCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "int64".to_owned(),
        Ty::Real => "float64".to_owned(),
        Ty::Char => "rune".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "string".to_owned()
            } else {
                format!("[]{}", go_ty(ctx, inner))
            }
        }
        Ty::Datatype { id, .. } => ctx.ty_name(*id),
        Ty::Class { id, .. } => format!("*{}", ctx.ty_name(*id)),
        Ty::Array { elem, .. } => format!("[]{}", go_ty(ctx, elem)),
        _ => "any".to_owned(),
    }
}

fn go_default(ctx: &GoCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'\\x00'".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "nil".to_owned()
            }
        }
        _ => "nil".to_owned(),
    }
}

fn go_expr(ctx: &mut GoCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => b.to_string(),
        TypedExprKind::IntLit(s) => format!("int64({s})"),
        TypedExprKind::RealLit(s) => format!("float64({s})"),
        TypedExprKind::CharLit(s, _) => format!("'{}'", escape_char_lit(s, false)),
        TypedExprKind::StringLit(s, _) => format!("\"{}\"", escape_string_lit(s, false)),
        TypedExprKind::Local(id, name) => ctx.lookup_local(*id, name),
        TypedExprKind::ConstRef(id, _, _) => ctx.const_name(*id),
        TypedExprKind::This => "this".to_owned(),
        TypedExprKind::Null => "nil".to_owned(),
        TypedExprKind::Unary { op, expr: inner } => {
            let s = go_expr(ctx, inner);
            match op {
                UnOp::Not => format!("!({s})"),
                UnOp::Neg => format!("-({s})"),
                UnOp::BitNot => format!("^({s})"),
            }
        }
        TypedExprKind::Binary { op, left, right } => go_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", go_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" && ")
        }
        TypedExprKind::Cardinality(inner) => format!("int64(len({}))", go_expr(ctx, inner)),
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            let fname = ctx.fn_name(*func);
            let f_hir = ctx.cp.functions.get(func).copied();
            let cargs: Vec<String> = args
                .iter()
                .enumerate()
                .filter(|(i, _)| f_hir.is_none_or(|f| f.params.get(*i).is_none_or(|p| !p.is_ghost)))
                .map(|(_, a)| go_expr(ctx, a))
                .collect();
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                format!("{}.{fname}({})", go_expr(ctx, recv), cargs.join(", "))
            } else {
                format!("{fname}({})", cargs.join(", "))
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = go_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| go_expr(ctx, i));
            format!("({rs})[{i0}]")
        }
        TypedExprKind::RealFloor(inner) => format!("int64(math.Floor({}))", go_expr(ctx, inner)),
        TypedExprKind::NewObject { class_id, .. } => class_id.map_or_else(
            || "nil".to_owned(),
            |cid| format!("&{} {{}}", ctx.ty_name(cid)),
        ),
        TypedExprKind::NewArray { elem_ty, dims, .. } => {
            let ety = go_ty(ctx, elem_ty);
            let d0 = dims
                .first()
                .map_or_else(|| "0".to_owned(), |d| go_expr(ctx, d));
            format!("make([]{ety}, {d0})")
        }
        _ => go_default(ctx, &expr.ty),
    }
}

fn go_binary(ctx: &mut GoCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = go_expr(ctx, left);
    let rs = go_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    match op {
        BinOp::Equiv | BinOp::Eq => format!("(({ls}) == ({rs}))"),
        BinOp::Neq => format!("(({ls}) != ({rs}))"),
        BinOp::Implies => format!("(!({ls}) || ({rs}))"),
        BinOp::Explies => format!("(({ls}) || !({rs}))"),
        BinOp::And => format!("(({ls}) && ({rs}))"),
        BinOp::Or => format!("(({ls}) || ({rs}))"),
        BinOp::Lt => format!("(({ls}) < ({rs}))"),
        BinOp::Le => format!("(({ls}) <= ({rs}))"),
        BinOp::Gt => format!("(({ls}) > ({rs}))"),
        BinOp::Ge => format!("(({ls}) >= ({rs}))"),
        BinOp::Add => format!("(({ls}) + ({rs}))"),
        BinOp::Sub => format!("(({ls}) - ({rs}))"),
        BinOp::Mul => format!("(({ls}) * ({rs}))"),
        BinOp::Div => match lty {
            Ty::Real => format!("(({ls}) / ({rs}))"),
            _ => format!("dafnyDiv({ls}, {rs})"),
        },
        BinOp::Mod => format!("dafnyMod({ls}, {rs})"),
        _ => "false".to_owned(),
    }
}
