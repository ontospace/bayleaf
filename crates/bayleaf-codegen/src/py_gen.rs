use std::collections::HashMap;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, TypedAssignLhs, TypedAssignRhs,
    TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{BinOp, CompKind, ForDir, UnOp};

use crate::CodegenOptions;
use crate::dast::{
    CompiledProgram, escape_char_lit, escape_string_lit, func_is_compiled, is_ghost_stmt,
    method_is_compiled, qual_type_name, sanitize_ident,
};

const PY_RESERVED: &[&str] = &[
    "False",
    "None",
    "True",
    "and",
    "as",
    "assert",
    "async",
    "await",
    "break",
    "class",
    "continue",
    "def",
    "del",
    "elif",
    "else",
    "except",
    "finally",
    "for",
    "from",
    "global",
    "if",
    "import",
    "in",
    "is",
    "lambda",
    "nonlocal",
    "not",
    "or",
    "pass",
    "raise",
    "return",
    "try",
    "while",
    "with",
    "yield",
    "match",
    "case",
    "_dafny_str",
    "_dafny_print",
];

struct PyCtx<'a> {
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

impl<'a> PyCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            let full = qual_type_name(&d.module_path, &d.name);
            type_names.insert(d.id, sanitize_ident(&full, PY_RESERVED));
        }
        for c in &cp.program.classes {
            let full = qual_type_name(&c.module_path, &c.name);
            type_names.insert(c.id, sanitize_ident(&full, PY_RESERVED));
        }
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            fn_names.insert(f.id, sanitize_ident(&base, PY_RESERVED));
        }
        let mut method_names = HashMap::new();
        for m in &cp.program.methods {
            let base = if m.enclosing_datatype.is_some() {
                m.name.clone()
            } else {
                m.full_name.clone()
            };
            let clean = if base == "Main" {
                "dafny_Main".to_owned()
            } else {
                sanitize_ident(&base, PY_RESERVED)
            };
            method_names.insert(m.id, clean);
        }
        let mut const_names = HashMap::new();
        for c in &cp.program.consts {
            const_names.insert(c.id, sanitize_ident(&c.name, PY_RESERVED));
        }
        Self {
            cp,
            type_names,
            fn_names,
            method_names,
            const_names,
            locals: HashMap::new(),
            tmp_counter: 0,
            out: String::with_capacity(8192),
            indent: 0,
        }
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn local_name(&mut self, var: &VarDeclHir) -> String {
        if let Some(existing) = self.locals.get(&var.id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, PY_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, PY_RESERVED), id.0))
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
            .unwrap_or_else(|| format!("dafny_fn_{}", id.0))
    }

    fn method_name(&self, id: DefId) -> String {
        self.method_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafny_method_{}", id.0))
    }

    fn const_name(&self, id: DefId) -> String {
        self.const_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafny_const_{}", id.0))
    }
}

const PY_PRELUDE: &str = r#"from dataclasses import dataclass
import math
import sys

def _dafny_str(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, str):
        return v
    if isinstance(v, list):
        return "[" + ", ".join(_dafny_str(x) for x in v) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(_dafny_str(x) for x in v) + ")"
    if isinstance(v, frozenset):
        return "{" + ", ".join(_dafny_str(x) for x in sorted(v, key=_dafny_str)) + "}"
    if isinstance(v, dict):
        return "map[" + ", ".join(f"{_dafny_str(k)} := {_dafny_str(val)}" for k, val in v.items()) + "]"
    if hasattr(v, "_dafny_repr"):
        return v._dafny_repr()
    return str(v)

def _dafny_print(*args):
    sys.stdout.write("".join(_dafny_str(a) for a in args))

def _dafny_div(a, b):
    if isinstance(a, int) and isinstance(b, int):
        r = a % b
        if r < 0:
            r += abs(b)
        return (a - r) // b
    return a // b

def _dafny_mod(a, b):
    r = a % b
    if r < 0:
        r += abs(b)
    return r

def _dafny_expect(cond, msg="expectation violation"):
    if not cond:
        raise AssertionError(_dafny_str(msg))

def _dafny_seq_update(s, idx, val):
    if isinstance(s, str):
        return s[:idx] + val + s[idx + 1:]
    c = list(s)
    c[idx] = val
    return c

def _dafny_map_update(m, k, v):
    c = dict(m)
    c[k] = v
    return c
"#;

/// Emit a complete self-contained Python 3 source file for a resolved Dafny program.
///
/// # Errors
/// Returns an error if an unsupported construct is encountered.
pub fn emit_python(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut ctx = PyCtx::new(cp);
    ctx.out.push_str(PY_PRELUDE);
    ctx.out.push('\n');
    ctx.line("sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))");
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
            emit_function(&mut ctx, f, false);
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && method_is_compiled(m) {
            emit_method(&mut ctx, m, false);
        }
    }

    ctx.line("if __name__ == \"__main__\":");
    ctx.indent += 1;
    if opts.test_mode {
        ctx.line("_passed = 0");
        ctx.line("_failed = 0");
        for tm in ctx.cp.test_methods.clone() {
            let mname = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            ctx.line("try:");
            ctx.indent += 1;
            ctx.line(&format!("{mname}()"));
            ctx.line(&format!("print(\"PASS {label}\")"));
            ctx.line("_passed += 1");
            ctx.indent -= 1;
            ctx.line("except Exception as _err:");
            ctx.indent += 1;
            ctx.line(&format!("print(f\"FAIL {label}: {{_err}}\")"));
            ctx.line("_failed += 1");
            ctx.indent -= 1;
        }
        ctx.line("print(f\"Test summary: {_passed} passed, {_failed} failed\")");
        ctx.line("if _failed > 0:");
        ctx.line("    sys.exit(1)");
    } else if let Some(main_m) = ctx.cp.main_method {
        ctx.line(&format!("{}()", ctx.method_name(main_m.id)));
    } else {
        ctx.line("pass");
    }
    ctx.indent -= 1;
    Ok(ctx.out)
}

fn emit_datatype(ctx: &mut PyCtx<'_>, dt: &DatatypeHir) {
    let dt_name = ctx.ty_name(dt.id);
    ctx.line(&format!("class {dt_name}:"));
    ctx.indent += 1;
    if dt.ctors.is_empty() {
        ctx.line("pass");
        ctx.indent -= 1;
        return;
    }
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, PY_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let fields: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, PY_RESERVED))
            .collect();
        ctx.line("@dataclass(frozen=True)");
        ctx.line(&format!("class {cname}:"));
        ctx.indent += 1;
        if fields.is_empty() {
            ctx.line(&format!("def _dafny_repr(self): return \"{raw_cname}\""));
        } else {
            for f in &fields {
                ctx.line(&format!("{f}: object"));
            }
            let fmt_args = fields
                .iter()
                .map(|f| format!("_dafny_str(self.{f})"))
                .collect::<Vec<_>>()
                .join(", ");
            ctx.line(&format!(
                "def _dafny_repr(self): return f\"{raw_cname}({{', '.join([{fmt_args}])}})\""
            ));
        }
        ctx.indent -= 1;
    }
    ctx.indent -= 1;
    ctx.out.push('\n');
}

fn emit_class(ctx: &mut PyCtx<'_>, cls: &ClassHir) {
    let cname = ctx.ty_name(cls.id);
    ctx.line(&format!("class {cname}:"));
    ctx.indent += 1;
    ctx.line("def __init__(self):");
    ctx.indent += 1;
    let non_ghost: Vec<_> = cls.fields.iter().filter(|f| !f.is_ghost).collect();
    if non_ghost.is_empty() {
        ctx.line("pass");
    } else {
        for fld in non_ghost {
            let fname = sanitize_ident(&fld.name, PY_RESERVED);
            let def = py_default(ctx, &fld.ty);
            ctx.line(&format!("self.{fname} = {def}"));
        }
    }
    ctx.indent -= 1;
    for fid in &cls.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            emit_function(ctx, f, true);
        }
    }
    for mid in &cls.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
        {
            emit_method(ctx, m, true);
        }
    }
    ctx.indent -= 1;
    ctx.out.push('\n');
}

fn emit_const(ctx: &mut PyCtx<'_>, c: &ConstHir) {
    if let Some(init) = &c.init {
        let name = ctx.const_name(c.id);
        let e = py_expr(ctx, init);
        ctx.line(&format!("{name} = {e}"));
    }
}

fn emit_function(ctx: &mut PyCtx<'_>, f: &FunctionHir, in_class: bool) {
    ctx.locals.clear();
    let fname = ctx.fn_name(f.id);
    let mut params = Vec::new();
    if in_class {
        if f.is_static {
            ctx.line("@staticmethod");
        } else {
            params.push("self".to_owned());
        }
    }
    for p in &f.params {
        if !p.is_ghost {
            params.push(ctx.local_name(p));
        }
    }
    ctx.line(&format!("def {fname}({}):", params.join(", ")));
    ctx.indent += 1;
    if let Some(stmts) = &f.by_method {
        let rets: Vec<&VarDeclHir> = f.return_var.iter().collect();
        for rv in &rets {
            let rn = ctx.local_name(rv);
            let def = py_default(ctx, &rv.ty);
            ctx.line(&format!("{rn} = {def}"));
        }
        for s in stmts {
            emit_stmt(ctx, s, &rets);
        }
        if let Some(rv) = &f.return_var {
            let rn = ctx.local_name(rv);
            ctx.line(&format!("return {rn}"));
        }
    } else if let Some(body) = &f.body {
        let b = py_expr(ctx, body);
        ctx.line(&format!("return {b}"));
    } else {
        let def = py_default(ctx, &f.return_ty);
        ctx.line(&format!("return {def}"));
    }
    ctx.indent -= 1;
    ctx.out.push('\n');
}

fn emit_method(ctx: &mut PyCtx<'_>, m: &MethodHir, in_class: bool) {
    ctx.locals.clear();
    let mname = ctx.method_name(m.id);
    let mut params = Vec::new();
    if in_class {
        if m.is_static {
            ctx.line("@staticmethod");
        } else {
            params.push("self".to_owned());
        }
    }
    for p in &m.params {
        if !p.is_ghost {
            params.push(ctx.local_name(p));
        }
    }
    ctx.line(&format!("def {mname}({}):", params.join(", ")));
    ctx.indent += 1;
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let mut wrote_any = false;
    for r in &rets {
        let rn = ctx.local_name(r);
        let def = py_default(ctx, &r.ty);
        ctx.line(&format!("{rn} = {def}"));
        wrote_any = true;
    }
    if let Some(body) = &m.body {
        for s in body {
            if !is_ghost_stmt(s) {
                emit_stmt(ctx, s, &rets);
                wrote_any = true;
            }
        }
    }
    if rets.len() == 1 {
        let rn = ctx.local_name(rets[0]);
        ctx.line(&format!("return {rn}"));
        wrote_any = true;
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| ctx.local_name(r)).collect();
        ctx.line(&format!("return ({})", rs.join(", ")));
        wrote_any = true;
    }
    if !wrote_any {
        ctx.line("pass");
    }
    ctx.indent -= 1;
    ctx.out.push('\n');
}

#[allow(clippy::too_many_lines)]
fn emit_stmt(ctx: &mut PyCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
    if is_ghost_stmt(stmt) {
        return;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                emit_stmt(ctx, s, ret_vars);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            let exec: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
            if let Some(TypedVarInit::Assign(rhss)) = init
                && exec.len() == rhss.len()
            {
                for (v, r) in exec.iter().zip(rhss.iter()) {
                    let vn = ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => py_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => py_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("{vn} = {rs}"));
                }
            } else {
                for v in exec {
                    let vn = ctx.local_name(v);
                    let def = py_default(ctx, &v.ty);
                    ctx.line(&format!("{vn} = {def}"));
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut tmps = Vec::with_capacity(rhs.len());
            for r in rhs {
                let tmp = format!("_rhs_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                let rs = match r {
                    TypedAssignRhs::Expr(e) => py_expr(ctx, e),
                    TypedAssignRhs::Havoc(_) => "None".to_owned(),
                };
                ctx.line(&format!("{tmp} = {rs}"));
                tmps.push(tmp);
            }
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
                .map(|(_, a)| py_expr(ctx, a))
                .collect();
            let call = if let Some(recv) = receiver
                && m_hir.is_some_and(|m| !m.is_static)
            {
                format!("{}.{mname}({})", py_expr(ctx, recv), cargs.join(", "))
            } else if let Some(oid) = m_hir.and_then(|m| m.enclosing_datatype) {
                format!("{}.{mname}({})", ctx.ty_name(oid), cargs.join(", "))
            } else {
                format!("{mname}({})", cargs.join(", "))
            };
            if outs.is_empty() {
                ctx.line(&call);
            } else if outs.len() == 1 {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("{tmp} = {call}"));
                emit_single_lhs_assign(ctx, &outs[0], &tmp);
            } else {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("{tmp} = {call}"));
                for (i, l) in outs.iter().enumerate() {
                    emit_single_lhs_assign(ctx, l, &format!("{tmp}[{i}]"));
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = py_expr(ctx, e);
            ctx.line(&es);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "True".to_owned(), |c| py_expr(ctx, c));
            ctx.line(&format!("if {cs}:"));
            ctx.indent += 1;
            emit_py_block_body(ctx, then_branch, ret_vars);
            ctx.indent -= 1;
            if let Some(el) = else_branch {
                ctx.line("else:");
                ctx.indent += 1;
                emit_py_block_body(ctx, &[el.as_ref().clone()], ret_vars);
                ctx.indent -= 1;
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (idx, (g, body, _)) in cases.iter().enumerate() {
                let kw = if idx == 0 { "if" } else { "elif" };
                let gs = py_expr(ctx, g);
                ctx.line(&format!("{kw} {gs}:"));
                ctx.indent += 1;
                emit_py_block_body(ctx, body, ret_vars);
                ctx.indent -= 1;
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "True".to_owned(), |c| py_expr(ctx, c));
            ctx.line(&format!("while {cs}:"));
            ctx.indent += 1;
            if let Some(b) = body {
                emit_py_block_body(ctx, b, ret_vars);
            } else {
                ctx.line("pass");
            }
            ctx.indent -= 1;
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
            let ss = py_expr(ctx, start);
            ctx.line(&format!("{vn} = {ss}"));
            if let Some(end_e) = end {
                let es = py_expr(ctx, end_e);
                let lim = format!("_end_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("{lim} = {es}"));
                if *dir == ForDir::To {
                    ctx.line(&format!("while {vn} < {lim}:"));
                    ctx.indent += 1;
                    if let Some(b) = body {
                        for s in b {
                            emit_stmt(ctx, s, ret_vars);
                        }
                    }
                    ctx.line(&format!("{vn} += 1"));
                } else {
                    ctx.line(&format!("while {vn} > {lim}:"));
                    ctx.indent += 1;
                    ctx.line(&format!("{vn} -= 1"));
                    if let Some(b) = body {
                        for s in b {
                            emit_stmt(ctx, s, ret_vars);
                        }
                    }
                }
                ctx.indent -= 1;
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let sc_tmp = format!("_m_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            let sc = py_expr(ctx, scrutinee);
            ctx.line(&format!("{sc_tmp} = {sc}"));
            for (idx, c) in cases.iter().enumerate() {
                let kw = if idx == 0 { "if" } else { "elif" };
                let mut binds = Vec::new();
                let cond = py_pattern_cond(ctx, &sc_tmp, &c.pattern, &mut binds);
                ctx.line(&format!("{kw} {cond}:"));
                ctx.indent += 1;
                for (name, e) in binds {
                    ctx.line(&format!("{name} = {e}"));
                }
                emit_py_block_body(ctx, &c.body, ret_vars);
                ctx.indent -= 1;
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            let es = py_expr(ctx, expr);
            match msg {
                Some(m) => {
                    let ms = py_expr(ctx, m);
                    ctx.line(&format!("_dafny_expect({es}, {ms})"));
                }
                None => ctx.line(&format!("_dafny_expect({es})")),
            }
        }
        TypedStmtKind::Return { values } => {
            if values.is_empty() {
                if ret_vars.is_empty() {
                    ctx.line("return");
                } else if ret_vars.len() == 1 {
                    let r = ctx.local_name(ret_vars[0]);
                    ctx.line(&format!("return {r}"));
                } else {
                    let rs: Vec<String> = ret_vars.iter().map(|r| ctx.local_name(r)).collect();
                    ctx.line(&format!("return ({})", rs.join(", ")));
                }
            } else if values.len() == 1 {
                let v = py_expr(ctx, &values[0]);
                ctx.line(&format!("return {v}"));
            } else {
                let vs: Vec<String> = values.iter().map(|v| py_expr(ctx, v)).collect();
                ctx.line(&format!("return ({})", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { .. } => ctx.line("break"),
        TypedStmtKind::Continue { .. } => ctx.line("continue"),
        TypedStmtKind::Label { stmt, .. } => emit_stmt(ctx, stmt, ret_vars),
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| py_expr(ctx, a)).collect();
            ctx.line(&format!("_dafny_print({})", ps.join(", ")));
        }
        TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => {}
    }
}

fn emit_py_block_body(ctx: &mut PyCtx<'_>, stmts: &[TypedStmt], ret_vars: &[&VarDeclHir]) {
    let mut emitted = false;
    for s in stmts {
        if !is_ghost_stmt(s) {
            emit_stmt(ctx, s, ret_vars);
            emitted = true;
        }
    }
    if !emitted {
        ctx.line("pass");
    }
}

fn emit_single_lhs_assign(ctx: &mut PyCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = ctx.lookup_local(*id, name);
            ctx.line(&format!("{lname} = {val}"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = py_expr(ctx, receiver);
            let fn_s = sanitize_ident(field, PY_RESERVED);
            ctx.line(&format!("{rs}.{fn_s} = {val}"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = py_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| py_expr(ctx, i));
            ctx.line(&format!("{rs}[{i0}] = {val}"));
        }
    }
}

fn py_pattern_cond(
    ctx: &mut PyCtx<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String)>,
) -> String {
    match pat {
        TypedPattern::Wildcard(_, _) => "True".to_owned(),
        TypedPattern::Var(v) => {
            let vn = ctx.local_name(v);
            bindings.push((vn, scrut.to_owned()));
            "True".to_owned()
        }
        TypedPattern::Lit(e) => {
            let ls = py_expr(ctx, e);
            format!("({scrut} == {ls})")
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "False".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "False".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            let mut conds = vec![format!("isinstance({scrut}, {dt_name}.{cname})")];
            let non_ghost: Vec<&bayleaf_resolve::hir::DatatypeFieldHir> =
                ctor.params.iter().filter(|p| !p.is_ghost).collect();
            for (f, sub) in non_ghost.iter().zip(args.iter()) {
                let fname = sanitize_ident(&f.name, PY_RESERVED);
                let access = format!("{scrut}.{fname}");
                conds.push(py_pattern_cond(ctx, &access, sub, bindings));
            }
            conds.join(" and ")
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut conds = vec![format!("isinstance({scrut}, tuple)")];
            for (i, sub) in elems.iter().enumerate() {
                conds.push(py_pattern_cond(
                    ctx,
                    &format!("{scrut}[{i}]"),
                    sub,
                    bindings,
                ));
            }
            conds.join(" and ")
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = py_pattern_cond(ctx, scrut, left, &mut lb);
            let mut rb = Vec::new();
            let rc = py_pattern_cond(ctx, scrut, right, &mut rb);
            format!("(({lc}) or ({rc}))")
        }
    }
}

fn py_default(ctx: &PyCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "False".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "\"\\0\"".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "[]".to_owned()
            }
        }
        Ty::Set(_) | Ty::ISet(_) => "frozenset()".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "{}".to_owned(),
        _ => "None".to_owned(),
    }
}

#[allow(clippy::too_many_lines)]
fn py_expr(ctx: &mut PyCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => if *b { "True" } else { "False" }.to_owned(),
        TypedExprKind::IntLit(s) | TypedExprKind::RealLit(s) => s.clone(),
        TypedExprKind::CharLit(s, _) => format!("'{}'", escape_char_lit(s, false)),
        TypedExprKind::StringLit(s, _) => format!("\"{}\"", escape_string_lit(s, false)),
        TypedExprKind::Local(id, name) => ctx.lookup_local(*id, name),
        TypedExprKind::ConstRef(id, _, _) => ctx.const_name(*id),
        TypedExprKind::This => "self".to_owned(),
        TypedExprKind::Null => "None".to_owned(),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems.iter().map(|e| py_expr(ctx, e)).collect();
            if es.len() == 1 {
                format!("({},)", es[0])
            } else {
                format!("({})", es.join(", "))
            }
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            format!("({})[{index}]", py_expr(ctx, receiver))
        }
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems.iter().map(|e| py_expr(ctx, e)).collect();
            if expr.ty.is_string() {
                format!("\"\".join([{}])", es.join(", "))
            } else {
                format!("[{}]", es.join(", "))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = py_expr(ctx, len);
            let is = py_expr(ctx, init);
            format!("[({is})(_i) for _i in range({ls})]")
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            let es: Vec<String> = elems.iter().map(|e| py_expr(ctx, e)).collect();
            format!("frozenset([{}])", es.join(", "))
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", py_expr(ctx, k), py_expr(ctx, v)))
                .collect();
            format!("{{{}}}", es.join(", "))
        }
        TypedExprKind::Cardinality(inner) => format!("len({})", py_expr(ctx, inner)),
        TypedExprKind::Unary { op, expr: inner } => {
            let s = py_expr(ctx, inner);
            match op {
                UnOp::Not => format!("(not ({s}))"),
                UnOp::Neg => format!("-({s})"),
                UnOp::BitNot => format!("~({s})"),
            }
        }
        TypedExprKind::Binary { op, left, right } => py_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", py_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" and ")
        }
        TypedExprKind::Cast { expr: inner, to } => {
            let s = py_expr(ctx, inner);
            match (ctx.cp.unwrap_ty(&inner.ty), ctx.cp.unwrap_ty(to)) {
                (Ty::Char, Ty::Int | Ty::Nat) => format!("ord({s})"),
                (Ty::Int | Ty::Nat, Ty::Char) => format!("chr({s})"),
                (_, Ty::Real) => format!("float({s})"),
                (Ty::Real, Ty::Int | Ty::Nat) => format!("math.floor({s})"),
                _ => s,
            }
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "None".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "None".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            let cargs: Vec<String> = ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
                .map(|(_, a)| py_expr(ctx, a))
                .collect();
            format!("{dt_name}.{cname}({})", cargs.join(", "))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "False".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "False".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            format!("isinstance({}, {dt_name}.{cname})", py_expr(ctx, receiver))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            field_name,
            ..
        } => format!(
            "({}).{}",
            py_expr(ctx, receiver),
            sanitize_ident(field_name, PY_RESERVED)
        ),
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
                .map(|(_, a)| py_expr(ctx, a))
                .collect();
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                format!("{}.{fname}({})", py_expr(ctx, recv), cargs.join(", "))
            } else if let Some(oid) = f_hir.and_then(|f| f.enclosing_datatype) {
                format!("{}.{fname}({})", ctx.ty_name(oid), cargs.join(", "))
            } else {
                format!("{fname}({})", cargs.join(", "))
            }
        }
        TypedExprKind::Apply { callee, args } => {
            let cs = py_expr(ctx, callee);
            let as_s: Vec<String> = args.iter().map(|a| py_expr(ctx, a)).collect();
            format!("({cs})({})", as_s.join(", "))
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = py_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| py_expr(ctx, i));
            format!("({rs})[{i0}]")
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = py_expr(ctx, receiver);
            let is = py_expr(ctx, index);
            let vs = py_expr(ctx, value);
            match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => format!("_dafny_map_update({rs}, {is}, {vs})"),
                _ => format!("_dafny_seq_update({rs}, {is}, {vs})"),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = py_expr(ctx, receiver);
            let ss = start.as_ref().map_or_else(String::new, |s| py_expr(ctx, s));
            let es = end.as_ref().map_or_else(String::new, |e| py_expr(ctx, e));
            format!("({rs})[{ss}:{es}]")
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = py_expr(ctx, receiver);
            match member {
                bayleaf_resolve::hir::MapMemberKind::Keys => format!("frozenset(({rs}).keys())"),
                bayleaf_resolve::hir::MapMemberKind::Values => {
                    format!("frozenset(({rs}).values())")
                }
                bayleaf_resolve::hir::MapMemberKind::Items => format!("frozenset(({rs}).items())"),
            }
        }
        TypedExprKind::RealFloor(inner) => format!("math.floor({})", py_expr(ctx, inner)),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(({}) if ({}) else ({}))",
            py_expr(ctx, then_branch),
            py_expr(ctx, cond),
            py_expr(ctx, else_branch)
        ),
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            let mut params = Vec::new();
            let mut args = Vec::new();
            for (v, r) in vars.iter().zip(rhs.iter()) {
                if !v.is_ghost {
                    params.push(ctx.local_name(v));
                    args.push(py_expr(ctx, r));
                }
            }
            let bs = py_expr(ctx, body);
            if params.is_empty() {
                bs
            } else {
                format!("(lambda {}: {bs})({})", params.join(", "), args.join(", "))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc = py_expr(ctx, scrutinee);
            let scrut_var = format!("_pm_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            let mut acc = "None".to_owned();
            for c in cases.iter().rev() {
                let mut binds = Vec::new();
                let cond = py_pattern_cond(ctx, &scrut_var, &c.pattern, &mut binds);
                let body_s = py_expr(ctx, &c.body);
                let branch = if binds.is_empty() {
                    body_s
                } else {
                    let ps: Vec<&str> = binds.iter().map(|(n, _)| n.as_str()).collect();
                    let es: Vec<&str> = binds.iter().map(|(_, e)| e.as_str()).collect();
                    format!("(lambda {}: {body_s})({})", ps.join(", "), es.join(", "))
                };
                acc = format!("(({branch}) if ({cond}) else ({acc}))");
            }
            format!("(lambda {scrut_var}: {acc})({sc})")
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => format!(
            "({}).{}",
            py_expr(ctx, receiver),
            sanitize_ident(field, PY_RESERVED)
        ),
        TypedExprKind::ArrayLength { receiver, .. } => format!("len({})", py_expr(ctx, receiver)),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => {
            let Some(cid) = class_id else {
                return "None".to_owned();
            };
            let cname = ctx.ty_name(*cid);
            ctor_id.as_ref().map_or_else(
                || format!("{cname}()"),
                |ctor| {
                    let mname = ctx.method_name(*ctor);
                    let cargs: Vec<String> = args.iter().map(|a| py_expr(ctx, a)).collect();
                    format!(
                        "(lambda _o: (_o.{mname}({}), _o)[1])({cname}())",
                        cargs.join(", ")
                    )
                },
            )
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => {
            if dims.is_empty() {
                init.as_ref()
                    .map_or_else(|| "[]".to_owned(), |e| format!("list({})", py_expr(ctx, e)))
            } else {
                let d0 = dims
                    .first()
                    .map_or_else(|| "0".to_owned(), |d| py_expr(ctx, d));
                if let Some(e) = init {
                    let f_s = py_expr(ctx, e);
                    format!("[({f_s})(_i) for _i in range({d0})]")
                } else {
                    let val = py_default(ctx, elem_ty);
                    format!("[{val} for _ in range({d0})]")
                }
            }
        }
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| ctx.local_name(p))
                .collect();
            format!("(lambda {}: {})", ps.join(", "), py_expr(ctx, body))
        }
        TypedExprKind::SetComprehension { kind, .. } => match kind {
            CompKind::Set | CompKind::Iset => "frozenset()".to_owned(),
            CompKind::Map | CompKind::Imap => "{}".to_owned(),
        },
        _ => py_default(ctx, &expr.ty),
    }
}

fn py_binary(ctx: &mut PyCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = py_expr(ctx, left);
    let rs = py_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    match op {
        BinOp::Equiv | BinOp::Eq => format!("(({ls}) == ({rs}))"),
        BinOp::Neq => format!("(({ls}) != ({rs}))"),
        BinOp::Implies => format!("((not ({ls})) or ({rs}))"),
        BinOp::Explies => format!("(({ls}) or (not ({rs})))"),
        BinOp::And => format!("(({ls}) and ({rs}))"),
        BinOp::Or => format!("(({ls}) or ({rs}))"),
        BinOp::Lt => format!("(({ls}) < ({rs}))"),
        BinOp::Le => format!("(({ls}) <= ({rs}))"),
        BinOp::Gt => format!("(({ls}) > ({rs}))"),
        BinOp::Ge => format!("(({ls}) >= ({rs}))"),
        BinOp::Disjoint => format!("(({ls}).isdisjoint({rs}))"),
        BinOp::In => format!("(({ls}) in ({rs}))"),
        BinOp::NotIn => format!("(({ls}) not in ({rs}))"),
        BinOp::Add => match lty {
            Ty::Set(_) | Ty::ISet(_) => format!("(({ls}) | ({rs}))"),
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("({{**({ls}), **({rs})}})"),
            _ => format!("(({ls}) + ({rs}))"),
        },
        BinOp::Sub => match lty {
            Ty::Map(_, _) | Ty::IMap(_, _) => {
                format!("({{_k: _v for _k, _v in ({ls}).items() if _k not in ({rs})}})")
            }
            _ => format!("(({ls}) - ({rs}))"),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => format!("(({ls}) & ({rs}))"),
            _ => format!("(({ls}) * ({rs}))"),
        },
        BinOp::Div => match lty {
            Ty::Real => format!("(({ls}) / ({rs}))"),
            _ => format!("_dafny_div({ls}, {rs})"),
        },
        BinOp::Mod => format!("_dafny_mod({ls}, {rs})"),
        BinOp::ShiftLeft => format!("(({ls}) << ({rs}))"),
        BinOp::ShiftRight => format!("(({ls}) >> ({rs}))"),
        BinOp::BitAnd => format!("(({ls}) & ({rs}))"),
        BinOp::BitOr => format!("(({ls}) | ({rs}))"),
        BinOp::BitXor => format!("(({ls}) ^ ({rs}))"),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => "True".to_owned(),
    }
}
