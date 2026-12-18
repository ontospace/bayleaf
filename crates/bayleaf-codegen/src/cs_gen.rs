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

const CS_RESERVED: &[&str] = &[
    "abstract",
    "as",
    "base",
    "bool",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "checked",
    "class",
    "const",
    "continue",
    "decimal",
    "default",
    "delegate",
    "do",
    "double",
    "else",
    "enum",
    "event",
    "explicit",
    "extern",
    "false",
    "finally",
    "fixed",
    "float",
    "for",
    "foreach",
    "goto",
    "if",
    "implicit",
    "in",
    "int",
    "interface",
    "internal",
    "is",
    "lock",
    "long",
    "namespace",
    "new",
    "null",
    "object",
    "operator",
    "out",
    "override",
    "params",
    "private",
    "protected",
    "public",
    "readonly",
    "ref",
    "return",
    "sbyte",
    "sealed",
    "short",
    "sizeof",
    "stackalloc",
    "static",
    "string",
    "struct",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "uint",
    "ulong",
    "unchecked",
    "unsafe",
    "ushort",
    "using",
    "virtual",
    "void",
    "volatile",
    "while",
    "var",
];

struct CsCtx<'a> {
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

impl<'a> CsCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            let full = qual_type_name(&d.module_path, &d.name);
            type_names.insert(d.id, sanitize_ident(&full, CS_RESERVED));
        }
        for c in &cp.program.classes {
            let full = qual_type_name(&c.module_path, &c.name);
            type_names.insert(c.id, sanitize_ident(&full, CS_RESERVED));
        }
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            fn_names.insert(f.id, sanitize_ident(&base, CS_RESERVED));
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
                sanitize_ident(&base, CS_RESERVED)
            };
            method_names.insert(m.id, clean);
        }
        let mut const_names = HashMap::new();
        for c in &cp.program.consts {
            const_names.insert(c.id, sanitize_ident(&c.name, CS_RESERVED));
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
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn local_name(&mut self, var: &VarDeclHir) -> String {
        if let Some(existing) = self.locals.get(&var.id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, CS_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, CS_RESERVED), id.0))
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
            .unwrap_or_else(|| format!("DafnyFn_{}", id.0))
    }

    fn method_name(&self, id: DefId) -> String {
        self.method_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("DafnyMethod_{}", id.0))
    }

    fn const_name(&self, id: DefId) -> String {
        self.const_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("DafnyConst_{}", id.0))
    }
}

const CS_HELPERS: &str = r#"
    static string DafnyStr(object? v) => v switch {
        null => "null",
        bool b => b ? "true" : "false",
        _ => v.ToString() ?? ""
    };
    static void DafnyPrint(params object?[] args) {
        foreach (var a in args) Console.Write(DafnyStr(a));
    }
    static BigInteger DafnyDiv(BigInteger a, BigInteger b) {
        var r = BigInteger.Remainder(a, b);
        if (r < 0) return BigInteger.Divide(a - (r + BigInteger.Abs(b)), b);
        return BigInteger.Divide(a, b);
    }
    static BigInteger DafnyMod(BigInteger a, BigInteger b) {
        var r = BigInteger.Remainder(a, b);
        return r < 0 ? r + BigInteger.Abs(b) : r;
    }
    static void DafnyExpect(bool cond, object? msg) {
        if (!cond) throw new Exception(DafnyStr(msg));
    }
"#;

/// Emit a complete self-contained C# file targeting .NET 8+.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_cs(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut ctx = CsCtx::new(cp);
    ctx.line("using System;");
    ctx.line("using System.Collections.Generic;");
    ctx.line("using System.Numerics;");
    ctx.out.push('\n');
    ctx.line("public static class DafnyProgram {");
    ctx.indent += 1;
    ctx.out.push_str(CS_HELPERS);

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

    ctx.line("public static int Main(string[] args) {");
    ctx.indent += 1;
    if opts.test_mode {
        ctx.line("int passed = 0, failed = 0;");
        for tm in ctx.cp.test_methods.clone() {
            let mname = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            ctx.line("try {");
            ctx.indent += 1;
            ctx.line(&format!("{mname}();"));
            ctx.line(&format!("Console.WriteLine(\"PASS {label}\"); passed++;"));
            ctx.indent -= 1;
            ctx.line("} catch (Exception ex) {");
            ctx.indent += 1;
            ctx.line(&format!(
                "Console.WriteLine($\"FAIL {label}: {{ex.Message}}\"); failed++;"
            ));
            ctx.indent -= 1;
            ctx.line("}");
        }
        ctx.line("Console.WriteLine($\"Test summary: {passed} passed, {failed} failed\");");
        ctx.line("return failed > 0 ? 1 : 0;");
    } else if let Some(main_m) = ctx.cp.main_method {
        ctx.line(&format!("{}();", ctx.method_name(main_m.id)));
        ctx.line("return 0;");
    } else {
        ctx.line("return 0;");
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
    Ok(ctx.out)
}

fn emit_datatype(ctx: &mut CsCtx<'_>, dt: &DatatypeHir) {
    let dt_name = ctx.ty_name(dt.id);
    ctx.line(&format!("public interface {dt_name} {{}}"));
    for ctor in &dt.ctors {
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
        let params: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| {
                format!(
                    "{} {}",
                    cs_ty(ctx, &p.ty),
                    sanitize_ident(&p.name, CS_RESERVED)
                )
            })
            .collect();
        ctx.line(&format!(
            "public sealed record {cname}({}) : {dt_name};",
            params.join(", ")
        ));
    }
}

fn emit_class(ctx: &mut CsCtx<'_>, cls: &ClassHir) {
    let cname = ctx.ty_name(cls.id);
    ctx.line(&format!("public class {cname} {{"));
    ctx.indent += 1;
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, CS_RESERVED);
            let fty = cs_ty(ctx, &fld.ty);
            let fdef = cs_default(ctx, &fld.ty);
            ctx.line(&format!("public {fty} {fname} = {fdef};"));
        }
    }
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
    ctx.line("}");
}

fn emit_const(ctx: &mut CsCtx<'_>, c: &ConstHir) {
    if let Some(init) = &c.init {
        let name = ctx.const_name(c.id);
        let ty = cs_ty(ctx, &c.ty);
        let val = cs_expr(ctx, init);
        ctx.line(&format!("public static readonly {ty} {name} = {val};"));
    }
}

fn emit_function(ctx: &mut CsCtx<'_>, f: &FunctionHir, in_class: bool) {
    ctx.locals.clear();
    let fname = ctx.fn_name(f.id);
    let rty = cs_ty(ctx, &f.return_ty);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", cs_ty(ctx, &p.ty), ctx.local_name(p)))
        .collect();
    let st = if !in_class || f.is_static {
        "static "
    } else {
        ""
    };
    ctx.line(&format!(
        "public {st}{rty} {fname}({}) {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    if let Some(stmts) = &f.by_method {
        let rets: Vec<&VarDeclHir> = f.return_var.iter().collect();
        for rv in &rets {
            let rn = ctx.local_name(rv);
            let def = cs_default(ctx, &rv.ty);
            ctx.line(&format!("{rty} {rn} = {def};"));
        }
        for s in stmts {
            emit_stmt(ctx, s, &rets);
        }
        if let Some(rv) = &f.return_var {
            let rn = ctx.local_name(rv);
            ctx.line(&format!("return {rn};"));
        }
    } else if let Some(body) = &f.body {
        let bs = cs_expr(ctx, body);
        ctx.line(&format!("return {bs};"));
    } else {
        ctx.line(&format!("return {};", cs_default(ctx, &f.return_ty)));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_method(ctx: &mut CsCtx<'_>, m: &MethodHir, in_class: bool) {
    ctx.locals.clear();
    let mname = ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", cs_ty(ctx, &p.ty), ctx.local_name(p)))
        .collect();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let rty = if rets.is_empty() {
        "void".to_owned()
    } else if rets.len() == 1 {
        cs_ty(ctx, &rets[0].ty)
    } else {
        let rs: Vec<String> = rets.iter().map(|r| cs_ty(ctx, &r.ty)).collect();
        format!("({})", rs.join(", "))
    };
    let st = if !in_class || m.is_static {
        "static "
    } else {
        ""
    };
    ctx.line(&format!(
        "public {st}{rty} {mname}({}) {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    for r in &rets {
        let rn = ctx.local_name(r);
        ctx.line(&format!(
            "{} {rn} = {};",
            cs_ty(ctx, &r.ty),
            cs_default(ctx, &r.ty)
        ));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(ctx, s, &rets);
        }
    }
    if rets.len() == 1 {
        let rn = ctx.local_name(rets[0]);
        ctx.line(&format!("return {rn};"));
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| ctx.local_name(r)).collect();
        ctx.line(&format!("return ({});", rs.join(", ")));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

#[allow(clippy::too_many_lines)]
fn emit_stmt(ctx: &mut CsCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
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
                        TypedAssignRhs::Expr(e) => cs_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => cs_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("{} {vn} = {rs};", cs_ty(ctx, &v.ty)));
                }
            } else {
                for v in exec {
                    let vn = ctx.local_name(v);
                    ctx.line(&format!(
                        "{} {vn} = {};",
                        cs_ty(ctx, &v.ty),
                        cs_default(ctx, &v.ty)
                    ));
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut tmps = Vec::with_capacity(rhs.len());
            for (i, r) in rhs.iter().enumerate() {
                let tmp = format!("_rhs_{}_{}", ctx.tmp_counter, i);
                let rs = match r {
                    TypedAssignRhs::Expr(e) => cs_expr(ctx, e),
                    TypedAssignRhs::Havoc(_) => "null!".to_owned(),
                };
                ctx.line(&format!("var {tmp} = {rs};"));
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
                .map(|(_, a)| cs_expr(ctx, a))
                .collect();
            let call = if let Some(recv) = receiver
                && m_hir.is_some_and(|m| !m.is_static)
            {
                format!("{}.{mname}({})", cs_expr(ctx, recv), cargs.join(", "))
            } else {
                format!("{mname}({})", cargs.join(", "))
            };
            if outs.is_empty() {
                ctx.line(&format!("{call};"));
            } else if outs.len() == 1 {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("var {tmp} = {call};"));
                emit_single_lhs_assign(ctx, &outs[0], &tmp);
            } else {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("var {tmp} = {call};"));
                for (i, l) in outs.iter().enumerate() {
                    emit_single_lhs_assign(ctx, l, &format!("{tmp}.Item{}", i + 1));
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = cs_expr(ctx, e);
            ctx.line(&format!("{es};"));
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| cs_expr(ctx, c));
            ctx.line(&format!("if ({cs}) {{"));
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
                let gs = cs_expr(ctx, g);
                ctx.line(&format!("{kw} ({gs}) {{"));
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
                .map_or_else(|| "true".to_owned(), |c| cs_expr(ctx, c));
            ctx.line(&format!("while ({cs}) {{"));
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
            let ss = cs_expr(ctx, start);
            ctx.line(&format!("BigInteger {vn} = {ss};"));
            if let Some(end_e) = end {
                let lim = format!("_end_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                let es = cs_expr(ctx, end_e);
                ctx.line(&format!("BigInteger {lim} = {es};"));
                if *dir == ForDir::To {
                    ctx.line(&format!("for (; {vn} < {lim}; {vn}++) {{"));
                } else {
                    ctx.line(&format!("for (; {vn} > {lim}; ) {{"));
                    ctx.line(&format!("    {vn}--;"));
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
            let es = cs_expr(ctx, expr);
            let ms = msg.as_ref().map_or_else(
                || "\"expectation violation\"".to_owned(),
                |m| cs_expr(ctx, m),
            );
            ctx.line(&format!("DafnyExpect({es}, {ms});"));
        }
        TypedStmtKind::Return { values } => {
            if values.is_empty() {
                if ret_vars.is_empty() {
                    ctx.line("return;");
                } else if ret_vars.len() == 1 {
                    let rn = ctx.local_name(ret_vars[0]);
                    ctx.line(&format!("return {rn};"));
                } else {
                    let rs: Vec<String> = ret_vars.iter().map(|r| ctx.local_name(r)).collect();
                    ctx.line(&format!("return ({});", rs.join(", ")));
                }
            } else if values.len() == 1 {
                let vs = cs_expr(ctx, &values[0]);
                ctx.line(&format!("return {vs};"));
            } else {
                let vs: Vec<String> = values.iter().map(|v| cs_expr(ctx, v)).collect();
                ctx.line(&format!("return ({});", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { .. } => ctx.line("break;"),
        TypedStmtKind::Continue { .. } => ctx.line("continue;"),
        TypedStmtKind::Label { stmt, .. } => emit_stmt(ctx, stmt, ret_vars),
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| cs_expr(ctx, a)).collect();
            ctx.line(&format!("DafnyPrint({});", ps.join(", ")));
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

fn emit_single_lhs_assign(ctx: &mut CsCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            ctx.line(&format!("{} = {val};", ctx.lookup_local(*id, name)));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = cs_expr(ctx, receiver);
            let fn_s = sanitize_ident(field, CS_RESERVED);
            ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = cs_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| format!("(int)({})", cs_expr(ctx, i)));
            ctx.line(&format!("{rs}[{i0}] = {val};"));
        }
    }
}

fn cs_ty(ctx: &CsCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger".to_owned(),
        Ty::Real => "double".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "string".to_owned()
            } else {
                format!("List<{}>", cs_ty(ctx, inner))
            }
        }
        Ty::Datatype { id, .. } | Ty::Class { id, .. } => ctx.ty_name(*id),
        Ty::Array { elem, .. } => format!("{}[]", cs_ty(ctx, elem)),
        _ => "object".to_owned(),
    }
}

fn cs_default(ctx: &CsCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger.Zero".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'\\0'".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "new()".to_owned()
            }
        }
        _ => "null!".to_owned(),
    }
}

fn cs_expr(ctx: &mut CsCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => b.to_string(),
        TypedExprKind::IntLit(s) => format!("BigInteger.Parse(\"{s}\")"),
        TypedExprKind::RealLit(s) => s.clone(),
        TypedExprKind::CharLit(s, _) => format!("'{}'", escape_char_lit(s, false)),
        TypedExprKind::StringLit(s, _) => format!("\"{}\"", escape_string_lit(s, false)),
        TypedExprKind::Local(id, name) => ctx.lookup_local(*id, name),
        TypedExprKind::ConstRef(id, _, _) => ctx.const_name(*id),
        TypedExprKind::This => "this".to_owned(),
        TypedExprKind::Null => "null!".to_owned(),
        TypedExprKind::Unary { op, expr: inner } => {
            let s = cs_expr(ctx, inner);
            match op {
                UnOp::Not => format!("!({s})"),
                UnOp::Neg => format!("-({s})"),
                UnOp::BitNot => format!("~({s})"),
            }
        }
        TypedExprKind::Binary { op, left, right } => cs_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", cs_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" && ")
        }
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
                .map(|(_, a)| cs_expr(ctx, a))
                .collect();
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                format!("{}.{fname}({})", cs_expr(ctx, recv), cargs.join(", "))
            } else {
                format!("{fname}({})", cargs.join(", "))
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = cs_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| format!("(int)({})", cs_expr(ctx, i)));
            format!("({rs})[{i0}]")
        }
        TypedExprKind::NewObject { class_id, .. } => class_id.map_or_else(
            || "null!".to_owned(),
            |cid| format!("new {}()", ctx.ty_name(cid)),
        ),
        TypedExprKind::NewArray { elem_ty, dims, .. } => {
            let ety = cs_ty(ctx, elem_ty);
            let d0 = dims
                .first()
                .map_or_else(|| "0".to_owned(), |d| format!("(int)({})", cs_expr(ctx, d)));
            format!("new {ety}[{d0}]")
        }
        _ => cs_default(ctx, &expr.ty),
    }
}

fn cs_binary(ctx: &mut CsCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = cs_expr(ctx, left);
    let rs = cs_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    match op {
        BinOp::Equiv | BinOp::Eq => format!("Equals({ls}, {rs})"),
        BinOp::Neq => format!("!Equals({ls}, {rs})"),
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
            _ => format!("DafnyDiv({ls}, {rs})"),
        },
        BinOp::Mod => format!("DafnyMod({ls}, {rs})"),
        _ => "false".to_owned(),
    }
}
