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

const JAVA_RESERVED: &[&str] = &[
    "abstract",
    "assert",
    "boolean",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "class",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extends",
    "final",
    "finally",
    "float",
    "for",
    "goto",
    "if",
    "implements",
    "import",
    "instanceof",
    "int",
    "interface",
    "long",
    "native",
    "new",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "short",
    "static",
    "strictfp",
    "super",
    "switch",
    "synchronized",
    "this",
    "throw",
    "throws",
    "transient",
    "try",
    "void",
    "volatile",
    "while",
    "true",
    "false",
    "null",
    "var",
];

struct JavaCtx<'a> {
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

impl<'a> JavaCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            type_names.insert(
                d.id,
                sanitize_ident(&qual_type_name(&d.module_path, &d.name), JAVA_RESERVED),
            );
        }
        for c in &cp.program.classes {
            type_names.insert(
                c.id,
                sanitize_ident(&qual_type_name(&c.module_path, &c.name), JAVA_RESERVED),
            );
        }
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            fn_names.insert(f.id, sanitize_ident(&base, JAVA_RESERVED));
        }
        let mut method_names = HashMap::new();
        for m in &cp.program.methods {
            let base = if m.enclosing_datatype.is_some() {
                m.name.clone()
            } else {
                m.full_name.clone()
            };
            let clean = if base == "Main" {
                "dafnyMain".to_owned()
            } else {
                sanitize_ident(&base, JAVA_RESERVED)
            };
            method_names.insert(m.id, clean);
        }
        let mut const_names = HashMap::new();
        for c in &cp.program.consts {
            const_names.insert(c.id, sanitize_ident(&c.name, JAVA_RESERVED));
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
        let clean = format!("{}_{}", sanitize_ident(&var.name, JAVA_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, JAVA_RESERVED), id.0))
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

const JAVA_HELPERS: &str = r#"
    static String _dafnyStr(Object v) {
        if (v == null) return "null";
        if (v instanceof Boolean) return ((Boolean) v) ? "true" : "false";
        if (v instanceof List<?> list) {
            StringBuilder sb = new StringBuilder("[");
            for (int i = 0; i < list.size(); i++) {
                if (i > 0) sb.append(", ");
                sb.append(_dafnyStr(list.get(i)));
            }
            return sb.append("]").toString();
        }
        if (v instanceof Set<?> set) {
            StringBuilder sb = new StringBuilder("{");
            int i = 0;
            for (Object item : set) {
                if (i++ > 0) sb.append(", ");
                sb.append(_dafnyStr(item));
            }
            return sb.append("}").toString();
        }
        if (v instanceof Map<?, ?> map) {
            StringBuilder sb = new StringBuilder("map[");
            int i = 0;
            for (Map.Entry<?, ?> e : map.entrySet()) {
                if (i++ > 0) sb.append(", ");
                sb.append(_dafnyStr(e.getKey())).append(" := ").append(_dafnyStr(e.getValue()));
            }
            return sb.append("]").toString();
        }
        return String.valueOf(v);
    }
    static void _dafnyPrint(Object... args) {
        for (Object a : args) System.out.print(_dafnyStr(a));
    }
    static BigInteger _dafnyDiv(BigInteger a, BigInteger b) {
        BigInteger[] qr = a.divideAndRemainder(b);
        if (qr[1].signum() < 0) {
            return qr[0].subtract(BigInteger.valueOf(b.signum()));
        }
        return qr[0];
    }
    static BigInteger _dafnyMod(BigInteger a, BigInteger b) {
        BigInteger r = a.remainder(b);
        if (r.signum() < 0) r = r.add(b.abs());
        return r;
    }
    static void _dafnyExpect(boolean cond, Object msg) {
        if (!cond) throw new AssertionError(_dafnyStr(msg));
    }
"#;

/// Emit a complete self-contained Java file compilable by `javac`.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_java(
    cp: &CompiledProgram<'_>,
    opts: &CodegenOptions,
    public_class_name: &str,
) -> Result<String, String> {
    let mut ctx = JavaCtx::new(cp);
    ctx.line("import java.math.BigInteger;");
    ctx.line("import java.util.*;");
    ctx.out.push('\n');
    ctx.line(&format!("public class {public_class_name} {{"));
    ctx.indent += 1;
    ctx.out.push_str(JAVA_HELPERS);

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

    ctx.line("public static void main(String[] args) {");
    ctx.indent += 1;
    if opts.test_mode {
        ctx.line("int passed = 0, failed = 0;");
        for tm in ctx.cp.test_methods.clone() {
            let mname = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            ctx.line("try {");
            ctx.indent += 1;
            ctx.line(&format!("{mname}();"));
            ctx.line(&format!("System.out.println(\"PASS {label}\"); passed++;"));
            ctx.indent -= 1;
            ctx.line("} catch (Throwable _t) {");
            ctx.indent += 1;
            ctx.line(&format!(
                "System.out.println(\"FAIL {label}: \" + _t.getMessage()); failed++;"
            ));
            ctx.indent -= 1;
            ctx.line("}");
        }
        ctx.line("System.out.println(\"Test summary: \" + passed + \" passed, \" + failed + \" failed\");");
        ctx.line("if (failed > 0) System.exit(1);");
    } else if let Some(main_m) = ctx.cp.main_method {
        ctx.line(&format!("{}();", ctx.method_name(main_m.id)));
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
    Ok(ctx.out)
}

fn emit_datatype(ctx: &mut JavaCtx<'_>, dt: &DatatypeHir) {
    let dt_name = ctx.ty_name(dt.id);
    ctx.line(&format!("public interface {dt_name} {{"));
    ctx.indent += 1;
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let fields: Vec<(String, String)> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| (java_ty(ctx, &p.ty), sanitize_ident(&p.name, JAVA_RESERVED)))
            .collect();
        let params_s: Vec<String> = fields.iter().map(|(t, n)| format!("{t} {n}")).collect();
        ctx.line(&format!(
            "record {cname}({}) implements {dt_name} {{",
            params_s.join(", ")
        ));
        ctx.indent += 1;
        if fields.is_empty() {
            ctx.line(&format!(
                "@Override public String toString() {{ return \"{raw_cname}\"; }}"
            ));
        } else {
            let parts: Vec<String> = fields
                .iter()
                .map(|(_, n)| format!("_dafnyStr({n})"))
                .collect();
            ctx.line(&format!(
                "@Override public String toString() {{ return \"{raw_cname}(\" + {} + \")\"; }}",
                parts.join(" + \", \" + ")
            ));
        }
        ctx.indent -= 1;
        ctx.line("}");
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_class(ctx: &mut JavaCtx<'_>, cls: &ClassHir) {
    let cname = ctx.ty_name(cls.id);
    ctx.line(&format!("public static class {cname} {{"));
    ctx.indent += 1;
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, JAVA_RESERVED);
            let fty = java_ty(ctx, &fld.ty);
            let fdef = java_default(ctx, &fld.ty);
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

fn emit_const(ctx: &mut JavaCtx<'_>, c: &ConstHir) {
    if let Some(init) = &c.init {
        let cname = ctx.const_name(c.id);
        let cty = java_ty(ctx, &c.ty);
        let val = java_expr(ctx, init);
        ctx.line(&format!("static final {cty} {cname} = {val};"));
    }
}

fn emit_function(ctx: &mut JavaCtx<'_>, f: &FunctionHir, in_class: bool) {
    ctx.locals.clear();
    let fname = ctx.fn_name(f.id);
    let rty = java_ty(ctx, &f.return_ty);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", java_ty(ctx, &p.ty), ctx.local_name(p)))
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
            let def = java_default(ctx, &rv.ty);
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
        let b = java_expr(ctx, body);
        ctx.line(&format!("return {b};"));
    } else {
        let def = java_default(ctx, &f.return_ty);
        ctx.line(&format!("return {def};"));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_method(ctx: &mut JavaCtx<'_>, m: &MethodHir, in_class: bool) {
    ctx.locals.clear();
    let mname = ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", java_ty(ctx, &p.ty), ctx.local_name(p)))
        .collect();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_ty = if rets.is_empty() {
        "void".to_owned()
    } else if rets.len() == 1 {
        java_ty(ctx, &rets[0].ty)
    } else {
        "Object[]".to_owned()
    };
    let st = if !in_class || m.is_static {
        "static "
    } else {
        ""
    };
    ctx.line(&format!(
        "public {st}{ret_ty} {mname}({}) {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    for r in &rets {
        let rn = ctx.local_name(r);
        let rty = java_ty(ctx, &r.ty);
        let def = java_default(ctx, &r.ty);
        ctx.line(&format!("{rty} {rn} = {def};"));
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
        ctx.line(&format!("return new Object[]{{ {} }};", rs.join(", ")));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

#[allow(clippy::too_many_lines)]
fn emit_stmt(ctx: &mut JavaCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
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
                    let vty = java_ty(ctx, &v.ty);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => java_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => java_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("{vty} {vn} = {rs};"));
                }
            } else {
                for v in exec {
                    let vn = ctx.local_name(v);
                    let vty = java_ty(ctx, &v.ty);
                    let def = java_default(ctx, &v.ty);
                    ctx.line(&format!("{vty} {vn} = {def};"));
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut tmps = Vec::with_capacity(rhs.len());
            for (i, r) in rhs.iter().enumerate() {
                let tmp = format!("_rhs_{}_{}", ctx.tmp_counter, i);
                let rs = match r {
                    TypedAssignRhs::Expr(e) => java_expr(ctx, e),
                    TypedAssignRhs::Havoc(_) => "null".to_owned(),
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
                .map(|(_, a)| java_expr(ctx, a))
                .collect();
            let call = if let Some(recv) = receiver
                && m_hir.is_some_and(|m| !m.is_static)
            {
                format!("{}.{mname}({})", java_expr(ctx, recv), cargs.join(", "))
            } else if let Some(oid) = m_hir.and_then(|m| m.enclosing_datatype) {
                format!("{}.{mname}({})", ctx.ty_name(oid), cargs.join(", "))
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
                ctx.line(&format!("Object[] {tmp} = {call};"));
                for (i, l) in outs.iter().enumerate() {
                    let ty = lhs_java_ty(ctx, l);
                    emit_single_lhs_assign(ctx, l, &format!("({ty}) {tmp}[{i}]"));
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = java_expr(ctx, e);
            ctx.line(&format!("{es};"));
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| java_expr(ctx, c));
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
                let gs = java_expr(ctx, g);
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
                .map_or_else(|| "true".to_owned(), |c| java_expr(ctx, c));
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
            let ss = java_expr(ctx, start);
            ctx.line(&format!("BigInteger {vn} = {ss};"));
            if let Some(end_e) = end {
                let es = java_expr(ctx, end_e);
                let lim = format!("_end_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("BigInteger {lim} = {es};"));
                if *dir == ForDir::To {
                    ctx.line(&format!(
                        "for (; {vn}.compareTo({lim}) < 0; {vn} = {vn}.add(BigInteger.ONE)) {{"
                    ));
                } else {
                    ctx.line(&format!("for (; {vn}.compareTo({lim}) > 0; ) {{"));
                    ctx.line(&format!("    {vn} = {vn}.subtract(BigInteger.ONE);"));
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
            let es = java_expr(ctx, expr);
            let ms = msg.as_ref().map_or_else(
                || "\"expectation violation\"".to_owned(),
                |m| java_expr(ctx, m),
            );
            ctx.line(&format!("_dafnyExpect({es}, {ms});"));
        }
        TypedStmtKind::Return { values } => {
            if values.is_empty() {
                if ret_vars.is_empty() {
                    ctx.line("return;");
                } else if ret_vars.len() == 1 {
                    let r = ctx.local_name(ret_vars[0]);
                    ctx.line(&format!("return {r};"));
                } else {
                    let rs: Vec<String> = ret_vars.iter().map(|r| ctx.local_name(r)).collect();
                    ctx.line(&format!("return new Object[]{{ {} }};", rs.join(", ")));
                }
            } else if values.len() == 1 {
                let v = java_expr(ctx, &values[0]);
                ctx.line(&format!("return {v};"));
            } else {
                let vs: Vec<String> = values.iter().map(|v| java_expr(ctx, v)).collect();
                ctx.line(&format!("return new Object[]{{ {} }};", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { .. } => ctx.line("break;"),
        TypedStmtKind::Continue { .. } => ctx.line("continue;"),
        TypedStmtKind::Label { stmt, .. } => emit_stmt(ctx, stmt, ret_vars),
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| java_expr(ctx, a)).collect();
            ctx.line(&format!("_dafnyPrint({});", ps.join(", ")));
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

fn lhs_java_ty(ctx: &JavaCtx<'_>, lhs: &TypedAssignLhs) -> String {
    match lhs {
        TypedAssignLhs::Local(_, _, t, _)
        | TypedAssignLhs::Field { ty: t, .. }
        | TypedAssignLhs::Index { ty: t, .. } => java_ty(ctx, t),
    }
}

fn emit_single_lhs_assign(ctx: &mut JavaCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = ctx.lookup_local(*id, name);
            ctx.line(&format!("{lname} = {val};"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = java_expr(ctx, receiver);
            let fn_s = sanitize_ident(field, JAVA_RESERVED);
            ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = java_expr(ctx, receiver);
            let i0 = indices.first().map_or_else(
                || "0".to_owned(),
                |i| format!("({}).intValue()", java_expr(ctx, i)),
            );
            ctx.line(&format!("{rs}[{i0}] = {val};"));
        }
    }
}

fn java_ty(ctx: &JavaCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "boolean".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger".to_owned(),
        Ty::Real => "double".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "String".to_owned()
            } else {
                format!("List<{}>", java_boxed_ty(ctx, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("Set<{}>", java_boxed_ty(ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!("Map<{}, {}>", java_boxed_ty(ctx, k), java_boxed_ty(ctx, v))
        }
        Ty::Datatype { id, .. } | Ty::Class { id, .. } => ctx.ty_name(*id),
        Ty::Array { elem, .. } => format!("{}[]", java_ty(ctx, elem)),
        _ => "Object".to_owned(),
    }
}

fn java_boxed_ty(ctx: &JavaCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "Boolean".to_owned(),
        Ty::Real => "Double".to_owned(),
        Ty::Char => "Character".to_owned(),
        other => java_ty(ctx, other),
    }
}

fn java_default(ctx: &JavaCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger.ZERO".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'\\0'".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "new ArrayList<>()".to_owned()
            }
        }
        Ty::Set(_) | Ty::ISet(_) => "new LinkedHashSet<>()".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "new LinkedHashMap<>()".to_owned(),
        _ => "null".to_owned(),
    }
}

#[allow(clippy::too_many_lines)]
fn java_expr(ctx: &mut JavaCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => b.to_string(),
        TypedExprKind::IntLit(s) => format!("new BigInteger(\"{s}\")"),
        TypedExprKind::RealLit(s) => format!("Double.parseDouble(\"{s}\")"),
        TypedExprKind::CharLit(s, _) => format!("'{}'", escape_char_lit(s, false)),
        TypedExprKind::StringLit(s, _) => format!("\"{}\"", escape_string_lit(s, false)),
        TypedExprKind::Local(id, name) => ctx.lookup_local(*id, name),
        TypedExprKind::ConstRef(id, _, _) => ctx.const_name(*id),
        TypedExprKind::This => "this".to_owned(),
        TypedExprKind::Null => "null".to_owned(),
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems.iter().map(|e| java_expr(ctx, e)).collect();
            if expr.ty.is_string() {
                "\"\"".to_owned()
            } else {
                format!("new ArrayList<>(Arrays.asList({}))", es.join(", "))
            }
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            let es: Vec<String> = elems.iter().map(|e| java_expr(ctx, e)).collect();
            format!("new LinkedHashSet<>(Arrays.asList({}))", es.join(", "))
        }
        TypedExprKind::Cardinality(inner) => {
            let ins = java_expr(ctx, inner);
            if inner.ty.is_string() {
                format!("BigInteger.valueOf(({ins}).length())")
            } else {
                format!("BigInteger.valueOf(({ins}).size())")
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = java_expr(ctx, inner);
            match op {
                UnOp::Not => format!("!({s})"),
                UnOp::Neg => {
                    if matches!(ctx.cp.unwrap_ty(&inner.ty), Ty::Real) {
                        format!("-({s})")
                    } else {
                        format!("({s}).negate()")
                    }
                }
                UnOp::BitNot => format!("({s}).not()"),
            }
        }
        TypedExprKind::Binary { op, left, right } => java_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", java_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" && ")
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "null".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "null".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
            let cargs: Vec<String> = ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
                .map(|(_, a)| java_expr(ctx, a))
                .collect();
            format!("new {dt_name}.{cname}({})", cargs.join(", "))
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
                .map(|(_, a)| java_expr(ctx, a))
                .collect();
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                format!("{}.{fname}({})", java_expr(ctx, recv), cargs.join(", "))
            } else if let Some(oid) = f_hir.and_then(|f| f.enclosing_datatype) {
                format!("{}.{fname}({})", ctx.ty_name(oid), cargs.join(", "))
            } else {
                format!("{fname}({})", cargs.join(", "))
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = java_expr(ctx, receiver);
            let i0 = indices.first().map_or_else(
                || "0".to_owned(),
                |i| format!("({}).intValue()", java_expr(ctx, i)),
            );
            match ctx.cp.unwrap_ty(&receiver.ty) {
                t if t.is_string() => format!("({rs}).charAt({i0})"),
                Ty::Array { .. } => format!("({rs})[{i0}]"),
                Ty::Map(_, _) | Ty::IMap(_, _) => format!(
                    "({rs}).get({})",
                    indices
                        .first()
                        .map_or_else(|| "null".to_owned(), |i| java_expr(ctx, i))
                ),
                _ => format!("({rs}).get({i0})"),
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(({}) ? ({}) : ({}))",
            java_expr(ctx, cond),
            java_expr(ctx, then_branch),
            java_expr(ctx, else_branch)
        ),
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => format!(
            "({}).{}",
            java_expr(ctx, receiver),
            sanitize_ident(field, JAVA_RESERVED)
        ),
        TypedExprKind::ArrayLength { receiver, .. } => {
            format!("BigInteger.valueOf(({}).length)", java_expr(ctx, receiver))
        }
        TypedExprKind::NewObject { class_id, .. } => class_id.map_or_else(
            || "null".to_owned(),
            |cid| format!("new {}()", ctx.ty_name(cid)),
        ),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => {
            let ety = java_ty(ctx, elem_ty);
            let d0 = dims
                .first()
                .map_or_else(|| "BigInteger.ZERO".to_owned(), |d| java_expr(ctx, d));
            if let Some(init_e) = init
                && let TypedExprKind::Lambda { params, body, .. } = &init_e.kind
            {
                let p0 = params
                    .first()
                    .map_or_else(|| "_unused".to_owned(), |p| ctx.local_name(p));
                let body_s = java_expr(ctx, body);
                format!(
                    "((java.util.function.Supplier<{ety}[]>) (() -> {{ int _n = ({d0}).intValue(); {ety}[] _a = new {ety}[_n]; for (int _idx = 0; _idx < _n; _idx++) {{ BigInteger {p0} = BigInteger.valueOf(_idx); _a[_idx] = {body_s}; }} return _a; }})).get()"
                )
            } else {
                let def = java_default(ctx, elem_ty);
                format!(
                    "((java.util.function.Supplier<{ety}[]>) (() -> {{ int _n = ({d0}).intValue(); {ety}[] _a = new {ety}[_n]; Arrays.fill(_a, {def}); return _a; }})).get()"
                )
            }
        }
        _ => java_default(ctx, &expr.ty),
    }
}

fn java_binary(ctx: &mut JavaCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = java_expr(ctx, left);
    let rs = java_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    let is_bigint = matches!(lty, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal);
    match op {
        BinOp::Equiv | BinOp::Eq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real) {
                format!("(({ls}) == ({rs}))")
            } else {
                format!("Objects.equals({ls}, {rs})")
            }
        }
        BinOp::Neq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real) {
                format!("(({ls}) != ({rs}))")
            } else {
                format!("!Objects.equals({ls}, {rs})")
            }
        }
        BinOp::Implies => format!("(!({ls}) || ({rs}))"),
        BinOp::Explies => format!("(({ls}) || !({rs}))"),
        BinOp::And => format!("(({ls}) && ({rs}))"),
        BinOp::Or => format!("(({ls}) || ({rs}))"),
        BinOp::Lt => {
            if is_bigint {
                format!("({ls}.compareTo({rs}) < 0)")
            } else {
                format!("(({ls}) < ({rs}))")
            }
        }
        BinOp::Le => {
            if is_bigint {
                format!("({ls}.compareTo({rs}) <= 0)")
            } else {
                format!("(({ls}) <= ({rs}))")
            }
        }
        BinOp::Gt => {
            if is_bigint {
                format!("({ls}.compareTo({rs}) > 0)")
            } else {
                format!("(({ls}) > ({rs}))")
            }
        }
        BinOp::Ge => {
            if is_bigint {
                format!("({ls}.compareTo({rs}) >= 0)")
            } else {
                format!("(({ls}) >= ({rs}))")
            }
        }
        BinOp::Add => {
            if is_bigint {
                format!("({ls}).add({rs})")
            } else {
                format!("(({ls}) + ({rs}))")
            }
        }
        BinOp::Sub => {
            if is_bigint {
                format!("({ls}).subtract({rs})")
            } else {
                format!("(({ls}) - ({rs}))")
            }
        }
        BinOp::Mul => {
            if is_bigint {
                format!("({ls}).multiply({rs})")
            } else {
                format!("(({ls}) * ({rs}))")
            }
        }
        BinOp::Div => {
            if is_bigint {
                format!("_dafnyDiv({ls}, {rs})")
            } else {
                format!("(({ls}) / ({rs}))")
            }
        }
        BinOp::Mod => format!("_dafnyMod({ls}, {rs})"),
        _ => "false".to_owned(),
    }
}
