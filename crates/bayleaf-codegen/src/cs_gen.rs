use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_syntax::{BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CS_RESERVED, CodeWriter, CodegenCtx, LoopFrame, NamingConfig, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{CompiledProgram, escape_char_lit, escape_string_lit, sanitize_ident};

const CS_CFG: NamingConfig = NamingConfig {
    reserved: CS_RESERVED,
    main_name: "DafnyMain",
    indent_unit: "    ",
    fn_prefix: "DafnyFn_",
    method_prefix: "DafnyMethod_",
    const_prefix: "DafnyConst_",
    top_level_static_members: false,
    top_level_datatype_members: false,
};

struct CsGen<'a> {
    ctx: CodegenCtx<'a>,
}

const CS_HELPERS: &str = r#"
    public sealed record DafnyTuple(params object?[] Elems) {
        public bool Equals(DafnyTuple? other) {
            if (other is null || Elems.Length != other.Elems.Length) return false;
            for (int i = 0; i < Elems.Length; i++) {
                if (!DafnyEq(Elems[i], other.Elems[i])) return false;
            }
            return true;
        }
        public override int GetHashCode() => Elems.Length;
        public override string ToString() {
            var parts = new string[Elems.Length];
            for (int i = 0; i < Elems.Length; i++) parts[i] = DafnyStr(Elems[i]);
            return "(" + string.Join(", ", parts) + ")";
        }
    }
    static bool DafnyEq(object? a, object? b) {
        if (ReferenceEquals(a, b)) return true;
        if (a is null || b is null) return false;
        if (a.GetType().IsArray || b.GetType().IsArray) return ReferenceEquals(a, b);
        if (a is System.Collections.IList la && b is System.Collections.IList lb) {
            if (la.Count != lb.Count) return false;
            for (int i = 0; i < la.Count; i++) {
                if (!DafnyEq(la[i], lb[i])) return false;
            }
            return true;
        }
        if (a is System.Collections.IDictionary da && b is System.Collections.IDictionary db) {
            if (da.Count != db.Count) return false;
            foreach (System.Collections.DictionaryEntry e in da) {
                if (!db.Contains(e.Key) || !DafnyEq(e.Value, db[e.Key])) return false;
            }
            return true;
        }
        if (a.GetType().IsGenericType && a.GetType() == b.GetType()
            && a.GetType().GetGenericTypeDefinition() == typeof(HashSet<>)) {
            return Equals(a.GetType().GetMethod("SetEquals")?.Invoke(a, new object[] { b }), true);
        }
        return a.Equals(b);
    }
    static string DafnyStr(object? v) {
        if (v is null) return "null";
        if (v is bool b) return b ? "true" : "false";
        if (v is string s) return s;
        if (v is System.Collections.IList list && !v.GetType().IsArray) {
            var parts = new List<string>(list.Count);
            foreach (var item in list) parts.Add(DafnyStr(item));
            return "[" + string.Join(", ", parts) + "]";
        }
        if (v is System.Collections.IDictionary dict) {
            var parts = new List<string>(dict.Count);
            foreach (System.Collections.DictionaryEntry e in dict) parts.Add(DafnyStr(e.Key) + " := " + DafnyStr(e.Value));
            return "map[" + string.Join(", ", parts) + "]";
        }
        return v.ToString() ?? "";
    }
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
    static List<T> DafnySeqConcat<T>(List<T> a, List<T> b) {
        var res = new List<T>(a.Count + b.Count);
        res.AddRange(a);
        res.AddRange(b);
        return res;
    }
    static List<T> DafnySeqSlice<T>(IList<T> a, BigInteger s, BigInteger e) {
        int lo = Math.Max(0, Math.Min(a.Count, (int)s));
        int hi = Math.Max(lo, Math.Min(a.Count, (int)e));
        var res = new List<T>(hi - lo);
        for (int i = lo; i < hi; i++) res.Add(a[i]);
        return res;
    }
    static List<T> DafnySeqUpdate<T>(List<T> a, BigInteger i, T val) {
        var res = new List<T>(a);
        res[(int)i] = val;
        return res;
    }
    static string DafnySeqUpdate(string a, BigInteger i, char val) {
        int idx = (int)i;
        return a.Substring(0, idx) + val + a.Substring(idx + 1);
    }
    static bool DafnySeqPrefix<T>(List<T> a, List<T> b, bool strict) {
        if (strict ? a.Count >= b.Count : a.Count > b.Count) return false;
        for (int i = 0; i < a.Count; i++) {
            if (!DafnyEq(a[i], b[i])) return false;
        }
        return true;
    }
    static bool DafnySeqPrefix(string a, string b, bool strict) {
        if (strict ? a.Length >= b.Length : a.Length > b.Length) return false;
        return b.StartsWith(a, StringComparison.Ordinal);
    }
    static HashSet<T> DafnySetUnion<T>(HashSet<T> a, HashSet<T> b) { var s = new HashSet<T>(a); s.UnionWith(b); return s; }
    static HashSet<T> DafnySetInter<T>(HashSet<T> a, HashSet<T> b) { var s = new HashSet<T>(a); s.IntersectWith(b); return s; }
    static HashSet<T> DafnySetDiff<T>(HashSet<T> a, HashSet<T> b) { var s = new HashSet<T>(a); s.ExceptWith(b); return s; }
    static Dictionary<K, V> DafnyMapUnion<K, V>(Dictionary<K, V> a, Dictionary<K, V> b) where K : notnull {
        var d = new Dictionary<K, V>(a);
        foreach (var kv in b) d[kv.Key] = kv.Value;
        return d;
    }
    static Dictionary<K, V> DafnyMapDiff<K, V>(Dictionary<K, V> a, HashSet<K> ks) where K : notnull {
        var d = new Dictionary<K, V>(a);
        foreach (var k in ks) d.Remove(k);
        return d;
    }
    static Dictionary<K, V> DafnyMapUpdate<K, V>(Dictionary<K, V> a, K k, V v) where K : notnull {
        var d = new Dictionary<K, V>(a);
        d[k] = v;
        return d;
    }
"#;

/// Emit a complete self-contained C# file targeting .NET 8+.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_cs(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = CsGen {
        ctx: CodegenCtx::new(cp, CS_CFG),
    };
    g.ctx.line("using System;");
    g.ctx.line("using System.Collections.Generic;");
    g.ctx.line("using System.Numerics;");
    g.ctx.blank();
    g.ctx.line("public static class DafnyProgram {");
    g.ctx.indent();
    g.ctx.writer.push_str(CS_HELPERS);

    for dt in &cp.program.datatypes {
        if !dt.is_codatatype {
            emit_datatype(&mut g, dt)?;
        }
    }
    for cls in &cp.program.classes {
        emit_class(&mut g, cls)?;
    }
    for c in &cp.program.consts {
        if g.ctx.is_const_emitted(c) {
            emit_const(&mut g, c)?;
        }
    }
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && g.ctx.is_fn_emitted(f) {
            emit_function(&mut g, f, false)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method(&mut g, m, false)?;
        }
    }

    emit_cs_main(&mut g, opts);
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(g.ctx.writer.finish())
}

fn emit_cs_main(g: &mut CsGen<'_>, opts: &CodegenOptions) {
    g.ctx.line("public static int Main(string[] args) {");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("int passed = 0, failed = 0;");
        for tm in g.ctx.cp.test_methods.clone() {
            let mname = g.ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            g.ctx.line("try {");
            g.ctx.indent();
            g.ctx.line(&format!("{mname}();"));
            g.ctx
                .line(&format!("Console.WriteLine(\"PASS {label}\"); passed++;"));
            g.ctx.dedent();
            g.ctx.line("} catch (Exception ex) {");
            g.ctx.indent();
            g.ctx.line(&format!(
                "Console.WriteLine(\"FAIL {label}: \" + ex.Message); failed++;"
            ));
            g.ctx.dedent();
            g.ctx.line("}");
        }
        g.ctx
            .line("Console.WriteLine($\"Test summary: {passed} passed, {failed} failed\");");
        g.ctx.line("return failed > 0 ? 1 : 0;");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        g.ctx.line(&format!("{}();", g.ctx.method_name(main_m.id)));
        g.ctx.line("return 0;");
    } else {
        g.ctx.line("return 0;");
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype(g: &mut CsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    g.ctx.line(&format!("public interface {dt_name} {{"));
    g.ctx.indent();
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true)?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    for ctor in &dt.ctors {
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
        let raw_cname = escape_string_lit(&ctor.name, false);
        let fields: Vec<(String, String)> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| {
                (
                    cs_ty(g.ctx.cp, &g.ctx, &p.ty),
                    sanitize_ident(&p.name, CS_RESERVED),
                )
            })
            .collect();
        let params: Vec<String> = fields.iter().map(|(t, n)| format!("{t} {n}")).collect();
        if fields.is_empty() {
            g.ctx.line(&format!(
                "public sealed record {cname}() : {dt_name} {{ public override string ToString() => \"{raw_cname}\"; }}"
            ));
        } else {
            let eq_checks: Vec<String> = fields
                .iter()
                .map(|(_, n)| format!("DafnyEq({n}, other.{n})"))
                .collect();
            let str_parts: Vec<String> = fields
                .iter()
                .map(|(_, n)| format!("DafnyStr({n})"))
                .collect();
            g.ctx.line(&format!(
                "public sealed record {cname}({}) : {dt_name} {{",
                params.join(", ")
            ));
            g.ctx.indent();
            g.ctx.line(&format!(
                "public bool Equals({cname}? other) => other is not null && {};",
                eq_checks.join(" && ")
            ));
            g.ctx.line("public override int GetHashCode() => 0;");
            g.ctx.line(&format!(
                "public override string ToString() => \"{raw_cname}(\" + {} + \")\";",
                str_parts.join(" + \", \" + ")
            ));
            g.ctx.dedent();
            g.ctx.line("}");
        }
    }
    Ok(())
}

fn emit_class(g: &mut CsGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    g.ctx.line(&format!("public class {cname} {{"));
    g.ctx.indent();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, CS_RESERVED);
            let fty = cs_ty(g.ctx.cp, &g.ctx, &fld.ty);
            let fdef = cs_default(g.ctx.cp, &g.ctx, &fld.ty);
            g.ctx.line(&format!("public {fty} {fname} = {fdef};"));
        }
    }
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true)?;
        }
    }
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_const(g: &mut CsGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let name = g.ctx.const_name(c.id);
    let ty = cs_ty(g.ctx.cp, &g.ctx, &c.ty);
    let val = cs_expr(g, init)?;
    g.ctx
        .line(&format!("public static readonly {ty} {name} = {val};"));
    Ok(())
}

fn emit_function(g: &mut CsGen<'_>, f: &FunctionHir, in_type: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let rty = cs_ty(g.ctx.cp, &g.ctx, &f.return_ty);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", cs_ty(g.ctx.cp, &g.ctx, &p.ty), g.ctx.local_name(p)))
        .collect();
    let st = if !in_type || f.is_static {
        "static "
    } else {
        ""
    };
    g.ctx.line(&format!(
        "public {st}{rty} {fname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rn = g.ctx.local_name(rv);
            let def = cs_default(g.ctx.cp, &g.ctx, &rv.ty);
            g.ctx.line(&format!("{rty} {rn} = {def};"));
        }
        for s in stmts {
            emit_stmt(g, s, &rets, None)?;
        }
        if let Some(rv) = &f.return_var {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn};"));
        }
    } else if let Some(body) = &f.body {
        let bs = cs_expr(g, body)?;
        g.ctx.line(&format!("return {bs};"));
    } else {
        g.ctx.line(&format!(
            "return {};",
            cs_default(g.ctx.cp, &g.ctx, &f.return_ty)
        ));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_method(g: &mut CsGen<'_>, m: &MethodHir, in_type: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| format!("{} {}", cs_ty(g.ctx.cp, &g.ctx, &p.ty), g.ctx.local_name(p)))
        .collect();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let rty = if rets.is_empty() {
        "void".to_owned()
    } else if rets.len() == 1 {
        cs_ty(g.ctx.cp, &g.ctx, &rets[0].ty)
    } else {
        let rs: Vec<String> = rets
            .iter()
            .map(|r| cs_ty(g.ctx.cp, &g.ctx, &r.ty))
            .collect();
        format!("({})", rs.join(", "))
    };
    let st = if !in_type || m.is_static {
        "static "
    } else {
        ""
    };
    g.ctx.line(&format!(
        "public {st}{rty} {mname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    for r in &rets {
        let rn = g.ctx.local_name(r);
        g.ctx.line(&format!(
            "{} {rn} = {};",
            cs_ty(g.ctx.cp, &g.ctx, &r.ty),
            cs_default(g.ctx.cp, &g.ctx, &r.ty)
        ));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(g, s, &m.returns, None)?;
        }
    }
    if rets.len() == 1 {
        let rn = g.ctx.local_name(rets[0]);
        g.ctx.line(&format!("return {rn};"));
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return ({});", rs.join(", ")));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_stmt(
    g: &mut CsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) {
        return Ok(());
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns, dafny_label),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs),
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => emit_method_call(g, *method, receiver.as_ref(), args, outs),
        TypedStmtKind::ExprStmt(e) => {
            let es = cs_expr(g, e)?;
            g.ctx.line(&format!("{es};"));
            Ok(())
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => emit_if_stmt(
            g,
            cond.as_ref(),
            then_branch,
            else_branch.as_deref(),
            all_returns,
        ),
        TypedStmtKind::IfCase { cases } => emit_if_case_stmt(g, cases, all_returns),
        TypedStmtKind::While { cond, body, .. } => {
            emit_while_stmt(g, cond.as_ref(), body.as_deref(), all_returns, dafny_label)
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let spec = ForLoopSpec {
                var,
                start,
                dir: *dir,
                end: end.as_ref(),
                body: body.as_deref(),
                dafny_label,
            };
            emit_for_stmt(g, &spec, all_returns)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            emit_match_stmt(g, scrutinee, cases, all_returns)
        }
        _ => emit_stmt_tail(g, stmt, all_returns),
    }
}

fn emit_stmt_tail(
    g: &mut CsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = cs_expr(g, expr)?;
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => cs_expr(g, m)?,
            };
            g.ctx.line(&format!("DafnyExpect({es}, {ms});"));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            if label.is_none() && *count <= 1 {
                g.ctx.line("break;");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_break_target(label.as_deref(), *count) {
                let lbl = frame.break_label.clone();
                g.ctx.line(&format!("goto {lbl};"));
                Ok(())
            } else {
                Err("unresolved `break` target in C# codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if label.is_none() && *count <= 1 {
                g.ctx.line("continue;");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref(), *count) {
                let lbl = frame.continue_label.clone();
                g.ctx.line(&format!("goto {lbl};"));
                Ok(())
            } else {
                Err("unresolved `continue` target in C# codegen".to_owned())
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            g.ctx.line(&format!("DafnyPrint({});", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in C# codegen"
                .to_owned(),
        ),
        _ => Ok(()),
    }
}

fn emit_block_stmt(
    g: &mut CsGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        let brk = g.ctx.fresh_tmp("_brk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(lbl),
            break_label: brk.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
        });
        g.ctx.line("{");
        g.ctx.indent();
        for s in stmts {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("{brk}: ;"));
        g.ctx.loop_stack.pop();
    } else {
        g.ctx.line("{");
        g.ctx.indent();
        for s in stmts {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_if_stmt(
    g: &mut CsGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => cs_expr(g, c)?,
    };
    g.ctx.line(&format!("if ({cs}) {{"));
    g.ctx.indent();
    for s in then_branch {
        emit_stmt(g, s, all_returns, None)?;
    }
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_stmt(g, el, all_returns, None)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut CsGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "} else if" };
        let gs = cs_expr(g, guard)?;
        g.ctx.line(&format!("{kw} ({gs}) {{"));
        g.ctx.indent();
        for s in body {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut CsGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => cs_expr(g, c)?,
    };
    let brk = g.ctx.fresh_tmp("_brk");
    let step_lbl = g.ctx.fresh_tmp("_cont");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: brk.clone(),
        continue_label: step_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("while ({cs}) {{"));
    g.ctx.indent();
    if let Some(b) = body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.line(&format!("{step_lbl}: ;"));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line(&format!("{brk}: ;"));
    g.ctx.loop_stack.pop();
    Ok(())
}

struct ForLoopSpec<'a> {
    var: &'a VarDeclHir,
    start: &'a TypedExpr,
    dir: ForDir,
    end: Option<&'a TypedExpr>,
    body: Option<&'a [TypedStmt]>,
    dafny_label: Option<String>,
}

fn emit_for_stmt(
    g: &mut CsGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in C# codegen".to_owned(),
        );
    };
    let vn = g.ctx.local_name(spec.var);
    let ss = cs_expr(g, spec.start)?;
    let es = cs_expr(g, end_e)?;
    let lim = g.ctx.fresh_tmp("_end");
    let brk = g.ctx.fresh_tmp("_brk");
    let cont = g.ctx.fresh_tmp("_cont");
    g.ctx.line(&format!("BigInteger {vn} = {ss};"));
    g.ctx.line(&format!("BigInteger {lim} = {es};"));
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: brk.clone(),
        continue_label: cont.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    if spec.dir == ForDir::To {
        g.ctx.line(&format!("for (; {vn} < {lim}; {vn}++) {{"));
        g.ctx.indent();
    } else {
        g.ctx.line(&format!("for (; {vn} > {lim}; ) {{"));
        g.ctx.indent();
        g.ctx.line(&format!("{vn}--;"));
    }
    if let Some(b) = spec.body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.line(&format!("{cont}: ;"));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line(&format!("{brk}: ;"));
    g.ctx.loop_stack.pop();
    Ok(())
}

fn emit_var_decl(
    g: &mut CsGen<'_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
) -> Result<(), String> {
    let exec: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
    if exec.is_empty() {
        return Ok(());
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    let vn = g.ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => cs_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => cs_default(g.ctx.cp, &g.ctx, &v.ty),
                    };
                    g.ctx
                        .line(&format!("{} {vn} = {rs};", cs_ty(g.ctx.cp, &g.ctx, &v.ty)));
                }
            } else {
                for v in exec {
                    let vn = g.ctx.local_name(v);
                    g.ctx.line(&format!(
                        "{} {vn} = {};",
                        cs_ty(g.ctx.cp, &g.ctx, &v.ty),
                        cs_default(g.ctx.cp, &g.ctx, &v.ty)
                    ));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in C# codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec {
                let vn = g.ctx.local_name(v);
                g.ctx.line(&format!(
                    "{} {vn} = {};",
                    cs_ty(g.ctx.cp, &g.ctx, &v.ty),
                    cs_default(g.ctx.cp, &g.ctx, &v.ty)
                ));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut CsGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut tmps = Vec::with_capacity(rhs.len());
    for (i, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp(&format!("_rhs_{i}"));
        let lhs_ty = lhs
            .get(i)
            .map_or_else(|| "object".to_owned(), |l| cs_ty(g.ctx.cp, &g.ctx, l.ty()));
        let rs = match r {
            TypedAssignRhs::Expr(e) => cs_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs.get(i).map_or_else(
                || "null!".to_owned(),
                |l| cs_default(g.ctx.cp, &g.ctx, l.ty()),
            ),
        };
        g.ctx.line(&format!("{lhs_ty} {tmp} = {rs};"));
        tmps.push(tmp);
    }
    for (l, t) in lhs.iter().zip(tmps.iter()) {
        emit_single_lhs_assign(g, l, t)?;
    }
    Ok(())
}

fn emit_method_call(
    g: &mut CsGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let cargs: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| cs_expr(g, a))
        .collect::<Result<_, _>>()?;
    let call = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        format!("{}.{mname}({})", cs_expr(g, recv)?, cargs.join(", "))
    } else if let Some(oid) = m_hir.and_then(|m| m.enclosing_datatype) {
        format!("{}.{mname}({})", g.ctx.ty_name(oid), cargs.join(", "))
    } else {
        format!("{mname}({})", cargs.join(", "))
    };

    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    if exec_outs.is_empty() {
        g.ctx.line(&format!("{call};"));
    } else if exec_outs.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("var {tmp} = {call};"));
        emit_single_lhs_assign(g, exec_outs[0], &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("var {tmp} = {call};"));
        for (i, l) in exec_outs.iter().enumerate() {
            emit_single_lhs_assign(g, l, &format!("{tmp}.Item{}", i + 1))?;
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut CsGen<'_>,
    values: &[TypedExpr],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    if values.is_empty() {
        let exec_rets: Vec<String> = all_returns
            .iter()
            .filter(|r| !r.is_ghost)
            .map(|r| g.ctx.local_name(r))
            .collect();
        if exec_rets.is_empty() {
            g.ctx.line("return;");
        } else if exec_rets.len() == 1 {
            g.ctx.line(&format!("return {};", exec_rets[0]));
        } else {
            g.ctx.line(&format!("return ({});", exec_rets.join(", ")));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let vs = cs_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {vs};"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| cs_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx.line(&format!("return ({});", vs.join(", ")));
    }
    Ok(())
}

fn emit_single_lhs_assign(
    g: &mut CsGen<'_>,
    lhs: &TypedAssignLhs,
    val: &str,
) -> Result<(), String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            g.ctx
                .line(&format!("{} = {val};", g.ctx.lookup_local(*id, name)));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = cs_expr(g, receiver)?;
            let fn_s = sanitize_ident(field, CS_RESERVED);
            g.ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = cs_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => format!("(int)({})", cs_expr(g, i)?),
            };
            g.ctx.line(&format!("{rs}[{i0}] = {val};"));
        }
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut CsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = cs_expr(g, scrutinee)?;
    let st_ty = cs_ty(g.ctx.cp, &g.ctx, &scrutinee.ty);
    g.ctx.line(&format!("{st_ty} {sc_tmp} = {sc};"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut bindings = Vec::new();
        let cond = cs_pattern_cond(g, &sc_tmp, &c.pattern, &mut bindings)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} ({cond}) {{"));
        g.ctx.indent();
        for (name, val_expr, vty) in bindings {
            g.ctx.line(&format!("{vty} {name} = {val_expr};"));
        }
        for s in &c.body {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn cs_pattern_cond(
    g: &mut CsGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("true".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                let vty = cs_ty(g.ctx.cp, &g.ctx, &v.ty);
                bindings.push((g.ctx.local_name(v), scrut.to_owned(), vty));
            }
            Ok("true".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = cs_expr(g, e)?;
            Ok(format!("DafnyEq({scrut}, {ls})"))
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in C# pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in C# pattern".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
            let mut conds = vec![format!("({scrut} is {cname})")];
            for (f, subpat) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, CS_RESERVED);
                let access = format!("(({cname}) {scrut}).{fname}");
                conds.push(cs_pattern_cond(g, &access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut conds = vec![format!("({scrut} is DafnyTuple)")];
            for (i, sub) in elems.iter().enumerate() {
                let elem_ty = pattern_ty(sub);
                let cty = cs_ty(g.ctx.cp, &g.ctx, elem_ty);
                let access = format!("(({cty}) ({scrut}).Elems[{i}]!)");
                conds.push(cs_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = cs_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = cs_pattern_cond(g, scrut, right, &mut rb)?;
            let lb_pairs: Vec<(String, String)> =
                lb.iter().map(|(n, e, _)| (n.clone(), e.clone())).collect();
            let rb_pairs: Vec<(String, String)> =
                rb.iter().map(|(n, e, _)| (n.clone(), e.clone())).collect();
            let rb_tys: HashMap<&str, &str> = rb
                .iter()
                .map(|(n, _, t)| (n.as_str(), t.as_str()))
                .collect();
            let merged = merge_or_bindings(&lc, &lb_pairs, &rb_pairs, |cond, l_e, r_e| {
                format!("(({cond}) ? ({l_e}) : ({r_e}))")
            });
            for (name, expr) in merged {
                let vty = rb_tys.get(name.as_str()).copied().unwrap_or("object");
                bindings.push((name, expr, vty.to_owned()));
            }
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

fn pattern_ty(pat: &TypedPattern) -> &Ty {
    match pat {
        TypedPattern::Wildcard(t, _)
        | TypedPattern::Ctor { ty: t, .. }
        | TypedPattern::Tuple { ty: t, .. }
        | TypedPattern::Or { ty: t, .. } => t,
        TypedPattern::Var(v) => &v.ty,
        TypedPattern::Lit(e) => &e.ty,
    }
}

fn cs_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger".to_owned(),
        Ty::Real => "double".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "string".to_owned()
            } else {
                format!("List<{}>", cs_ty(cp, ctx, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("HashSet<{}>", cs_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!("Dictionary<{}, {}>", cs_ty(cp, ctx, k), cs_ty(cp, ctx, v))
        }
        Ty::Tuple(_) => "DafnyTuple".to_owned(),
        Ty::Datatype { id, .. } | Ty::Class { id, .. } => ctx.ty_name(*id),
        Ty::Array { elem, .. } => format!("{}[]", cs_ty(cp, ctx, elem)),
        Ty::Arrow { params, ret, .. } => {
            let mut ps: Vec<String> = params.iter().map(|p| cs_ty(cp, ctx, p)).collect();
            ps.push(cs_ty(cp, ctx, ret));
            format!("Func<{}>", ps.join(", "))
        }
        _ => "object".to_owned(),
    }
}

fn cs_default(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger.Zero".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'\\0'".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                format!("new List<{}>()", cs_ty(cp, ctx, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("new HashSet<{}>()", cs_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!(
                "new Dictionary<{}, {}>()",
                cs_ty(cp, ctx, k),
                cs_ty(cp, ctx, v)
            )
        }
        Ty::Tuple(_) => "new DafnyTuple()".to_owned(),
        _ => format!("({}) null!", cs_ty(cp, ctx, ty)),
    }
}

fn cs_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("BigInteger.Parse(\"{s}\")")),
        TypedExprKind::RealLit(s) => Ok(s.clone()),
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_char_lit(s, false))),
        TypedExprKind::StringLit(s, _) => Ok(format!("\"{}\"", escape_string_lit(s, false))),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, _) => Ok(g.ctx.const_name(*id)),
        TypedExprKind::This => Ok("this".to_owned()),
        TypedExprKind::Null => Ok("null!".to_owned()),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("new DafnyTuple({})", es.join(", ")))
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            let r_s = cs_expr(g, receiver)?;
            let ety = cs_ty(g.ctx.cp, &g.ctx, &expr.ty);
            Ok(format!("(({ety}) ({r_s}).Elems[{index}]!)"))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MapDisplay { .. } => cs_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => {
            let ins = cs_expr(g, inner)?;
            if inner.ty.is_string() || matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::Array { .. }) {
                Ok(format!("new BigInteger(({ins}).Length)"))
            } else {
                Ok(format!("new BigInteger(({ins}).Count)"))
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = cs_expr(g, inner)?;
            match op {
                UnOp::Not => Ok(format!("!({s})")),
                UnOp::Neg => Ok(format!("-({s})")),
                UnOp::BitNot => Ok(format!("~({s})")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = cs_expr(g, left)?;
            let rs = cs_expr(g, right)?;
            cs_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => cs_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => cs_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => cs_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => cs_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => cs_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => cs_control_expr(g, expr),
        TypedExprKind::MultiSetDisplay(_) | TypedExprKind::MultiSetFrom(_) => {
            Err("multiset is not supported in C# codegen".to_owned())
        }
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable C# codegen".to_owned())
        }
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable C# codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in C# codegen".to_owned())
        }
        TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {
            Err("ghost or invalid expression encountered in executable C# codegen".to_owned())
        }
    }
}

fn cs_collection_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            if expr.ty.is_string() {
                if es.is_empty() {
                    Ok("\"\"".to_owned())
                } else {
                    Ok(format!("new string(new char[]{{ {} }})", es.join(", ")))
                }
            } else {
                let ety = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Seq(inner) => cs_ty(g.ctx.cp, &g.ctx, inner),
                    _ => "object".to_owned(),
                };
                Ok(format!("new List<{ety}> {{ {} }}", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = cs_expr(g, len)?;
            let is = cs_expr(g, init)?;
            let ety = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Seq(inner) => cs_ty(g.ctx.cp, &g.ctx, inner),
                _ => "object".to_owned(),
            };
            let n_v = g.ctx.fresh_tmp("_n");
            let r_v = g.ctx.fresh_tmp("_s");
            let i_v = g.ctx.fresh_tmp("_i");
            let f_v = g.ctx.fresh_tmp("_f");
            Ok(format!(
                "((Func<List<{ety}>>)(() => {{ int {n_v} = (int)({ls}); var {r_v} = new List<{ety}>({n_v}); var {f_v} = {is}; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {r_v}.Add({f_v}(new BigInteger({i_v}))); return {r_v}; }}))()"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in C# codegen".to_owned());
            }
            let ety = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Set(inner) | Ty::ISet(inner) => cs_ty(g.ctx.cp, &g.ctx, inner),
                _ => "object".to_owned(),
            };
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("new HashSet<{ety}> {{ {} }}", es.join(", ")))
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in C# codegen".to_owned());
            }
            let (kt, vt) = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Map(k, v) | Ty::IMap(k, v) => {
                    (cs_ty(g.ctx.cp, &g.ctx, k), cs_ty(g.ctx.cp, &g.ctx, v))
                }
                _ => ("object".to_owned(), "object".to_owned()),
            };
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("[{}] = {}", cs_expr(g, k)?, cs_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!(
                "new Dictionary<{kt}, {vt}> {{ {} }}",
                es.join(", ")
            ))
        }
        _ => Err("internal error in cs_collection_expr".to_owned()),
    }
}

fn cs_chained_rel(
    g: &mut CsGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = cs_expr(g, first)?;
        let rs = cs_expr(g, &ops[0].1)?;
        return cs_binary_parts(g.ctx.cp, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut binds = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_ty = cs_ty(g.ctx.cp, &g.ctx, &first.ty);
    let first_s = cs_expr(g, first)?;
    binds.push(format!("{first_ty} {first_tmp} = {first_s};"));
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rty = cs_ty(g.ctx.cp, &g.ctx, &rhs.ty);
            let rs = cs_expr(g, rhs)?;
            binds.push(format!("{rty} {tmp} = {rs};"));
            checks.push(format!(
                "({})",
                cs_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = cs_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                cs_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!(
        "((Func<bool>)(() => {{ {} return {}; }}))()",
        binds.join(" "),
        checks.join(" && ")
    ))
}

fn cs_cast_expr(g: &mut CsGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = cs_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("new BigInteger((int)({ins}))")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!("(char)(int)({ins})")),
        (_, Ty::Real) => Ok(format!("(double)({ins})")),
        (Ty::Real, Ty::Int | Ty::Nat) => Ok(format!("new BigInteger(Math.Floor({ins}))")),
        _ => Ok(ins),
    }
}

fn cs_datatype_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in C# constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in C# datatype".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(_, a)| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("new {cname}({})", cargs.join(", ")))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in C# discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in C# discriminator".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
            Ok(format!("({} is {cname})", cs_expr(g, receiver)?))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in C# destructor".to_owned());
            };
            let r_s = cs_expr(g, receiver)?;
            let f_ident = sanitize_ident(field_name, CS_RESERVED);
            let rty = cs_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let v_tmp = g.ctx.fresh_tmp("_dv");
            let mut branches = Vec::new();
            for ctor in &dt.ctors {
                if ctor
                    .params
                    .iter()
                    .any(|p| !p.is_ghost && p.name == *field_name)
                {
                    let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
                    branches.push(format!("if ({v_tmp} is {cname} _c) return _c.{f_ident};"));
                }
            }
            if branches.is_empty() {
                return Err(format!("destructor `{field_name}` has no non-ghost fields"));
            }
            Ok(format!(
                "((Func<{rty}>)(() => {{ var {v_tmp} = {r_s}; {} throw new Exception(\"invalid destructor\"); }}))()",
                branches.join(" ")
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => cs_datatype_update(g, receiver, *datatype, updates),
        _ => Err("internal error in cs_datatype_expr".to_owned()),
    }
}

fn cs_datatype_update(
    g: &mut CsGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    updates: &[(String, TypedExpr)],
) -> Result<String, String> {
    let r_s = cs_expr(g, receiver)?;
    let dt_name = g.ctx.ty_name(datatype);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in C# update".to_owned());
    };
    let mut non_ghost_names = HashSet::new();
    for c in &dt.ctors {
        for p in &c.params {
            if !p.is_ghost {
                non_ghost_names.insert(p.name.as_str());
            }
        }
    }
    let mut upd_map: HashMap<String, String> = HashMap::new();
    for (k, v) in updates {
        if non_ghost_names.contains(k.as_str()) {
            upd_map.insert(sanitize_ident(k, CS_RESERVED), cs_expr(g, v)?);
        }
    }
    if upd_map.is_empty() {
        return Ok(r_s);
    }
    let v_tmp = g.ctx.fresh_tmp("_du");
    let mut branches = Vec::new();
    for ctor in &dt.ctors {
        let fields: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, CS_RESERVED))
            .collect();
        if !upd_map.keys().all(|k| fields.contains(k)) {
            continue;
        }
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, CS_RESERVED));
        let ctor_args: Vec<String> = fields
            .iter()
            .map(|f| upd_map.get(f).cloned().unwrap_or_else(|| format!("_c.{f}")))
            .collect();
        branches.push(format!(
            "if ({v_tmp} is {cname} _c) return new {cname}({});",
            ctor_args.join(", ")
        ));
    }
    if branches.is_empty() {
        return Err("datatype update matches no constructors".to_owned());
    }
    Ok(format!(
        "((Func<{dt_name}>)(() => {{ var {v_tmp} = {r_s}; {} throw new Exception(\"invalid datatype update\"); }}))()",
        branches.join(" ")
    ))
}

fn cs_call_and_heap_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            let fname = g.ctx.fn_name(*func);
            let f_hir = g.ctx.cp.functions.get(func).copied();
            let cargs: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
                .into_iter()
                .map(|a| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                Ok(format!(
                    "{}.{fname}({})",
                    cs_expr(g, recv)?,
                    cargs.join(", ")
                ))
            } else if let Some(oid) = f_hir.and_then(|f| f.enclosing_datatype) {
                Ok(format!(
                    "{}.{fname}({})",
                    g.ctx.ty_name(oid),
                    cargs.join(", ")
                ))
            } else {
                Ok(format!("{fname}({})", cargs.join(", ")))
            }
        }
        TypedExprKind::Apply { callee, args } => {
            let cs = cs_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => Ok(format!(
            "({}).{}",
            cs_expr(g, receiver)?,
            sanitize_ident(field, CS_RESERVED)
        )),
        TypedExprKind::ArrayLength { receiver, .. } => Ok(format!(
            "new BigInteger(({}).Length)",
            cs_expr(g, receiver)?
        )),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => cs_new_object(g, *class_id, *ctor_id, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => cs_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in cs_call_and_heap_expr".to_owned()),
    }
}

fn cs_index_and_member_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = cs_expr(g, receiver)?;
            let i0_raw = indices.first();
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    let k_s = match i0_raw {
                        None => "null!".to_owned(),
                        Some(i) => cs_expr(g, i)?,
                    };
                    Ok(format!("({rs})[{k_s}]"))
                }
                _ => {
                    let i0 = match i0_raw {
                        None => "0".to_owned(),
                        Some(i) => format!("(int)({})", cs_expr(g, i)?),
                    };
                    Ok(format!("({rs})[{i0}]"))
                }
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = cs_expr(g, receiver)?;
            let is = cs_expr(g, index)?;
            let vs = cs_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("DafnyMapUpdate({rs}, {is}, {vs})")),
                _ => Ok(format!("DafnySeqUpdate({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = cs_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "BigInteger.Zero".to_owned(),
                Some(s) => cs_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "new BigInteger(int.MaxValue)".to_owned(),
                Some(e) => cs_expr(g, e)?,
            };
            if receiver.ty.is_string() {
                let s_v = g.ctx.fresh_tmp("_s");
                let lo_v = g.ctx.fresh_tmp("_lo");
                let hi_v = g.ctx.fresh_tmp("_hi");
                Ok(format!(
                    "((Func<string>)(() => {{ var {s_v} = {rs}; int {lo_v} = Math.Max(0, Math.Min({s_v}.Length, (int)({ss}))); int {hi_v} = Math.Max({lo_v}, Math.Min({s_v}.Length, (int)({es}))); return {s_v}.Substring({lo_v}, {hi_v} - {lo_v}); }}))()"
                ))
            } else {
                Ok(format!("DafnySeqSlice({rs}, {ss}, {es})"))
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = cs_expr(g, receiver)?;
            let (kt, vt) = match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(k, v) | Ty::IMap(k, v) => {
                    (cs_ty(g.ctx.cp, &g.ctx, k), cs_ty(g.ctx.cp, &g.ctx, v))
                }
                _ => ("object".to_owned(), "object".to_owned()),
            };
            match member {
                MapMemberKind::Keys => Ok(format!("new HashSet<{kt}>(({rs}).Keys)")),
                MapMemberKind::Values => Ok(format!("new HashSet<{vt}>(({rs}).Values)")),
                MapMemberKind::Items => {
                    let s_v = g.ctx.fresh_tmp("_items");
                    let e_v = g.ctx.fresh_tmp("_e");
                    Ok(format!(
                        "((Func<HashSet<DafnyTuple>>)(() => {{ var {s_v} = new HashSet<DafnyTuple>(); foreach (var {e_v} in {rs}) {s_v}.Add(new DafnyTuple({e_v}.Key, {e_v}.Value)); return {s_v}; }}))()"
                    ))
                }
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!(
            "new BigInteger(Math.Floor({}))",
            cs_expr(g, inner)?
        )),
        _ => Err("internal error in cs_index_and_member_expr".to_owned()),
    }
}

fn cs_new_object(
    g: &mut CsGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("null!".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(format!("new {cname}()"));
        }
        let mname = g.ctx.method_name(ctor);
        let cargs: Vec<String> = exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
            .into_iter()
            .map(|a| cs_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "((Func<{cname}>)(() => {{ var {obj} = new {cname}(); {obj}.{mname}({}); return {obj}; }}))()",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("new {cname}()"))
    }
}

fn cs_new_array(
    g: &mut CsGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    let ety = cs_ty(g.ctx.cp, &g.ctx, elem_ty);
    let d0 = match dims.first() {
        None => "BigInteger.Zero".to_owned(),
        Some(d) => cs_expr(g, d)?,
    };
    let n_v = g.ctx.fresh_tmp("_n");
    let a_v = g.ctx.fresh_tmp("_a");
    let idx_v = g.ctx.fresh_tmp("_idx");
    if let Some(init_e) = init
        && let TypedExprKind::Lambda { params, body, .. } = &init_e.kind
    {
        let p0 = if let Some(p) = params.first() {
            g.ctx.local_name(p)
        } else {
            g.ctx.fresh_tmp("_unused")
        };
        let body_s = cs_expr(g, body)?;
        Ok(format!(
            "((Func<{ety}[]>)(() => {{ int {n_v} = (int)({d0}); var {a_v} = new {ety}[{n_v}]; for (int {idx_v} = 0; {idx_v} < {n_v}; {idx_v}++) {{ BigInteger {p0} = new BigInteger({idx_v}); {a_v}[{idx_v}] = {body_s}; }} return {a_v}; }}))()"
        ))
    } else if let Some(init_e) = init {
        let f_s = cs_expr(g, init_e)?;
        let f_v = g.ctx.fresh_tmp("_f");
        Ok(format!(
            "((Func<{ety}[]>)(() => {{ int {n_v} = (int)({d0}); var {a_v} = new {ety}[{n_v}]; var {f_v} = {f_s}; for (int {idx_v} = 0; {idx_v} < {n_v}; {idx_v}++) {{ {a_v}[{idx_v}] = {f_v}(new BigInteger({idx_v})); }} return {a_v}; }}))()"
        ))
    } else {
        Ok(format!("new {ety}[(int)({d0})]"))
    }
}

fn cs_control_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(({}) ? ({}) : ({}))",
            cs_expr(g, cond)?,
            cs_expr(g, then_branch)?,
            cs_expr(g, else_branch)?
        )),
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return Err(
                    "executable let-such-that (`:|`) expression is not supported in C# codegen"
                        .to_owned(),
                );
            }
            let rty = cs_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let mut decls = String::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vty = cs_ty(g.ctx.cp, &g.ctx, &v.ty);
                let vn = g.ctx.local_name(v);
                let rs = cs_expr(g, r)?;
                let _ = write!(decls, "{vty} {vn} = {rs}; ");
            }
            let bs = cs_expr(g, body)?;
            if decls.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "((Func<{rty}>)(() => {{ {decls}return {bs}; }}))()"
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => cs_match_expr(g, scrutinee, cases, &expr.ty),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| format!("{} {}", cs_ty(g.ctx.cp, &g.ctx, &p.ty), g.ctx.local_name(p)))
                .collect();
            let bs = cs_expr(g, body)?;
            Ok(format!("(({}) => {bs})", ps.join(", ")))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                return cs_expr(g, inner);
            }
            let rty = cs_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
            let res = (|| -> Result<String, String> {
                emit_stmt(g, stmt, &[], None)?;
                cs_expr(g, inner)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!(
                "((Func<{rty}>)(() => {{ {stmt_s} return {inner_s}; }}))()"
            ))
        }
        _ => Err("internal error in cs_control_expr".to_owned()),
    }
}

fn cs_match_expr(
    g: &mut CsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
    result_ty: &Ty,
) -> Result<String, String> {
    let sc = cs_expr(g, scrutinee)?;
    let rty = cs_ty(g.ctx.cp, &g.ctx, result_ty);
    let st_ty = cs_ty(g.ctx.cp, &g.ctx, &scrutinee.ty);
    let sc_var = g.ctx.fresh_tmp("_cm");
    let mut out = format!("((Func<{rty}>)(() => {{ {st_ty} {sc_var} = {sc}; ");
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = cs_pattern_cond(g, &sc_var, &c.pattern, &mut binds)?;
        let kw = if idx == 0 { "if" } else { "else if" };
        let mut decls = String::new();
        for (n, e, vty) in &binds {
            let _ = write!(decls, "{vty} {n} = {e}; ");
        }
        let body_s = cs_expr(g, &c.body)?;
        let _ = write!(out, "{kw} ({cond}) {{ {decls}return {body_s}; }} ");
    }
    out.push_str("throw new Exception(\"non-exhaustive match\"); }))()");
    Ok(out)
}

fn cs_binary_parts(
    cp: &CompiledProgram<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    rty_raw: &Ty,
) -> Result<String, String> {
    let lty = cp.unwrap_ty(lty_raw);
    let rty = cp.unwrap_ty(rty_raw);
    match op {
        BinOp::Equiv | BinOp::Eq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real | Ty::Array { .. }) {
                Ok(format!("(({ls}) == ({rs}))"))
            } else {
                Ok(format!("DafnyEq({ls}, {rs})"))
            }
        }
        BinOp::Neq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real | Ty::Array { .. }) {
                Ok(format!("(({ls}) != ({rs}))"))
            } else {
                Ok(format!("!DafnyEq({ls}, {rs})"))
            }
        }
        BinOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) || !({rs}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Lt => match lty {
            Ty::Seq(_) => Ok(format!("DafnySeqPrefix({ls}, {rs}, true)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(({ls}).Count < ({rs}).Count && ({ls}).IsSubsetOf({rs}))"
            )),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => Ok(format!("DafnySeqPrefix({ls}, {rs}, false)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({ls}).IsSubsetOf({rs})")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(({ls}).Count > ({rs}).Count && ({ls}).IsSupersetOf({rs}))"
            )),
            _ => Ok(format!("(({ls}) > ({rs}))")),
        },
        BinOp::Ge => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({ls}).IsSupersetOf({rs})")),
            _ => Ok(format!("(({ls}) >= ({rs}))")),
        },
        BinOp::Disjoint => Ok(format!("!({ls}).Overlaps({rs})")),
        BinOp::In => match rty {
            t if t.is_string() => Ok(format!("({rs}).Contains({ls})")),
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) => Ok(format!("({rs}).Contains({ls})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("({rs}).ContainsKey({ls})")),
            _ => Err("unsupported `in` right-hand type in C# codegen".to_owned()),
        },
        BinOp::NotIn => match rty {
            t if t.is_string() => Ok(format!("!({rs}).Contains({ls})")),
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) => Ok(format!("!({rs}).Contains({ls})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("!({rs}).ContainsKey({ls})")),
            _ => Err("unsupported `!in` right-hand type in C# codegen".to_owned()),
        },
        BinOp::Add => match lty {
            t if t.is_string() => Ok(format!("(({ls}) + ({rs}))")),
            Ty::Seq(_) => Ok(format!("DafnySeqConcat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("DafnySetUnion({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("DafnyMapUnion({ls}, {rs})")),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("DafnySetDiff({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("DafnyMapDiff({ls}, {rs})")),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("DafnySetInter({ls}, {rs})")),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("DafnyDiv({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("DafnyMod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("(({ls}) << (int)({rs}))")),
        BinOp::ShiftRight => Ok(format!("(({ls}) >> (int)({rs}))")),
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo | BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            Err("unsupported binary operator in executable C# codegen".to_owned())
        }
    }
}
