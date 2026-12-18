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
    CodeWriter, CodegenCtx, JAVA_RESERVED, LoopFrame, NamingConfig, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{CompiledProgram, escape_char_lit, escape_string_lit, sanitize_ident};

const JAVA_CFG: NamingConfig = NamingConfig {
    reserved: JAVA_RESERVED,
    main_name: "dafnyMain",
    indent_unit: "    ",
    fn_prefix: "dafnyFn_",
    method_prefix: "dafnyMethod_",
    const_prefix: "dafnyConst_",
    top_level_static_members: false,
    top_level_datatype_members: false,
};

struct JavaGen<'a> {
    ctx: CodegenCtx<'a>,
}

const JAVA_HELPERS: &str = r#"
    public record DafnyTuple(List<Object> elems) {
        @Override public String toString() {
            StringBuilder sb = new StringBuilder("(");
            for (int i = 0; i < elems.size(); i++) {
                if (i > 0) sb.append(", ");
                sb.append(_dafnyStr(elems.get(i)));
            }
            return sb.append(")").toString();
        }
    }
    public static final class DafnyMultiSet<T> {
        private final LinkedHashMap<T, BigInteger> map;
        public DafnyMultiSet(LinkedHashMap<T, BigInteger> map) { this.map = map; }
        public static <T> DafnyMultiSet<T> fromList(List<T> list) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>();
            for (T x : list) m.merge(x, BigInteger.ONE, BigInteger::add);
            return new DafnyMultiSet<>(m);
        }
        public static <T> DafnyMultiSet<T> fromSet(Set<T> set) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>();
            for (T x : set) m.put(x, BigInteger.ONE);
            return new DafnyMultiSet<>(m);
        }
        public BigInteger count(T k) { return map.getOrDefault(k, BigInteger.ZERO); }
        public boolean contains(T k) { return count(k).signum() > 0; }
        public BigInteger size() {
            BigInteger s = BigInteger.ZERO;
            for (BigInteger v : map.values()) s = s.add(v);
            return s;
        }
        public DafnyMultiSet<T> update(T k, BigInteger n) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>(map);
            if (n.signum() <= 0) m.remove(k); else m.put(k, n);
            return new DafnyMultiSet<>(m);
        }
        public DafnyMultiSet<T> union(DafnyMultiSet<T> o) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>(map);
            for (Map.Entry<T, BigInteger> e : o.map.entrySet()) m.merge(e.getKey(), e.getValue(), BigInteger::add);
            return new DafnyMultiSet<>(m);
        }
        public DafnyMultiSet<T> inter(DafnyMultiSet<T> o) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>();
            for (Map.Entry<T, BigInteger> e : map.entrySet()) {
                BigInteger mn = e.getValue().min(o.count(e.getKey()));
                if (mn.signum() > 0) m.put(e.getKey(), mn);
            }
            return new DafnyMultiSet<>(m);
        }
        public DafnyMultiSet<T> diff(DafnyMultiSet<T> o) {
            LinkedHashMap<T, BigInteger> m = new LinkedHashMap<>();
            for (Map.Entry<T, BigInteger> e : map.entrySet()) {
                BigInteger rem = e.getValue().subtract(o.count(e.getKey()));
                if (rem.signum() > 0) m.put(e.getKey(), rem);
            }
            return new DafnyMultiSet<>(m);
        }
        public boolean isDisjoint(DafnyMultiSet<T> o) {
            for (T k : map.keySet()) if (o.count(k).signum() > 0) return false;
            return true;
        }
        public boolean isSubMultiSet(DafnyMultiSet<T> o) {
            for (Map.Entry<T, BigInteger> e : map.entrySet()) if (e.getValue().compareTo(o.count(e.getKey())) > 0) return false;
            return true;
        }
        @Override public boolean equals(Object o) { return o instanceof DafnyMultiSet<?> other && map.equals(other.map); }
        @Override public int hashCode() { return map.hashCode(); }
        @Override public String toString() {
            StringBuilder sb = new StringBuilder("multiset{");
            boolean first = true;
            for (Map.Entry<T, BigInteger> e : map.entrySet()) {
                for (BigInteger i = BigInteger.ZERO; i.compareTo(e.getValue()) < 0; i = i.add(BigInteger.ONE)) {
                    if (!first) sb.append(", ");
                    first = false;
                    sb.append(_dafnyStr(e.getKey()));
                }
            }
            return sb.append("}").toString();
        }
    }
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
    static <T> List<T> _dafnySeqConcat(List<T> a, List<T> b) {
        ArrayList<T> res = new ArrayList<>(a);
        res.addAll(b);
        return res;
    }
    static <T> List<T> _dafnySeqSlice(List<T> a, BigInteger s, BigInteger e) {
        int lo = Math.max(0, Math.min(a.size(), s.intValue()));
        int hi = Math.max(lo, Math.min(a.size(), e.intValue()));
        return new ArrayList<>(a.subList(lo, hi));
    }
    static <T> List<T> _dafnySeqUpdate(List<T> a, BigInteger i, T val) {
        ArrayList<T> res = new ArrayList<>(a);
        res.set(i.intValue(), val);
        return res;
    }
    static String _dafnySeqUpdate(String a, BigInteger i, char val) {
        int idx = i.intValue();
        return a.substring(0, idx) + val + a.substring(idx + 1);
    }
    static <T> boolean _dafnySeqPrefix(List<T> a, List<T> b, boolean strict) {
        if (strict ? a.size() >= b.size() : a.size() > b.size()) return false;
        return b.subList(0, a.size()).equals(a);
    }
    static boolean _dafnySeqPrefix(String a, String b, boolean strict) {
        if (strict ? a.length() >= b.length() : a.length() > b.length()) return false;
        return b.startsWith(a);
    }
    static <T> Set<T> _dafnySetUnion(Set<T> a, Set<T> b) { LinkedHashSet<T> s = new LinkedHashSet<>(a); s.addAll(b); return s; }
    static <T> Set<T> _dafnySetInter(Set<T> a, Set<T> b) { LinkedHashSet<T> s = new LinkedHashSet<>(a); s.retainAll(b); return s; }
    static <T> Set<T> _dafnySetDiff(Set<T> a, Set<T> b) { LinkedHashSet<T> s = new LinkedHashSet<>(a); s.removeAll(b); return s; }
    static <K, V> Map<K, V> _dafnyMapUnion(Map<K, V> a, Map<K, V> b) { LinkedHashMap<K, V> m = new LinkedHashMap<>(a); m.putAll(b); return m; }
    static <K, V> Map<K, V> _dafnyMapDiff(Map<K, V> a, Set<K> ks) {
        LinkedHashMap<K, V> m = new LinkedHashMap<>(a);
        for (K k : ks) m.remove(k);
        return m;
    }
    static <K, V> Map<K, V> _dafnyMapUpdate(Map<K, V> a, K k, V v) {
        LinkedHashMap<K, V> m = new LinkedHashMap<>(a);
        m.put(k, v);
        return m;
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
    let mut g = JavaGen {
        ctx: CodegenCtx::new(cp, JAVA_CFG),
    };
    g.ctx.line("import java.math.BigInteger;");
    g.ctx.line("import java.util.*;");
    g.ctx.blank();
    g.ctx.line(&format!("public class {public_class_name} {{"));
    g.ctx.indent();
    g.ctx.writer.push_str(JAVA_HELPERS);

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
            emit_function(&mut g, f, false, false)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method(&mut g, m, false, false)?;
        }
    }

    emit_java_main(&mut g, opts);
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(g.ctx.writer.finish())
}

fn emit_java_main(g: &mut JavaGen<'_>, opts: &CodegenOptions) {
    g.ctx.line("public static void main(String[] args) {");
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
                .line(&format!("System.out.println(\"PASS {label}\"); passed++;"));
            g.ctx.dedent();
            g.ctx.line("} catch (Throwable _t) {");
            g.ctx.indent();
            g.ctx.line(&format!(
                "System.out.println(\"FAIL {label}: \" + _t.getMessage()); failed++;"
            ));
            g.ctx.dedent();
            g.ctx.line("}");
        }
        g.ctx.line(
            "System.out.println(\"Test summary: \" + passed + \" passed, \" + failed + \" failed\");",
        );
        g.ctx.line("if (failed > 0) System.exit(1);");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        g.ctx.line(&format!("{}();", g.ctx.method_name(main_m.id)));
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype(g: &mut JavaGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    g.ctx.line(&format!("public interface {dt_name} {{"));
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let fields: Vec<(String, String)> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| {
                (
                    java_ty(g.ctx.cp, &g.ctx, &p.ty),
                    sanitize_ident(&p.name, JAVA_RESERVED),
                )
            })
            .collect();
        let params_s: Vec<String> = fields.iter().map(|(t, n)| format!("{t} {n}")).collect();
        g.ctx.line(&format!(
            "record {cname}({}) implements {dt_name} {{",
            params_s.join(", ")
        ));
        g.ctx.indent();
        if fields.is_empty() {
            g.ctx.line(&format!(
                "@Override public String toString() {{ return \"{raw_cname}\"; }}"
            ));
        } else {
            let parts: Vec<String> = fields
                .iter()
                .map(|(_, n)| format!("_dafnyStr({n})"))
                .collect();
            g.ctx.line(&format!(
                "@Override public String toString() {{ return \"{raw_cname}(\" + {} + \")\"; }}",
                parts.join(" + \", \" + ")
            ));
        }
        g.ctx.dedent();
        g.ctx.line("}");
    }
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true, true)?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true, true)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class(g: &mut JavaGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    g.ctx.line(&format!("public static class {cname} {{"));
    g.ctx.indent();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, JAVA_RESERVED);
            let fty = java_ty(g.ctx.cp, &g.ctx, &fld.ty);
            let fdef = java_default(g.ctx.cp, &g.ctx, &fld.ty);
            g.ctx.line(&format!("public {fty} {fname} = {fdef};"));
        }
    }
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true, false)?;
        }
    }
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true, false)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_const(g: &mut JavaGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let cname = g.ctx.const_name(c.id);
    let cty = java_ty(g.ctx.cp, &g.ctx, &c.ty);
    let val = java_expr(g, init)?;
    g.ctx.line(&format!("static final {cty} {cname} = {val};"));
    Ok(())
}

fn emit_function(
    g: &mut JavaGen<'_>,
    f: &FunctionHir,
    in_type: bool,
    in_interface: bool,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let rty = java_ty(g.ctx.cp, &g.ctx, &f.return_ty);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| {
            format!(
                "{} {}",
                java_ty(g.ctx.cp, &g.ctx, &p.ty),
                g.ctx.local_name(p)
            )
        })
        .collect();
    let mods = if !in_type || f.is_static {
        "public static "
    } else if in_interface {
        "default "
    } else {
        "public "
    };
    g.ctx
        .line(&format!("{mods}{rty} {fname}({}) {{", params.join(", ")));
    g.ctx.indent();
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rn = g.ctx.local_name(rv);
            let def = java_default(g.ctx.cp, &g.ctx, &rv.ty);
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
        let b = java_expr(g, body)?;
        g.ctx.line(&format!("return {b};"));
    } else {
        let def = java_default(g.ctx.cp, &g.ctx, &f.return_ty);
        g.ctx.line(&format!("return {def};"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_method(
    g: &mut JavaGen<'_>,
    m: &MethodHir,
    in_type: bool,
    in_interface: bool,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| {
            format!(
                "{} {}",
                java_ty(g.ctx.cp, &g.ctx, &p.ty),
                g.ctx.local_name(p)
            )
        })
        .collect();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_ty = if rets.is_empty() {
        "void".to_owned()
    } else if rets.len() == 1 {
        java_ty(g.ctx.cp, &g.ctx, &rets[0].ty)
    } else {
        "Object[]".to_owned()
    };
    let mods = if !in_type || m.is_static {
        "public static "
    } else if in_interface {
        "default "
    } else {
        "public "
    };
    g.ctx
        .line(&format!("{mods}{ret_ty} {mname}({}) {{", params.join(", ")));
    g.ctx.indent();
    for r in &rets {
        let rn = g.ctx.local_name(r);
        let rty = java_ty(g.ctx.cp, &g.ctx, &r.ty);
        let def = java_default(g.ctx.cp, &g.ctx, &r.ty);
        g.ctx.line(&format!("{rty} {rn} = {def};"));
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
        g.ctx
            .line(&format!("return new Object[]{{ {} }};", rs.join(", ")));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_stmt(
    g: &mut JavaGen<'_>,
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
            let es = java_expr(g, e)?;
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
    g: &mut JavaGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = java_expr(g, expr)?;
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => java_expr(g, m)?,
            };
            g.ctx.line(&format!("_dafnyExpect({es}, {ms});"));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            if let Some(frame) = g.ctx.resolve_break_target(label.as_deref(), *count) {
                if label.is_some() || *count > 1 {
                    let lbl = frame.break_label.clone();
                    g.ctx.line(&format!("break {lbl};"));
                } else {
                    g.ctx.line("break;");
                }
                Ok(())
            } else if label.is_none() && *count <= 1 {
                g.ctx.line("break;");
                Ok(())
            } else {
                Err("unresolved `break` target in Java codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref(), *count) {
                if label.is_some() || *count > 1 {
                    let lbl = frame.continue_label.clone();
                    g.ctx.line(&format!("continue {lbl};"));
                } else {
                    g.ctx.line("continue;");
                }
                Ok(())
            } else if label.is_none() && *count <= 1 {
                g.ctx.line("continue;");
                Ok(())
            } else {
                Err("unresolved `continue` target in Java codegen".to_owned())
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| java_expr(g, a))
                .collect::<Result<_, _>>()?;
            g.ctx.line(&format!("_dafnyPrint({});", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in Java codegen"
                .to_owned(),
        ),
        _ => Ok(()),
    }
}

fn emit_block_stmt(
    g: &mut JavaGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        let jlbl = g.ctx.fresh_tmp("_blk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(lbl),
            break_label: jlbl.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
        });
        g.ctx.line(&format!("{jlbl}: {{"));
        g.ctx.indent();
        for s in stmts {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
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
    g: &mut JavaGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => java_expr(g, c)?,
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
    g: &mut JavaGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "} else if" };
        let gs = java_expr(g, guard)?;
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
    g: &mut JavaGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => java_expr(g, c)?,
    };
    let lbl = g.ctx.fresh_tmp("_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("{lbl}: while ({cs}) {{"));
    g.ctx.indent();
    if let Some(b) = body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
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
    g: &mut JavaGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in Java codegen".to_owned(),
        );
    };
    let vn = g.ctx.local_name(spec.var);
    let ss = java_expr(g, spec.start)?;
    let es = java_expr(g, end_e)?;
    let lim = g.ctx.fresh_tmp("_end");
    let lbl = g.ctx.fresh_tmp("_for");
    g.ctx.line(&format!("BigInteger {vn} = {ss};"));
    g.ctx.line(&format!("BigInteger {lim} = {es};"));
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    if spec.dir == ForDir::To {
        g.ctx.line(&format!(
            "{lbl}: for (; {vn}.compareTo({lim}) < 0; {vn} = {vn}.add(BigInteger.ONE)) {{"
        ));
        g.ctx.indent();
    } else {
        g.ctx
            .line(&format!("{lbl}: for (; {vn}.compareTo({lim}) > 0; ) {{"));
        g.ctx.indent();
        g.ctx
            .line(&format!("{vn} = {vn}.subtract(BigInteger.ONE);"));
    }
    if let Some(b) = spec.body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    Ok(())
}

fn emit_var_decl(
    g: &mut JavaGen<'_>,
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
                    let vty = java_ty(g.ctx.cp, &g.ctx, &v.ty);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => java_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => java_default(g.ctx.cp, &g.ctx, &v.ty),
                    };
                    g.ctx.line(&format!("{vty} {vn} = {rs};"));
                }
            } else {
                for v in exec {
                    let vn = g.ctx.local_name(v);
                    let vty = java_ty(g.ctx.cp, &g.ctx, &v.ty);
                    let def = java_default(g.ctx.cp, &g.ctx, &v.ty);
                    g.ctx.line(&format!("{vty} {vn} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in Java codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec {
                let vn = g.ctx.local_name(v);
                let vty = java_ty(g.ctx.cp, &g.ctx, &v.ty);
                let def = java_default(g.ctx.cp, &g.ctx, &v.ty);
                g.ctx.line(&format!("{vty} {vn} = {def};"));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut JavaGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut tmps = Vec::with_capacity(rhs.len());
    for (i, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp(&format!("_rhs_{i}"));
        let lhs_ty = lhs
            .get(i)
            .map_or_else(|| "Object".to_owned(), |l| lhs_java_ty(g, l));
        let rs = match r {
            TypedAssignRhs::Expr(e) => java_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs.get(i).map_or_else(
                || "null".to_owned(),
                |l| java_default(g.ctx.cp, &g.ctx, l.ty()),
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
    g: &mut JavaGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let cargs: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| java_expr(g, a))
        .collect::<Result<_, _>>()?;
    let call = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        format!("{}.{mname}({})", java_expr(g, recv)?, cargs.join(", "))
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
        let out_ty = lhs_java_ty(g, exec_outs[0]);
        g.ctx.line(&format!("{out_ty} {tmp} = {call};"));
        emit_single_lhs_assign(g, exec_outs[0], &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("Object[] {tmp} = {call};"));
        for (i, l) in exec_outs.iter().enumerate() {
            let ty = java_boxed_ty(g.ctx.cp, &g.ctx, l.ty());
            emit_single_lhs_assign(g, l, &format!("({ty}) {tmp}[{i}]"))?;
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut JavaGen<'_>,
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
            g.ctx.line(&format!(
                "return new Object[]{{ {} }};",
                exec_rets.join(", ")
            ));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let v = java_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {v};"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| java_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx
            .line(&format!("return new Object[]{{ {} }};", vs.join(", ")));
    }
    Ok(())
}

fn lhs_java_ty(g: &JavaGen<'_>, lhs: &TypedAssignLhs) -> String {
    java_ty(g.ctx.cp, &g.ctx, lhs.ty())
}

fn emit_single_lhs_assign(
    g: &mut JavaGen<'_>,
    lhs: &TypedAssignLhs,
    val: &str,
) -> Result<(), String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = g.ctx.lookup_local(*id, name);
            g.ctx.line(&format!("{lname} = {val};"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = java_expr(g, receiver)?;
            let fn_s = sanitize_ident(field, JAVA_RESERVED);
            g.ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = java_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => format!("({}).intValue()", java_expr(g, i)?),
            };
            g.ctx.line(&format!("{rs}[{i0}] = {val};"));
        }
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut JavaGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = java_expr(g, scrutinee)?;
    let st_ty = java_ty(g.ctx.cp, &g.ctx, &scrutinee.ty);
    g.ctx.line(&format!("{st_ty} {sc_tmp} = {sc};"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut bindings = Vec::new();
        let cond = java_pattern_cond(g, &sc_tmp, &c.pattern, &mut bindings)?;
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

fn java_pattern_cond(
    g: &mut JavaGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("true".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                let vty = java_ty(g.ctx.cp, &g.ctx, &v.ty);
                bindings.push((g.ctx.local_name(v), scrut.to_owned(), vty));
            }
            Ok("true".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = java_expr(g, e)?;
            let ety = g.ctx.cp.unwrap_ty(&e.ty);
            if matches!(ety, Ty::Bool | Ty::Char | Ty::Real) {
                Ok(format!("(({scrut}) == ({ls}))"))
            } else {
                Ok(format!("Objects.equals({scrut}, {ls})"))
            }
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Java pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Java pattern".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
            let qname = format!("{dt_name}.{cname}");
            let mut conds = vec![format!("({scrut} instanceof {qname})")];
            for (f, subpat) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, JAVA_RESERVED);
                let access = format!("(({qname}) {scrut}).{fname}()");
                conds.push(java_pattern_cond(g, &access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut conds = vec![format!("({scrut} instanceof DafnyTuple)")];
            for (i, sub) in elems.iter().enumerate() {
                let elem_ty = pattern_ty(sub);
                let bty = java_boxed_ty(g.ctx.cp, &g.ctx, elem_ty);
                let access = format!("(({bty}) {scrut}.elems().get({i}))");
                conds.push(java_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = java_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = java_pattern_cond(g, scrut, right, &mut rb)?;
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
                let vty = rb_tys.get(name.as_str()).copied().unwrap_or("Object");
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

fn java_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "boolean".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "BigInteger".to_owned(),
        Ty::Real => "double".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "String".to_owned()
            } else {
                format!("List<{}>", java_boxed_ty(cp, ctx, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("Set<{}>", java_boxed_ty(cp, ctx, inner)),
        Ty::MultiSet(inner) => format!("DafnyMultiSet<{}>", java_boxed_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!(
                "Map<{}, {}>",
                java_boxed_ty(cp, ctx, k),
                java_boxed_ty(cp, ctx, v)
            )
        }
        Ty::Tuple(_) => "DafnyTuple".to_owned(),
        Ty::Datatype { id, .. } | Ty::Class { id, .. } => ctx.ty_name(*id),
        Ty::Array { elem, .. } => format!("{}[]", java_ty(cp, ctx, elem)),
        Ty::Arrow { params, ret, .. } if params.len() == 1 => {
            format!(
                "java.util.function.Function<{}, {}>",
                java_boxed_ty(cp, ctx, &params[0]),
                java_boxed_ty(cp, ctx, ret)
            )
        }
        _ => "Object".to_owned(),
    }
}

fn java_boxed_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "Boolean".to_owned(),
        Ty::Real => "Double".to_owned(),
        Ty::Char => "Character".to_owned(),
        other => java_ty(cp, ctx, other),
    }
}

fn java_default(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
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
        Ty::MultiSet(_) => "new DafnyMultiSet<>(new LinkedHashMap<>())".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "new LinkedHashMap<>()".to_owned(),
        Ty::Tuple(_) => "new DafnyTuple(List.of())".to_owned(),
        _ => format!("({}) null", java_ty(cp, ctx, ty)),
    }
}

fn java_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("new BigInteger(\"{s}\")")),
        TypedExprKind::RealLit(s) => Ok(format!("Double.parseDouble(\"{s}\")")),
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_char_lit(s, false))),
        TypedExprKind::StringLit(s, _) => Ok(format!("\"{}\"", escape_string_lit(s, false))),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, _) => Ok(g.ctx.const_name(*id)),
        TypedExprKind::This => Ok("this".to_owned()),
        TypedExprKind::Null => Ok("null".to_owned()),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| java_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("new DafnyTuple(Arrays.asList({}))", es.join(", ")))
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            let r_s = java_expr(g, receiver)?;
            let ety = java_boxed_ty(g.ctx.cp, &g.ctx, &expr.ty);
            Ok(format!("(({ety}) ({r_s}).elems().get({index}))"))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => java_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => java_cardinality_expr(g, inner),
        TypedExprKind::Unary { op, expr: inner } => {
            let s = java_expr(g, inner)?;
            match op {
                UnOp::Not => Ok(format!("!({s})")),
                UnOp::Neg => {
                    if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::Real) {
                        Ok(format!("-({s})"))
                    } else {
                        Ok(format!("({s}).negate()"))
                    }
                }
                UnOp::BitNot => Ok(format!("({s}).not()")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = java_expr(g, left)?;
            let rs = java_expr(g, right)?;
            java_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => java_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => java_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => java_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => java_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => java_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => java_control_expr(g, expr),
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable Java codegen".to_owned())
        }
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable Java codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in Java codegen".to_owned())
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
            Err("ghost or invalid expression encountered in executable Java codegen".to_owned())
        }
    }
}

fn java_cardinality_expr(g: &mut JavaGen<'_>, inner: &TypedExpr) -> Result<String, String> {
    let ins = java_expr(g, inner)?;
    if inner.ty.is_string() {
        Ok(format!("BigInteger.valueOf(({ins}).length())"))
    } else {
        Ok(format!("BigInteger.valueOf(({ins}).size())"))
    }
}

fn java_collection_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| java_expr(g, e))
                .collect::<Result<_, _>>()?;
            if expr.ty.is_string() {
                if es.is_empty() {
                    Ok("\"\"".to_owned())
                } else {
                    Ok(format!("new String(new char[]{{ {} }})", es.join(", ")))
                }
            } else {
                Ok(format!("new ArrayList<>(Arrays.asList({}))", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = java_expr(g, len)?;
            let is = java_expr(g, init)?;
            let ety = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Seq(inner) => java_boxed_ty(g.ctx.cp, &g.ctx, inner),
                _ => "Object".to_owned(),
            };
            let n_v = g.ctx.fresh_tmp("_n");
            let r_v = g.ctx.fresh_tmp("_s");
            let i_v = g.ctx.fresh_tmp("_i");
            let f_v = g.ctx.fresh_tmp("_f");
            Ok(format!(
                "((java.util.function.Supplier<List<{ety}>>) (() -> {{ int {n_v} = ({ls}).intValue(); List<{ety}> {r_v} = new ArrayList<>({n_v}); var {f_v} = {is}; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {{ {r_v}.add({f_v}.apply(BigInteger.valueOf({i_v}))); }} return {r_v}; }})).get()"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Java codegen".to_owned());
            }
            let es: Vec<String> = elems
                .iter()
                .map(|e| java_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!(
                "new LinkedHashSet<>(Arrays.asList({}))",
                es.join(", ")
            ))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| java_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!(
                "DafnyMultiSet.fromList(Arrays.asList({}))",
                es.join(", ")
            ))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = java_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::Seq(_)) {
                Ok(format!("DafnyMultiSet.fromList({ins})"))
            } else {
                Ok(format!("DafnyMultiSet.fromSet({ins})"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Java codegen".to_owned());
            }
            let (kt, vt) = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Map(k, v) | Ty::IMap(k, v) => (
                    java_boxed_ty(g.ctx.cp, &g.ctx, k),
                    java_boxed_ty(g.ctx.cp, &g.ctx, v),
                ),
                _ => ("Object".to_owned(), "Object".to_owned()),
            };
            if entries.is_empty() {
                return Ok(format!("new LinkedHashMap<{kt}, {vt}>()"));
            }
            let m_v = g.ctx.fresh_tmp("_m");
            let mut puts = String::new();
            for (k, v) in entries {
                let _ = write!(
                    puts,
                    "{m_v}.put({}, {}); ",
                    java_expr(g, k)?,
                    java_expr(g, v)?
                );
            }
            Ok(format!(
                "((java.util.function.Supplier<Map<{kt}, {vt}>>) (() -> {{ Map<{kt}, {vt}> {m_v} = new LinkedHashMap<>(); {puts}return {m_v}; }})).get()"
            ))
        }
        _ => Err("internal error in java_collection_expr".to_owned()),
    }
}

fn java_chained_rel(
    g: &mut JavaGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = java_expr(g, first)?;
        let rs = java_expr(g, &ops[0].1)?;
        return java_binary_parts(g.ctx.cp, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut binds = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_ty = java_ty(g.ctx.cp, &g.ctx, &first.ty);
    let first_s = java_expr(g, first)?;
    binds.push(format!("{first_ty} {first_tmp} = {first_s};"));
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rty = java_ty(g.ctx.cp, &g.ctx, &rhs.ty);
            let rs = java_expr(g, rhs)?;
            binds.push(format!("{rty} {tmp} = {rs};"));
            checks.push(format!(
                "({})",
                java_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = java_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                java_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!(
        "((java.util.function.BooleanSupplier) (() -> {{ {} return {}; }})).getAsBoolean()",
        binds.join(" "),
        checks.join(" && ")
    ))
}

fn java_cast_expr(g: &mut JavaGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = java_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("BigInteger.valueOf((int) ({ins}))")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!("(char) ({ins}).intValue()")),
        (_, Ty::Real) => Ok(format!("({ins}).doubleValue()")),
        (Ty::Real, Ty::Int | Ty::Nat) => {
            Ok(format!("BigInteger.valueOf((long) Math.floor({ins}))"))
        }
        _ => Ok(ins),
    }
}

fn java_datatype_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Java constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Java datatype".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(_, a)| java_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("new {dt_name}.{cname}({})", cargs.join(", ")))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Java discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Java discriminator".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
            let r_s = java_expr(g, receiver)?;
            Ok(format!("({r_s} instanceof {dt_name}.{cname})"))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Java destructor".to_owned());
            };
            let r_s = java_expr(g, receiver)?;
            let f_ident = sanitize_ident(field_name, JAVA_RESERVED);
            let rty = java_boxed_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let v_tmp = g.ctx.fresh_tmp("_dv");
            let mut branches = Vec::new();
            for ctor in &dt.ctors {
                if ctor
                    .params
                    .iter()
                    .any(|p| !p.is_ghost && p.name == *field_name)
                {
                    let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
                    branches.push(format!(
                        "if ({v_tmp} instanceof {dt_name}.{cname} _c) return _c.{f_ident}();"
                    ));
                }
            }
            if branches.is_empty() {
                return Err(format!("destructor `{field_name}` has no non-ghost fields"));
            }
            Ok(format!(
                "((java.util.function.Supplier<{rty}>) (() -> {{ {dt_name} {v_tmp} = {r_s}; {} throw new IllegalStateException(\"invalid destructor\"); }})).get()",
                branches.join(" ")
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => java_datatype_update(g, receiver, *datatype, updates),
        _ => Err("internal error in java_datatype_expr".to_owned()),
    }
}

fn java_datatype_update(
    g: &mut JavaGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    updates: &[(String, TypedExpr)],
) -> Result<String, String> {
    let r_s = java_expr(g, receiver)?;
    let dt_name = g.ctx.ty_name(datatype);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in Java update".to_owned());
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
            upd_map.insert(sanitize_ident(k, JAVA_RESERVED), java_expr(g, v)?);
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
            .map(|p| sanitize_ident(&p.name, JAVA_RESERVED))
            .collect();
        if !upd_map.keys().all(|k| fields.contains(k)) {
            continue;
        }
        let cname = sanitize_ident(&ctor.name, JAVA_RESERVED);
        let ctor_args: Vec<String> = fields
            .iter()
            .map(|f| {
                upd_map
                    .get(f)
                    .cloned()
                    .unwrap_or_else(|| format!("_c.{f}()"))
            })
            .collect();
        branches.push(format!(
            "if ({v_tmp} instanceof {dt_name}.{cname} _c) return new {dt_name}.{cname}({});",
            ctor_args.join(", ")
        ));
    }
    if branches.is_empty() {
        return Err("datatype update matches no constructors".to_owned());
    }
    Ok(format!(
        "((java.util.function.Supplier<{dt_name}>) (() -> {{ {dt_name} {v_tmp} = {r_s}; {} throw new IllegalStateException(\"invalid datatype update\"); }})).get()",
        branches.join(" ")
    ))
}

fn java_call_and_heap_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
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
                .map(|a| java_expr(g, a))
                .collect::<Result<_, _>>()?;
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                Ok(format!(
                    "{}.{fname}({})",
                    java_expr(g, recv)?,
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
            let cs = java_expr(g, callee)?;
            if args.len() == 1 {
                Ok(format!("({cs}).apply({})", java_expr(g, &args[0])?))
            } else {
                Err("multi-argument higher-order Apply is not supported in Java codegen".to_owned())
            }
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => Ok(format!(
            "({}).{}",
            java_expr(g, receiver)?,
            sanitize_ident(field, JAVA_RESERVED)
        )),
        TypedExprKind::ArrayLength { receiver, .. } => Ok(format!(
            "BigInteger.valueOf(({}).length)",
            java_expr(g, receiver)?
        )),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => java_new_object(g, *class_id, *ctor_id, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => java_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in java_call_and_heap_expr".to_owned()),
    }
}

fn java_index_and_member_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = java_expr(g, receiver)?;
            let i0_raw = indices.first();
            let i0_int = match i0_raw {
                None => "0".to_owned(),
                Some(i) => format!("({}).intValue()", java_expr(g, i)?),
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                t if t.is_string() => Ok(format!("({rs}).charAt({i0_int})")),
                Ty::Array { .. } => Ok(format!("({rs})[{i0_int}]")),
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    let key_s = match i0_raw {
                        None => "null".to_owned(),
                        Some(i) => java_expr(g, i)?,
                    };
                    Ok(format!("({rs}).get({key_s})"))
                }
                Ty::MultiSet(_) => {
                    let key_s = match i0_raw {
                        None => "null".to_owned(),
                        Some(i) => java_expr(g, i)?,
                    };
                    Ok(format!("({rs}).count({key_s})"))
                }
                _ => Ok(format!("({rs}).get({i0_int})")),
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = java_expr(g, receiver)?;
            let is = java_expr(g, index)?;
            let vs = java_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafnyMapUpdate({rs}, {is}, {vs})")),
                Ty::MultiSet(_) => Ok(format!("({rs}).update({is}, {vs})")),
                _ => Ok(format!("_dafnySeqUpdate({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = java_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "BigInteger.ZERO".to_owned(),
                Some(s) => java_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "BigInteger.valueOf(Integer.MAX_VALUE)".to_owned(),
                Some(e) => java_expr(g, e)?,
            };
            if receiver.ty.is_string() {
                Ok(format!(
                    "({rs}).substring(Math.max(0, ({ss}).intValue()), Math.min(({rs}).length(), ({es}).intValue()))"
                ))
            } else if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Array { .. }) {
                Ok(format!("_dafnySeqSlice(Arrays.asList({rs}), {ss}, {es})"))
            } else {
                Ok(format!("_dafnySeqSlice({rs}, {ss}, {es})"))
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = java_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("new LinkedHashSet<>(({rs}).keySet())")),
                MapMemberKind::Values => Ok(format!("new LinkedHashSet<>(({rs}).values())")),
                MapMemberKind::Items => {
                    let s_v = g.ctx.fresh_tmp("_items");
                    let e_v = g.ctx.fresh_tmp("_e");
                    Ok(format!(
                        "((java.util.function.Supplier<Set<DafnyTuple>>) (() -> {{ Set<DafnyTuple> {s_v} = new LinkedHashSet<>(); for (var {e_v} : ({rs}).entrySet()) {s_v}.add(new DafnyTuple(Arrays.asList({e_v}.getKey(), {e_v}.getValue()))); return {s_v}; }})).get()"
                    ))
                }
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!(
            "BigInteger.valueOf((long) Math.floor({}))",
            java_expr(g, inner)?
        )),
        _ => Err("internal error in java_index_and_member_expr".to_owned()),
    }
}

fn java_new_object(
    g: &mut JavaGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("null".to_owned());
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
            .map(|a| java_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "((java.util.function.Supplier<{cname}>) (() -> {{ {cname} {obj} = new {cname}(); {obj}.{mname}({}); return {obj}; }})).get()",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("new {cname}()"))
    }
}

fn java_new_array(
    g: &mut JavaGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    let ety = java_ty(g.ctx.cp, &g.ctx, elem_ty);
    let raw_ety = ety.split('<').next().unwrap_or(ety.as_str());
    let n_v = g.ctx.fresh_tmp("_n");
    let a_v = g.ctx.fresh_tmp("_a");
    let idx_v = g.ctx.fresh_tmp("_idx");
    let alloc = if ety.contains('<') {
        format!("({ety}[]) new {raw_ety}[{n_v}]")
    } else {
        format!("new {ety}[{n_v}]")
    };
    let d0 = match dims.first() {
        None => "BigInteger.ZERO".to_owned(),
        Some(d) => java_expr(g, d)?,
    };
    if let Some(init_e) = init
        && let TypedExprKind::Lambda { params, body, .. } = &init_e.kind
    {
        let p0 = if let Some(p) = params.first() {
            g.ctx.local_name(p)
        } else {
            g.ctx.fresh_tmp("_unused")
        };
        let body_s = java_expr(g, body)?;
        Ok(format!(
            "((java.util.function.Supplier<{ety}[]>) (() -> {{ int {n_v} = ({d0}).intValue(); {ety}[] {a_v} = {alloc}; for (int {idx_v} = 0; {idx_v} < {n_v}; {idx_v}++) {{ BigInteger {p0} = BigInteger.valueOf({idx_v}); {a_v}[{idx_v}] = {body_s}; }} return {a_v}; }})).get()"
        ))
    } else if let Some(init_e) = init {
        let f_s = java_expr(g, init_e)?;
        let f_v = g.ctx.fresh_tmp("_f");
        Ok(format!(
            "((java.util.function.Supplier<{ety}[]>) (() -> {{ int {n_v} = ({d0}).intValue(); {ety}[] {a_v} = {alloc}; var {f_v} = {f_s}; for (int {idx_v} = 0; {idx_v} < {n_v}; {idx_v}++) {{ {a_v}[{idx_v}] = {f_v}.apply(BigInteger.valueOf({idx_v})); }} return {a_v}; }})).get()"
        ))
    } else {
        let def = java_default(g.ctx.cp, &g.ctx, elem_ty);
        Ok(format!(
            "((java.util.function.Supplier<{ety}[]>) (() -> {{ int {n_v} = ({d0}).intValue(); {ety}[] {a_v} = {alloc}; Arrays.fill({a_v}, {def}); return {a_v}; }})).get()"
        ))
    }
}

fn java_control_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(({}) ? ({}) : ({}))",
            java_expr(g, cond)?,
            java_expr(g, then_branch)?,
            java_expr(g, else_branch)?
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
                    "executable let-such-that (`:|`) expression is not supported in Java codegen"
                        .to_owned(),
                );
            }
            let rty = java_boxed_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let mut decls = String::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vty = java_ty(g.ctx.cp, &g.ctx, &v.ty);
                let vn = g.ctx.local_name(v);
                let rs = java_expr(g, r)?;
                let _ = write!(decls, "{vty} {vn} = {rs}; ");
            }
            let bs = java_expr(g, body)?;
            if decls.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "((java.util.function.Supplier<{rty}>) (() -> {{ {decls}return {bs}; }})).get()"
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => java_match_expr(g, scrutinee, cases, &expr.ty),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| g.ctx.local_name(p))
                .collect();
            let bs = java_expr(g, body)?;
            if ps.len() == 1 {
                Ok(format!("(({}) -> {bs})", ps[0]))
            } else {
                Err("only single-parameter lambdas are supported in Java codegen".to_owned())
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                return java_expr(g, inner);
            }
            let rty = java_boxed_ty(g.ctx.cp, &g.ctx, &expr.ty);
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
            let res = (|| -> Result<String, String> {
                emit_stmt(g, stmt, &[], None)?;
                java_expr(g, inner)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!(
                "((java.util.function.Supplier<{rty}>) (() -> {{ {stmt_s} return {inner_s}; }})).get()"
            ))
        }
        _ => Err("internal error in java_control_expr".to_owned()),
    }
}

fn java_match_expr(
    g: &mut JavaGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
    result_ty: &Ty,
) -> Result<String, String> {
    let sc = java_expr(g, scrutinee)?;
    let rty = java_boxed_ty(g.ctx.cp, &g.ctx, result_ty);
    let st_ty = java_ty(g.ctx.cp, &g.ctx, &scrutinee.ty);
    let sc_var = g.ctx.fresh_tmp("_jm");
    let mut out =
        format!("((java.util.function.Supplier<{rty}>) (() -> {{ {st_ty} {sc_var} = {sc}; ");
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = java_pattern_cond(g, &sc_var, &c.pattern, &mut binds)?;
        let kw = if idx == 0 { "if" } else { "else if" };
        let mut decls = String::new();
        for (n, e, vty) in &binds {
            let _ = write!(decls, "{vty} {n} = {e}; ");
        }
        let body_s = java_expr(g, &c.body)?;
        let _ = write!(out, "{kw} ({cond}) {{ {decls}return {body_s}; }} ");
    }
    out.push_str("throw new IllegalStateException(\"non-exhaustive match\"); })).get()");
    Ok(out)
}

fn java_binary_parts(
    cp: &CompiledProgram<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    rty_raw: &Ty,
) -> Result<String, String> {
    let lty = cp.unwrap_ty(lty_raw);
    let rty = cp.unwrap_ty(rty_raw);
    let is_bigint = matches!(lty, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal);
    match op {
        BinOp::Equiv | BinOp::Eq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real | Ty::Array { .. }) {
                Ok(format!("(({ls}) == ({rs}))"))
            } else {
                Ok(format!("Objects.equals({ls}, {rs})"))
            }
        }
        BinOp::Neq => {
            if matches!(lty, Ty::Bool | Ty::Char | Ty::Real | Ty::Array { .. }) {
                Ok(format!("(({ls}) != ({rs}))"))
            } else {
                Ok(format!("!Objects.equals({ls}, {rs})"))
            }
        }
        BinOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) || !({rs}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::Disjoint
        | BinOp::In
        | BinOp::NotIn => java_binary_cmp(op, ls, lty, rs, rty, is_bigint),
        _ => java_binary_arith(op, ls, lty, rs, is_bigint),
    }
}

fn java_binary_cmp(
    op: BinOp,
    ls: &str,
    lty: &Ty,
    rs: &str,
    rty: &Ty,
    is_bigint: bool,
) -> Result<String, String> {
    match op {
        BinOp::Lt => match lty {
            _ if is_bigint => Ok(format!("({ls}.compareTo({rs}) < 0)")),
            Ty::Seq(_) => Ok(format!("_dafnySeqPrefix({ls}, {rs}, true)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(({ls}).size() < ({rs}).size() && ({rs}).containsAll({ls}))"
            )),
            Ty::MultiSet(_) => Ok(format!(
                "(({ls}).size().compareTo(({rs}).size()) < 0 && ({ls}).isSubMultiSet({rs}))"
            )),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            _ if is_bigint => Ok(format!("({ls}.compareTo({rs}) <= 0)")),
            Ty::Seq(_) => Ok(format!("_dafnySeqPrefix({ls}, {rs}, false)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({rs}).containsAll({ls})")),
            Ty::MultiSet(_) => Ok(format!("({ls}).isSubMultiSet({rs})")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => match lty {
            _ if is_bigint => Ok(format!("({ls}.compareTo({rs}) > 0)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(({ls}).size() > ({rs}).size() && ({ls}).containsAll({rs}))"
            )),
            Ty::MultiSet(_) => Ok(format!(
                "(({rs}).size().compareTo(({ls}).size()) < 0 && ({rs}).isSubMultiSet({ls}))"
            )),
            _ => Ok(format!("(({ls}) > ({rs}))")),
        },
        BinOp::Ge => match lty {
            _ if is_bigint => Ok(format!("({ls}.compareTo({rs}) >= 0)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({ls}).containsAll({rs})")),
            Ty::MultiSet(_) => Ok(format!("({rs}).isSubMultiSet({ls})")),
            _ => Ok(format!("(({ls}) >= ({rs}))")),
        },
        BinOp::Disjoint => match lty {
            Ty::MultiSet(_) => Ok(format!("({ls}).isDisjoint({rs})")),
            _ => Ok(format!("Collections.disjoint({ls}, {rs})")),
        },
        BinOp::In => match rty {
            t if t.is_string() => Ok(format!("(({rs}).indexOf({ls}) >= 0)")),
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => {
                Ok(format!("({rs}).contains({ls})"))
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("({rs}).containsKey({ls})")),
            _ => Err("unsupported `in` right-hand type in Java codegen".to_owned()),
        },
        BinOp::NotIn => match rty {
            t if t.is_string() => Ok(format!("(({rs}).indexOf({ls}) < 0)")),
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => {
                Ok(format!("!({rs}).contains({ls})"))
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("!({rs}).containsKey({ls})")),
            _ => Err("unsupported `!in` right-hand type in Java codegen".to_owned()),
        },
        _ => Err("internal error in java_binary_cmp".to_owned()),
    }
}

fn java_binary_arith(
    op: BinOp,
    ls: &str,
    lty: &Ty,
    rs: &str,
    is_bigint: bool,
) -> Result<String, String> {
    match op {
        BinOp::Add => match lty {
            _ if is_bigint => Ok(format!("({ls}).add({rs})")),
            t if t.is_string() => Ok(format!("(({ls}) + ({rs}))")),
            Ty::Seq(_) => Ok(format!("_dafnySeqConcat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafnySetUnion({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("({ls}).union({rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafnyMapUnion({ls}, {rs})")),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            _ if is_bigint => Ok(format!("({ls}).subtract({rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafnySetDiff({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("({ls}).diff({rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafnyMapDiff({ls}, {rs})")),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            _ if is_bigint => Ok(format!("({ls}).multiply({rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafnySetInter({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("({ls}).inter({rs})")),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => {
            if is_bigint {
                Ok(format!("_dafnyDiv({ls}, {rs})"))
            } else {
                Ok(format!("(({ls}) / ({rs}))"))
            }
        }
        BinOp::Mod => Ok(format!("_dafnyMod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("({ls}).shiftLeft(({rs}).intValue())")),
        BinOp::ShiftRight => Ok(format!("({ls}).shiftRight(({rs}).intValue())")),
        BinOp::BitAnd => Ok(format!("({ls}).and({rs})")),
        BinOp::BitOr => Ok(format!("({ls}).or({rs})")),
        BinOp::BitXor => Ok(format!("({ls}).xor({rs})")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo | BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            Err("unsupported binary operator in executable Java codegen".to_owned())
        }
        _ => Err("internal error in java_binary_arith".to_owned()),
    }
}
