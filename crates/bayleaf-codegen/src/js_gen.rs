use std::collections::HashSet;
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
    CodeWriter, CodegenCtx, JS_RESERVED, LoopFrame, NamingConfig, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{CompiledProgram, escape_char_lit, escape_string_lit, sanitize_ident};

const JS_CFG: NamingConfig = NamingConfig {
    reserved: JS_RESERVED,
    main_name: "dafny_Main",
    indent_unit: "  ",
    fn_prefix: "dafny_fn_",
    method_prefix: "dafny_method_",
    const_prefix: "dafny_const_",
    top_level_static_members: false,
    top_level_datatype_members: false,
};

struct JsGen<'a> {
    ctx: CodegenCtx<'a>,
}

const JS_PRELUDE: &str = r#""use strict";
const _dafny = {
  eq(a, b) {
    if (a === b) return true;
    if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
    if (a._isDafnyArray || b._isDafnyArray) return false;
    if (a._dafnySet && b._dafnySet) {
      return a._dafnySet.length === b._dafnySet.length && a._dafnySet.every((x) => _dafny.setHas(b, x));
    }
    if (a._dafnyMap && b._dafnyMap) {
      return a._dafnyMap.length === b._dafnyMap.length && a._dafnyMap.every(([k, v]) => _dafny.mapHas(b, k) && _dafny.eq(_dafny.mapGet(b, k), v));
    }
    if (a._dafnyMultiSet && b._dafnyMultiSet) {
      return _dafny.len(a) === _dafny.len(b) && a._dafnyMultiSet.every(([k, c]) => _dafny.msCount(b, k) === c);
    }
    if (Array.isArray(a) && Array.isArray(b)) {
      return a.length === b.length && a.every((v, i) => _dafny.eq(v, b[i]));
    }
    if (a._dafnyDt && b._dafnyDt) {
      if (a._tag !== b._tag || a._fields.length !== b._fields.length) return false;
      return a._fields.every((k) => _dafny.eq(a[k], b[k]));
    }
    return false;
  },
  toString(v) {
    if (v === null) return "null";
    if (typeof v === "boolean") return v ? "true" : "false";
    if (typeof v === "bigint" || typeof v === "number") return v.toString();
    if (typeof v === "string") return v;
    if (v && v._dafnySet) return "{" + v._dafnySet.map(_dafny.toString).join(", ") + "}";
    if (v && v._dafnyMultiSet) {
      const items = [];
      for (const [k, c] of v._dafnyMultiSet) {
        for (let i = 0n; i < c; i++) items.push(_dafny.toString(k));
      }
      return "multiset{" + items.join(", ") + "}";
    }
    if (v && v._dafnyMap) return "map[" + v._dafnyMap.map(([k, val]) => _dafny.toString(k) + " := " + _dafny.toString(val)).join(", ") + "]";
    if (v && v._dafnyDt) {
      if (v._fields.length === 0) return v._tag;
      return v._tag + "(" + v._fields.map((k) => _dafny.toString(v[k])).join(", ") + ")";
    }
    if (Array.isArray(v)) {
      if (v._isTuple) return "(" + v.map(_dafny.toString).join(", ") + ")";
      return "[" + v.map(_dafny.toString).join(", ") + "]";
    }
    return String(v);
  },
  print(...args) {
    process.stdout.write(args.map(_dafny.toString).join(""));
  },
  div(a, b) {
    const q = a / b;
    const r = a % b;
    if (r < 0n) return b < 0n ? q + 1n : q - 1n;
    return q;
  },
  mod(a, b) {
    const r = a % b;
    if (r < 0n) return r + (b < 0n ? -b : b);
    return r;
  },
  concat(a, b) {
    return typeof a === "string" ? a + b : a.concat(b);
  },
  len(v) {
    if (typeof v === "string" || Array.isArray(v)) return BigInt(v.length);
    if (v && v._dafnySet) return BigInt(v._dafnySet.length);
    if (v && v._dafnyMap) return BigInt(v._dafnyMap.length);
    if (v && v._dafnyMultiSet) return v._dafnyMultiSet.reduce((acc, [, c]) => acc + c, 0n);
    return 0n;
  },
  newArray(arr) {
    arr._isDafnyArray = true;
    return arr;
  },
  seqPrefix(a, b, strict) {
    if (strict ? a.length >= b.length : a.length > b.length) return false;
    if (typeof a === "string" && typeof b === "string") return b.startsWith(a);
    for (let i = 0; i < a.length; i++) {
      if (!_dafny.eq(a[i], b[i])) return false;
    }
    return true;
  },
  seqUpdate(s, idx, val) {
    const i = Number(idx);
    if (typeof s === "string") return s.slice(0, i) + val + s.slice(i + 1);
    const copy = s.slice();
    copy[i] = val;
    return copy;
  },
  seqHas(s, x) {
    return typeof s === "string" ? s.includes(x) : s.some((e) => _dafny.eq(e, x));
  },
  set(elems) {
    const arr = [];
    for (const e of elems) {
      if (!arr.some((x) => _dafny.eq(x, e))) arr.push(e);
    }
    return { _dafnySet: arr };
  },
  setHas(s, x) { return s._dafnySet.some((e) => _dafny.eq(e, x)); },
  setUnion(a, b) { return _dafny.set(a._dafnySet.concat(b._dafnySet)); },
  setInter(a, b) { return _dafny.set(a._dafnySet.filter((x) => _dafny.setHas(b, x))); },
  setDiff(a, b) { return _dafny.set(a._dafnySet.filter((x) => !_dafny.setHas(b, x))); },
  setSubset(a, b) { return a._dafnySet.every((x) => _dafny.setHas(b, x)); },
  ms(elems) {
    const pairs = [];
    for (const e of elems) {
      const hit = pairs.find(([k]) => _dafny.eq(k, e));
      if (hit) hit[1] += 1n;
      else pairs.push([e, 1n]);
    }
    return { _dafnyMultiSet: pairs };
  },
  msFromPairs(pairs) {
    const res = [];
    for (const [k, c] of pairs) {
      if (c > 0n) res.push([k, c]);
    }
    return { _dafnyMultiSet: res };
  },
  msCount(m, x) {
    const hit = m._dafnyMultiSet.find(([k]) => _dafny.eq(k, x));
    return hit ? hit[1] : 0n;
  },
  msUpdate(m, k, cnt) {
    const pairs = m._dafnyMultiSet.filter(([ek]) => !_dafny.eq(ek, k)).map(([ek, c]) => [ek, c]);
    if (cnt > 0n) pairs.push([k, cnt]);
    return { _dafnyMultiSet: pairs };
  },
  msUnion(a, b) {
    const pairs = a._dafnyMultiSet.map(([k, c]) => [k, c]);
    for (const [k, c] of b._dafnyMultiSet) {
      const hit = pairs.find(([ek]) => _dafny.eq(ek, k));
      if (hit) hit[1] += c;
      else pairs.push([k, c]);
    }
    return _dafny.msFromPairs(pairs);
  },
  msInter(a, b) {
    const pairs = [];
    for (const [k, c] of a._dafnyMultiSet) {
      const bc = _dafny.msCount(b, k);
      const mn = c < bc ? c : bc;
      if (mn > 0n) pairs.push([k, mn]);
    }
    return { _dafnyMultiSet: pairs };
  },
  msDiff(a, b) {
    const pairs = [];
    for (const [k, c] of a._dafnyMultiSet) {
      const rem = c - _dafny.msCount(b, k);
      if (rem > 0n) pairs.push([k, rem]);
    }
    return { _dafnyMultiSet: pairs };
  },
  msSubset(a, b, strict) {
    if (strict && _dafny.len(a) >= _dafny.len(b)) return false;
    return a._dafnyMultiSet.every(([k, c]) => c <= _dafny.msCount(b, k));
  },
  map(entries) {
    const res = [];
    for (const [k, v] of entries) {
      const idx = res.findIndex(([ek]) => _dafny.eq(ek, k));
      if (idx >= 0) res[idx] = [k, v];
      else res.push([k, v]);
    }
    return { _dafnyMap: res };
  },
  mapHas(m, k) { return m._dafnyMap.some(([ek]) => _dafny.eq(ek, k)); },
  mapGet(m, k) {
    const hit = m._dafnyMap.find(([ek]) => _dafny.eq(ek, k));
    if (!hit) throw new Error("map key missing");
    return hit[1];
  },
  mapUpdate(m, k, v) { return _dafny.map(m._dafnyMap.concat([[k, v]])); },
  mapUnion(a, b) { return _dafny.map(a._dafnyMap.concat(b._dafnyMap)); },
  mapDiff(a, keys) {
    return { _dafnyMap: a._dafnyMap.filter(([k]) => !_dafny.setHas(keys, k)) };
  },
  expect(cond, msg) {
    if (!cond) throw new Error(msg === undefined ? "expectation violation" : _dafny.toString(msg));
  },
  tuple(...xs) { xs._isTuple = true; return xs; }
};
"#;

/// Emit a complete self-contained Node.js file for a resolved Dafny program.
///
/// # Errors
/// Returns an error if an unsupported construct is encountered.
pub fn emit_js(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = JsGen {
        ctx: CodegenCtx::new(cp, JS_CFG),
    };
    g.ctx.writer.push_str(JS_PRELUDE);
    g.ctx.blank();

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

    emit_js_entry(&mut g, opts);
    Ok(g.ctx.writer.finish())
}

fn emit_js_entry(g: &mut JsGen<'_>, opts: &CodegenOptions) {
    if opts.test_mode {
        g.ctx.line("(function _runTests() {");
        g.ctx.indent();
        g.ctx.line("let passed = 0; let failed = 0;");
        for tm in g.ctx.cp.test_methods.clone() {
            let mname = g.ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            g.ctx.line("try {");
            g.ctx.indent();
            g.ctx.line(&format!("{mname}();"));
            g.ctx
                .line(&format!("console.log(\"PASS {label}\"); passed += 1;"));
            g.ctx.dedent();
            g.ctx.line("} catch (err) {");
            g.ctx.indent();
            g.ctx.line(&format!(
                "console.log(\"FAIL {label}: \" + (err && err.message ? err.message : err)); failed += 1;"
            ));
            g.ctx.dedent();
            g.ctx.line("}");
        }
        g.ctx
            .line("console.log(`Test summary: ${passed} passed, ${failed} failed`);");
        g.ctx.line("if (failed > 0) process.exitCode = 1;");
        g.ctx.dedent();
        g.ctx.line("})();");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        let mname = g.ctx.method_name(main_m.id);
        g.ctx.line(&format!("{mname}();"));
    }
}

fn emit_datatype(g: &mut JsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let inst_fns: Vec<&FunctionHir> = dt
        .functions
        .iter()
        .filter_map(|id| g.ctx.cp.functions.get(id).copied())
        .filter(|f| g.ctx.is_fn_emitted(f) && !f.is_static)
        .collect();
    let inst_methods: Vec<&MethodHir> = dt
        .methods
        .iter()
        .filter_map(|id| g.ctx.cp.methods.get(id).copied())
        .filter(|m| g.ctx.is_method_emitted(m) && !m.is_static)
        .collect();
    let has_proto = !inst_fns.is_empty() || !inst_methods.is_empty();
    let proto_name = format!("{dt_name}_proto");
    if has_proto {
        g.ctx.line(&format!("const {proto_name} = {{"));
        g.ctx.indent();
        for f in inst_fns {
            emit_dt_proto_fn(g, f)?;
        }
        for m in inst_methods {
            emit_dt_proto_method(g, m)?;
        }
        g.ctx.dedent();
        g.ctx.line("};");
    }

    g.ctx.line(&format!("const {dt_name} = {{"));
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, JS_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let non_ghost: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, JS_RESERVED))
            .collect();
        let fields_arr: Vec<String> = non_ghost
            .iter()
            .map(|f| format!("\"{}\"", escape_string_lit(f, false)))
            .collect();
        let params_s = non_ghost.join(", ");
        let props_s = if non_ghost.is_empty() {
            String::new()
        } else {
            format!(", {}", non_ghost.join(", "))
        };
        if has_proto {
            g.ctx.line(&format!(
                "{cname}({params_s}) {{ return Object.freeze(Object.assign(Object.create({proto_name}), {{ _dafnyDt: \"{dt_name}\", _tag: \"{raw_cname}\", _fields: [{}]{props_s} }})); }},",
                fields_arr.join(", ")
            ));
        } else {
            g.ctx.line(&format!(
                "{cname}({params_s}) {{ return Object.freeze({{ _dafnyDt: \"{dt_name}\", _tag: \"{raw_cname}\", _fields: [{}]{props_s} }}); }},",
                fields_arr.join(", ")
            ));
        }
    }
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
            && f.is_static
        {
            emit_dt_proto_fn(g, f)?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
            && m.is_static
        {
            emit_dt_proto_method(g, m)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("};");
    Ok(())
}

fn emit_dt_proto_fn(g: &mut JsGen<'_>, f: &FunctionHir) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
        .collect();
    g.ctx.line(&format!("{fname}({}) {{", params.join(", ")));
    g.ctx.indent();
    emit_fn_body(g, f)?;
    g.ctx.dedent();
    g.ctx.line("},");
    Ok(())
}

fn emit_dt_proto_method(g: &mut JsGen<'_>, m: &MethodHir) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
        .collect();
    g.ctx.line(&format!("{mname}({}) {{", params.join(", ")));
    g.ctx.indent();
    emit_method_body(g, m)?;
    g.ctx.dedent();
    g.ctx.line("},");
    Ok(())
}

fn emit_class(g: &mut JsGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    g.ctx.line(&format!("class {cname} {{"));
    g.ctx.indent();
    g.ctx.line("constructor() {");
    g.ctx.indent();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, JS_RESERVED);
            let fdef = js_default(g.ctx.cp, &fld.ty);
            g.ctx.line(&format!("this.{fname} = {fdef};"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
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

fn emit_const(g: &mut JsGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let name = g.ctx.const_name(c.id);
    let e = js_expr(g, init)?;
    g.ctx.line(&format!("const {name} = {e};"));
    Ok(())
}

fn emit_function(g: &mut JsGen<'_>, f: &FunctionHir, in_class: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let params: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
        .collect();
    let prefix = if in_class {
        if f.is_static { "static " } else { "" }
    } else {
        "function "
    };
    g.ctx
        .line(&format!("{prefix}{fname}({}) {{", params.join(", ")));
    g.ctx.indent();
    emit_fn_body(g, f)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_fn_body(g: &mut JsGen<'_>, f: &FunctionHir) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rname = g.ctx.local_name(rv);
            let def = js_default(g.ctx.cp, &rv.ty);
            g.ctx.line(&format!("let {rname} = {def};"));
        }
        for s in stmts {
            emit_stmt(g, s, &rets, None)?;
        }
        if let Some(rv) = &f.return_var {
            let rname = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rname};"));
        }
    } else if let Some(body) = &f.body {
        let b = js_expr(g, body)?;
        g.ctx.line(&format!("return {b};"));
    } else {
        g.ctx
            .line(&format!("return {};", js_default(g.ctx.cp, &f.return_ty)));
    }
    Ok(())
}

fn emit_method(g: &mut JsGen<'_>, m: &MethodHir, in_class: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let params: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
        .collect();
    let prefix = if in_class {
        if m.is_static { "static " } else { "" }
    } else {
        "function "
    };
    g.ctx
        .line(&format!("{prefix}{mname}({}) {{", params.join(", ")));
    g.ctx.indent();
    emit_method_body(g, m)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_method_body(g: &mut JsGen<'_>, m: &MethodHir) -> Result<(), String> {
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    for r in &non_ghost_rets {
        let rname = g.ctx.local_name(r);
        let def = js_default(g.ctx.cp, &r.ty);
        g.ctx.line(&format!("let {rname} = {def};"));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(g, s, &m.returns, None)?;
        }
    }
    if non_ghost_rets.len() == 1 {
        let r = g.ctx.local_name(non_ghost_rets[0]);
        g.ctx.line(&format!("return {r};"));
    } else if non_ghost_rets.len() > 1 {
        let rs: Vec<String> = non_ghost_rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return [{}];", rs.join(", ")));
    }
    Ok(())
}

fn emit_stmt(
    g: &mut JsGen<'_>,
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
            let es = js_expr(g, e)?;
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
    g: &mut JsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = js_expr(g, expr)?;
            match msg {
                Some(m) => {
                    let ms = js_expr(g, m)?;
                    g.ctx.line(&format!("_dafny.expect({es}, {ms});"));
                }
                None => g.ctx.line(&format!("_dafny.expect({es});")),
            }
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
                Err("unresolved `break` target in JS codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label } => {
            if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref()) {
                if label.is_some() {
                    let lbl = frame.continue_label.clone();
                    g.ctx.line(&format!("continue {lbl};"));
                } else {
                    g.ctx.line("continue;");
                }
                Ok(())
            } else if label.is_none() {
                g.ctx.line("continue;");
                Ok(())
            } else {
                Err("unresolved `continue` label in JS codegen".to_owned())
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| js_expr(g, a))
                .collect::<Result<_, _>>()?;
            g.ctx.line(&format!("_dafny.print({});", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in JS codegen"
                .to_owned(),
        ),
        _ => Ok(()),
    }
}

fn emit_block_stmt(
    g: &mut JsGen<'_>,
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
    g: &mut JsGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => js_expr(g, c)?,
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
    g: &mut JsGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let gs = js_expr(g, guard)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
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
    g: &mut JsGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => js_expr(g, c)?,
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
    g: &mut JsGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in JS codegen".to_owned(),
        );
    };
    let vn = g.ctx.local_name(spec.var);
    let ss = js_expr(g, spec.start)?;
    let es = js_expr(g, end_e)?;
    let lim = g.ctx.fresh_tmp("_end");
    let lbl = g.ctx.fresh_tmp("_for");
    g.ctx.line(&format!("let {vn} = {ss};"));
    g.ctx.line(&format!("const {lim} = {es};"));
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    if spec.dir == ForDir::To {
        g.ctx
            .line(&format!("{lbl}: for (; {vn} < {lim}; {vn} += 1n) {{"));
        g.ctx.indent();
    } else {
        g.ctx.line(&format!("{lbl}: for (; {vn} > {lim}; ) {{"));
        g.ctx.indent();
        g.ctx.line(&format!("{vn} -= 1n;"));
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
    g: &mut JsGen<'_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
) -> Result<(), String> {
    let exec_vars: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
    if exec_vars.is_empty() {
        return Ok(());
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    let vn = g.ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => js_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => js_default(g.ctx.cp, &v.ty),
                    };
                    g.ctx.line(&format!("let {vn} = {rs};"));
                }
            } else {
                for v in exec_vars {
                    let vn = g.ctx.local_name(v);
                    let def = js_default(g.ctx.cp, &v.ty);
                    g.ctx.line(&format!("let {vn} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in JS codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec_vars {
                let vn = g.ctx.local_name(v);
                let def = js_default(g.ctx.cp, &v.ty);
                g.ctx.line(&format!("let {vn} = {def};"));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut JsGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut tmps = Vec::with_capacity(rhs.len());
    for (i, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => js_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs
                .get(i)
                .map_or_else(|| "null".to_owned(), |l| js_default(g.ctx.cp, l.ty())),
        };
        g.ctx.line(&format!("const {tmp} = {rs};"));
        tmps.push(tmp);
    }
    for (l, t) in lhs.iter().zip(tmps.iter()) {
        emit_single_lhs_assign(g, l, t)?;
    }
    Ok(())
}

fn emit_method_call(
    g: &mut JsGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let cargs: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| js_expr(g, a))
        .collect::<Result<_, _>>()?;
    let call = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        format!("{}.{mname}({})", js_expr(g, recv)?, cargs.join(", "))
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
        g.ctx.line(&format!("const {tmp} = {call};"));
        emit_single_lhs_assign(g, exec_outs[0], &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("const {tmp} = {call};"));
        for (i, l) in exec_outs.iter().enumerate() {
            emit_single_lhs_assign(g, l, &format!("{tmp}[{i}]"))?;
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut JsGen<'_>,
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
            g.ctx.line(&format!("return [{}];", exec_rets.join(", ")));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let v = js_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {v};"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| js_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx.line(&format!("return [{}];", vs.join(", ")));
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut JsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = js_expr(g, scrutinee)?;
    g.ctx.line(&format!("const {sc_tmp} = {sc};"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut bindings = Vec::new();
        let cond = js_pattern_cond(g, &sc_tmp, &c.pattern, &mut bindings)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} ({cond}) {{"));
        g.ctx.indent();
        for (name, val_expr) in bindings {
            g.ctx.line(&format!("let {name} = {val_expr};"));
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

fn emit_single_lhs_assign(
    g: &mut JsGen<'_>,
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
            let rs = js_expr(g, receiver)?;
            let fn_s = sanitize_ident(field, JS_RESERVED);
            g.ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = js_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => format!("Number({})", js_expr(g, i)?),
            };
            g.ctx.line(&format!("{rs}[{i0}] = {val};"));
        }
    }
    Ok(())
}

fn js_pattern_cond(
    g: &mut JsGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("true".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                bindings.push((g.ctx.local_name(v), scrut.to_owned()));
            }
            Ok("true".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = js_expr(g, e)?;
            Ok(format!("_dafny.eq({scrut}, {ls})"))
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in JS pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in JS pattern".to_owned());
            };
            let raw_cname = escape_string_lit(&ctor.name, false);
            let mut conds = vec![format!("({scrut} && {scrut}._tag === \"{raw_cname}\")")];
            for (f, subpat) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, JS_RESERVED);
                let field_access = format!("{scrut}.{fname}");
                conds.push(js_pattern_cond(g, &field_access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut conds = vec![format!("Array.isArray({scrut})")];
            for (idx, subpat) in elems.iter().enumerate() {
                let elem_access = format!("{scrut}[{idx}]");
                conds.push(js_pattern_cond(g, &elem_access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = js_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = js_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("(({cond}) ? ({l_e}) : ({r_e}))")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

fn js_default(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0n".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "\"\\u0000\"".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "[]".to_owned()
            }
        }
        Ty::Set(_) | Ty::ISet(_) => "_dafny.set([])".to_owned(),
        Ty::MultiSet(_) => "_dafny.ms([])".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "_dafny.map([])".to_owned(),
        _ => "null".to_owned(),
    }
}

fn js_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("{s}n")),
        TypedExprKind::RealLit(s) => Ok(s.clone()),
        TypedExprKind::CharLit(s, raw_unit) => Ok(raw_unit.as_ref().map_or_else(
            || format!("'{}'", escape_char_lit(s, false)),
            |u| format!("'\\u{u:04x}'"),
        )),
        TypedExprKind::StringLit(s, raw_units) => Ok(js_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _) => Ok(g.ctx.const_name(*id)),
        TypedExprKind::This => Ok("this".to_owned()),
        TypedExprKind::Null => Ok("null".to_owned()),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("_dafny.tuple({})", es.join(", ")))
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            Ok(format!("({})[{index}]", js_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => js_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("_dafny.len({})", js_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => {
            let ins = js_expr(g, inner)?;
            match op {
                UnOp::Not => Ok(format!("!({ins})")),
                UnOp::Neg => Ok(format!("-({ins})")),
                UnOp::BitNot => Ok(format!("~({ins})")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = js_expr(g, left)?;
            let rs = js_expr(g, right)?;
            js_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => js_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => js_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => js_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_)
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => js_call_and_heap_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => js_control_expr(g, expr),
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable JS codegen".to_owned())
        }
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable JS codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in JS codegen".to_owned())
        }
        TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {
            Err("ghost or invalid expression encountered in executable JS codegen".to_owned())
        }
    }
}

fn js_string_lit(s: &str, raw_units: Option<&[u16]>) -> String {
    let Some(units) = raw_units else {
        return format!("\"{}\"", escape_string_lit(s, false));
    };
    let mut out = String::from("\"");
    for &u in units {
        match u {
            0x005C => out.push_str("\\\\"),
            0x0022 => out.push_str("\\\""),
            0x000A => out.push_str("\\n"),
            0x000D => out.push_str("\\r"),
            0x0009 => out.push_str("\\t"),
            u if u < 0x20 || u == 0x7F || (0xD800..=0xDFFF).contains(&u) => {
                let _ = write!(out, "\\u{u:04x}");
            }
            u => {
                if let Some(ch) = char::from_u32(u32::from(u)) {
                    out.push(ch);
                }
            }
        }
    }
    out.push('"');
    out
}

fn js_collection_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, _>>()?;
            if expr.ty.is_string() {
                Ok(format!("[{}].join(\"\")", es.join(", ")))
            } else {
                Ok(format!("[{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = js_expr(g, len)?;
            let is = js_expr(g, init)?;
            Ok(format!(
                "Array.from({{ length: Number({ls}) }}, (_, _i) => ({is})(BigInt(_i)))"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in JS codegen".to_owned());
            }
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("_dafny.set([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("_dafny.ms([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = js_expr(g, inner)?;
            match g.ctx.cp.unwrap_ty(&inner.ty) {
                Ty::Seq(_) => Ok(format!(
                    "_dafny.ms(typeof ({ins}) === \"string\" ? Array.from({ins}) : {ins})"
                )),
                Ty::MultiSet(_) => Ok(ins),
                _ => Ok(format!("_dafny.ms(({ins})._dafnySet)")),
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in JS codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("[{}, {}]", js_expr(g, k)?, js_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!("_dafny.map([{}])", es.join(", ")))
        }
        _ => Err("internal error in js_collection_expr".to_owned()),
    }
}

fn js_chained_rel(
    g: &mut JsGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = js_expr(g, first)?;
        let rs = js_expr(g, &ops[0].1)?;
        return js_binary_parts(g.ctx.cp, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut binds = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = js_expr(g, first)?;
    binds.push(format!("const {first_tmp} = {first_s};"));
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rs = js_expr(g, rhs)?;
            binds.push(format!("const {tmp} = {rs};"));
            checks.push(format!(
                "({})",
                js_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = js_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                js_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!(
        "(() => {{ {} return {}; }})()",
        binds.join(" "),
        checks.join(" && ")
    ))
}

fn js_cast_expr(g: &mut JsGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = js_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("BigInt(({ins}).codePointAt(0) || 0)")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!("String.fromCodePoint(Number({ins}))")),
        (_, Ty::Real) => Ok(format!("Number({ins})")),
        (Ty::Real, Ty::Int | Ty::Nat) => Ok(format!("BigInt(Math.floor({ins}))")),
        _ => Ok(ins),
    }
}

fn js_datatype_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in JS constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in JS datatype".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, JS_RESERVED);
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(_, a)| js_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("{dt_name}.{cname}({})", cargs.join(", ")))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in JS discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in JS discriminator".to_owned());
            };
            let raw_cname = escape_string_lit(&ctor.name, false);
            Ok(format!(
                "({})._tag === \"{raw_cname}\"",
                js_expr(g, receiver)?
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            field_name,
            ..
        } => Ok(format!(
            "({}).{}",
            js_expr(g, receiver)?,
            sanitize_ident(field_name, JS_RESERVED)
        )),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = js_expr(g, receiver)?;
            let mut non_ghost_names = HashSet::new();
            if let Some(dt) = g.ctx.cp.datatypes.get(datatype) {
                for c in &dt.ctors {
                    for p in &c.params {
                        if !p.is_ghost {
                            non_ghost_names.insert(p.name.as_str());
                        }
                    }
                }
            }
            let mut upd_pairs = Vec::new();
            for (k, v) in updates {
                if non_ghost_names.is_empty() || non_ghost_names.contains(k.as_str()) {
                    upd_pairs.push(format!(
                        "{}: {}",
                        sanitize_ident(k, JS_RESERVED),
                        js_expr(g, v)?
                    ));
                }
            }
            if upd_pairs.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!(
                    "Object.freeze({{ ...({r_s}), {} }})",
                    upd_pairs.join(", ")
                ))
            }
        }
        _ => Err("internal error in js_datatype_expr".to_owned()),
    }
}

fn js_call_and_heap_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => js_fn_call_expr(g, *func, receiver.as_deref(), args),
        TypedExprKind::Apply { callee, args } => {
            let cs = js_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| js_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. } => js_index_slice_expr(g, expr),
        TypedExprKind::RealFloor(inner) => {
            Ok(format!("BigInt(Math.floor({}))", js_expr(g, inner)?))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => Ok(format!(
            "({}).{}",
            js_expr(g, receiver)?,
            sanitize_ident(field, JS_RESERVED)
        )),
        TypedExprKind::ArrayLength { receiver, .. } => {
            Ok(format!("_dafny.len({})", js_expr(g, receiver)?))
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => js_new_object(g, *class_id, *ctor_id, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => js_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in js_call_and_heap_expr".to_owned()),
    }
}

fn js_fn_call_expr(
    g: &mut JsGen<'_>,
    func: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    let cargs: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
        .into_iter()
        .map(|a| js_expr(g, a))
        .collect::<Result<_, _>>()?;
    if let Some(recv) = receiver
        && f_hir.is_some_and(|f| !f.is_static)
    {
        Ok(format!(
            "{}.{fname}({})",
            js_expr(g, recv)?,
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

fn js_index_slice_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = js_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0n".to_owned(),
                Some(i) => js_expr(g, i)?,
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapGet({rs}, {i0})")),
                Ty::MultiSet(_) => Ok(format!("_dafny.msCount({rs}, {i0})")),
                _ => Ok(format!("({rs})[Number({i0})]")),
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = js_expr(g, receiver)?;
            let is = js_expr(g, index)?;
            let vs = js_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapUpdate({rs}, {is}, {vs})")),
                Ty::MultiSet(_) => Ok(format!("_dafny.msUpdate({rs}, {is}, {vs})")),
                _ => Ok(format!("_dafny.seqUpdate({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = js_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "0".to_owned(),
                Some(s) => format!("Number({})", js_expr(g, s)?),
            };
            match end.as_ref() {
                None => Ok(format!("({rs}).slice({ss})")),
                Some(e) => Ok(format!("({rs}).slice({ss}, Number({}))", js_expr(g, e)?)),
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = js_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("_dafny.set(({rs})._dafnyMap.map(([k]) => k))")),
                MapMemberKind::Values => {
                    Ok(format!("_dafny.set(({rs})._dafnyMap.map(([, v]) => v))"))
                }
                MapMemberKind::Items => Ok(format!(
                    "_dafny.set(({rs})._dafnyMap.map(([k, v]) => _dafny.tuple(k, v)))"
                )),
            }
        }
        _ => Err("internal error in js_index_slice_expr".to_owned()),
    }
}

fn js_new_object(
    g: &mut JsGen<'_>,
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
            .map(|a| js_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "(() => {{ const {obj} = new {cname}(); {obj}.{mname}({}); return {obj}; }})()",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("new {cname}()"))
    }
}

fn js_new_array(
    g: &mut JsGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        match init {
            None => Ok("_dafny.newArray([])".to_owned()),
            Some(e) => Ok(format!("_dafny.newArray(({}).slice())", js_expr(g, e)?)),
        }
    } else {
        let d0 = match dims.first() {
            None => "0n".to_owned(),
            Some(d) => js_expr(g, d)?,
        };
        if let Some(e) = init {
            let f_s = js_expr(g, e)?;
            Ok(format!(
                "_dafny.newArray(Array.from({{ length: Number({d0}) }}, (_, _i) => ({f_s})(BigInt(_i))))"
            ))
        } else {
            let val = js_default(g.ctx.cp, elem_ty);
            Ok(format!(
                "_dafny.newArray(Array.from({{ length: Number({d0}) }}, () => ({val})))"
            ))
        }
    }
}

fn js_control_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(({}) ? ({}) : ({}))",
            js_expr(g, cond)?,
            js_expr(g, then_branch)?,
            js_expr(g, else_branch)?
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
                    "executable let-such-that (`:|`) expression is not supported in JS codegen"
                        .to_owned(),
                );
            }
            let mut bindings = Vec::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                bindings.push(format!(
                    "const {} = {};",
                    g.ctx.local_name(v),
                    js_expr(g, r)?
                ));
            }
            let bs = js_expr(g, body)?;
            Ok(format!(
                "(() => {{ {} return {bs}; }})()",
                bindings.join(" ")
            ))
        }
        TypedExprKind::Match { scrutinee, cases } => js_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| g.ctx.local_name(p))
                .collect();
            Ok(format!("(({}) => {})", ps.join(", "), js_expr(g, body)?))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                return js_expr(g, inner);
            }
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("  ", 256));
            let res = (|| -> Result<String, String> {
                emit_stmt(g, stmt, &[], None)?;
                js_expr(g, inner)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!("(() => {{ {stmt_s} return {inner_s}; }})()"))
        }
        _ => Err("internal error in js_control_expr".to_owned()),
    }
}

fn js_match_expr(
    g: &mut JsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = js_expr(g, scrutinee)?;
    let sc_var = g.ctx.fresh_tmp("_m");
    let mut out = format!("(({sc_var}) => {{ ");
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = js_pattern_cond(g, &sc_var, &c.pattern, &mut binds)?;
        let kw = if idx == 0 { "if" } else { "else if" };
        let mut decls_s = String::new();
        for (n, e) in &binds {
            let _ = write!(decls_s, "const {n} = {e}; ");
        }
        let body_s = js_expr(g, &c.body)?;
        let _ = write!(out, "{kw} ({cond}) {{ {decls_s}return {body_s}; }} ");
    }
    out.push_str("throw new Error(\"non-exhaustive match\"); })(");
    out.push_str(&sc);
    out.push(')');
    Ok(out)
}

fn js_binary_parts(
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
        BinOp::Equiv | BinOp::Eq => Ok(format!("_dafny.eq({ls}, {rs})")),
        BinOp::Neq => Ok(format!("!_dafny.eq({ls}, {rs})")),
        BinOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) || !({rs}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Lt => match lty {
            Ty::Seq(_) => Ok(format!("_dafny.seqPrefix({ls}, {rs}, true)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(_dafny.len({ls}) < _dafny.len({rs}) && _dafny.setSubset({ls}, {rs}))"
            )),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({ls}, {rs}, true)")),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => Ok(format!("_dafny.seqPrefix({ls}, {rs}, false)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setSubset({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({ls}, {rs}, false)")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(_dafny.len({ls}) > _dafny.len({rs}) && _dafny.setSubset({rs}, {ls}))"
            )),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({rs}, {ls}, true)")),
            _ => Ok(format!("(({ls}) > ({rs}))")),
        },
        BinOp::Ge => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setSubset({rs}, {ls})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({rs}, {ls}, false)")),
            _ => Ok(format!("(({ls}) >= ({rs}))")),
        },
        BinOp::Disjoint => match lty {
            Ty::MultiSet(_) => Ok(format!("(_dafny.len(_dafny.msInter({ls}, {rs})) === 0n)")),
            _ => Ok(format!("(_dafny.len(_dafny.setInter({ls}, {rs})) === 0n)")),
        },
        BinOp::In => match rty {
            Ty::Seq(_) => Ok(format!("_dafny.seqHas({rs}, {ls})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setHas({rs}, {ls})")),
            Ty::MultiSet(_) => Ok(format!("(_dafny.msCount({rs}, {ls}) > 0n)")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapHas({rs}, {ls})")),
            _ => Err("unsupported `in` right-hand type in JS codegen".to_owned()),
        },
        BinOp::NotIn => match rty {
            Ty::Seq(_) => Ok(format!("!_dafny.seqHas({rs}, {ls})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("!_dafny.setHas({rs}, {ls})")),
            Ty::MultiSet(_) => Ok(format!("(_dafny.msCount({rs}, {ls}) === 0n)")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("!_dafny.mapHas({rs}, {ls})")),
            _ => Err("unsupported `!in` right-hand type in JS codegen".to_owned()),
        },
        BinOp::Add => match lty {
            Ty::Seq(_) => Ok(format!("_dafny.concat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setUnion({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msUnion({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapUnion({ls}, {rs})")),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setDiff({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msDiff({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapDiff({ls}, {rs})")),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setInter({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msInter({ls}, {rs})")),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("_dafny.div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("_dafny.mod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("(({ls}) << ({rs}))")),
        BinOp::ShiftRight => Ok(format!("(({ls}) >> ({rs}))")),
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            Err("decreases relation operator is not supported in executable JS codegen".to_owned())
        }
    }
}
