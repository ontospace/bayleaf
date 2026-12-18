use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, NewtypeHir, TraitHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{BinOp, CompKind, ForDir, QuantKind, UnOp};

use crate::CodegenOptions;
use crate::dast::{
    BinderDomain, CompiledProgram, arrow_depth, binder_type_constraints, choose_grounding_ctor,
    collect_class_traits, collect_conjuncts, collect_free_locals, collect_ghost_locals,
    compiled_tuple_indices, disambiguate_top, dt_ctor_display_name, escape_char_lit,
    escape_string_lit, expr_has_tail_fn_call, extract_binder_domain, func_is_compiled,
    is_compiled_noop, is_erasable_wrapper_dt, is_ghost_lhs, is_ghost_stmt, is_instance_ref_const,
    method_is_compiled, order_top_consts, qual_type_name, quantifier_domain_parts, sanitize_ident,
    stmts_have_tail_self_call, tail_call_rewrite_args, tail_fn_assign_call, unwrap_single_assign,
};

const JS_RESERVED: &[&str] = &[
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "let",
    "new",
    "null",
    "return",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "enum",
    "await",
    "implements",
    "interface",
    "package",
    "private",
    "protected",
    "public",
    "static",
    "_dafny",
    "Number",
    "String",
    "Object",
    "Array",
    "Set",
    "Map",
    "BigInt",
    "Math",
    "Error",
    "Boolean",
    "Symbol",
    "Function",
];

#[derive(Clone)]
struct TailTarget {
    id: DefId,
    ret_ids: Vec<LocalId>,
    param_names: Vec<String>,
    has_this: bool,
}

struct JsCtx<'a> {
    cp: &'a CompiledProgram<'a>,
    type_names: HashMap<DefId, String>,
    fn_names: HashMap<DefId, String>,
    method_names: HashMap<DefId, String>,
    const_names: HashMap<DefId, String>,
    locals: HashMap<LocalId, String>,
    ghost_locals: HashSet<LocalId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    loop_labels: Vec<String>,
    pending_loop_label: Option<String>,
    tmp_counter: usize,
    out: String,
    indent: usize,
}

impl<'a> JsCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            let full = qual_type_name(&d.module_path, &d.name);
            type_names.insert(d.id, sanitize_ident(&full, JS_RESERVED));
        }
        for c in &cp.program.classes {
            let full = qual_type_name(&c.module_path, &c.name);
            type_names.insert(c.id, sanitize_ident(&full, JS_RESERVED));
        }
        for t in &cp.program.traits {
            let full = qual_type_name(&t.module_path, &t.name);
            type_names.insert(t.id, sanitize_ident(&full, JS_RESERVED));
        }
        for n in &cp.program.newtypes {
            let full = qual_type_name(&n.module_path, &n.name);
            type_names.insert(n.id, sanitize_ident(&full, JS_RESERVED));
        }
        let mut used_top = HashSet::new();
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            let mut clean = sanitize_ident(&base, JS_RESERVED);
            if f.enclosing_datatype.is_none() && func_is_compiled(f) {
                clean = disambiguate_top(&mut used_top, clean, f.id);
            }
            fn_names.insert(f.id, clean);
        }
        let mut method_names = HashMap::new();
        for m in &cp.program.methods {
            let base = if m.enclosing_datatype.is_some() {
                m.name.clone()
            } else {
                m.full_name.clone()
            };
            let mut clean = if base == "Main" {
                "dafny_Main".to_owned()
            } else if base == "constructor" {
                "__ctor".to_owned()
            } else {
                sanitize_ident(&base, JS_RESERVED)
            };
            if m.enclosing_datatype.is_none() && method_is_compiled(m) {
                clean = disambiguate_top(&mut used_top, clean, m.id);
            }
            method_names.insert(m.id, clean);
        }
        let mut const_names = HashMap::new();
        for c in order_top_consts(cp) {
            let mut clean = sanitize_ident(&c.name, JS_RESERVED);
            clean = disambiguate_top(&mut used_top, clean, c.id);
            const_names.insert(c.id, clean);
        }
        for c in &cp.program.consts {
            const_names
                .entry(c.id)
                .or_insert_with(|| sanitize_ident(&c.name, JS_RESERVED));
        }
        Self {
            cp,
            type_names,
            fn_names,
            method_names,
            const_names,
            locals: HashMap::new(),
            ghost_locals: HashSet::new(),
            type_param_defaults: HashMap::new(),
            this_override: None,
            tail_target: None,
            loop_labels: Vec::new(),
            pending_loop_label: None,
            tmp_counter: 0,
            out: String::with_capacity(8192),
            indent: 0,
        }
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn local_name(&mut self, var: &VarDeclHir) -> String {
        if let Some(existing) = self.locals.get(&var.id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, JS_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, JS_RESERVED), id.0))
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

const JS_PRELUDE: &str = r#""use strict";
const _dafny = {
  char(s) { return { _dafnyChar: s }; },
  charVal(c) { return c && c._dafnyChar !== undefined ? c._dafnyChar : String(c); },
  charCode(c) { return BigInt(_dafny.charVal(c).codePointAt(0) || 0); },
  lazy(fn) { return { _dafnyCo: true, _memo: null, _fn: fn }; },
  force(v) {
    if (v && v._dafnyCo) {
      if (v._memo === null) v._memo = v._fn();
      return v._memo;
    }
    return v;
  },
  eq(a, b) {
    a = _dafny.force(a);
    b = _dafny.force(b);
    if (a === b) return true;
    if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
    if (a._dafnyChar !== undefined && b._dafnyChar !== undefined) return a._dafnyChar === b._dafnyChar;
    if (a._dafnySet && b._dafnySet) {
      return a._dafnySet.length === b._dafnySet.length && a._dafnySet.every((x) => _dafny.setHas(b, x));
    }
    if (a._dafnyMap && b._dafnyMap) {
      return a._dafnyMap.length === b._dafnyMap.length && a._dafnyMap.every(([k, v]) => _dafny.mapHas(b, k) && _dafny.eq(_dafny.mapGet(b, k), v));
    }
    if (a._dafnyMultiSet && b._dafnyMultiSet) {
      return _dafny.msetSubset(a, b) && _dafny.msetSubset(b, a);
    }
    if (a._dafnyMultiSet && b._dafnyMultiSet) {
      return a._dafnyMultiSet.length === b._dafnyMultiSet.length && a._dafnyMultiSet.every(([k, c]) => _dafny.msCount(b, k) === c);
    }
    if (Array.isArray(a) && Array.isArray(b)) {
      return a.length === b.length && a.every((v, i) => _dafny.eq(v, b[i]));
    }
    if (a._dafnyDt && b._dafnyDt) {
      if (a._tag !== b._tag || a._fields.length !== b._fields.length) return false;
      return a._fields.every((k, i) => _dafny.eq(a[k], b[k]));
    }
    return false;
  },
  toString(v) {
    v = _dafny.force(v);
    if (v === null) return "null";
    if (typeof v === "boolean") return v ? "true" : "false";
    if (typeof v === "bigint") return v.toString();
    if (typeof v === "number") return Number.isInteger(v) ? v.toFixed(1) : String(v);
    if (typeof v === "string") return v;
    if (v && v._dafnyChar !== undefined) return "'" + v._dafnyChar + "'";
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
      if (v._unwrapped && v._fields.length === 1) return _dafny.toString(v[v._fields[0]]);
      const label = v._display || (v._dafnyDt + "." + v._tag);
      if (v._isCo || v._fields.length === 0) return label;
      return label + "(" + v._fields.map((k) => _dafny.toString(v[k])).join(", ") + ")";
    }
    if (v && v._dafnyClass) return v._dafnyClass;
    if (Array.isArray(v)) {
      if (v._isTuple) {
        if (v.length === 1) return _dafny.toString(v[0]);
        return "(" + v.map(_dafny.toString).join(", ") + ")";
      }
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
    return r < 0n ? (b > 0n ? q - 1n : q + 1n) : q;
  },
  mod(a, b) {
    const r = a % b;
    return r < 0n ? r + (b < 0n ? -b : b) : r;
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
  seqUpdate(s, idx, val) {
    const i = Number(idx);
    if (typeof s === "string") return s.slice(0, i) + _dafny.charVal(val) + s.slice(i + 1);
    const copy = s.slice();
    copy[i] = val;
    return copy;
  },
  seqHas(s, x) {
    return typeof s === "string" ? s.includes(_dafny.charVal(x)) : s.some((e) => _dafny.eq(e, x));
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
  msCount(m, x) {
    const hit = m._dafnyMultiSet.find(([k]) => _dafny.eq(k, x));
    return hit ? hit[1] : 0n;
  },
  msetNorm(pairs) {
    const res = [];
    for (const [k, c] of pairs) {
      if (c <= 0n) continue;
      const hit = res.find(([ek]) => _dafny.eq(ek, k));
      if (hit) hit[1] += c;
      else res.push([k, c]);
    }
    return { _dafnyMultiSet: res };
  },
  msetAdd(a, b) { return _dafny.msetNorm(a._dafnyMultiSet.concat(b._dafnyMultiSet)); },
  msetSub(a, b) {
    return _dafny.msetNorm(a._dafnyMultiSet.map(([k, c]) => [k, c - _dafny.msCount(b, k)]));
  },
  msetInter(a, b) {
    return _dafny.msetNorm(a._dafnyMultiSet.map(([k, c]) => {
      const bc = _dafny.msCount(b, k);
      return [k, c < bc ? c : bc];
    }));
  },
  msetSubset(a, b) { return a._dafnyMultiSet.every(([k, c]) => c <= _dafny.msCount(b, k)); },
  msetDisjoint(a, b) {
    return a._dafnyMultiSet.every(([k, c]) => c === 0n || _dafny.msCount(b, k) === 0n);
  },
  msetUpdate(m, k, c) {
    const pairs = m._dafnyMultiSet.filter(([ek]) => !_dafny.eq(ek, k));
    if (c > 0n) pairs.push([k, c]);
    return { _dafnyMultiSet: pairs };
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
    let mut ctx = JsCtx::new(cp);
    ctx.out.push_str(JS_PRELUDE);
    ctx.out.push('\n');

    for dt in &cp.program.datatypes {
        emit_datatype(&mut ctx, dt);
    }
    for tr in &cp.program.traits {
        emit_trait(&mut ctx, tr);
    }
    for nt in &cp.program.newtypes {
        emit_newtype(&mut ctx, nt);
    }
    for cls in &cp.program.classes {
        emit_class(&mut ctx, cls);
    }
    emit_sorted_js_consts(&mut ctx, cp);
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

    if opts.test_mode {
        ctx.line("(function _runTests() {");
        ctx.indent += 1;
        ctx.line("let passed = 0; let failed = 0;");
        for tm in ctx.cp.test_methods.clone() {
            let mname = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            ctx.line("try {");
            ctx.indent += 1;
            ctx.line(&format!("{mname}();"));
            ctx.line(&format!("console.log(\"PASS {label}\"); passed += 1;"));
            ctx.indent -= 1;
            ctx.line("} catch (err) {");
            ctx.indent += 1;
            ctx.line(&format!(
                "console.log(\"FAIL {label}: \" + (err && err.message ? err.message : err)); failed += 1;"
            ));
            ctx.indent -= 1;
            ctx.line("}");
        }
        ctx.line("console.log(`Test summary: ${passed} passed, ${failed} failed`);");
        ctx.line("if (failed > 0) process.exitCode = 1;");
        ctx.indent -= 1;
        ctx.line("})();");
    } else if let Some(main_m) = ctx.cp.main_method {
        let mname = ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "[\"\"]"
        } else {
            ""
        };
        ctx.line(&format!("{mname}({arg});"));
    }

    Ok(ctx.out)
}

fn emit_datatype(ctx: &mut JsCtx<'_>, dt: &DatatypeHir) {
    let dt_name = ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(ctx.cp, dt);
    let unwrapped_prop = if unwrapped { ", _unwrapped: true" } else { "" };
    let co_prop = if dt.is_codatatype {
        ", _isCo: true"
    } else {
        ""
    };
    ctx.line(&format!("class {dt_name} {{"));
    ctx.indent += 1;
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, JS_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let display_name = escape_string_lit(&dt_ctor_display_name(dt, &ctor.name), false);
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
        let props: Vec<String> = non_ghost.iter().map(ToString::to_string).collect();
        let params_s = non_ghost.join(", ");
        let body_props = if props.is_empty() {
            String::new()
        } else {
            format!(", {}", props.join(", "))
        };
        ctx.line(&format!(
            "static {cname}({params_s}) {{ return Object.freeze(Object.assign(Object.create({dt_name}.prototype), {{ _dafnyDt: \"{dt_name}\", _tag: \"{raw_cname}\", _display: \"{display_name}\"{unwrapped_prop}{co_prop}, _fields: [{}]{body_props} }})); }}",
            fields_arr.join(", ")
        ));
    }
    for c in &ctx.cp.program.consts {
        if !c.is_ghost
            && !c.is_static
            && c.enclosing_type == Some(dt.id)
            && is_instance_ref_const(ctx.cp, c.id).is_some()
        {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            let val = if let Some(e) = &c.init {
                js_expr(ctx, e)
            } else {
                js_default(ctx, &c.ty)
            };
            ctx.line(&format!("get {fname}() {{ return {val}; }}"));
        }
    }
    for fid in &dt.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            emit_function(ctx, f, true);
        }
    }
    for mid in &dt.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
        {
            emit_method(ctx, m, true);
        }
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_trait(ctx: &mut JsCtx<'_>, tr: &TraitHir) {
    let tname = ctx.ty_name(tr.id);
    ctx.line(&format!("class {tname} {{"));
    ctx.indent += 1;
    for fid in &tr.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && f.is_static
            && func_is_compiled(f)
        {
            emit_function(ctx, f, true);
        }
    }
    for mid in &tr.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && m.is_static
            && method_is_compiled(m)
            && m.body.is_some()
        {
            emit_method(ctx, m, true);
        }
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_newtype(ctx: &mut JsCtx<'_>, nt: &NewtypeHir) {
    let nname = ctx.ty_name(nt.id);
    ctx.line(&format!("class {nname} {{"));
    ctx.indent += 1;
    for fid in &nt.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            emit_function_ex(ctx, f, true, !f.is_static);
        }
    }
    for mid in &nt.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
            && m.body.is_some()
        {
            emit_method_ex(ctx, m, true, !m.is_static);
        }
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_class(ctx: &mut JsCtx<'_>, cls: &ClassHir) {
    let cname = ctx.ty_name(cls.id);
    let traits = collect_class_traits(ctx.cp, cls);
    ctx.line(&format!("class {cname} {{"));
    ctx.indent += 1;
    emit_class_ctor(ctx, cls, &cname, &traits);
    emit_class_members(ctx, cls, &traits);
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_class_ctor(ctx: &mut JsCtx<'_>, cls: &ClassHir, cname: &str, traits: &[&TraitHir]) {
    let display_cls = if cls.module_path.is_empty() {
        format!("_module.{}", cls.name)
    } else {
        format!("{}.{}", cls.module_path.join("."), cls.name)
    };
    let display_esc = escape_string_lit(&display_cls, false);
    ctx.line("constructor() {");
    ctx.indent += 1;
    ctx.line(&format!("this._dafnyClass = \"{display_esc}\";"));
    let mut runtime_types = vec![format!("\"{}\"", escape_string_lit(cname, false))];
    for tr in traits {
        runtime_types.push(format!(
            "\"{}\"",
            escape_string_lit(&ctx.ty_name(tr.id), false)
        ));
    }
    ctx.line(&format!(
        "this._dafnyTypes = new Set([{}]);",
        runtime_types.join(", ")
    ));
    let mut seen_fields = HashSet::new();
    for fld in cls
        .fields
        .iter()
        .chain(traits.iter().flat_map(|t| t.fields.iter()))
    {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, JS_RESERVED);
            if seen_fields.insert(fname.clone()) {
                let fdef = js_default(ctx, &fld.ty);
                ctx.line(&format!("this.{fname} = {fdef};"));
            }
        }
    }
    let owner_ids: Vec<DefId> = std::iter::once(cls.id)
        .chain(traits.iter().map(|t| t.id))
        .collect();
    for oid in owner_ids {
        let inst_consts: Vec<&ConstHir> = ctx
            .cp
            .program
            .consts
            .iter()
            .filter(|c| !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid))
            .collect();
        for c in inst_consts {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            if seen_fields.insert(fname.clone()) {
                let val = if let Some(e) = &c.init {
                    js_expr(ctx, e)
                } else {
                    js_default(ctx, &c.ty)
                };
                ctx.line(&format!("this.{fname} = {val};"));
            }
        }
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_class_members(ctx: &mut JsCtx<'_>, cls: &ClassHir, traits: &[&TraitHir]) {
    let mut seen_fns = HashSet::new();
    for fid in &cls.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            seen_fns.insert(ctx.fn_name(*fid));
            emit_function(ctx, f, true);
        }
    }
    for tr in traits {
        for fid in &tr.functions {
            if let Some(f) = ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && func_is_compiled(f)
                && seen_fns.insert(ctx.fn_name(*fid))
            {
                emit_function(ctx, f, true);
            }
        }
    }
    let mut seen_methods = HashSet::new();
    for mid in &cls.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
        {
            seen_methods.insert(ctx.method_name(*mid));
            emit_method(ctx, m, true);
        }
    }
    for tr in traits {
        for mid in &tr.methods {
            if let Some(m) = ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && method_is_compiled(m)
                && m.body.is_some()
                && seen_methods.insert(ctx.method_name(*mid))
            {
                emit_method(ctx, m, true);
            }
        }
    }
}

fn emit_const(ctx: &mut JsCtx<'_>, c: &ConstHir) {
    let name = ctx.const_name(c.id);
    let e = match &c.init {
        Some(init) => js_expr(ctx, init),
        None => js_default(ctx, &c.ty),
    };
    ctx.line(&format!("const {name} = {e};"));
}

fn emit_function(ctx: &mut JsCtx<'_>, f: &FunctionHir, in_class: bool) {
    emit_function_ex(ctx, f, in_class, false);
}

fn emit_function_ex(ctx: &mut JsCtx<'_>, f: &FunctionHir, in_class: bool, newtype_inst: bool) {
    ctx.locals.clear();
    let prev_td = std::mem::take(&mut ctx.type_param_defaults);
    let prev_this = ctx.this_override.take();
    let prev_tail = ctx.tail_target.take();
    ctx.ghost_locals = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        collect_ghost_locals(&f.params, &rets, stmts)
    });
    let fname = ctx.fn_name(f.id);
    let mut params: Vec<String> = Vec::new();
    if newtype_inst {
        params.push("_this".to_owned());
        ctx.this_override = Some("_this".to_owned());
    }
    for tp in &f.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            ctx.type_param_defaults.insert(tp.id, td.clone());
            params.push(td);
        }
    }
    let param_names: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| ctx.local_name(p))
        .collect();
    params.extend(param_names.iter().cloned());
    let prefix = if in_class {
        if f.is_static || newtype_inst {
            "static "
        } else {
            ""
        }
    } else {
        "function "
    };
    ctx.line(&format!("{prefix}{fname}({}) {{", params.join(", ")));
    ctx.indent += 1;
    let has_this = in_class && !f.is_static;
    emit_function_body(ctx, f, has_this, newtype_inst, param_names);
    ctx.indent -= 1;
    ctx.line("}");
    ctx.type_param_defaults = prev_td;
    ctx.this_override = prev_this;
    ctx.tail_target = prev_tail;
}

fn emit_function_body(
    ctx: &mut JsCtx<'_>,
    f: &FunctionHir,
    has_this: bool,
    newtype_inst: bool,
    param_names: Vec<String>,
) {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<&VarDeclHir> = f.return_var.iter().collect();
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        for rv in &rets {
            let rname = ctx.local_name(rv);
            let def = js_default(ctx, &rv.ty);
            ctx.line(&format!("let {rname} = {def};"));
        }
        let is_tail = stmts_have_tail_self_call(ctx.cp, &ctx.ghost_locals, f.id, &ret_ids, stmts);
        if is_tail {
            if has_this && !newtype_inst {
                ctx.line("let _this = this;");
                ctx.this_override = Some("_this".to_owned());
            }
            ctx.tail_target = Some(TailTarget {
                id: f.id,
                ret_ids,
                param_names,
                has_this,
            });
            ctx.line("while (true) {");
            ctx.indent += 1;
        }
        emit_stmt_seq(ctx, stmts, &rets, is_tail);
        if is_tail {
            if let Some(rv) = &f.return_var {
                let rname = ctx.local_name(rv);
                ctx.line(&format!("return {rname};"));
            }
            ctx.indent -= 1;
            ctx.line("}");
        } else if let Some(rv) = &f.return_var {
            let rname = ctx.local_name(rv);
            ctx.line(&format!("return {rname};"));
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) {
            if has_this && !newtype_inst {
                ctx.line("let _this = this;");
                ctx.this_override = Some("_this".to_owned());
            }
            let tail = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names,
                has_this,
            };
            ctx.line("while (true) {");
            ctx.indent += 1;
            emit_js_tail_fn_expr(ctx, body, &tail);
            ctx.indent -= 1;
            ctx.line("}");
        } else {
            let b = js_expr(ctx, body);
            ctx.line(&format!("return {b};"));
        }
    } else {
        let def = js_default(ctx, &f.return_ty);
        ctx.line(&format!("return {def};"));
    }
}

fn emit_method(ctx: &mut JsCtx<'_>, m: &MethodHir, in_class: bool) {
    emit_method_ex(ctx, m, in_class, false);
}

fn emit_method_ex(ctx: &mut JsCtx<'_>, m: &MethodHir, in_class: bool, newtype_inst: bool) {
    ctx.locals.clear();
    let prev_td = std::mem::take(&mut ctx.type_param_defaults);
    let prev_this = ctx.this_override.take();
    let prev_tail = ctx.tail_target.take();
    ctx.ghost_locals =
        collect_ghost_locals(&m.params, &m.returns, m.body.as_deref().unwrap_or(&[]));
    let mname = ctx.method_name(m.id);
    let mut params: Vec<String> = Vec::new();
    if newtype_inst {
        params.push("_this".to_owned());
        ctx.this_override = Some("_this".to_owned());
    }
    for tp in &m.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            ctx.type_param_defaults.insert(tp.id, td.clone());
            params.push(td);
        }
    }
    let param_names: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| ctx.local_name(p))
        .collect();
    params.extend(param_names.iter().cloned());
    let prefix = if in_class {
        if m.is_static || newtype_inst {
            "static "
        } else {
            ""
        }
    } else {
        "function "
    };
    ctx.line(&format!("{prefix}{mname}({}) {{", params.join(", ")));
    ctx.indent += 1;
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_ids: Vec<LocalId> = non_ghost_rets.iter().map(|r| r.id).collect();
    for r in &non_ghost_rets {
        let rname = ctx.local_name(r);
        let def = js_default(ctx, &r.ty);
        ctx.line(&format!("let {rname} = {def};"));
    }
    let has_this = in_class && !m.is_static;
    let body = m.body.as_deref().unwrap_or(&[]);
    let is_tail = stmts_have_tail_self_call(ctx.cp, &ctx.ghost_locals, m.id, &ret_ids, body);
    if is_tail {
        if has_this && !newtype_inst {
            ctx.line("let _this = this;");
            ctx.this_override = Some("_this".to_owned());
        }
        ctx.tail_target = Some(TailTarget {
            id: m.id,
            ret_ids,
            param_names,
            has_this,
        });
        ctx.line("while (true) {");
        ctx.indent += 1;
    }
    emit_stmt_seq(ctx, body, &non_ghost_rets, is_tail);
    if non_ghost_rets.len() == 1 {
        let r = ctx.local_name(non_ghost_rets[0]);
        ctx.line(&format!("return {r};"));
    } else if non_ghost_rets.len() > 1 {
        let rs: Vec<String> = non_ghost_rets.iter().map(|r| ctx.local_name(r)).collect();
        ctx.line(&format!("return [{}];", rs.join(", ")));
    } else if is_tail {
        ctx.line("return;");
    }
    if is_tail {
        ctx.indent -= 1;
        ctx.line("}");
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.type_param_defaults = prev_td;
    ctx.this_override = prev_this;
    ctx.tail_target = prev_tail;
}

fn emit_stmt_seq(
    ctx: &mut JsCtx<'_>,
    stmts: &[TypedStmt],
    ret_vars: &[&VarDeclHir],
    in_tail: bool,
) {
    let last_exec = if in_tail {
        stmts
            .iter()
            .rposition(|s| !is_compiled_noop(ctx.cp, &ctx.ghost_locals, s))
    } else {
        None
    };
    for (idx, s) in stmts.iter().enumerate() {
        let stmt_tail = last_exec == Some(idx);
        emit_stmt_impl(ctx, s, ret_vars, stmt_tail);
    }
}

fn emit_stmt(ctx: &mut JsCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
    emit_stmt_impl(ctx, stmt, ret_vars, false);
}

#[allow(clippy::too_many_lines)]
fn emit_stmt_impl(ctx: &mut JsCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir], in_tail: bool) {
    if is_ghost_stmt(stmt) || is_compiled_noop(ctx.cp, &ctx.ghost_locals, stmt) {
        return;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            emit_stmt_seq(ctx, stmts, ret_vars, in_tail);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            let exec_vars: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
            if exec_vars.is_empty() {
                return;
            }
            if let Some(TypedVarInit::Assign(rhss)) = init
                && exec_vars.len() == rhss.len()
            {
                for (v, r) in exec_vars.iter().zip(rhss.iter()) {
                    let vn = ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => js_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => js_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("let {vn} = {rs};"));
                }
            } else {
                for v in &exec_vars {
                    let vn = ctx.local_name(v);
                    let def = js_default(ctx, &v.ty);
                    ctx.line(&format!("let {vn} = {def};"));
                }
                if let Some(TypedVarInit::SuchThat { predicate, .. }) = init {
                    let target_vars: Vec<(LocalId, String, Ty)> = exec_vars
                        .iter()
                        .map(|v| (v.id, ctx.local_name(v), v.ty.clone()))
                        .collect();
                    if !target_vars.is_empty() {
                        emit_js_such_that_multi(ctx, &target_vars, predicate);
                    }
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            if in_tail
                && let Some(tt) = ctx.tail_target.clone()
                && let Some((recv, fn_args)) =
                    tail_fn_assign_call(ctx.cp, &ctx.ghost_locals, tt.id, &tt.ret_ids, lhs, rhs)
            {
                let f_hir = ctx.cp.functions.get(&tt.id).copied();
                let mut new_vals = Vec::new();
                for (idx, a) in fn_args.iter().enumerate() {
                    if f_hir.is_none_or(|f| f.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                        new_vals.push(js_expr(ctx, a));
                    }
                }
                emit_js_tail_continue(ctx, &tt, recv, &new_vals);
                return;
            }
            let pairs: Vec<(&TypedAssignLhs, &TypedAssignRhs)> = lhs
                .iter()
                .zip(rhs.iter())
                .filter(|(l, _)| !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l))
                .collect();
            let mut tmps = Vec::with_capacity(pairs.len());
            for (l, r) in &pairs {
                let tmp = format!("_rhs_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                let rs = match r {
                    TypedAssignRhs::Expr(e) => js_expr(ctx, e),
                    TypedAssignRhs::Havoc(_) => {
                        let ty = match l {
                            TypedAssignLhs::Local(_, _, t, _)
                            | TypedAssignLhs::Field { ty: t, .. }
                            | TypedAssignLhs::Index { ty: t, .. } => t,
                        };
                        js_default(ctx, ty)
                    }
                };
                ctx.line(&format!("const {tmp} = {rs};"));
                tmps.push(tmp);
            }
            for ((l, _), t) in pairs.into_iter().zip(tmps.iter()) {
                emit_single_lhs_assign(ctx, l, t);
            }
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            outs,
            ..
        } => {
            let mname = ctx.method_name(*method);
            let m_hir = ctx.cp.methods.get(method).copied();
            if m_hir.is_some_and(|m| m.is_ghost) {
                return;
            }
            if in_tail
                && let Some(tt) = ctx.tail_target.clone()
                && tail_call_rewrite_args(
                    ctx.cp,
                    &ctx.ghost_locals,
                    tt.id,
                    &tt.ret_ids,
                    outs,
                    *method,
                    &[],
                )
            {
                let mut new_vals = Vec::new();
                for (idx, a) in args.iter().enumerate() {
                    if m_hir.is_none_or(|m| m.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                        new_vals.push(js_expr(ctx, a));
                    }
                }
                emit_js_tail_continue(ctx, &tt, receiver.as_ref(), &new_vals);
                return;
            }
            let mut cargs = js_tp_default_args(
                ctx,
                m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
                type_args,
            );
            cargs.extend(
                args.iter()
                    .enumerate()
                    .filter(|(idx, _)| {
                        m_hir.is_none_or(|m| m.params.get(*idx).is_none_or(|p| !p.is_ghost))
                    })
                    .map(|(_, a)| js_expr(ctx, a)),
            );
            let call = js_member_call_expr(
                ctx,
                &mname,
                m_hir.and_then(|m| m.enclosing_datatype),
                m_hir.is_none_or(|m| m.is_static),
                receiver.as_ref(),
                &cargs,
            );
            let total_ret_slots = m_hir.map_or(outs.len(), |m| {
                m.returns.iter().filter(|r| !r.is_ghost).count()
            });
            let mut assigns = Vec::new();
            let mut slot = 0_usize;
            for (idx, l) in outs.iter().enumerate() {
                if m_hir.is_some_and(|m| m.returns.get(idx).is_some_and(|r| r.is_ghost)) {
                    continue;
                }
                if !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l) {
                    assigns.push((slot, l));
                }
                slot += 1;
            }
            if total_ret_slots == 0 || assigns.is_empty() {
                ctx.line(&format!("{call};"));
            } else if total_ret_slots == 1 {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("const {tmp} = {call};"));
                emit_single_lhs_assign(ctx, assigns[0].1, &tmp);
            } else {
                let tmp = format!("_call_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("const {tmp} = {call};"));
                for (s_idx, l) in assigns {
                    emit_single_lhs_assign(ctx, l, &format!("{tmp}[{s_idx}]"));
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = js_expr(ctx, e);
            ctx.line(&format!("{es};"));
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| js_expr(ctx, c));
            ctx.line(&format!("if ({cs}) {{"));
            ctx.indent += 1;
            emit_stmt_seq(ctx, then_branch, ret_vars, in_tail);
            ctx.indent -= 1;
            if let Some(el) = else_branch {
                ctx.line("} else {");
                ctx.indent += 1;
                emit_stmt_impl(ctx, el, ret_vars, in_tail);
                ctx.indent -= 1;
            }
            ctx.line("}");
        }
        TypedStmtKind::IfCase { cases } => {
            for (idx, (guard, body, _)) in cases.iter().enumerate() {
                let gs = js_expr(ctx, guard);
                let kw = if idx == 0 { "if" } else { "} else if" };
                ctx.line(&format!("{kw} ({gs}) {{"));
                ctx.indent += 1;
                emit_stmt_seq(ctx, body, ret_vars, in_tail);
                ctx.indent -= 1;
            }
            if !cases.is_empty() {
                ctx.line("}");
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            let lbl = ctx.pending_loop_label.take().unwrap_or_else(|| {
                let id = format!("_loop_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                id
            });
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| js_expr(ctx, c));
            ctx.loop_labels.push(lbl.clone());
            ctx.line(&format!("{lbl}: while ({cs}) {{"));
            ctx.indent += 1;
            if let Some(b) = body {
                for s in b {
                    emit_stmt(ctx, s, ret_vars);
                }
            }
            ctx.indent -= 1;
            ctx.line("}");
            ctx.loop_labels.pop();
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let lbl = ctx.pending_loop_label.take().unwrap_or_else(|| {
                let id = format!("_loop_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                id
            });
            let vn = ctx.local_name(var);
            let ss = js_expr(ctx, start);
            ctx.line(&format!("let {vn} = {ss};"));
            ctx.loop_labels.push(lbl.clone());
            if let Some(end_e) = end {
                let es = js_expr(ctx, end_e);
                let lim = format!("_end_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                ctx.line(&format!("const {lim} = {es};"));
                if *dir == ForDir::To {
                    ctx.line(&format!("{lbl}: for (; {vn} < {lim}; {vn} += 1n) {{"));
                } else {
                    ctx.line(&format!("{lbl}: for (; {vn} > {lim}; ) {{"));
                    ctx.line(&format!("  {vn} -= 1n;"));
                }
            } else if *dir == ForDir::To {
                ctx.line(&format!("{lbl}: for (; ; {vn} += 1n) {{"));
            } else {
                ctx.line(&format!("{lbl}: for (; ; ) {{"));
                ctx.line(&format!("  {vn} -= 1n;"));
            }
            ctx.indent += 1;
            if let Some(b) = body {
                for s in b {
                    emit_stmt(ctx, s, ret_vars);
                }
            }
            ctx.indent -= 1;
            ctx.line("}");
            ctx.loop_labels.pop();
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let sc_tmp = format!("_m_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            let raw_sc = js_expr(ctx, scrutinee);
            let sc = if is_codatatype_ty(ctx.cp, &scrutinee.ty) {
                format!("_dafny.force({raw_sc})")
            } else {
                raw_sc
            };
            ctx.line(&format!("const {sc_tmp} = {sc};"));
            for (idx, c) in cases.iter().enumerate() {
                let mut bindings = Vec::new();
                let cond = js_pattern_cond(ctx, &sc_tmp, &c.pattern, &mut bindings);
                let kw = if idx == 0 { "if" } else { "} else if" };
                ctx.line(&format!("{kw} ({cond}) {{"));
                ctx.indent += 1;
                for (name, val_expr) in bindings {
                    ctx.line(&format!("let {name} = {val_expr};"));
                }
                emit_stmt_seq(ctx, &c.body, ret_vars, in_tail);
                ctx.indent -= 1;
            }
            if !cases.is_empty() {
                ctx.line("}");
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            let es = js_expr(ctx, expr);
            match msg {
                Some(m) => {
                    let ms = js_expr(ctx, m);
                    ctx.line(&format!("_dafny.expect({es}, {ms});"));
                }
                None => ctx.line(&format!("_dafny.expect({es});")),
            }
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
                    ctx.line(&format!("return [{}];", rs.join(", ")));
                }
            } else if values.len() == 1 {
                let v = js_expr(ctx, &values[0]);
                ctx.line(&format!("return {v};"));
            } else {
                let vs: Vec<String> = values.iter().map(|v| js_expr(ctx, v)).collect();
                ctx.line(&format!("return [{}];", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { label, count } => {
            if let Some(l) = label {
                ctx.line(&format!("break L_{};", sanitize_ident(l, JS_RESERVED)));
            } else if *count > 1 && ctx.loop_labels.len() >= *count {
                let target = &ctx.loop_labels[ctx.loop_labels.len() - *count];
                ctx.line(&format!("break {target};"));
            } else {
                ctx.line("break;");
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if let Some(l) = label {
                ctx.line(&format!("continue L_{};", sanitize_ident(l, JS_RESERVED)));
            } else if *count > 1 && ctx.loop_labels.len() >= *count {
                let target = &ctx.loop_labels[ctx.loop_labels.len() - *count];
                ctx.line(&format!("continue {target};"));
            } else {
                ctx.line("continue;");
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            let lbl = format!("L_{}", sanitize_ident(label, JS_RESERVED));
            if matches!(
                stmt.kind,
                TypedStmtKind::While { .. } | TypedStmtKind::For { .. }
            ) {
                let prev = ctx.pending_loop_label.replace(lbl);
                emit_stmt_impl(ctx, stmt, ret_vars, in_tail);
                ctx.pending_loop_label = prev;
            } else {
                ctx.line(&format!("{lbl}: {{"));
                ctx.indent += 1;
                emit_stmt_impl(ctx, stmt, ret_vars, in_tail);
                ctx.indent -= 1;
                ctx.line("}");
            }
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| js_expr(ctx, a)).collect();
            ctx.line(&format!("_dafny.print({});", ps.join(", ")));
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let mut target_vars = Vec::new();
            for l in lhs {
                if !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l)
                    && let TypedAssignLhs::Local(id, name, ty, _) = l
                {
                    target_vars.push((*id, ctx.lookup_local(*id, name), ty.clone()));
                }
            }
            if !target_vars.is_empty() {
                emit_js_such_that_multi(ctx, &target_vars, predicate);
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            body: Some(stmts),
            ..
        } if !stmts
            .iter()
            .all(|s| is_compiled_noop(ctx.cp, &ctx.ghost_locals, s)) =>
        {
            emit_js_forall(ctx, binders, range.as_ref(), stmts, ret_vars);
        }
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => {}
    }
}

fn emit_single_lhs_assign(ctx: &mut JsCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = ctx.lookup_local(*id, name);
            ctx.line(&format!("{lname} = {val};"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = js_expr(ctx, receiver);
            let fn_s = sanitize_ident(field, JS_RESERVED);
            ctx.line(&format!("{rs}.{fn_s} = {val};"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = js_expr(ctx, receiver);
            let idx_chain = js_index_chain(ctx, indices);
            ctx.line(&format!("{rs}{idx_chain} = {val};"));
        }
    }
}

fn js_pattern_cond(
    ctx: &mut JsCtx<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String)>,
) -> String {
    match pat {
        TypedPattern::Wildcard(_, _) => "true".to_owned(),
        TypedPattern::Var(v) => {
            let vn = ctx.local_name(v);
            bindings.push((vn, scrut.to_owned()));
            "true".to_owned()
        }
        TypedPattern::Lit(e) => {
            let ls = js_expr(ctx, e);
            format!("_dafny.eq({scrut}, {ls})")
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "false".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "false".to_owned();
            };
            let raw_cname = escape_string_lit(&ctor.name, false);
            let sc_s = if dt.is_codatatype {
                format!("_dafny.force({scrut})")
            } else {
                scrut.to_owned()
            };
            let mut conds = vec![format!("({sc_s} && {sc_s}._tag === \"{raw_cname}\")")];
            for (f, subpat) in ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
            {
                let fname = sanitize_ident(&f.name, JS_RESERVED);
                let field_access = format!("{sc_s}.{fname}");
                conds.push(js_pattern_cond(ctx, &field_access, subpat, bindings));
            }
            conds.join(" && ")
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!("Array.isArray({scrut})")];
            if let Some(ids) = compiled_tuple_indices(ctx.cp, ty) {
                for (c_idx, orig_idx) in ids.into_iter().enumerate() {
                    if let Some(subpat) = elems.get(orig_idx) {
                        let elem_access = format!("{scrut}[{c_idx}]");
                        conds.push(js_pattern_cond(ctx, &elem_access, subpat, bindings));
                    }
                }
            } else {
                for (idx, subpat) in elems.iter().enumerate() {
                    let elem_access = format!("{scrut}[{idx}]");
                    conds.push(js_pattern_cond(ctx, &elem_access, subpat, bindings));
                }
            }
            conds.join(" && ")
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = js_pattern_cond(ctx, scrut, left, &mut lb);
            let mut rb = Vec::new();
            let rc = js_pattern_cond(ctx, scrut, right, &mut rb);
            format!("(({lc}) || ({rc}))")
        }
    }
}

fn js_default(ctx: &mut JsCtx<'_>, ty: &Ty) -> String {
    js_default_at(ctx, ty, 0)
}

fn js_default_at(ctx: &mut JsCtx<'_>, ty: &Ty, depth: usize) -> String {
    if depth >= 6 {
        return "null".to_owned();
    }
    let cp = ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return js_expr(ctx, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return js_expr(ctx, w);
            }
        }
        Ty::Ghost(inner) => return js_default_at(ctx, inner, depth),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0n".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "_dafny.char(\"D\")".to_owned(),
        Ty::TypeParam { id, .. } => ctx
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "null".to_owned()),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "[]".to_owned()
            }
        }
        Ty::Set(_) | Ty::ISet(_) => "_dafny.set([])".to_owned(),
        Ty::MultiSet(_) => "_dafny.ms([])".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "_dafny.map([])".to_owned(),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(js_default_at(ctx, e, depth + 1));
                }
            }
            format!("_dafny.tuple({})", ds.join(", "))
        }
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = cp.datatypes.get(id).copied() else {
                return "null".to_owned();
            };
            let Some(ctor) = choose_grounding_ctor(cp, dt) else {
                return "null".to_owned();
            };
            let dt_name = ctx.ty_name(dt.id);
            let cname = sanitize_ident(&ctor.name, JS_RESERVED);
            let tp_map: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let mut ctor_args = Vec::new();
            for p in &ctor.params {
                if !p.is_ghost {
                    let pty = if tp_map.is_empty() {
                        p.ty.clone()
                    } else {
                        p.ty.substitute_params(&tp_map)
                    };
                    ctor_args.push(js_default_at(ctx, &pty, depth + 1));
                }
            }
            let call = format!("{dt_name}.{cname}({})", ctor_args.join(", "));
            if dt.is_codatatype {
                format!("_dafny.lazy(() => {call})")
            } else {
                call
            }
        }
        Ty::Arrow { params, ret, .. } => {
            let mut pnames = Vec::new();
            for p in params {
                if !matches!(p, Ty::Ghost(_)) {
                    pnames.push(format!("_p{}", pnames.len()));
                }
            }
            let rdef = js_default_at(ctx, ret, depth + 1);
            format!("(({}) => {rdef})", pnames.join(", "))
        }
        _ => "null".to_owned(),
    }
}

#[allow(clippy::too_many_lines)]
fn js_expr(ctx: &mut JsCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => b.to_string(),
        TypedExprKind::IntLit(s) => format!("{}n", clean_js_int_lit(s)),
        TypedExprKind::RealLit(s) => clean_js_real_lit(s),
        TypedExprKind::CharLit(s, raw_unit) => raw_unit.as_ref().map_or_else(
            || format!("_dafny.char(\"{}\")", escape_char_lit(s, false)),
            |u| format!("_dafny.char(\"\\u{u:04x}\")"),
        ),
        TypedExprKind::StringLit(s, raw_units) => raw_units.as_ref().map_or_else(
            || format!("\"{}\"", escape_string_lit(s, false)),
            |units| {
                use std::fmt::Write as _;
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
            },
        ),
        TypedExprKind::Local(id, name) => ctx.lookup_local(*id, name),
        TypedExprKind::ConstRef(id, _, receiver) => {
            if let Some(c) = is_instance_ref_const(ctx.cp, *id) {
                let fname = sanitize_ident(&c.name, JS_RESERVED);
                if let Some(rec) = receiver {
                    format!("({}).{fname}", js_expr(ctx, rec))
                } else {
                    let recv = ctx.this_override.as_deref().unwrap_or("this");
                    format!("{recv}.{fname}")
                }
            } else {
                ctx.const_name(*id)
            }
        }
        TypedExprKind::This => ctx
            .this_override
            .clone()
            .unwrap_or_else(|| "this".to_owned()),
        TypedExprKind::Null => "null".to_owned(),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = if let Some(ids) = compiled_tuple_indices(ctx.cp, &expr.ty) {
                ids.into_iter()
                    .filter_map(|i| elems.get(i).map(|e| js_expr(ctx, e)))
                    .collect()
            } else {
                elems.iter().map(|e| js_expr(ctx, e)).collect()
            };
            format!("_dafny.tuple({})", es.join(", "))
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            format!("({})[{mapped}]", js_expr(ctx, receiver))
        }
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems.iter().map(|e| js_expr(ctx, e)).collect();
            if expr.ty.is_string() {
                format!("[{}].map(_dafny.charVal).join(\"\")", es.join(", "))
            } else {
                format!("[{}]", es.join(", "))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = js_expr(ctx, len);
            let is = js_expr(ctx, init);
            let arr =
                format!("Array.from({{ length: Number({ls}) }}, (_, _i) => ({is})(BigInt(_i)))");
            if expr.ty.is_string() {
                format!("{arr}.map(_dafny.charVal).join(\"\")")
            } else {
                arr
            }
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            let es: Vec<String> = elems.iter().map(|e| js_expr(ctx, e)).collect();
            format!("_dafny.set([{}])", es.join(", "))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems.iter().map(|e| js_expr(ctx, e)).collect();
            format!("_dafny.ms([{}])", es.join(", "))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = js_expr(ctx, inner);
            match ctx.cp.unwrap_ty(&inner.ty) {
                Ty::Seq(elem) if matches!(ctx.cp.unwrap_ty(elem), Ty::Char) => {
                    format!(
                        "_dafny.ms(typeof ({ins}) === \"string\" ? Array.from({ins}, _dafny.char) : {ins})"
                    )
                }
                Ty::Seq(_) => format!("_dafny.ms({ins})"),
                _ => format!("_dafny.ms(({ins})._dafnySet)"),
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("[{}, {}]", js_expr(ctx, k), js_expr(ctx, v)))
                .collect();
            format!("_dafny.map([{}])", es.join(", "))
        }
        TypedExprKind::Cardinality(inner) => format!("_dafny.len({})", js_expr(ctx, inner)),
        TypedExprKind::Unary { op, expr: inner } => {
            let ins = js_expr(ctx, inner);
            let res = match op {
                UnOp::Not => format!("!({ins})"),
                UnOp::Neg => format!("-({ins})"),
                UnOp::BitNot => format!("~({ins})"),
            };
            if matches!(op, UnOp::Neg | UnOp::BitNot) {
                js_mask_bv(&res, &expr.ty, ctx.cp)
            } else {
                res
            }
        }
        TypedExprKind::Binary { op, left, right } => js_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", js_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" && ")
        }
        TypedExprKind::Cast { expr: inner, to } => {
            let ins = js_expr(ctx, inner);
            let to_u = ctx.cp.unwrap_ty(to);
            match (ctx.cp.unwrap_ty(&inner.ty), to_u) {
                (Ty::Char, Ty::BitVec(_)) => {
                    let code = format!("_dafny.charCode({ins})");
                    js_mask_bv(&code, to, ctx.cp)
                }
                (Ty::Char, Ty::Int | Ty::Nat) => format!("_dafny.charCode({ins})"),
                (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::Char) => {
                    format!("_dafny.char(String.fromCodePoint(Number({ins})))")
                }
                (Ty::Char, Ty::Real) => format!("Number(_dafny.charCode({ins}))"),
                (_, Ty::Real) => format!("Number({ins})"),
                (Ty::Real, Ty::BitVec(_)) => {
                    let v = format!("BigInt(Math.floor({ins}))");
                    js_mask_bv(&v, to, ctx.cp)
                }
                (Ty::Real, Ty::Int | Ty::Nat) => format!("BigInt(Math.floor({ins}))"),
                (_, Ty::BitVec(_)) => js_mask_bv(&ins, to, ctx.cp),
                _ => ins,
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
                return "null".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "null".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, JS_RESERVED);
            let cargs: Vec<String> = ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
                .map(|(_, a)| js_expr(ctx, a))
                .collect();
            let call = format!("{dt_name}.{cname}({})", cargs.join(", "));
            if dt.is_codatatype {
                format!("_dafny.lazy(() => {call})")
            } else {
                call
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "false".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "false".to_owned();
            };
            let raw_cname = escape_string_lit(&ctor.name, false);
            let rs = js_expr(ctx, receiver);
            let recv_s = if dt.is_codatatype {
                format!("_dafny.force({rs})")
            } else {
                format!("({rs})")
            };
            format!("{recv_s}._tag === \"{raw_cname}\"")
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let rs = js_expr(ctx, receiver);
            let recv_s = if ctx
                .cp
                .datatypes
                .get(datatype)
                .is_some_and(|d| d.is_codatatype)
            {
                format!("_dafny.force({rs})")
            } else {
                format!("({rs})")
            };
            format!("{recv_s}.{}", sanitize_ident(field_name, JS_RESERVED))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = js_expr(ctx, receiver);
            let dt = ctx.cp.datatypes.get(datatype);
            let upd_pairs: Vec<String> = updates
                .iter()
                .filter(|(k, _)| {
                    dt.is_none_or(|d| {
                        d.ctors
                            .iter()
                            .flat_map(|c| c.params.iter())
                            .any(|p| !p.is_ghost && p.name == *k)
                    })
                })
                .map(|(k, v)| format!("{}: {}", sanitize_ident(k, JS_RESERVED), js_expr(ctx, v)))
                .collect();
            if upd_pairs.is_empty() {
                return r_s;
            }
            format!(
                "Object.freeze(Object.assign(Object.create({}.prototype), ({r_s}), {{ {} }}))",
                ctx.ty_name(*datatype),
                upd_pairs.join(", ")
            )
        }
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => {
            let fname = ctx.fn_name(*func);
            let f_hir = ctx.cp.functions.get(func).copied();
            if f_hir.is_some_and(|f| !func_is_compiled(f)) {
                return js_default(ctx, &expr.ty);
            }
            let mut cargs = js_tp_default_args(
                ctx,
                f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
                type_args,
            );
            if args.is_empty()
                && let Some(f) = f_hir
                && arrow_depth(ctx.cp, &expr.ty) > arrow_depth(ctx.cp, &f.return_ty)
            {
                return js_fn_arrow_wrapper(ctx, f, &fname, receiver.as_deref(), &mut cargs);
            }
            cargs.extend(
                args.iter()
                    .enumerate()
                    .filter(|(idx, _)| {
                        f_hir.is_none_or(|f| f.params.get(*idx).is_none_or(|p| !p.is_ghost))
                    })
                    .map(|(_, a)| js_expr(ctx, a)),
            );
            js_member_call_expr(
                ctx,
                &fname,
                f_hir.and_then(|f| f.enclosing_datatype),
                f_hir.is_none_or(|f| f.is_static),
                receiver.as_deref(),
                &cargs,
            )
        }
        TypedExprKind::Apply { callee, args } => {
            let cs = js_expr(ctx, callee);
            let as_s: Vec<String> = args.iter().map(|a| js_expr(ctx, a)).collect();
            format!("({cs})({})", as_s.join(", "))
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = js_expr(ctx, receiver);
            let i0 = indices
                .first()
                .map_or_else(|| "0n".to_owned(), |i| js_expr(ctx, i));
            match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => format!("_dafny.mapGet({rs}, {i0})"),
                Ty::MultiSet(_) => format!("_dafny.msCount({rs}, {i0})"),
                Ty::Seq(inner) if matches!(ctx.cp.unwrap_ty(inner), Ty::Char) => {
                    format!("_dafny.char(({rs})[Number({i0})])")
                }
                _ => {
                    let chain = js_index_chain(ctx, indices);
                    format!("({rs}){chain}")
                }
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = js_expr(ctx, receiver);
            let is = js_expr(ctx, index);
            let vs = js_expr(ctx, value);
            match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => format!("_dafny.mapUpdate({rs}, {is}, {vs})"),
                Ty::MultiSet(_) => format!("_dafny.msetUpdate({rs}, {is}, {vs})"),
                _ => format!("_dafny.seqUpdate({rs}, {is}, {vs})"),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = js_expr(ctx, receiver);
            let ss = start.as_ref().map_or_else(
                || "0".to_owned(),
                |s| format!("Number({})", js_expr(ctx, s)),
            );
            end.as_ref().map_or_else(
                || format!("({rs}).slice({ss})"),
                |e| format!("({rs}).slice({ss}, Number({}))", js_expr(ctx, e)),
            )
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = js_expr(ctx, receiver);
            match member {
                bayleaf_resolve::hir::MapMemberKind::Keys => {
                    format!("_dafny.set(({rs})._dafnyMap.map(([k]) => k))")
                }
                bayleaf_resolve::hir::MapMemberKind::Values => {
                    format!("_dafny.set(({rs})._dafnyMap.map(([, v]) => v))")
                }
                bayleaf_resolve::hir::MapMemberKind::Items => {
                    format!("_dafny.set(({rs})._dafnyMap.map(([k, v]) => _dafny.tuple(k, v)))")
                }
            }
        }
        TypedExprKind::RealFloor(inner) => format!("BigInt(Math.floor({}))", js_expr(ctx, inner)),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => format!(
            "(({}) ? ({}) : ({}))",
            js_expr(ctx, cond),
            js_expr(ctx, then_branch),
            js_expr(ctx, else_branch)
        ),
        TypedExprKind::Let {
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => js_let_expr(ctx, *is_such_that, vars, rhs, body),
        TypedExprKind::Match { scrutinee, cases } => {
            let raw_sc = js_expr(ctx, scrutinee);
            let sc = if is_codatatype_ty(ctx.cp, &scrutinee.ty) {
                format!("_dafny.force({raw_sc})")
            } else {
                raw_sc
            };
            let mut out = String::from("((_m) => { ");
            for (idx, c) in cases.iter().enumerate() {
                let mut binds = Vec::new();
                let cond = js_pattern_cond(ctx, "_m", &c.pattern, &mut binds);
                let kw = if idx == 0 { "if" } else { "else if" };
                let mut decls_s = String::new();
                for (n, e) in &binds {
                    let _ = write!(decls_s, "const {n} = {e}; ");
                }
                let body_s = js_expr(ctx, &c.body);
                let _ = write!(out, "{kw} ({cond}) {{ {decls_s}return {body_s}; }} ");
            }
            out.push_str("throw new Error(\"non-exhaustive match\"); })(");
            out.push_str(&sc);
            out.push(')');
            out
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => format!(
            "({}).{}",
            js_expr(ctx, receiver),
            sanitize_ident(field, JS_RESERVED)
        ),
        TypedExprKind::ArrayLength { receiver, dim } => {
            let rs = js_expr(ctx, receiver);
            if *dim == 0 {
                format!("((_a) => _a && _a._dims ? _a._dims[0] : _dafny.len(_a))({rs})")
            } else {
                format!("((_a) => _a && _a._dims ? _a._dims[{dim}] : 0n)({rs})")
            }
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => {
            let Some(cid) = class_id else {
                return "null".to_owned();
            };
            let cname = ctx.ty_name(*cid);
            ctor_id.as_ref().map_or_else(
                || format!("new {cname}()"),
                |ctor| {
                    let m_hir = ctx.cp.methods.get(ctor).copied();
                    if m_hir.is_some_and(|m| m.is_ghost) {
                        return "null".to_owned();
                    }
                    let mname = ctx.method_name(*ctor);
                    let mut cargs = js_tp_default_args(
                        ctx,
                        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
                        type_args,
                    );
                    cargs.extend(
                        args.iter()
                            .enumerate()
                            .filter(|(idx, _)| {
                                m_hir.is_none_or(|m| m.params.get(*idx).is_none_or(|p| !p.is_ghost))
                            })
                            .map(|(_, a)| js_expr(ctx, a)),
                    );
                    format!(
                        "(() => {{ const _o = new {cname}(); _o.{mname}({}); return _o; }})()",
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
        } => js_new_array_expr(ctx, elem_ty, dims, init.as_deref()),
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => js_quantifier(ctx, *kind, binders, range.as_deref(), body),
        TypedExprKind::Lambda { params, body, .. } => {
            let mut bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            bound.extend(ctx.ghost_locals.iter().copied());
            let captures: Vec<String> = collect_free_locals(body, &bound)
                .into_iter()
                .filter_map(|(id, _)| ctx.locals.get(&id).cloned())
                .collect();
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| ctx.local_name(p))
                .collect();
            let arrow = format!("(({}) => {})", ps.join(", "), js_expr(ctx, body));
            if captures.is_empty() {
                arrow
            } else {
                let cap_list = captures.join(", ");
                format!("(({cap_list}) => {arrow})({cap_list})")
            }
        }
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => js_comprehension(
            ctx,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = js_expr(ctx, inner);
            js_is_type_expr(ctx, &ins, target)
        }
        _ => js_default(ctx, &expr.ty),
    }
}

fn js_mask_bv(expr_s: &str, ty: &Ty, cp: &CompiledProgram<'_>) -> String {
    if let Ty::BitVec(w) = cp.unwrap_ty(ty) {
        if *w == 0 {
            "0n".to_owned()
        } else {
            format!("(({expr_s}) & ((1n << {w}n) - 1n))")
        }
    } else {
        expr_s.to_owned()
    }
}

fn js_tp_default_args(
    ctx: &mut JsCtx<'_>,
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    type_args: &[Ty],
) -> Vec<String> {
    tps.iter()
        .enumerate()
        .filter(|(_, tp)| tp.is_auto_init)
        .map(|(idx, _)| {
            type_args
                .get(idx)
                .map_or_else(|| "null".to_owned(), |ta| js_default(ctx, ta))
        })
        .collect()
}

fn js_index_chain(ctx: &mut JsCtx<'_>, indices: &[TypedExpr]) -> String {
    if indices.is_empty() {
        return "[0]".to_owned();
    }
    let mut out = String::new();
    for i in indices {
        let _ = write!(out, "[Number({})]", js_expr(ctx, i));
    }
    out
}

fn js_new_array_expr(
    ctx: &mut JsCtx<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> String {
    if dims.is_empty() {
        return init.map_or_else(
            || "[]".to_owned(),
            |e| format!("({}).slice()", js_expr(ctx, e)),
        );
    }
    if dims.len() == 1 {
        let d0 = js_expr(ctx, &dims[0]);
        return match init {
            Some(e) if matches!(ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_)) => {
                format!("({}).slice()", js_expr(ctx, e))
            }
            Some(e) if matches!(ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. }) => {
                let f_s = js_expr(ctx, e);
                format!("Array.from({{ length: Number({d0}) }}, (_, _i) => ({f_s})(BigInt(_i)))")
            }
            _ => {
                let val = js_default(ctx, elem_ty);
                format!("Array.from({{ length: Number({d0}) }}, () => ({val}))")
            }
        };
    }
    let dim_vars: Vec<String> = (0..dims.len()).map(|i| format!("_d_{i}")).collect();
    let mut decls = String::new();
    for (dv, de) in dim_vars.iter().zip(dims.iter()) {
        let ds = js_expr(ctx, de);
        let _ = write!(decls, "const {dv} = {ds}; ");
    }
    let idx_vars: Vec<String> = (0..dims.len()).map(|i| format!("_i{i}")).collect();
    let mut leaf = if let Some(e) = init
        && matches!(ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let f_s = js_expr(ctx, e);
        let _ = write!(decls, "const _fn_init = {f_s}; ");
        let args_s: Vec<String> = idx_vars.iter().map(|v| format!("BigInt({v})")).collect();
        format!("_fn_init({})", args_s.join(", "))
    } else {
        js_default(ctx, elem_ty)
    };
    for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()).rev() {
        leaf = format!("Array.from({{ length: Number({dv}) }}, (_, {iv}) => ({leaf}))");
    }
    format!(
        "(() => {{ {decls}const _arr = {leaf}; _arr._dims = [{}]; return _arr; }})()",
        dim_vars.join(", ")
    )
}

fn js_binary(ctx: &mut JsCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = js_expr(ctx, left);
    let rs = js_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    match op {
        BinOp::Equiv | BinOp::Eq => format!("_dafny.eq({ls}, {rs})"),
        BinOp::Neq => format!("!_dafny.eq({ls}, {rs})"),
        BinOp::Implies => format!("(!({ls}) || ({rs}))"),
        BinOp::Explies => format!("(({ls}) || !({rs}))"),
        BinOp::And => format!("(({ls}) && ({rs}))"),
        BinOp::Or => format!("(({ls}) || ({rs}))"),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => js_cmp_binary(op, lty, &ls, &rs),
        BinOp::Disjoint => {
            if matches!(lty, Ty::MultiSet(_)) {
                format!("_dafny.msetDisjoint({ls}, {rs})")
            } else {
                format!("(_dafny.len(_dafny.setInter({ls}, {rs})) === 0n)")
            }
        }
        BinOp::In | BinOp::NotIn => {
            let neg = if op == BinOp::NotIn { "!" } else { "" };
            let rty = ctx.cp.unwrap_ty(&right.ty);
            match rty {
                Ty::Seq(_) => format!("{neg}_dafny.seqHas({rs}, {ls})"),
                Ty::Set(_) | Ty::ISet(_) => format!("{neg}_dafny.setHas({rs}, {ls})"),
                Ty::MultiSet(_) => {
                    let cmp = if op == BinOp::NotIn { "=== 0n" } else { "> 0n" };
                    format!("(_dafny.msCount({rs}, {ls}) {cmp})")
                }
                Ty::Map(_, _) | Ty::IMap(_, _) => format!("{neg}_dafny.mapHas({rs}, {ls})"),
                _ => (op == BinOp::NotIn).to_string(),
            }
        }
        BinOp::Add => match lty {
            Ty::Char => format!(
                "_dafny.char(String.fromCodePoint(Number(_dafny.charCode({ls}) + _dafny.charCode({rs}))))"
            ),
            Ty::Seq(_) => format!("_dafny.concat({ls}, {rs})"),
            Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setUnion({ls}, {rs})"),
            Ty::MultiSet(_) => format!("_dafny.msetAdd({ls}, {rs})"),
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("_dafny.mapUnion({ls}, {rs})"),
            Ty::BitVec(_) => js_mask_bv(&format!("(({ls}) + ({rs}))"), &left.ty, ctx.cp),
            _ => format!("(({ls}) + ({rs}))"),
        },
        BinOp::Sub => match lty {
            Ty::Char => format!(
                "_dafny.char(String.fromCodePoint(Number(_dafny.charCode({ls}) - _dafny.charCode({rs}))))"
            ),
            Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setDiff({ls}, {rs})"),
            Ty::MultiSet(_) => format!("_dafny.msetSub({ls}, {rs})"),
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("_dafny.mapDiff({ls}, {rs})"),
            Ty::BitVec(_) => js_mask_bv(&format!("(({ls}) - ({rs}))"), &left.ty, ctx.cp),
            _ => format!("(({ls}) - ({rs}))"),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setInter({ls}, {rs})"),
            Ty::MultiSet(_) => format!("_dafny.msetInter({ls}, {rs})"),
            Ty::BitVec(_) => js_mask_bv(&format!("(({ls}) * ({rs}))"), &left.ty, ctx.cp),
            _ => format!("(({ls}) * ({rs}))"),
        },
        BinOp::Div => match lty {
            Ty::Real => format!("(({ls}) / ({rs}))"),
            _ => format!("_dafny.div({ls}, {rs})"),
        },
        BinOp::Mod => format!("_dafny.mod({ls}, {rs})"),
        BinOp::ShiftLeft => {
            let s = format!("(({ls}) << ({rs}))");
            if matches!(lty, Ty::BitVec(_)) {
                js_mask_bv(&s, &left.ty, ctx.cp)
            } else {
                s
            }
        }
        BinOp::ShiftRight => format!("(({ls}) >> ({rs}))"),
        BinOp::BitAnd => format!("(({ls}) & ({rs}))"),
        BinOp::BitOr => format!("(({ls}) | ({rs}))"),
        BinOp::BitXor => format!("(({ls}) ^ ({rs}))"),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => "true".to_owned(),
    }
}

fn js_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> String {
    match op {
        BinOp::Lt => match lty {
            Ty::Char => format!("(_dafny.charCode({ls}) < _dafny.charCode({rs}))"),
            Ty::Set(_) | Ty::ISet(_) => {
                format!("(_dafny.len({ls}) < _dafny.len({rs}) && _dafny.setSubset({ls}, {rs}))")
            }
            Ty::MultiSet(_) => {
                format!("(_dafny.len({ls}) < _dafny.len({rs}) && _dafny.msetSubset({ls}, {rs}))")
            }
            _ => format!("(({ls}) < ({rs}))"),
        },
        BinOp::Le => match lty {
            Ty::Char => format!("(_dafny.charCode({ls}) <= _dafny.charCode({rs}))"),
            Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setSubset({ls}, {rs})"),
            Ty::MultiSet(_) => format!("_dafny.msetSubset({ls}, {rs})"),
            _ => format!("(({ls}) <= ({rs}))"),
        },
        BinOp::Gt => match lty {
            Ty::Char => format!("(_dafny.charCode({ls}) > _dafny.charCode({rs}))"),
            Ty::Set(_) | Ty::ISet(_) => {
                format!("(_dafny.len({ls}) > _dafny.len({rs}) && _dafny.setSubset({rs}, {ls}))")
            }
            Ty::MultiSet(_) => {
                format!("(_dafny.len({ls}) > _dafny.len({rs}) && _dafny.msetSubset({rs}, {ls}))")
            }
            _ => format!("(({ls}) > ({rs}))"),
        },
        BinOp::Ge => match lty {
            Ty::Char => format!("(_dafny.charCode({ls}) >= _dafny.charCode({rs}))"),
            Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setSubset({rs}, {ls})"),
            Ty::MultiSet(_) => format!("_dafny.msetSubset({rs}, {ls})"),
            _ => format!("(({ls}) >= ({rs}))"),
        },
        _ => "false".to_owned(),
    }
}

fn clean_js_int_lit(s: &str) -> String {
    let no_us: String = s.chars().filter(|&c| c != '_').collect();
    if no_us.starts_with("0x") || no_us.starts_with("0X") {
        return no_us;
    }
    let trimmed = no_us.trim_start_matches('0');
    if trimmed.is_empty() {
        "0".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn clean_js_real_lit(s: &str) -> String {
    let no_us: String = s.chars().filter(|&c| c != '_').collect();
    if let Some((int_part, frac)) = no_us.split_once('.') {
        let trimmed = int_part.trim_start_matches('0');
        let head = if trimmed.is_empty() { "0" } else { trimmed };
        format!("{head}.{frac}")
    } else {
        clean_js_int_lit(&no_us)
    }
}

fn is_codatatype_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(cp.unwrap_ty(ty), Ty::Datatype { id, .. } if cp.datatypes.get(id).is_some_and(|d| d.is_codatatype))
}

fn emit_sorted_js_consts(ctx: &mut JsCtx<'_>, cp: &CompiledProgram<'_>) {
    for c in order_top_consts(cp) {
        emit_const(ctx, c);
    }
}

fn emit_js_tail_continue(
    ctx: &mut JsCtx<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    new_arg_exprs: &[String],
) {
    let mut tmp_names = Vec::with_capacity(new_arg_exprs.len());
    let this_tmp = if tt.has_this {
        receiver.map(|r| {
            let rs = js_expr(ctx, r);
            let t = format!("_tr_this_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            ctx.line(&format!("const {t} = {rs};"));
            t
        })
    } else {
        None
    };
    for val_s in new_arg_exprs {
        let t = format!("_tr_{}", ctx.tmp_counter);
        ctx.tmp_counter += 1;
        ctx.line(&format!("const {t} = {val_s};"));
        tmp_names.push(t);
    }
    if let Some(t) = this_tmp {
        ctx.line(&format!("_this = {t};"));
    }
    for (p, t) in tt.param_names.iter().zip(tmp_names.iter()) {
        ctx.line(&format!("{p} = {t};"));
    }
    ctx.line("continue;");
}

fn js_recv_expr(ctx: &mut JsCtx<'_>, recv: &TypedExpr) -> String {
    let rs = js_expr(ctx, recv);
    if is_codatatype_ty(ctx.cp, &recv.ty) {
        format!("_dafny.force({rs})")
    } else {
        rs
    }
}

fn js_member_call_expr(
    ctx: &mut JsCtx<'_>,
    member_name: &str,
    enclosing: Option<DefId>,
    is_static: bool,
    receiver: Option<&TypedExpr>,
    cargs: &[String],
) -> String {
    let args_s = cargs.join(", ");
    if let Some(oid) = enclosing
        && !is_static
        && ctx.cp.newtypes.contains_key(&oid)
    {
        let recv_s = if let Some(r) = receiver {
            js_recv_expr(ctx, r)
        } else {
            ctx.this_override.as_deref().unwrap_or("this").to_owned()
        };
        let all_args = if args_s.is_empty() {
            recv_s
        } else {
            format!("{recv_s}, {args_s}")
        };
        return format!("{}.{member_name}({all_args})", ctx.ty_name(oid));
    }
    if !is_static && let Some(recv) = receiver {
        format!("({}).{member_name}({args_s})", js_recv_expr(ctx, recv))
    } else if !is_static && enclosing.is_some() {
        let this_s = ctx.this_override.as_deref().unwrap_or("this");
        format!("{this_s}.{member_name}({args_s})")
    } else if let Some(oid) = enclosing {
        format!("{}.{member_name}({args_s})", ctx.ty_name(oid))
    } else {
        format!("{member_name}({args_s})")
    }
}

fn js_fn_arrow_wrapper(
    ctx: &mut JsCtx<'_>,
    f: &FunctionHir,
    fname: &str,
    receiver: Option<&TypedExpr>,
    cargs: &mut Vec<String>,
) -> String {
    let mut pnames = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            pnames.push(format!("_p{}", pnames.len()));
        }
    }
    cargs.extend(pnames.iter().cloned());
    let params_s = pnames.join(", ");
    let args_s = cargs.join(", ");
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = if let Some(r) = receiver {
            js_recv_expr(ctx, r)
        } else {
            ctx.this_override.as_deref().unwrap_or("this").to_owned()
        };
        let nname = ctx.ty_name(oid);
        let all_args = if args_s.is_empty() {
            "_r".to_owned()
        } else {
            format!("_r, {args_s}")
        };
        return format!("((_r) => ({params_s}) => {nname}.{fname}({all_args}))({rs})");
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = if let Some(r) = receiver {
            js_recv_expr(ctx, r)
        } else {
            ctx.this_override.as_deref().unwrap_or("this").to_owned()
        };
        format!("((_r) => ({params_s}) => _r.{fname}({args_s}))({rs})")
    } else if let Some(oid) = f.enclosing_datatype {
        let tname = ctx.ty_name(oid);
        format!("(({params_s}) => {tname}.{fname}({args_s}))")
    } else {
        format!("(({params_s}) => {fname}({args_s}))")
    }
}

fn emit_js_tail_fn_expr(ctx: &mut JsCtx<'_>, expr: &TypedExpr, tt: &TailTarget) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } if *func == tt.id => {
            let f_hir = ctx.cp.functions.get(func).copied();
            let mut new_vals = Vec::new();
            for (idx, a) in args.iter().enumerate() {
                if f_hir.is_none_or(|f| f.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                    new_vals.push(js_expr(ctx, a));
                }
            }
            emit_js_tail_continue(ctx, tt, receiver.as_deref(), &new_vals);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = js_expr(ctx, cond);
            ctx.line(&format!("if ({cs}) {{"));
            ctx.indent += 1;
            emit_js_tail_fn_expr(ctx, then_branch, tt);
            ctx.indent -= 1;
            ctx.line("} else {");
            ctx.indent += 1;
            emit_js_tail_fn_expr(ctx, else_branch, tt);
            ctx.indent -= 1;
            ctx.line("}");
        }
        TypedExprKind::Let {
            is_such_that: false,
            vars,
            rhs,
            body,
            ..
        } => {
            for (v, r) in vars.iter().zip(rhs.iter()) {
                if !v.is_ghost {
                    let vn = ctx.local_name(v);
                    let rs = js_expr(ctx, r);
                    ctx.line(&format!("const {vn} = {rs};"));
                }
            }
            emit_js_tail_fn_expr(ctx, body, tt);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc_tmp = format!("_m_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            let raw_sc = js_expr(ctx, scrutinee);
            let sc = if is_codatatype_ty(ctx.cp, &scrutinee.ty) {
                format!("_dafny.force({raw_sc})")
            } else {
                raw_sc
            };
            ctx.line(&format!("const {sc_tmp} = {sc};"));
            for (idx, c) in cases.iter().enumerate() {
                let mut binds = Vec::new();
                let cond = js_pattern_cond(ctx, &sc_tmp, &c.pattern, &mut binds);
                let kw = if idx == 0 { "if" } else { "} else if" };
                ctx.line(&format!("{kw} ({cond}) {{"));
                ctx.indent += 1;
                for (n, e) in binds {
                    ctx.line(&format!("const {n} = {e};"));
                }
                emit_js_tail_fn_expr(ctx, &c.body, tt);
                ctx.indent -= 1;
            }
            if !cases.is_empty() {
                ctx.line("}");
            }
        }
        _ => {
            let es = js_expr(ctx, expr);
            ctx.line(&format!("return {es};"));
        }
    }
}

fn js_is_type_expr(ctx: &JsCtx<'_>, val_s: &str, target: &Ty) -> String {
    match ctx.cp.unwrap_ty(target) {
        Ty::Class { id, nullable, .. } | Ty::Trait { id, nullable, .. } => {
            let tname = escape_string_lit(&ctx.ty_name(*id), false);
            if *nullable {
                format!(
                    "((_v) => _v === null || Boolean(_v && _v._dafnyTypes && _v._dafnyTypes.has(\"{tname}\")))({val_s})"
                )
            } else {
                format!(
                    "((_v) => _v !== null && Boolean(_v._dafnyTypes && _v._dafnyTypes.has(\"{tname}\")))({val_s})"
                )
            }
        }
        Ty::Object { nullable: false }
        | Ty::Array {
            nullable: false, ..
        } => {
            format!("(({val_s}) !== null)")
        }
        Ty::Nat => format!("(({val_s}) >= 0n)"),
        _ => "true".to_owned(),
    }
}

fn emit_js_domain_step(
    ctx: &mut JsCtx<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Option<usize> {
    let add_type_guard = |ctx: &mut JsCtx<'_>, opens: &mut Vec<String>| -> usize {
        if matches!(
            ctx.cp.unwrap_ty(bty),
            Ty::Class { .. }
                | Ty::Trait { .. }
                | Ty::Object { nullable: false }
                | Ty::Array {
                    nullable: false,
                    ..
                }
        ) {
            let cond = js_is_type_expr(ctx, cand_var, bty);
            opens.push(format!("if ({cond}) {{"));
            1
        } else {
            0
        }
    };
    match dom {
        BinderDomain::Collection(coll) => {
            let cs = js_expr(ctx, coll);
            let base = match ctx.cp.unwrap_ty(&coll.ty) {
                Ty::Set(_) | Ty::ISet(_) => {
                    opens.push(format!("for (const {cand_var} of ({cs})._dafnySet) {{"));
                    1
                }
                Ty::Seq(inner) if matches!(ctx.cp.unwrap_ty(inner), Ty::Char) => {
                    let ch = format!("_ch_{}", ctx.tmp_counter);
                    ctx.tmp_counter += 1;
                    opens.push(format!(
                        "for (const {ch} of ({cs})) {{ const {cand_var} = _dafny.char({ch});"
                    ));
                    1
                }
                Ty::Seq(_) => {
                    opens.push(format!("for (const {cand_var} of ({cs})) {{"));
                    1
                }
                Ty::MultiSet(_) => {
                    let cnt = format!("_cnt_{}", ctx.tmp_counter);
                    ctx.tmp_counter += 1;
                    opens.push(format!(
                        "for (const [{cand_var}, {cnt}] of ({cs})._dafnyMultiSet) {{ if ({cnt} > 0n) {{"
                    ));
                    2
                }
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    opens.push(format!("for (const [{cand_var}] of ({cs})._dafnyMap) {{"));
                    1
                }
                _ => return None,
            };
            Some(base + add_type_guard(ctx, opens))
        }
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let lo_s = js_expr(ctx, lo);
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + 1n)")
            };
            let hi_s = js_expr(ctx, hi);
            let hi_var = format!("_hi_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            let cmp = if *hi_inc { "<=" } else { "<" };
            opens.push(format!("const {hi_var} = {hi_s};"));
            opens.push(format!(
                "for (let {cand_var} = {start_s}; {cand_var} {cmp} {hi_var}; {cand_var} += 1n) {{"
            ));
            Some(1)
        }
        BinderDomain::Bool => {
            opens.push(format!("for (const {cand_var} of [false, true]) {{"));
            Some(1)
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = ctx.ty_name(*dt_id);
            let items: Vec<String> = ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("{dt_name}.{}()", sanitize_ident(&c.name, JS_RESERVED)))
                    .collect()
            });
            opens.push(format!(
                "for (const {cand_var} of [{}]) {{",
                items.join(", ")
            ));
            Some(1)
        }
    }
}

fn emit_js_domain_loops(
    ctx: &mut JsCtx<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut dyn FnMut(&mut JsCtx<'_>, &[String]) -> String,
) -> Option<String> {
    let extra: Vec<TypedExpr> = binders
        .iter()
        .flat_map(|(id, name, ty)| binder_type_constraints(ctx.cp, *id, name, ty))
        .collect();
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let mut closes: usize = 0;

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let (dom, next_rem) = extract_binder_domain(&rem, *bid, bty, &unbound, ctx.cp)?;
        rem = next_rem;
        let cand_var = if assign_existing {
            let c = format!("_cand_{}", ctx.tmp_counter);
            ctx.tmp_counter += 1;
            c
        } else {
            bname.clone()
        };
        closes += emit_js_domain_step(ctx, &dom, &cand_var, bty, &mut opens)?;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        }
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| format!("({})", js_expr(ctx, e)))
        .collect();
    let inner = inner_body(ctx, &guard_parts);
    let close_str = "} ".repeat(closes);
    Some(format!("{} {inner} {close_str}", opens.join(" ")))
}

fn js_let_expr(
    ctx: &mut JsCtx<'_>,
    is_such_that: bool,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> String {
    if !is_such_that {
        let mut bindings = Vec::new();
        for (v, r) in vars.iter().zip(rhs.iter()) {
            if !v.is_ghost {
                bindings.push(format!(
                    "const {} = {};",
                    ctx.local_name(v),
                    js_expr(ctx, r)
                ));
            }
        }
        let bs = js_expr(ctx, body);
        return format!("(() => {{ {} return {bs}; }})()", bindings.join(" "));
    }
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, ctx.local_name(v), v.ty.clone()))
        .collect();
    let mut decls = String::new();
    for (_, name, ty) in &exec_vars {
        let def = js_default(ctx, ty);
        let _ = write!(decls, "let {name} = {def}; ");
    }
    let search_s = if let Some(pred) = rhs.first()
        && !exec_vars.is_empty()
    {
        let mut conjs = Vec::new();
        collect_conjuncts(pred, &mut conjs);
        let lbl = format!("_st_{}", ctx.tmp_counter);
        ctx.tmp_counter += 1;
        emit_js_domain_loops(ctx, &exec_vars, conjs, true, &mut |_ctx, rem| {
            if rem.is_empty() {
                format!("break {lbl};")
            } else {
                format!("if ({}) break {lbl};", rem.join(" && "))
            }
        })
        .map_or_else(String::new, |loops| format!("{lbl}: {{ {loops} }} "))
    } else {
        String::new()
    };
    let bs = js_expr(ctx, body);
    format!("(() => {{ {decls}{search_s}return {bs}; }})()")
}

fn js_quantifier(
    ctx: &mut JsCtx<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> String {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    if exec_binders.is_empty() {
        return js_expr(ctx, body);
    }
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);

    emit_js_domain_loops(ctx, &exec_binders, conjs, false, &mut |ctx, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = js_expr(ctx, b);
                if parts.is_empty() {
                    format!("if (!({bs})) return false;")
                } else {
                    format!("if (({}) && !({bs})) return false;", parts.join(" && "))
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("({})", js_expr(ctx, b)));
                }
                if parts.is_empty() {
                    "return true;".to_owned()
                } else {
                    format!("if ({}) return true;", parts.join(" && "))
                }
            }
            _ => String::new(),
        }
    })
    .map_or_else(
        || fallback.to_owned(),
        |loops| format!("(() => {{ {loops} return {fallback}; }})()"),
    )
}

fn js_comprehension(
    ctx: &mut JsCtx<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> String {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map | CompKind::Imap);
    let empty = if is_map {
        "_dafny.map([])"
    } else {
        "_dafny.set([])"
    };
    if exec_binders.is_empty() {
        return empty.to_owned();
    }
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    let binder_key = || -> String {
        if exec_binders.len() == 1 {
            exec_binders[0].1.clone()
        } else {
            let names: Vec<&str> = exec_binders.iter().map(|(_, n, _)| n.as_str()).collect();
            format!("_dafny.tuple({})", names.join(", "))
        }
    };
    emit_js_domain_loops(ctx, &exec_binders, conjs, false, &mut |ctx, rem| {
        let item_push = if is_map {
            let k = term.map_or_else(binder_key, |t| js_expr(ctx, t));
            let v = map_val.map_or_else(|| "null".to_owned(), |e| js_expr(ctx, e));
            format!("_acc.push([{k}, {v}]);")
        } else {
            let elem = term.map_or_else(binder_key, |t| js_expr(ctx, t));
            format!("_acc.push({elem});")
        };
        wrap_js_rem_guard(rem, &item_push)
    })
    .map_or_else(
        || empty.to_owned(),
        |loops| {
            let wrap = if is_map {
                "_dafny.map(_acc)"
            } else {
                "_dafny.set(_acc)"
            };
            format!("(() => {{ const _acc = []; {loops} return {wrap}; }})()")
        },
    )
}

fn emit_js_such_that_multi(ctx: &mut JsCtx<'_>, vars: &[(LocalId, String, Ty)], pred: &TypedExpr) {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = format!("_st_{}", ctx.tmp_counter);
    ctx.tmp_counter += 1;
    if let Some(loops) = emit_js_domain_loops(ctx, vars, conjs, true, &mut |_ctx, rem| {
        if rem.is_empty() {
            format!("break {lbl};")
        } else {
            format!("if ({}) break {lbl};", rem.join(" && "))
        }
    }) {
        ctx.line(&format!("{lbl}: {{ {loops} }}"));
    }
}

fn wrap_js_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if ({}) {{ {stmt_s} }}", rem.join(" && "))
    }
}

fn emit_js_forall(
    ctx: &mut JsCtx<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    ret_vars: &[&VarDeclHir],
) {
    let binder_info: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    if let Some((lhs, rhs)) = unwrap_single_assign(body)
        && lhs.len() == 1
        && rhs.len() == 1
        && let TypedAssignRhs::Expr(rhs_e) = &rhs[0]
    {
        match &lhs[0] {
            TypedAssignLhs::Field {
                receiver, field, ..
            } => {
                let fa = format!("_fa_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                if let Some(loops) =
                    emit_js_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
                        let rs = js_expr(ctx, receiver);
                        let vs = js_expr(ctx, rhs_e);
                        let push = format!("{fa}.push([{rs}, {vs}]);");
                        wrap_js_rem_guard(rem, &push)
                    })
                {
                    let f_ident = sanitize_ident(field, JS_RESERVED);
                    ctx.line(&format!("const {fa} = [];"));
                    ctx.line(&loops);
                    ctx.line(&format!(
                        "for (const _u of {fa}) {{ _u[0].{f_ident} = _u[1]; }}"
                    ));
                }
                return;
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                let fa = format!("_fa_{}", ctx.tmp_counter);
                ctx.tmp_counter += 1;
                if let Some(loops) =
                    emit_js_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
                        let rs = js_expr(ctx, receiver);
                        let idxs: Vec<String> = if indices.is_empty() {
                            vec!["0".to_owned()]
                        } else {
                            indices
                                .iter()
                                .map(|i| format!("Number({})", js_expr(ctx, i)))
                                .collect()
                        };
                        let vs = js_expr(ctx, rhs_e);
                        let push = format!("{fa}.push([{rs}, {}, {vs}]);", idxs.join(", "));
                        wrap_js_rem_guard(rem, &push)
                    })
                {
                    let n = indices.len().max(1);
                    let mut chain = String::new();
                    for k in 1..=n {
                        let _ = write!(chain, "[_u[{k}]]");
                    }
                    ctx.line(&format!("const {fa} = [];"));
                    ctx.line(&loops);
                    ctx.line(&format!(
                        "for (const _u of {fa}) {{ _u[0]{chain} = _u[{}]; }}",
                        n + 1
                    ));
                }
                return;
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    if let Some(loops) = emit_js_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
        let saved = std::mem::take(&mut ctx.out);
        emit_stmt_seq(ctx, body, ret_vars, false);
        let body_s = std::mem::replace(&mut ctx.out, saved);
        wrap_js_rem_guard(rem, body_s.trim())
    }) {
        ctx.line(&loops);
    }
}
