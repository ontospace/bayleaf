use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, NewtypeHir, TraitHir,
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
    TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, ForDir, MethodKind, QuantKind, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, JS_RESERVED, LoopFrame, NamingConfig, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_pattern_ctor_args, exec_return_values, exec_var_decl_inits,
    is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{
    BinderDomain, CompiledProgram, arrow_depth, binder_type_constraints, choose_grounding_ctor,
    collect_class_traits, collect_conjuncts, collect_free_locals, collect_ghost_locals,
    collect_transitive_traits, compiled_tuple_indices, dt_ctor_display_name,
    empty_collection_quantifier, enclosing_takes_tp_args, escape_char_lit, escape_string_lit,
    expr_has_tail_fn_call, expr_mentions_any_local, extract_binder_domain, func_is_callable,
    infer_enclosing_type_args, is_compiled_noop, is_erasable_wrapper_dt, is_ghost_lhs,
    is_instance_ref_const, order_emitted_top_consts, owner_type_params, quantifier_domain_parts,
    sanitize_ident, stmts_have_tail_self_call, tail_call_rewrite_args, tail_fn_assign_call,
    unwrap_single_assign,
};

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

#[derive(Clone)]
struct TailTarget {
    id: DefId,
    ret_ids: Vec<LocalId>,
    param_names: Vec<String>,
    has_this: bool,
}

struct JsGen<'a> {
    ctx: CodegenCtx<'a>,
    ghost_locals: HashSet<LocalId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    iter_yields: Vec<String>,
}

const JS_PRELUDE: &str = r#""use strict";
const _dafny = {
  char(s) { return s && s._dafnyChar !== undefined ? s : { _dafnyChar: s }; },
  charVal(c) { return c && c._dafnyChar !== undefined ? c._dafnyChar : String(c); },
  charCode(c) { return BigInt(_dafny.charVal(c).codePointAt(0) || 0); },
  escapeChar(c) {
    if (c === "\0") return "\\0";
    if (c === "\t") return "\\t";
    if (c === "\n") return "\\n";
    if (c === "\r") return "\\r";
    if (c === "\\") return "\\\\";
    if (c === "\"") return "\\\"";
    if (c === "'") return "\\'";
    return c;
  },
  escapeStr(s) {
    const chars = typeof s === "string" ? Array.from(s) : s.map(_dafny.charVal);
    return "\"" + chars.map(_dafny.escapeChar).join("") + "\"";
  },
  strLen(s) {
    if (typeof s !== "string") return BigInt(s.length);
    let n = 0;
    for (const _ of s) n++;
    return BigInt(n);
  },
  strAt(s, i) {
    if (typeof s === "string") return _dafny.char(Array.from(s)[Number(i)]);
    return _dafny.char(s[Number(i)]);
  },
  seqAt(s, i) {
    return typeof s === "string" ? _dafny.char(Array.from(s)[Number(i)]) : s[Number(i)];
  },
  strSlice(s, lo, hi) {
    if (typeof s === "string") {
      const a = Array.from(s);
      return (hi === undefined ? a.slice(lo) : a.slice(lo, hi)).join("");
    }
    return hi === undefined ? s.slice(lo) : s.slice(lo, hi);
  },
  real(num, den = 1n) {
    if (den < 0n) { num = -num; den = -den; }
    return { _dafnyReal: true, num, den };
  },
  realFromStr(s) {
    s = s.replace(/_/g, "");
    const neg = s.startsWith("-");
    if (neg) s = s.slice(1);
    const [ip, fpRaw = ""] = s.split(".");
    const fp = fpRaw.replace(/0+$/, "");
    let num = BigInt((ip || "0") + fp);
    if (neg && num !== 0n) num = -num;
    const den = 10n ** BigInt(fp.length);
    return { _dafnyReal: true, num, den };
  },
  realAdd(a, b) {
    if (a.den === b.den) return _dafny.real(a.num + b.num, a.den);
    if (b.den % a.den === 0n) return _dafny.real(a.num * (b.den / a.den) + b.num, b.den);
    if (a.den % b.den === 0n) return _dafny.real(a.num + b.num * (a.den / b.den), a.den);
    return _dafny.real(a.num * b.den + b.num * a.den, a.den * b.den);
  },
  realSub(a, b) { return _dafny.realAdd(a, _dafny.real(-b.num, b.den)); },
  realMul(a, b) { return _dafny.real(a.num * b.num, a.den * b.den); },
  realDiv(a, b) { return _dafny.real(a.num * b.den, a.den * b.num); },
  realNeg(a) { return { _dafnyReal: true, num: -a.num, den: a.den }; },
  realFloor(a) {
    const q = a.num / a.den;
    return a.num < 0n && a.num % a.den !== 0n ? q - 1n : q;
  },
  realCmp(a, b) {
    const x = a.num * b.den, y = b.num * a.den;
    return x < y ? -1 : x > y ? 1 : 0;
  },
  realToString(a) {
    if (a.num === 0n) return "0.0";
    if (a.den === 1n) return a.num.toString() + ".0";
    let d = a.den, p2 = 0n, p5 = 0n;
    while (d % 2n === 0n) { d /= 2n; p2 += 1n; }
    while (d % 5n === 0n) { d /= 5n; p5 += 1n; }
    if (d !== 1n) return "(" + a.num.toString() + ".0 / " + a.den.toString() + ".0)";
    const k = p2 > p5 ? p2 : p5;
    let scaled = a.num * (2n ** (k - p2)) * (5n ** (k - p5));
    const neg = scaled < 0n;
    if (neg) scaled = -scaled;
    const digits = scaled.toString().padStart(Number(k) + 1, "0");
    const cut = digits.length - Number(k);
    return (neg ? "-" : "") + digits.slice(0, cut) + "." + digits.slice(cut);
  },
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
    if (a._isDafnyArray || b._isDafnyArray) return false;
    if (a._dafnyReal && b._dafnyReal) return a.num * b.den === b.num * a.den;
    if (a._dafnyChar !== undefined && b._dafnyChar !== undefined) return a._dafnyChar === b._dafnyChar;
    if (a._dafnySet && b._dafnySet) {
      return a._dafnySet.length === b._dafnySet.length && a._dafnySet.every((x) => _dafny.setHas(b, x));
    }
    if (a._dafnyMap && b._dafnyMap) {
      return a._dafnyMap.length === b._dafnyMap.length && a._dafnyMap.every(([k, v]) => _dafny.mapHas(b, k) && _dafny.eq(_dafny.mapGet(b, k), v));
    }
    if (a._dafnyMultiSet && b._dafnyMultiSet) {
      return _dafny.msSubset(a, b, false) && _dafny.msSubset(b, a, false);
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
  cmpVal(a, b) {
    a = _dafny.force(a);
    b = _dafny.force(b);
    if (a === b && (typeof a === "bigint" || typeof a === "number" || typeof a === "boolean" || typeof a === "string")) return 0;
    if (typeof a === "bigint" && typeof b === "bigint") return a < b ? -1 : a > b ? 1 : 0;
    if (typeof a === "number" && typeof b === "number") return a < b ? -1 : a > b ? 1 : 0;
    if (typeof a === "boolean" && typeof b === "boolean") return a === b ? 0 : (a ? 1 : -1);
    if (typeof a === "string" && typeof b === "string") return a < b ? -1 : a > b ? 1 : 0;
    if (a && b && a._dafnyReal && b._dafnyReal) return _dafny.realCmp(a, b);
    if (a && b && a._dafnyChar !== undefined && b._dafnyChar !== undefined) {
      const ca = _dafny.charCode(a), cb = _dafny.charCode(b);
      return ca < cb ? -1 : ca > cb ? 1 : 0;
    }
    if (Array.isArray(a) && Array.isArray(b) && !a._isDafnyArray && !b._isDafnyArray) {
      const n = Math.min(a.length, b.length);
      for (let i = 0; i < n; i++) {
        const d = _dafny.cmpVal(a[i], b[i]);
        if (d === null) return null;
        if (d !== 0) return d;
      }
      return a.length < b.length ? -1 : a.length > b.length ? 1 : 0;
    }
    return null;
  },
  toString(v) {
    v = _dafny.force(v);
    if (v === null) return "null";
    if (typeof v === "boolean") return v ? "true" : "false";
    if (typeof v === "bigint") return v.toString();
    if (typeof v === "number") return Number.isInteger(v) ? v.toFixed(1) : String(v);
    if (v && v._dafnyReal) return _dafny.realToString(v);
    if (typeof v === "string") return "[" + Array.from(v, (c) => "'" + _dafny.escapeChar(c) + "'").join(", ") + "]";
    if (v && v._dafnyChar !== undefined) return "'" + _dafny.escapeChar(v._dafnyChar) + "'";
    if (v && v._dafnySet) {
      const s = v._dafnySet.slice().sort((a, b) => _dafny.cmpVal(a, b) ?? 0);
      return "{" + s.map(_dafny.toString).join(", ") + "}";
    }
    if (v && v._dafnyMultiSet) {
      const ps = v._dafnyMultiSet.slice().sort((a, b) => _dafny.cmpVal(a[0], b[0]) ?? 0);
      const items = [];
      for (const [k, c] of ps) {
        for (let i = 0n; i < c; i++) items.push(_dafny.toString(k));
      }
      return "multiset{" + items.join(", ") + "}";
    }
    if (v && v._dafnyMap) {
      const es = v._dafnyMap.slice().sort((a, b) => _dafny.cmpVal(a[0], b[0]) ?? 0);
      return "map[" + es.map(([k, val]) => _dafny.toString(k) + " := " + _dafny.toString(val)).join(", ") + "]";
    }
    if (v && v._dafnyDt) {
      if (v._unwrapped && v._fields.length === 1) return _dafny.toString(v[v._fields[0]]);
      const label = v._display || (v._dafnyDt + "." + v._tag);
      if (v._isCo || v._fields.length === 0) return label;
      return label + "(" + v._fields.map((k) => (v._strFields && v._strFields[k] ? _dafny.escapeStr(v[k]) : _dafny.toString(v[k]))).join(", ") + ")";
    }
    if (v && v._dafnyClass) return v._dafnyClass;
    if (Array.isArray(v)) {
      if (v._isTuple) {
        if (v.length === 1) {
          return _dafny._optimizeWrappers ? _dafny.toString(v[0]) : "(" + _dafny.toString(v[0]) + ")";
        }
        return "(" + v.map(_dafny.toString).join(", ") + ")";
      }
      return "[" + v.map(_dafny.toString).join(", ") + "]";
    }
    return String(v);
  },
  _optimizeWrappers: true,
  _unicodeChar: true,
  ZERO: 0n,
  toRawString(v) {
    while (v && v._dafnyDt && v._unwrapped && v._fields.length === 1) v = v[v._fields[0]];
    if (typeof v === "string") return v;
    if (!_dafny._unicodeChar && v && v._dafnyChar !== undefined) return v._dafnyChar;
    return _dafny.toString(v);
  },
  printStr(v) {
    if (typeof v === "string") return v;
    if (Array.isArray(v)) return v.map(_dafny.charVal).join("");
    return _dafny.toRawString(v);
  },
  print(...args) {
    process.stdout.write(args.map(_dafny.toRawString).join(""));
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
    if (typeof a === "string" || typeof b === "string") {
      const asStr = (x) =>
        typeof x === "string"
          ? x
          : Array.isArray(x)
            ? x.map((c) => (c && typeof c === "object" && c._dafnyChar !== undefined ? c._dafnyChar : String(c))).join("")
            : String(x);
      return asStr(a) + asStr(b);
    }
    return a.concat(b);
  },
  len(v) {
    if (typeof v === "string") return _dafny.strLen(v);
    if (Array.isArray(v)) return BigInt(v.length);
    if (v && v._dafnySet) return BigInt(v._dafnySet.length);
    if (v && v._dafnyMap) return BigInt(v._dafnyMap.length);
    if (v && v._dafnyMultiSet) return v._dafnyMultiSet.reduce((acc, [, c]) => acc + c, 0n);
    return 0n;
  },
  newArray(arr) {
    if (typeof arr === "string") arr = Array.from(arr, _dafny.char);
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
  msFromPairs(pairs) {
    const res = [];
    for (const [k, c] of pairs) {
      if (c <= 0n) continue;
      const hit = res.find(([ek]) => _dafny.eq(ek, k));
      if (hit) hit[1] += c;
      else res.push([k, c]);
    }
    return { _dafnyMultiSet: res };
  },
  msUnion(a, b) { return _dafny.msFromPairs(a._dafnyMultiSet.concat(b._dafnyMultiSet)); },
  msDiff(a, b) {
    return _dafny.msFromPairs(a._dafnyMultiSet.map(([k, c]) => [k, c - _dafny.msCount(b, k)]));
  },
  msInter(a, b) {
    return _dafny.msFromPairs(a._dafnyMultiSet.map(([k, c]) => {
      const bc = _dafny.msCount(b, k);
      return [k, c < bc ? c : bc];
    }));
  },
  msSubset(a, b, strict) {
    if (strict && _dafny.len(a) >= _dafny.len(b)) return false;
    return a._dafnyMultiSet.every(([k, c]) => c <= _dafny.msCount(b, k));
  },
  msDisjoint(a, b) {
    return a._dafnyMultiSet.every(([k, c]) => c === 0n || _dafny.msCount(b, k) === 0n);
  },
  msUpdate(m, k, c) {
    const idx = m._dafnyMultiSet.findIndex(([ek]) => _dafny.eq(ek, k));
    if (c <= 0n) {
      return { _dafnyMultiSet: m._dafnyMultiSet.filter((_, i) => i !== idx) };
    }
    const pairs = m._dafnyMultiSet.slice();
    if (idx >= 0) pairs[idx] = [k, c];
    else pairs.push([k, c]);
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
    if (!cond) throw new Error(msg === undefined ? "expectation violation" : _dafny.toRawString(msg));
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
        ghost_locals: HashSet::new(),
        type_param_defaults: HashMap::new(),
        this_override: None,
        tail_target: None,
        iter_yields: Vec::new(),
    };
    g.ctx.writer.push_str(JS_PRELUDE);
    g.ctx.blank();
    if !opts.optimize_erasable_datatype_wrappers {
        g.ctx.line("_dafny._optimizeWrappers = false;");
    }
    if !opts.unicode_char {
        g.ctx.line("_dafny._unicodeChar = false;");
    }

    for dt in &cp.program.datatypes {
        emit_datatype(&mut g, dt)?;
    }
    for tr in &cp.program.traits {
        emit_trait(&mut g, tr)?;
    }
    for nt in &cp.program.newtypes {
        emit_newtype(&mut g, nt)?;
    }
    for cls in &cp.program.classes {
        emit_class(&mut g, cls)?;
    }
    for c in order_emitted_top_consts(cp, &g.ctx.reachable) {
        emit_const(&mut g, c)?;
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
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "[\"\"]"
        } else {
            ""
        };
        if let Some(cid) = main_m.enclosing_datatype {
            let cname = g.ctx.ty_name(cid);
            if main_m.is_static {
                g.ctx.line(&format!("{cname}.{mname}({arg});"));
            } else {
                g.ctx.line(&format!("(new {cname}()).{mname}({arg});"));
            }
        } else {
            g.ctx.line(&format!("{mname}({arg});"));
        }
    }
}

fn emit_datatype(g: &mut JsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(g.ctx.cp, dt);
    let unwrapped_prop = if unwrapped { ", _unwrapped: true" } else { "" };
    let co_prop = if dt.is_codatatype {
        ", _isCo: true"
    } else {
        ""
    };
    g.ctx.line(&format!("class {dt_name} {{"));
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, JS_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let display_name = escape_string_lit(&dt_ctor_display_name(dt, &ctor.name), false);
        let non_ghost_params: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        let non_ghost: Vec<String> = non_ghost_params
            .iter()
            .map(|p| sanitize_ident(&p.name, JS_RESERVED))
            .collect();
        let str_fields: Vec<String> = non_ghost_params
            .iter()
            .filter(|p| {
                matches!(
                    g.ctx.cp.unwrap_ty(&p.ty),
                    Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
                )
            })
            .map(|p| format!("{}: true", sanitize_ident(&p.name, JS_RESERVED)))
            .collect();
        let str_fields_prop = if str_fields.is_empty() {
            String::new()
        } else {
            format!(", _strFields: {{ {} }}", str_fields.join(", "))
        };
        let fields_arr: Vec<String> = non_ghost
            .iter()
            .map(|f| format!("\"{}\"", escape_string_lit(f, false)))
            .collect();
        let params_s = non_ghost.join(", ");
        let body_props = if non_ghost.is_empty() {
            String::new()
        } else {
            format!(", {params_s}")
        };
        g.ctx.line(&format!(
            "static {cname}({params_s}) {{ return Object.freeze(Object.assign(Object.create({dt_name}.prototype), {{ _dafnyDt: \"{dt_name}\", _tag: \"{raw_cname}\", _display: \"{display_name}\"{unwrapped_prop}{co_prop}{str_fields_prop}, _fields: [{}]{body_props} }})); }}",
            fields_arr.join(", ")
        ));
    }
    emit_datatype_consts(g, dt)?;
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
    Ok(())
}

fn emit_datatype_consts(g: &mut JsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let mut dt_td_params = Vec::new();
    for tp in &dt.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            dt_td_params.push(td);
        }
    }
    let dt_has_auto_init = !dt_td_params.is_empty();
    let dt_td_s = dt_td_params.join(", ");
    for c in &g.ctx.cp.program.consts {
        if c.is_ghost || c.enclosing_type != Some(dt.id) {
            continue;
        }
        if c.is_static && enclosing_takes_tp_args(g.ctx.cp, dt.id, true) {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            let val = match &c.init {
                Some(e) => js_expr(g, e)?,
                None => js_default(g, &c.ty)?,
            };
            g.ctx
                .line(&format!("static {fname}({dt_td_s}) {{ return {val}; }}"));
        } else if !c.is_static && is_instance_ref_const(g.ctx.cp, c.id).is_some() {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            let val = match &c.init {
                Some(e) => js_expr(g, e)?,
                None => js_default(g, &c.ty)?,
            };
            if dt_has_auto_init {
                g.ctx
                    .line(&format!("{fname}({dt_td_s}) {{ return {val}; }}"));
            } else {
                g.ctx.line(&format!("get {fname}() {{ return {val}; }}"));
            }
        }
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_trait(g: &mut JsGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    g.ctx.line(&format!("class {tname} {{"));
    g.ctx.indent();
    if enclosing_takes_tp_args(g.ctx.cp, tr.id, true) {
        let prev_td = std::mem::take(&mut g.type_param_defaults);
        let mut tr_td_params = Vec::new();
        for tp in &tr.type_params {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                tr_td_params.push(td);
            }
        }
        let tr_td_s = tr_td_params.join(", ");
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && c.is_static && c.enclosing_type == Some(tr.id) {
                let fname = sanitize_ident(&c.name, JS_RESERVED);
                let val = match &c.init {
                    Some(e) => js_expr(g, e)?,
                    None => js_default(g, &c.ty)?,
                };
                g.ctx
                    .line(&format!("static {fname}({tr_td_s}) {{ return {val}; }}"));
            }
        }
        g.type_param_defaults = prev_td;
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && f.is_static
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true)?;
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && m.is_static
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_newtype(g: &mut JsGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    let nname = g.ctx.ty_name(nt.id);
    g.ctx.line(&format!("class {nname} {{"));
    g.ctx.indent();
    for fid in &nt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function_ex(g, f, true, !f.is_static, None)?;
        }
    }
    for mid in &nt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method_ex(g, m, true, !m.is_static, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class(g: &mut JsGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    let traits = collect_class_traits(g.ctx.cp, cls);
    g.ctx.line(&format!("class {cname} {{"));
    g.ctx.indent();
    let class_tds = emit_class_ctor(g, cls, &cname, &traits)?;
    emit_class_members(g, cls, &traits, &class_tds)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class_ctor(
    g: &mut JsGen<'_>,
    cls: &ClassHir,
    cname: &str,
    traits: &[&TraitHir],
) -> Result<HashMap<u32, String>, String> {
    let display_cls = if cls.module_path.is_empty() {
        format!("_module.{}", cls.name)
    } else {
        format!("{}.{}", cls.module_path.join("."), cls.name)
    };
    let display_esc = escape_string_lit(&display_cls, false);
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let mut ctor_td_params = Vec::new();
    let mut td_map = HashMap::new();
    for tp in &cls.type_params {
        if tp.is_auto_init {
            ctor_td_params.push(format!("_td_{}", tp.id));
            let field_ref = format!("this._td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, field_ref.clone());
            td_map.insert(tp.id, field_ref);
        }
    }
    g.ctx
        .line(&format!("constructor({}) {{", ctor_td_params.join(", ")));
    g.ctx.indent();
    g.ctx
        .line(&format!("this._dafnyClass = \"{display_esc}\";"));
    let mut runtime_types = vec![format!("\"{}\"", escape_string_lit(cname, false))];
    for tr in traits {
        runtime_types.push(format!(
            "\"{}\"",
            escape_string_lit(&g.ctx.ty_name(tr.id), false)
        ));
    }
    g.ctx.line(&format!(
        "this._dafnyTypes = new Set([{}]);",
        runtime_types.join(", ")
    ));
    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("this._td_{} = _td_{};", tp.id, tp.id));
        }
    }
    let identity_args: Vec<Ty> = cls
        .type_params
        .iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect();
    for (tr, tr_args) in collect_transitive_traits(g.ctx.cp, cls.id, &identity_args) {
        for (tr_tp, arg) in tr.type_params.iter().zip(tr_args.iter()) {
            if tr_tp.is_auto_init {
                let val = js_default(g, arg)?;
                g.ctx.line(&format!("this._td_{} = {val};", tr_tp.id));
                let field_ref = format!("this._td_{}", tr_tp.id);
                g.type_param_defaults.insert(tr_tp.id, field_ref.clone());
                td_map.insert(tr_tp.id, field_ref);
            }
        }
    }
    let mut seen_fields = HashSet::new();
    for fld in cls
        .fields
        .iter()
        .chain(traits.iter().flat_map(|t| t.fields.iter()))
    {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, JS_RESERVED);
            if seen_fields.insert(fname.clone()) {
                let fdef = js_default(g, &fld.ty)?;
                g.ctx.line(&format!("this.{fname} = {fdef};"));
            }
        }
    }
    let owner_ids: Vec<DefId> = std::iter::once(cls.id)
        .chain(traits.iter().map(|t| t.id))
        .collect();
    for oid in owner_ids {
        let inst_consts: Vec<&ConstHir> = g
            .ctx
            .cp
            .program
            .consts
            .iter()
            .filter(|c| !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid))
            .collect();
        for c in inst_consts {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            if c.init.is_none() && seen_fields.insert(fname.clone()) {
                let val = js_default(g, &c.ty)?;
                g.ctx.line(&format!("this.{fname} = {val};"));
            }
        }
    }
    if cls.is_iterator {
        g.ctx.line("this._gen = null;");
    }
    g.type_param_defaults = prev_td;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(td_map)
}

fn emit_class_members(
    g: &mut JsGen<'_>,
    cls: &ClassHir,
    traits: &[&TraitHir],
    class_tds: &HashMap<u32, String>,
) -> Result<(), String> {
    let prev_td = std::mem::replace(&mut g.type_param_defaults, class_tds.clone());
    let mut seen_getters = HashSet::new();
    let owner_ids: Vec<DefId> = std::iter::once(cls.id)
        .chain(traits.iter().map(|t| t.id))
        .collect();
    for oid in owner_ids {
        let inst_consts: Vec<&ConstHir> = g
            .ctx
            .cp
            .program
            .consts
            .iter()
            .filter(|c| {
                !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_some()
            })
            .collect();
        for c in inst_consts {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            if seen_getters.insert(fname.clone())
                && let Some(init) = &c.init
            {
                let val = js_expr(g, init)?;
                g.ctx.line(&format!("get {fname}() {{ return {val}; }}"));
            }
        }
    }
    g.type_param_defaults = prev_td;

    if enclosing_takes_tp_args(g.ctx.cp, cls.id, true) {
        let prev_static_td = std::mem::take(&mut g.type_param_defaults);
        let mut cls_td_params = Vec::new();
        for tp in &cls.type_params {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                cls_td_params.push(td);
            }
        }
        let cls_td_s = cls_td_params.join(", ");
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && c.is_static && c.enclosing_type == Some(cls.id) {
                let fname = sanitize_ident(&c.name, JS_RESERVED);
                let val = match &c.init {
                    Some(e) => js_expr(g, e)?,
                    None => js_default(g, &c.ty)?,
                };
                g.ctx
                    .line(&format!("static {fname}({cls_td_s}) {{ return {val}; }}"));
            }
        }
        g.type_param_defaults = prev_static_td;
    }

    let mut seen_fns = HashSet::new();
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            seen_fns.insert(g.ctx.fn_name(*fid));
            emit_function_ex(g, f, true, false, (!f.is_static).then_some(class_tds))?;
        }
    }
    for tr in traits {
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && seen_fns.insert(g.ctx.fn_name(*fid))
            {
                emit_function_ex(g, f, true, false, Some(class_tds))?;
            }
        }
    }
    if cls.is_iterator {
        emit_js_iterator_methods(g, cls, class_tds)?;
        return Ok(());
    }
    let mut seen_methods = HashSet::new();
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            seen_methods.insert(g.ctx.method_name(*mid));
            emit_method_ex(g, m, true, false, (!m.is_static).then_some(class_tds))?;
        }
    }
    for tr in traits {
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && seen_methods.insert(g.ctx.method_name(*mid))
            {
                emit_method_ex(g, m, true, false, Some(class_tds))?;
            }
        }
    }
    Ok(())
}

fn emit_js_iterator_methods(
    g: &mut JsGen<'_>,
    cls: &ClassHir,
    class_tds: &HashMap<u32, String>,
) -> Result<(), String> {
    let methods: Vec<&MethodHir> = cls
        .methods
        .iter()
        .filter_map(|mid| g.ctx.cp.methods.get(mid).copied())
        .collect();
    if let Some(ctor_m) = methods
        .iter()
        .copied()
        .find(|m| m.kind == MethodKind::Constructor)
    {
        g.ctx.locals.clear();
        g.ctx.local_aliases.clear();
        let mname = g.ctx.method_name(ctor_m.id);
        let mut params = Vec::new();
        for tp in &ctor_m.type_params {
            if tp.is_auto_init {
                params.push(format!("_td_{}", tp.id));
            }
        }
        let non_ghost_p: Vec<&VarDeclHir> = ctor_m.params.iter().filter(|p| !p.is_ghost).collect();
        for p in &non_ghost_p {
            params.push(g.ctx.local_name(p));
        }
        g.ctx.line(&format!("{mname}({}) {{", params.join(", ")));
        g.ctx.indent();
        for p in &non_ghost_p {
            let fname = sanitize_ident(&p.name, JS_RESERVED);
            let lname = g.ctx.local_name(p);
            g.ctx.line(&format!("this.{fname} = {lname};"));
        }
        g.ctx.line("this._gen = this._iterBody();");
        g.ctx.dedent();
        g.ctx.line("}");
    }
    if let Some(body) = &cls.iterator_body {
        g.ctx.locals.clear();
        g.ctx.local_aliases.clear();
        let prev_td = std::mem::replace(&mut g.type_param_defaults, class_tds.clone());
        let prev_this = g.this_override.replace("this".to_owned());
        let prev_yields = std::mem::replace(&mut g.iter_yields, cls.iterator_yields.clone());
        let prev_ghost =
            std::mem::replace(&mut g.ghost_locals, collect_ghost_locals(&[], &[], body));
        g.ctx.line("*_iterBody() {");
        g.ctx.indent();
        emit_stmt_seq(g, body, &[], false)?;
        g.ctx.dedent();
        g.ctx.line("}");
        g.ghost_locals = prev_ghost;
        g.iter_yields = prev_yields;
        g.this_override = prev_this;
        g.type_param_defaults = prev_td;
    }
    if let Some(mn_m) = methods.iter().copied().find(|m| m.name == "MoveNext") {
        let mname = g.ctx.method_name(mn_m.id);
        g.ctx.line(&format!("{mname}() {{"));
        g.ctx.indent();
        g.ctx.line("if (!this._gen) this._gen = this._iterBody();");
        g.ctx.line("const _r = this._gen.next();");
        g.ctx.line("return !_r.done;");
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_const(g: &mut JsGen<'_>, c: &ConstHir) -> Result<(), String> {
    if c.is_static
        && c.enclosing_type
            .is_some_and(|oid| enclosing_takes_tp_args(g.ctx.cp, oid, true))
    {
        return Ok(());
    }
    let name = g.ctx.const_name(c.id);
    let e = match &c.init {
        Some(init) => js_expr(g, init)?,
        None => js_default(g, &c.ty)?,
    };
    g.ctx.line(&format!("const {name} = {e};"));
    Ok(())
}

fn emit_function(g: &mut JsGen<'_>, f: &FunctionHir, in_class: bool) -> Result<(), String> {
    emit_function_ex(g, f, in_class, false, None)
}

fn emit_function_ex(
    g: &mut JsGen<'_>,
    f: &FunctionHir,
    in_class: bool,
    newtype_inst: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_tail = g.tail_target.take();
    let new_ghost = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        collect_ghost_locals(&f.params, &rets, stmts)
    });
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, new_ghost);

    let fname = g.ctx.fn_name(f.id);
    let mut params: Vec<String> = Vec::new();
    if newtype_inst {
        params.push("_this".to_owned());
        g.this_override = Some("_this".to_owned());
    }
    if let Some(ctd) = class_tds {
        g.type_param_defaults.extend(ctd.clone());
    } else if let Some(oid) = f.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, f.is_static)
    {
        for tp in owner_type_params(g.ctx.cp, oid) {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                params.push(td);
            }
        }
    }
    for tp in &f.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            params.push(td);
        }
    }
    let param_names: Vec<String> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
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
    g.ctx
        .line(&format!("{prefix}{fname}({}) {{", params.join(", ")));
    g.ctx.indent();
    let has_this = in_class && !f.is_static;
    let res = emit_function_body(g, f, has_this, newtype_inst, param_names);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.tail_target = prev_tail;
    res
}

fn emit_function_body(
    g: &mut JsGen<'_>,
    f: &FunctionHir,
    has_this: bool,
    newtype_inst: bool,
    param_names: Vec<String>,
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        for rv in &rets {
            let rname = g.ctx.local_name(rv);
            let def = js_default(g, &rv.ty)?;
            g.ctx.line(&format!("let {rname} = {def};"));
        }
        let is_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, f.id, &ret_ids, stmts);
        if is_tail {
            if has_this && !newtype_inst {
                g.ctx.line("let _this = this;");
                g.this_override = Some("_this".to_owned());
            }
            g.tail_target = Some(TailTarget {
                id: f.id,
                ret_ids,
                param_names,
                has_this,
            });
            g.ctx.line("while (true) {");
            g.ctx.indent();
        }
        emit_stmt_seq(g, stmts, &rets, is_tail)?;
        if is_tail {
            if let Some(rv) = &f.return_var {
                let rname = g.ctx.local_name(rv);
                g.ctx.line(&format!("return {rname};"));
            }
            g.ctx.dedent();
            g.ctx.line("}");
        } else if let Some(rv) = &f.return_var {
            let rname = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rname};"));
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) {
            if has_this && !newtype_inst {
                g.ctx.line("let _this = this;");
                g.this_override = Some("_this".to_owned());
            }
            let tail = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names,
                has_this,
            };
            g.ctx.line("while (true) {");
            g.ctx.indent();
            emit_js_tail_fn_expr(g, body, &tail)?;
            g.ctx.dedent();
            g.ctx.line("}");
        } else {
            let b = js_expr(g, body)?;
            g.ctx.line(&format!("return {b};"));
        }
    } else {
        let def = js_default(g, &f.return_ty)?;
        g.ctx.line(&format!("return {def};"));
    }
    Ok(())
}

fn emit_method(g: &mut JsGen<'_>, m: &MethodHir, in_class: bool) -> Result<(), String> {
    emit_method_ex(g, m, in_class, false, None)
}

fn emit_method_ex(
    g: &mut JsGen<'_>,
    m: &MethodHir,
    in_class: bool,
    newtype_inst: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_tail = g.tail_target.take();
    let new_ghost = collect_ghost_locals(&m.params, &m.returns, m.body.as_deref().unwrap_or(&[]));
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, new_ghost);

    let mname = g.ctx.method_name(m.id);
    let mut params: Vec<String> = Vec::new();
    if newtype_inst {
        params.push("_this".to_owned());
        g.this_override = Some("_this".to_owned());
    }
    if let Some(ctd) = class_tds {
        g.type_param_defaults.extend(ctd.clone());
    } else if let Some(oid) = m.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, m.is_static)
    {
        for tp in owner_type_params(g.ctx.cp, oid) {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                params.push(td);
            }
        }
    }
    for tp in &m.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            params.push(td);
        }
    }
    let param_names: Vec<String> = m
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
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
    g.ctx
        .line(&format!("{prefix}{mname}({}) {{", params.join(", ")));
    g.ctx.indent();
    let res = emit_method_body(g, m, in_class, newtype_inst, param_names);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.tail_target = prev_tail;
    res
}

fn emit_method_body(
    g: &mut JsGen<'_>,
    m: &MethodHir,
    in_class: bool,
    newtype_inst: bool,
    param_names: Vec<String>,
) -> Result<(), String> {
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_ids: Vec<LocalId> = non_ghost_rets.iter().map(|r| r.id).collect();
    for r in &non_ghost_rets {
        let rname = g.ctx.local_name(r);
        let def = js_default(g, &r.ty)?;
        g.ctx.line(&format!("let {rname} = {def};"));
    }
    let has_this = in_class && !m.is_static;
    let body = m.body.as_deref().unwrap_or(&[]);
    let is_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, m.id, &ret_ids, body);
    if is_tail {
        if has_this && !newtype_inst {
            g.ctx.line("let _this = this;");
            g.this_override = Some("_this".to_owned());
        }
        g.tail_target = Some(TailTarget {
            id: m.id,
            ret_ids,
            param_names,
            has_this,
        });
        g.ctx.line("while (true) {");
        g.ctx.indent();
    }
    emit_stmt_seq(g, body, &m.returns, is_tail)?;
    if non_ghost_rets.len() == 1 {
        let r = g.ctx.local_name(non_ghost_rets[0]);
        g.ctx.line(&format!("return {r};"));
    } else if non_ghost_rets.len() > 1 {
        let rs: Vec<String> = non_ghost_rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return [{}];", rs.join(", ")));
    } else if is_tail {
        g.ctx.line("return;");
    }
    if is_tail {
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_stmt_seq(
    g: &mut JsGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let last_exec = if in_tail {
        stmts
            .iter()
            .rposition(|s| !is_compiled_noop(g.ctx.cp, &g.ghost_locals, s))
    } else {
        None
    };
    for (idx, s) in stmts.iter().enumerate() {
        emit_stmt_impl(g, s, all_returns, last_exec == Some(idx), None)?;
    }
    Ok(())
}

fn emit_stmt(
    g: &mut JsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    emit_stmt_impl(g, stmt, all_returns, false, dafny_label)
}

fn emit_stmt_impl(
    g: &mut JsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    in_tail: bool,
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt) {
        return Ok(());
    }
    if let Some(outer_lbl) = dafny_label.as_ref()
        && !matches!(
            stmt.kind,
            TypedStmtKind::Block(_) | TypedStmtKind::While { .. } | TypedStmtKind::For { .. }
        )
    {
        let jlbl = g.ctx.fresh_tmp("_blk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(outer_lbl.clone()),
            break_label: jlbl.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
        });
        g.ctx.line(&format!("{jlbl}: {{"));
        g.ctx.indent();
        let res = emit_stmt_impl(g, stmt, all_returns, in_tail, None);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        return res;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns, in_tail, dafny_label),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs, in_tail),
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            outs,
            ..
        } => emit_method_call(
            g,
            *method,
            type_args,
            receiver.as_ref(),
            args,
            outs,
            in_tail,
        ),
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
            in_tail,
        ),
        TypedStmtKind::IfCase { cases } => emit_if_case_stmt(g, cases, all_returns, in_tail),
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
            emit_match_stmt(g, scrutinee, cases, all_returns, in_tail)
        }
        _ => emit_stmt_tail(g, stmt, all_returns, in_tail),
    }
}

fn emit_stmt_tail(
    g: &mut JsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    in_tail: bool,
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
        TypedStmtKind::Break { label, count } => emit_break_stmt(g, label.as_deref(), *count),
        TypedStmtKind::Continue { label, count } => emit_continue_stmt(g, label.as_deref(), *count),
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt_impl(g, stmt, all_returns, in_tail, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| {
                    let s = js_expr(g, a)?;
                    if matches!(
                        g.ctx.cp.unwrap_ty(&a.ty),
                        Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
                    ) {
                        Ok(format!("_dafny.printStr({s})"))
                    } else {
                        Ok(s)
                    }
                })
                .collect::<Result<_, String>>()?;
            g.ctx.line(&format!("_dafny.print({});", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::Yield(values) => {
            let yf_names = g.iter_yields.clone();
            for (yf, val) in yf_names.iter().zip(values.iter()) {
                let v_s = js_expr(g, val)?;
                let f_ident = sanitize_ident(yf, JS_RESERVED);
                g.ctx.line(&format!("this.{f_ident} = {v_s};"));
            }
            g.ctx.line("yield;");
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let mut target_vars = Vec::new();
            let mut has_non_local = false;
            for l in lhs {
                if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                    continue;
                }
                if let TypedAssignLhs::Local(id, name, ty, _) = l {
                    target_vars.push((*id, g.ctx.lookup_local(*id, name), ty.clone()));
                } else {
                    has_non_local = true;
                }
            }
            if has_non_local {
                return Err(
                    "assign-such-that (`:|`) to non-local LHS is not supported in JS codegen"
                        .to_owned(),
                );
            }
            if !target_vars.is_empty() {
                emit_js_such_that_multi(g, &target_vars, predicate)?;
            }
            Ok(())
        }
        TypedStmtKind::Forall {
            binders,
            range,
            body: Some(stmts),
            ..
        } if !stmts
            .iter()
            .all(|s| is_compiled_noop(g.ctx.cp, &g.ghost_locals, s)) =>
        {
            emit_js_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        _ => Ok(()),
    }
}

fn emit_break_stmt(g: &mut JsGen<'_>, label: Option<&str>, count: usize) -> Result<(), String> {
    if let Some(frame) = g.ctx.resolve_break_target(label, count) {
        if label.is_some() || count > 1 {
            let lbl = frame.break_label.clone();
            g.ctx.line(&format!("break {lbl};"));
        } else {
            g.ctx.line("break;");
        }
        Ok(())
    } else if label.is_none() && count <= 1 {
        g.ctx.line("break;");
        Ok(())
    } else {
        Err("unresolved `break` target in JS codegen".to_owned())
    }
}

fn emit_continue_stmt(g: &mut JsGen<'_>, label: Option<&str>, count: usize) -> Result<(), String> {
    if let Some(frame) = g.ctx.resolve_continue_target(label, count) {
        if label.is_some() || count > 1 {
            let lbl = frame.continue_label.clone();
            g.ctx.line(&format!("continue {lbl};"));
        } else {
            g.ctx.line("continue;");
        }
        Ok(())
    } else if label.is_none() && count <= 1 {
        g.ctx.line("continue;");
        Ok(())
    } else {
        Err("unresolved `continue` target in JS codegen".to_owned())
    }
}

fn emit_block_stmt(
    g: &mut JsGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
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
        let res = emit_stmt_seq(g, stmts, all_returns, in_tail);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        res
    } else {
        emit_stmt_seq(g, stmts, all_returns, in_tail)
    }
}

fn emit_if_stmt(
    g: &mut JsGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => js_expr(g, c)?,
    };
    g.ctx.line(&format!("if ({cs}) {{"));
    g.ctx.indent();
    emit_stmt_seq(g, then_branch, all_returns, in_tail)?;
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_stmt_impl(g, el, all_returns, in_tail, None)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut JsGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let gs = js_expr(g, guard)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} ({gs}) {{"));
        g.ctx.indent();
        emit_stmt_seq(g, body, all_returns, in_tail)?;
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
    let res = body.map_or(Ok(()), |b| emit_stmt_seq(g, b, all_returns, false));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    res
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
    let vn = g.ctx.local_name(spec.var);
    let ss = js_expr(g, spec.start)?;
    let lbl = g.ctx.fresh_tmp("_for");
    g.ctx.line(&format!("let {vn} = {ss};"));
    if let Some(end_e) = spec.end {
        let es = js_expr(g, end_e)?;
        let lim = g.ctx.fresh_tmp("_end");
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
    } else {
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: spec.dafny_label.clone(),
            break_label: lbl.clone(),
            continue_label: lbl.clone(),
            is_loop: true,
            is_rust_for_step: false,
        });
        if spec.dir == ForDir::To {
            g.ctx.line(&format!("{lbl}: for (; ; {vn} += 1n) {{"));
            g.ctx.indent();
        } else {
            g.ctx.line(&format!("{lbl}: for (; ; ) {{"));
            g.ctx.indent();
            g.ctx.line(&format!("{vn} -= 1n;"));
        }
    }
    let res = spec
        .body
        .map_or(Ok(()), |b| emit_stmt_seq(g, b, all_returns, false));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    res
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
                        TypedAssignRhs::Havoc(_) => js_default(g, &v.ty)?,
                    };
                    g.ctx.line(&format!("let {vn} = {rs};"));
                }
            } else {
                for v in exec_vars {
                    let vn = g.ctx.local_name(v);
                    let def = js_default(g, &v.ty)?;
                    g.ctx.line(&format!("let {vn} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { predicate, .. }) => {
            let mut target_vars = Vec::with_capacity(exec_vars.len());
            for v in &exec_vars {
                let vn = g.ctx.local_name(v);
                let def = js_default(g, &v.ty)?;
                g.ctx.line(&format!("let {vn} = {def};"));
                target_vars.push((v.id, vn, v.ty.clone()));
            }
            emit_js_such_that_multi(g, &target_vars, predicate)?;
        }
        None => {
            for v in exec_vars {
                let vn = g.ctx.local_name(v);
                let def = js_default(g, &v.ty)?;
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
    in_tail: bool,
) -> Result<(), String> {
    if in_tail
        && let Some(tt) = g.tail_target.clone()
        && let Some((recv, fn_args)) =
            tail_fn_assign_call(g.ctx.cp, &g.ghost_locals, tt.id, &tt.ret_ids, lhs, rhs)
    {
        let f_hir = g.ctx.cp.functions.get(&tt.id).copied();
        let new_vals: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), fn_args)
            .into_iter()
            .map(|a| js_expr(g, a))
            .collect::<Result<_, _>>()?;
        return emit_js_tail_continue(g, &tt, recv, &new_vals);
    }
    let pairs: Vec<(&TypedAssignLhs, &TypedAssignRhs)> = lhs
        .iter()
        .zip(rhs.iter())
        .filter(|(l, _)| !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l))
        .collect();
    let mut tmps = Vec::with_capacity(pairs.len());
    for (l, r) in &pairs {
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => js_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => js_default(g, l.ty())?,
        };
        g.ctx.line(&format!("const {tmp} = {rs};"));
        tmps.push(tmp);
    }
    // Evaluate all LHS receivers and index expressions before any mutation so
    // simultaneous updates (e.g. `m[a, b], a := ...`) see pre-assignment values.
    let mut targets = Vec::with_capacity(pairs.len());
    for (l, _) in &pairs {
        targets.push(prepare_js_lhs_target(g, l)?);
    }
    for (target, t) in targets.into_iter().zip(tmps.iter()) {
        write_js_lhs_target(g, target, t);
    }
    Ok(())
}

enum PreparedJsLhs {
    Local(String),
    Field { recv: String, field: String },
    Index { recv: String, idxs: Vec<String> },
}

fn prepare_js_lhs_target(g: &mut JsGen<'_>, lhs: &TypedAssignLhs) -> Result<PreparedJsLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedJsLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = js_expr(g, receiver)?;
            let r_tmp = g.ctx.fresh_tmp("_lhs_r");
            g.ctx.line(&format!("const {r_tmp} = {rs};"));
            Ok(PreparedJsLhs::Field {
                recv: r_tmp,
                field: sanitize_ident(field, JS_RESERVED),
            })
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = js_expr(g, receiver)?;
            let r_tmp = g.ctx.fresh_tmp("_lhs_r");
            g.ctx.line(&format!("const {r_tmp} = {rs};"));
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("0".to_owned());
            } else {
                for ix in indices {
                    let is = js_expr(g, ix)?;
                    let itmp = g.ctx.fresh_tmp("_lhs_i");
                    g.ctx.line(&format!("const {itmp} = Number({is});"));
                    idx_tmps.push(itmp);
                }
            }
            Ok(PreparedJsLhs::Index {
                recv: r_tmp,
                idxs: idx_tmps,
            })
        }
    }
}

fn write_js_lhs_target(g: &mut JsGen<'_>, target: PreparedJsLhs, val: &str) {
    match target {
        PreparedJsLhs::Local(lname) => {
            g.ctx.line(&format!("{lname} = {val};"));
        }
        PreparedJsLhs::Field { recv, field } => {
            g.ctx.line(&format!("{recv}.{field} = {val};"));
        }
        PreparedJsLhs::Index { recv, idxs } => {
            let mut chain = String::new();
            for it in idxs {
                let _ = write!(chain, "[{it}]");
            }
            g.ctx.line(&format!("{recv}{chain} = {val};"));
        }
    }
}

fn emit_method_call(
    g: &mut JsGen<'_>,
    method: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
    in_tail: bool,
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    if m_hir.is_some_and(|m| m.is_ghost) {
        return Ok(());
    }
    if in_tail
        && let Some(tt) = g.tail_target.clone()
        && tail_call_rewrite_args(
            g.ctx.cp,
            &g.ghost_locals,
            tt.id,
            &tt.ret_ids,
            outs,
            method,
            &[],
        )
    {
        let new_vals: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
            .into_iter()
            .map(|a| js_expr(g, a))
            .collect::<Result<_, _>>()?;
        return emit_js_tail_continue(g, &tt, receiver, &new_vals);
    }
    let mut cargs = Vec::new();
    if let Some(m) = m_hir
        && let Some(oid) = m.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, m.is_static)
    {
        let mut pairs: Vec<(&Ty, &Ty)> = m
            .params
            .iter()
            .zip(args.iter())
            .map(|(p, a)| (&p.ty, &a.ty))
            .collect();
        for (r, out) in m.returns.iter().zip(outs.iter()) {
            let out_ty = match out {
                TypedAssignLhs::Local(_, _, t, _)
                | TypedAssignLhs::Field { ty: t, .. }
                | TypedAssignLhs::Index { ty: t, .. } => t,
            };
            pairs.push((&r.ty, out_ty));
        }
        let enc_args = infer_enclosing_type_args(g.ctx.cp, oid, receiver, &pairs);
        cargs.extend(js_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(js_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    )?);
    for a in exec_call_args(m_hir.map(|m| m.params.as_slice()), args) {
        cargs.push(js_expr(g, a)?);
    }
    let call = js_member_call_expr(
        g,
        &mname,
        m_hir.and_then(|m| m.enclosing_datatype),
        m_hir.is_none_or(|m| m.is_static),
        receiver,
        &cargs,
    )?;
    let total_ret_slots = m_hir.map_or(outs.len(), |m| {
        m.returns.iter().filter(|r| !r.is_ghost).count()
    });
    let mut assigns = Vec::new();
    let mut slot = 0_usize;
    for (idx, l) in outs.iter().enumerate() {
        if m_hir.is_some_and(|m| m.returns.get(idx).is_some_and(|r| r.is_ghost)) {
            continue;
        }
        if !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
            assigns.push((slot, l));
        }
        slot += 1;
    }
    if total_ret_slots == 0 || assigns.is_empty() {
        g.ctx.line(&format!("{call};"));
    } else if total_ret_slots == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("const {tmp} = {call};"));
        emit_single_lhs_assign(g, assigns[0].1, &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("const {tmp} = {call};"));
        for (s_idx, l) in assigns {
            emit_single_lhs_assign(g, l, &format!("{tmp}[{s_idx}]"))?;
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
    in_tail: bool,
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let raw_sc = js_expr(g, scrutinee)?;
    let sc = if is_codatatype_ty(g.ctx.cp, &scrutinee.ty) {
        format!("_dafny.force({raw_sc})")
    } else {
        raw_sc
    };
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
        emit_stmt_seq(g, &c.body, all_returns, in_tail)?;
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
            let idx_chain = js_index_chain(g, indices)?;
            g.ctx.line(&format!("{rs}{idx_chain} = {val};"));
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
            let sc_s = if dt.is_codatatype {
                format!("_dafny.force({scrut})")
            } else {
                scrut.to_owned()
            };
            let mut conds = vec![format!("({sc_s} && {sc_s}._tag === \"{raw_cname}\")")];
            for (f, subpat) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, JS_RESERVED);
                let field_access = format!("{sc_s}.{fname}");
                conds.push(js_pattern_cond(g, &field_access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!("Array.isArray({scrut})")];
            if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
                for (c_idx, orig_idx) in ids.into_iter().enumerate() {
                    if let Some(subpat) = elems.get(orig_idx) {
                        let elem_access = format!("{scrut}[{c_idx}]");
                        conds.push(js_pattern_cond(g, &elem_access, subpat, bindings)?);
                    }
                }
            } else {
                for (idx, subpat) in elems.iter().enumerate() {
                    let elem_access = format!("{scrut}[{idx}]");
                    conds.push(js_pattern_cond(g, &elem_access, subpat, bindings)?);
                }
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

fn js_default(g: &mut JsGen<'_>, ty: &Ty) -> Result<String, String> {
    js_default_at(g, ty, 0)
}

fn js_default_at(g: &mut JsGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("null".to_owned());
    }
    let cp = g.ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return js_expr(g, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return js_expr(g, w);
            }
        }
        Ty::Ghost(inner) => return js_default_at(g, inner, depth),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("false".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("0n".to_owned()),
        Ty::Real => Ok("_dafny.real(0n, 1n)".to_owned()),
        Ty::Char => Ok("_dafny.char(\"D\")".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "null".to_owned())),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                Ok("\"\"".to_owned())
            } else {
                Ok("[]".to_owned())
            }
        }
        Ty::Set(_) | Ty::ISet(_) => Ok("_dafny.set([])".to_owned()),
        Ty::MultiSet(_) => Ok("_dafny.ms([])".to_owned()),
        Ty::Map(_, _) | Ty::IMap(_, _) => Ok("_dafny.map([])".to_owned()),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(js_default_at(g, e, depth + 1)?);
                }
            }
            Ok(format!("_dafny.tuple({})", ds.join(", ")))
        }
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = cp.datatypes.get(id).copied() else {
                return Ok("null".to_owned());
            };
            let Some(ctor) = choose_grounding_ctor(cp, dt) else {
                return Ok("null".to_owned());
            };
            let dt_name = g.ctx.ty_name(dt.id);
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
                    ctor_args.push(js_default_at(g, &pty, depth + 1)?);
                }
            }
            let call = format!("{dt_name}.{cname}({})", ctor_args.join(", "));
            if dt.is_codatatype {
                Ok(format!("_dafny.lazy(() => {call})"))
            } else {
                Ok(call)
            }
        }
        Ty::Arrow { kind, ret, .. } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("null".to_owned());
            }
            let rdef = js_default_at(g, ret, depth + 1)?;
            let body = if rdef == "0n" {
                "_dafny.ZERO".to_owned()
            } else {
                rdef
            };
            Ok(format!("function () {{ return {body}; }}"))
        }
        _ => Ok("null".to_owned()),
    }
}

fn js_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("{}n", clean_js_int_lit(s))),
        TypedExprKind::RealLit(s) => Ok(format!(
            "_dafny.realFromStr(\"{}\")",
            escape_string_lit(s, false)
        )),
        TypedExprKind::CharLit(s, raw_unit) => Ok(raw_unit.as_ref().map_or_else(
            || format!("_dafny.char(\"{}\")", escape_char_lit(s, false)),
            |u| format!("_dafny.char(\"\\u{u:04x}\")"),
        )),
        TypedExprKind::StringLit(s, raw_units) => Ok(js_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver) => {
            js_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(g.this_override.clone().unwrap_or_else(|| "this".to_owned())),
        TypedExprKind::Null => Ok("null".to_owned()),
        TypedExprKind::Tuple(elems) => js_tuple_expr(g, &expr.ty, elems),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!("({})[{mapped}]", js_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => js_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("_dafny.len({})", js_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => js_unary_expr(g, *op, inner, &expr.ty),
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
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => js_control_expr(g, expr),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = js_expr(g, inner)?;
            js_is_type_expr(g, &ins, &inner.ty, target)
        }
        TypedExprKind::Error => Err(
            "ghost or invalid expression (`Error`) encountered in executable JS codegen".to_owned(),
        ),
        other => Err(format!(
            "ghost or invalid expression (`{}`) encountered in executable JS codegen",
            std::any::type_name_of_val(other)
        )),
    }
}

fn js_const_ref_expr(
    g: &mut JsGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = sanitize_ident(&c.name, JS_RESERVED);
        let recv_s = if let Some(rec) = receiver {
            format!("({})", js_expr(g, rec)?)
        } else {
            g.this_override.as_deref().unwrap_or("this").to_owned()
        };
        if let Some(eid) = c.enclosing_type
            && g.ctx.cp.datatypes.contains_key(&eid)
            && enclosing_takes_tp_args(g.ctx.cp, eid, false)
        {
            let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
            let tds = js_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
            return Ok(format!("{recv_s}.{fname}({})", tds.join(", ")));
        }
        Ok(format!("{recv_s}.{fname}"))
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let fname = sanitize_ident(&c.name, JS_RESERVED);
        let tname = g.ctx.ty_name(eid);
        let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
        let tds = js_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
        Ok(format!("{tname}.{fname}({})", tds.join(", ")))
    } else {
        Ok(g.ctx.const_name(id))
    }
}

fn js_tuple_expr(g: &mut JsGen<'_>, ty: &Ty, elems: &[TypedExpr]) -> Result<String, String> {
    let es: Vec<String> = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
        ids.into_iter()
            .filter_map(|i| elems.get(i))
            .map(|e| js_expr(g, e))
            .collect::<Result<_, _>>()?
    } else {
        elems
            .iter()
            .map(|e| js_expr(g, e))
            .collect::<Result<_, _>>()?
    };
    Ok(format!("_dafny.tuple({})", es.join(", ")))
}

fn js_unary_expr(
    g: &mut JsGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    result_ty: &Ty,
) -> Result<String, String> {
    let ins = js_expr(g, inner)?;
    let res = match op {
        UnOp::Not => {
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::BitVec(_)) {
                return Ok(js_mask_bv(&format!("~({ins})"), &inner.ty, g.ctx.cp));
            }
            format!("!({ins})")
        }
        UnOp::Neg => {
            if matches!(g.ctx.cp.unwrap_ty(result_ty), Ty::Real) {
                return Ok(format!("_dafny.realNeg({ins})"));
            }
            format!("-({ins})")
        }
        UnOp::BitNot => format!("~({ins})"),
    };
    if matches!(op, UnOp::Neg | UnOp::BitNot) {
        Ok(js_mask_bv(&res, result_ty, g.ctx.cp))
    } else {
        Ok(res)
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
                .collect::<Result<_, String>>()?;
            if expr.ty.is_string() {
                Ok(format!(
                    "[{}].map(_dafny.charVal).join(\"\")",
                    es.join(", ")
                ))
            } else {
                Ok(format!("[{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = js_expr(g, len)?;
            let is = js_expr(g, init)?;
            let arr =
                format!("Array.from({{ length: Number({ls}) }}, (_, _i) => ({is})(BigInt(_i)))");
            if expr.ty.is_string() {
                Ok(format!("{arr}.map(_dafny.charVal).join(\"\")"))
            } else {
                Ok(arr)
            }
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in JS codegen".to_owned());
            }
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, String>>()?;
            Ok(format!("_dafny.set([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| js_expr(g, e))
                .collect::<Result<_, String>>()?;
            Ok(format!("_dafny.ms([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = js_expr(g, inner)?;
            match g.ctx.cp.unwrap_ty(&inner.ty) {
                Ty::Seq(elem) if matches!(g.ctx.cp.unwrap_ty(elem), Ty::Char) => Ok(format!(
                    "_dafny.ms(typeof ({ins}) === \"string\" ? Array.from({ins}, _dafny.char) : {ins})"
                )),
                Ty::Seq(_) => Ok(format!("_dafny.ms({ins})")),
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
    let to_u = g.ctx.cp.unwrap_ty(to);
    match (g.ctx.cp.unwrap_ty(&inner.ty), to_u) {
        (Ty::Char, Ty::BitVec(_)) => {
            let code = format!("_dafny.charCode({ins})");
            Ok(js_mask_bv(&code, to, g.ctx.cp))
        }
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("_dafny.charCode({ins})")),
        (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::Char) => {
            Ok(format!("_dafny.char(String.fromCodePoint(Number({ins})))"))
        }
        (Ty::Char, Ty::Real) => Ok(format!("_dafny.real(_dafny.charCode({ins}), 1n)")),
        (Ty::Real, Ty::Char) => Ok(format!(
            "_dafny.char(String.fromCodePoint(Number(_dafny.realFloor({ins}))))"
        )),
        (Ty::Real, Ty::Real) => Ok(ins),
        (_, Ty::Real) => Ok(format!("_dafny.real(BigInt({ins}), 1n)")),
        (Ty::Real, Ty::BitVec(_)) => {
            let v = format!("_dafny.realFloor({ins})");
            Ok(js_mask_bv(&v, to, g.ctx.cp))
        }
        (Ty::Real, Ty::Int | Ty::Nat | Ty::Ordinal) => Ok(format!("_dafny.realFloor({ins})")),
        (_, Ty::BitVec(_)) => Ok(js_mask_bv(&ins, to, g.ctx.cp)),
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
                .collect::<Result<_, String>>()?;
            let call = format!("{dt_name}.{cname}({})", cargs.join(", "));
            if dt.is_codatatype {
                Ok(format!("_dafny.lazy(() => {call})"))
            } else {
                Ok(call)
            }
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
            let rs = js_expr(g, receiver)?;
            let recv_s = if dt.is_codatatype {
                format!("_dafny.force({rs})")
            } else {
                format!("({rs})")
            };
            Ok(format!("{recv_s}._tag === \"{raw_cname}\""))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let rs = js_expr(g, receiver)?;
            let recv_s = if g
                .ctx
                .cp
                .datatypes
                .get(datatype)
                .is_some_and(|d| d.is_codatatype)
            {
                format!("_dafny.force({rs})")
            } else {
                format!("({rs})")
            };
            Ok(format!(
                "{recv_s}.{}",
                sanitize_ident(field_name, JS_RESERVED)
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => js_datatype_update(g, receiver, *datatype, updates),
        _ => Err("internal error in js_datatype_expr".to_owned()),
    }
}

fn js_datatype_update(
    g: &mut JsGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    updates: &[(String, TypedExpr)],
) -> Result<String, String> {
    let r_s = js_expr(g, receiver)?;
    let mut non_ghost_names = HashSet::new();
    if let Some(dt) = g.ctx.cp.datatypes.get(&datatype) {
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
            "Object.freeze(Object.assign(Object.create({}.prototype), ({r_s}), {{ {} }}))",
            g.ctx.ty_name(datatype),
            upd_pairs.join(", ")
        ))
    }
}

fn js_call_and_heap_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => js_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = js_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| js_expr(g, a))
                .collect::<Result<_, String>>()?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. } => js_index_slice_expr(g, expr),
        TypedExprKind::RealFloor(inner) => Ok(format!("_dafny.realFloor({})", js_expr(g, inner)?)),
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let rs = js_expr(g, receiver)?;
            if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Ordinal) {
                match field.as_str() {
                    "IsNat" => Ok("true".to_owned()),
                    "IsLimit" => Ok(format!("(({rs}) === 0n)")),
                    "IsSucc" => Ok(format!("(({rs}) > 0n)")),
                    "Offset" => Ok(format!("({rs})")),
                    _ => Err(format!("unknown ORDINAL member `{field}` in JS codegen")),
                }
            } else {
                Ok(format!("({rs}).{}", sanitize_ident(field, JS_RESERVED)))
            }
        }
        TypedExprKind::ArrayLength { receiver, dim } => {
            let rs = js_expr(g, receiver)?;
            if *dim == 0 {
                Ok(format!(
                    "((_a) => _a && _a._dims ? _a._dims[0] : _dafny.len(_a))({rs})"
                ))
            } else {
                Ok(format!(
                    "((_a) => _a && _a._dims ? _a._dims[{dim}] : 0n)({rs})"
                ))
            }
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => js_new_object(g, *class_id, *ctor_id, type_args, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => js_new_array_expr(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in js_call_and_heap_expr".to_owned()),
    }
}

fn js_fn_call_expr(
    g: &mut JsGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return js_default(g, expr_ty);
    }
    let mut cargs = Vec::new();
    if let Some(f) = f_hir
        && let Some(oid) = f.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, f.is_static)
    {
        let mut pairs: Vec<(&Ty, &Ty)> = Vec::new();
        if args.is_empty() && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty) {
            if let Ty::Arrow { params, ret, .. } = g.ctx.cp.unwrap_ty(expr_ty) {
                let exec_params: Vec<&VarDeclHir> =
                    f.params.iter().filter(|p| !p.is_ghost).collect();
                for (p, a) in exec_params.iter().zip(params.iter()) {
                    pairs.push((&p.ty, a));
                }
                pairs.push((&f.return_ty, ret.as_ref()));
            }
        } else {
            for (p, a) in f.params.iter().zip(args.iter()) {
                pairs.push((&p.ty, &a.ty));
            }
            pairs.push((&f.return_ty, expr_ty));
        }
        let enc_args = infer_enclosing_type_args(g.ctx.cp, oid, receiver, &pairs);
        cargs.extend(js_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(js_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        type_args,
    )?);
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return js_fn_arrow_wrapper(g, f, &fname, receiver, &mut cargs);
    }
    for a in exec_call_args(f_hir.map(|f| f.params.as_slice()), args) {
        cargs.push(js_expr(g, a)?);
    }
    js_member_call_expr(
        g,
        &fname,
        f_hir.and_then(|f| f.enclosing_datatype),
        f_hir.is_none_or(|f| f.is_static),
        receiver,
        &cargs,
    )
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
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char) => {
                    Ok(format!("_dafny.strAt({rs}, {i0})"))
                }
                Ty::Seq(inner)
                    if matches!(
                        g.ctx.cp.unwrap_ty(inner),
                        Ty::TypeParam { .. } | Ty::Proxy(_) | Ty::Error
                    ) && indices.len() == 1 =>
                {
                    Ok(format!("_dafny.seqAt({rs}, {i0})"))
                }
                _ => {
                    let chain = js_index_chain(g, indices)?;
                    Ok(format!("({rs}){chain}"))
                }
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
            let recv_u = g.ctx.cp.unwrap_ty(&receiver.ty);
            let is_char_arr = matches!(
                recv_u,
                Ty::Array { elem, .. } if matches!(g.ctx.cp.unwrap_ty(elem), Ty::Char)
            );
            let is_char_seq = matches!(
                recv_u,
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            );
            if is_char_seq {
                let end_arg = match end.as_ref() {
                    None => String::new(),
                    Some(e) => format!(", Number({})", js_expr(g, e)?),
                };
                return Ok(format!("_dafny.strSlice({rs}, {ss}{end_arg})"));
            }
            let slice_call = match end.as_ref() {
                None => format!("({rs}).slice({ss})"),
                Some(e) => format!("({rs}).slice({ss}, Number({}))", js_expr(g, e)?),
            };
            if is_char_arr {
                Ok(format!("{slice_call}.map(_dafny.charVal).join(\"\")"))
            } else {
                Ok(slice_call)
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
    type_args: &[Ty],
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("({ _dafnyClass: \"object\", _dafnyTypes: new Set() })".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    let cls_tds = g
        .ctx
        .cp
        .classes
        .get(&cid)
        .copied()
        .map(|cls| js_tp_default_args(g, &cls.type_params, type_args))
        .transpose()?
        .unwrap_or_default()
        .join(", ");
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(format!("new {cname}({cls_tds})"));
        }
        let mname = g.ctx.method_name(ctor);
        let mut cargs = js_tp_default_args(
            g,
            ctor_hir.map_or(&[][..], |m| m.type_params.as_slice()),
            type_args,
        )?;
        for a in exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args) {
            cargs.push(js_expr(g, a)?);
        }
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "(() => {{ const {obj} = new {cname}({cls_tds}); {obj}.{mname}({}); return {obj}; }})()",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("new {cname}({cls_tds})"))
    }
}

fn js_new_array_expr(
    g: &mut JsGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("_dafny.newArray([])".to_owned()),
            Some(e) => Ok(format!("_dafny.newArray(({}).slice())", js_expr(g, e)?)),
        };
    }
    if dims.len() == 1 {
        let d0 = js_expr(g, &dims[0])?;
        return match init {
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_)) => {
                Ok(format!("_dafny.newArray(({}).slice())", js_expr(g, e)?))
            }
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. }) => {
                let f_s = js_expr(g, e)?;
                Ok(format!(
                    "_dafny.newArray(Array.from({{ length: Number({d0}) }}, (_, _i) => ({f_s})(BigInt(_i))))"
                ))
            }
            _ => {
                let val = js_default(g, elem_ty)?;
                Ok(format!(
                    "_dafny.newArray(Array.from({{ length: Number({d0}) }}, () => ({val})))"
                ))
            }
        };
    }
    let dim_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_d{i}")))
        .collect();
    let mut decls = String::new();
    for (dv, de) in dim_vars.iter().zip(dims.iter()) {
        let ds = js_expr(g, de)?;
        let _ = write!(decls, "const {dv} = {ds}; ");
    }
    let idx_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_i{i}")))
        .collect();
    let mut leaf = if let Some(e) = init
        && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let f_s = js_expr(g, e)?;
        let fn_tmp = g.ctx.fresh_tmp("_fn_init");
        let _ = write!(decls, "const {fn_tmp} = {f_s}; ");
        let args_s: Vec<String> = idx_vars.iter().map(|v| format!("BigInt({v})")).collect();
        format!("{fn_tmp}({})", args_s.join(", "))
    } else {
        js_default(g, elem_ty)?
    };
    for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()).rev() {
        leaf = format!("Array.from({{ length: Number({dv}) }}, (_, {iv}) => ({leaf}))");
    }
    let arr_var = g.ctx.fresh_tmp("_arr");
    Ok(format!(
        "(() => {{ {decls}const {arr_var} = _dafny.newArray({leaf}); {arr_var}._dims = [{}]; return {arr_var}; }})()",
        dim_vars.join(", ")
    ))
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
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => js_let_expr(g, *is_such_that, vars, rhs, body),
        TypedExprKind::Match { scrutinee, cases } => js_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let mut bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            bound.extend(g.ghost_locals.iter().copied());
            let captures: Vec<String> = collect_free_locals(body, &bound)
                .into_iter()
                .filter_map(|(id, _)| {
                    let resolved = g.ctx.resolve_local_id(id);
                    g.ctx.locals.get(&resolved).cloned()
                })
                .collect();
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| g.ctx.local_name(p))
                .collect();
            let arrow = format!("(({}) => {})", ps.join(", "), js_expr(g, body)?);
            if captures.is_empty() {
                Ok(arrow)
            } else {
                let cap_list = captures.join(", ");
                Ok(format!("(({cap_list}) => {arrow})({cap_list})"))
            }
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
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => js_quantifier(g, *kind, binders, range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => js_comprehension(
            g,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in js_control_expr".to_owned()),
    }
}

fn js_match_expr(
    g: &mut JsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let raw_sc = js_expr(g, scrutinee)?;
    let sc = if is_codatatype_ty(g.ctx.cp, &scrutinee.ty) {
        format!("_dafny.force({raw_sc})")
    } else {
        raw_sc
    };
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
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => js_cmp_binary(op, lty, ls, rs),
        BinOp::Disjoint => match lty {
            Ty::MultiSet(_) => Ok(format!("_dafny.msDisjoint({ls}, {rs})")),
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
            Ty::Char => Ok(format!(
                "_dafny.char(String.fromCodePoint(Number(_dafny.charCode({ls}) + _dafny.charCode({rs}))))"
            )),
            Ty::Seq(_) => Ok(format!("_dafny.concat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setUnion({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msUnion({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapUnion({ls}, {rs})")),
            Ty::Real => Ok(format!("_dafny.realAdd({ls}, {rs})")),
            Ty::BitVec(_) => Ok(js_mask_bv(&format!("(({ls}) + ({rs}))"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Char => Ok(format!(
                "_dafny.char(String.fromCodePoint(Number(_dafny.charCode({ls}) - _dafny.charCode({rs}))))"
            )),
            Ty::Real => Ok(format!("_dafny.realSub({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setDiff({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msDiff({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapDiff({ls}, {rs})")),
            Ty::BitVec(_) => Ok(js_mask_bv(&format!("(({ls}) - ({rs}))"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Real => Ok(format!("_dafny.realMul({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setInter({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msInter({ls}, {rs})")),
            Ty::BitVec(_) => Ok(js_mask_bv(&format!("(({ls}) * ({rs}))"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("_dafny.realDiv({ls}, {rs})")),
            _ => Ok(format!("_dafny.div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("_dafny.mod({ls}, {rs})")),
        BinOp::ShiftLeft => {
            let s = format!("(({ls}) << ({rs}))");
            if matches!(lty, Ty::BitVec(_)) {
                Ok(js_mask_bv(&s, lty_raw, cp))
            } else {
                Ok(s)
            }
        }
        BinOp::ShiftRight => Ok(format!("(({ls}) >> ({rs}))")),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => Ok(js_bv_rotate(op, lty_raw, ls, rs, cp)),
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            Err("decreases relation operator is not supported in executable JS codegen".to_owned())
        }
    }
}

fn js_bv_rotate(op: BinOp, ty: &Ty, ls: &str, rs: &str, cp: &CompiledProgram<'_>) -> String {
    let Ty::BitVec(w) = cp.unwrap_ty(ty) else {
        return format!("({ls})");
    };
    let w = *w;
    if w == 0 {
        return "0n".to_owned();
    }
    let expr = if op == BinOp::BvRotateLeft {
        "((_v << _s) | (_v >> (_w - _s))) & _m"
    } else {
        "((_v >> _s) | (_v << (_w - _s))) & _m"
    };
    format!(
        "((_v, _k) => {{ const _w = {w}n, _m = (1n << _w) - 1n, _s = ((_k % _w) + _w) % _w; _v &= _m; return _s === 0n ? _v : ({expr}); }})({ls}, BigInt({rs}))"
    )
}

fn js_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> Result<String, String> {
    match op {
        BinOp::Lt => match lty {
            Ty::Char => Ok(format!("(_dafny.charCode({ls}) < _dafny.charCode({rs}))")),
            Ty::Real => Ok(format!("(_dafny.realCmp({ls}, {rs}) < 0)")),
            Ty::Seq(_) => Ok(format!("_dafny.seqPrefix({ls}, {rs}, true)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(_dafny.len({ls}) < _dafny.len({rs}) && _dafny.setSubset({ls}, {rs}))"
            )),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({ls}, {rs}, true)")),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Char => Ok(format!("(_dafny.charCode({ls}) <= _dafny.charCode({rs}))")),
            Ty::Real => Ok(format!("(_dafny.realCmp({ls}, {rs}) <= 0)")),
            Ty::Seq(_) => Ok(format!("_dafny.seqPrefix({ls}, {rs}, false)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setSubset({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({ls}, {rs}, false)")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => match lty {
            Ty::Char => Ok(format!("(_dafny.charCode({ls}) > _dafny.charCode({rs}))")),
            Ty::Real => Ok(format!("(_dafny.realCmp({ls}, {rs}) > 0)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "(_dafny.len({ls}) > _dafny.len({rs}) && _dafny.setSubset({rs}, {ls}))"
            )),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({rs}, {ls}, true)")),
            _ => Ok(format!("(({ls}) > ({rs}))")),
        },
        BinOp::Ge => match lty {
            Ty::Char => Ok(format!("(_dafny.charCode({ls}) >= _dafny.charCode({rs}))")),
            Ty::Real => Ok(format!("(_dafny.realCmp({ls}, {rs}) >= 0)")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setSubset({rs}, {ls})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msSubset({rs}, {ls}, false)")),
            _ => Ok(format!("(({ls}) >= ({rs}))")),
        },
        _ => Err("internal error in js_cmp_binary".to_owned()),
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
    g: &mut JsGen<'_>,
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    tps.iter()
        .enumerate()
        .filter(|(_, tp)| tp.is_auto_init)
        .map(|(idx, _)| {
            type_args
                .get(idx)
                .map_or_else(|| Ok("null".to_owned()), |ta| js_default(g, ta))
        })
        .collect()
}

fn js_index_chain(g: &mut JsGen<'_>, indices: &[TypedExpr]) -> Result<String, String> {
    if indices.is_empty() {
        return Ok("[0]".to_owned());
    }
    let mut out = String::new();
    for i in indices {
        let _ = write!(out, "[Number({})]", js_expr(g, i)?);
    }
    Ok(out)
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

fn is_codatatype_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(
        cp.unwrap_ty(ty),
        Ty::Datatype { id, .. } if cp.datatypes.get(id).is_some_and(|d| d.is_codatatype)
    )
}

fn emit_js_tail_continue(
    g: &mut JsGen<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    new_arg_exprs: &[String],
) -> Result<(), String> {
    let mut tmp_names = Vec::with_capacity(new_arg_exprs.len());
    let this_tmp = if tt.has_this {
        match receiver {
            None => None,
            Some(r) => {
                let rs = js_expr(g, r)?;
                let t = g.ctx.fresh_tmp("_tr_this");
                g.ctx.line(&format!("const {t} = {rs};"));
                Some(t)
            }
        }
    } else {
        None
    };
    for val_s in new_arg_exprs {
        let t = g.ctx.fresh_tmp("_tr");
        g.ctx.line(&format!("const {t} = {val_s};"));
        tmp_names.push(t);
    }
    if let Some(t) = this_tmp {
        g.ctx.line(&format!("_this = {t};"));
    }
    for (p, t) in tt.param_names.iter().zip(tmp_names.iter()) {
        g.ctx.line(&format!("{p} = {t};"));
    }
    g.ctx.line("continue;");
    Ok(())
}

fn js_recv_expr(g: &mut JsGen<'_>, recv: &TypedExpr) -> Result<String, String> {
    let rs = js_expr(g, recv)?;
    if is_codatatype_ty(g.ctx.cp, &recv.ty) {
        Ok(format!("_dafny.force({rs})"))
    } else {
        Ok(rs)
    }
}

fn js_member_call_expr(
    g: &mut JsGen<'_>,
    member_name: &str,
    enclosing: Option<DefId>,
    is_static: bool,
    receiver: Option<&TypedExpr>,
    cargs: &[String],
) -> Result<String, String> {
    let args_s = cargs.join(", ");
    if let Some(oid) = enclosing
        && !is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let recv_s = match receiver {
            Some(r) => js_recv_expr(g, r)?,
            None => g.this_override.as_deref().unwrap_or("this").to_owned(),
        };
        let all_args = if args_s.is_empty() {
            recv_s
        } else {
            format!("{recv_s}, {args_s}")
        };
        return Ok(format!("{}.{member_name}({all_args})", g.ctx.ty_name(oid)));
    }
    if !is_static && let Some(recv) = receiver {
        Ok(format!(
            "({}).{member_name}({args_s})",
            js_recv_expr(g, recv)?
        ))
    } else if !is_static && enclosing.is_some() {
        let this_s = g.this_override.as_deref().unwrap_or("this");
        Ok(format!("{this_s}.{member_name}({args_s})"))
    } else if let Some(oid) = enclosing {
        Ok(format!("{}.{member_name}({args_s})", g.ctx.ty_name(oid)))
    } else {
        Ok(format!("{member_name}({args_s})"))
    }
}

fn js_fn_arrow_wrapper(
    g: &mut JsGen<'_>,
    f: &FunctionHir,
    fname: &str,
    receiver: Option<&TypedExpr>,
    cargs: &mut Vec<String>,
) -> Result<String, String> {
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
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = match receiver {
            Some(r) => js_recv_expr(g, r)?,
            None => g.this_override.as_deref().unwrap_or("this").to_owned(),
        };
        let nname = g.ctx.ty_name(oid);
        let all_args = if args_s.is_empty() {
            "_r".to_owned()
        } else {
            format!("_r, {args_s}")
        };
        return Ok(format!(
            "((_r) => ({params_s}) => {nname}.{fname}({all_args}))({rs})"
        ));
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = match receiver {
            Some(r) => js_recv_expr(g, r)?,
            None => g.this_override.as_deref().unwrap_or("this").to_owned(),
        };
        Ok(format!(
            "((_r) => ({params_s}) => _r.{fname}({args_s}))({rs})"
        ))
    } else if let Some(oid) = f.enclosing_datatype {
        let tname = g.ctx.ty_name(oid);
        Ok(format!("(({params_s}) => {tname}.{fname}({args_s}))"))
    } else {
        Ok(format!("(({params_s}) => {fname}({args_s}))"))
    }
}

fn emit_js_tail_fn_expr(
    g: &mut JsGen<'_>,
    expr: &TypedExpr,
    tt: &TailTarget,
) -> Result<(), String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } if *func == tt.id => {
            let f_hir = g.ctx.cp.functions.get(func).copied();
            let new_vals: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
                .into_iter()
                .map(|a| js_expr(g, a))
                .collect::<Result<_, String>>()?;
            emit_js_tail_continue(g, tt, receiver.as_deref(), &new_vals)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = js_expr(g, cond)?;
            g.ctx.line(&format!("if ({cs}) {{"));
            g.ctx.indent();
            emit_js_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            emit_js_tail_fn_expr(g, else_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(())
        }
        TypedExprKind::Let {
            is_such_that: false,
            vars,
            rhs,
            body,
            ..
        } => {
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = js_expr(g, r)?;
                g.ctx.line(&format!("const {vn} = {rs};"));
            }
            emit_js_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc_tmp = g.ctx.fresh_tmp("_m");
            let raw_sc = js_expr(g, scrutinee)?;
            let sc = if is_codatatype_ty(g.ctx.cp, &scrutinee.ty) {
                format!("_dafny.force({raw_sc})")
            } else {
                raw_sc
            };
            g.ctx.line(&format!("const {sc_tmp} = {sc};"));
            for (idx, c) in cases.iter().enumerate() {
                g.ctx.register_pattern_aliases(&c.pattern);
                let mut binds = Vec::new();
                let cond = js_pattern_cond(g, &sc_tmp, &c.pattern, &mut binds)?;
                let kw = if idx == 0 { "if" } else { "} else if" };
                g.ctx.line(&format!("{kw} ({cond}) {{"));
                g.ctx.indent();
                for (n, e) in binds {
                    g.ctx.line(&format!("const {n} = {e};"));
                }
                emit_js_tail_fn_expr(g, &c.body, tt)?;
                g.ctx.dedent();
            }
            if !cases.is_empty() {
                g.ctx.line("}");
            }
            Ok(())
        }
        _ => {
            let es = js_expr(g, expr)?;
            g.ctx.line(&format!("return {es};"));
            Ok(())
        }
    }
}

fn js_is_type_expr(
    g: &mut JsGen<'_>,
    val_s: &str,
    src_ty: &Ty,
    target: &Ty,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let src_u = cp.unwrap_ty(src_ty);
    let tgt_u = cp.unwrap_ty(target);

    let tmp_id = LocalId(
        cp.program
            .next_local_id
            .saturating_add(u32::try_from(g.ctx.tmp_counter).unwrap_or(0))
            .saturating_add(1),
    );
    g.ctx.tmp_counter += 1;
    let prev_local = g.ctx.locals.insert(tmp_id, "_v".to_owned());

    let mut conds = Vec::new();
    match tgt_u {
        Ty::Class { id, nullable, .. } | Ty::Trait { id, nullable, .. } => {
            let tname = escape_string_lit(&g.ctx.ty_name(*id), false);
            if *nullable {
                conds.push(format!(
                    "(_v === null || Boolean(_v && _v._dafnyTypes && _v._dafnyTypes.has(\"{tname}\")))"
                ));
            } else {
                conds.push(format!(
                    "(_v !== null && Boolean(_v._dafnyTypes && _v._dafnyTypes.has(\"{tname}\")))"
                ));
            }
        }
        Ty::Object { nullable: false }
        | Ty::Array {
            nullable: false, ..
        } => {
            conds.push("(_v !== null)".to_owned());
        }
        Ty::BitVec(w) => {
            if *w == 0 {
                conds.push("(_v === 0n)".to_owned());
            } else {
                conds.push(format!("(_v >= 0n && _v < (1n << {w}n))"));
            }
        }
        Ty::Char if !matches!(src_u, Ty::Char) => {
            conds.push(
                "(_dafny._unicodeChar ? (_v >= 0n && _v <= 0x10FFFFn && !(_v >= 0xD800n && _v <= 0xDFFFn)) : (_v >= 0n && _v <= 0xFFFFn))"
                    .to_owned(),
            );
        }
        _ => {}
    }

    for c in binder_type_constraints(cp, tmp_id, "_v", target) {
        conds.push(format!("({})", js_expr(g, &c)?));
    }

    match prev_local {
        Some(old) => {
            g.ctx.locals.insert(tmp_id, old);
        }
        None => {
            g.ctx.locals.remove(&tmp_id);
        }
    }

    let check_s = if conds.is_empty() {
        "true".to_owned()
    } else {
        conds.join(" && ")
    };

    if matches!(src_u, Ty::Real)
        && matches!(
            tgt_u,
            Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_) | Ty::Char
        )
    {
        Ok(format!(
            "(() => {{ const _r = {val_s}; if (!(_r && _r._dafnyReal && _r.num % _r.den === 0n)) return false; const _v = _r.num / _r.den; return {check_s}; }})()"
        ))
    } else if matches!(src_u, Ty::Char)
        && matches!(tgt_u, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_))
    {
        Ok(format!(
            "(() => {{ const _v = _dafny.charCode({val_s}); return {check_s}; }})()"
        ))
    } else if !matches!(src_u, Ty::Real) && matches!(tgt_u, Ty::Real) {
        Ok(format!(
            "(() => {{ const _v = _dafny.real({val_s}, 1n); return {check_s}; }})()"
        ))
    } else {
        Ok(format!(
            "(() => {{ const _v = {val_s}; return {check_s}; }})()"
        ))
    }
}

fn emit_js_int_domain_step(
    g: &mut JsGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let lo_s = js_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + 1n)")
            };
            let hi_s = js_expr(g, hi)?;
            let hi_var = g.ctx.fresh_tmp("_hi");
            let cmp = if *hi_inc { "<=" } else { "<" };
            opens.push(format!("const {hi_var} = {hi_s};"));
            opens.push(format!(
                "for (let {cand_var} = {start_s}; {cand_var} {cmp} {hi_var}; {cand_var} += 1n) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let lo_s = js_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + 1n)")
            };
            opens.push(format!(
                "for (let {cand_var} = {start_s}; ; {cand_var} += 1n) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let hi_s = js_expr(g, hi)?;
            let end_s = if *hi_inc {
                hi_s
            } else {
                format!("(({hi_s}) - 1n)")
            };
            opens.push(format!(
                "for (let {cand_var} = {end_s}; ; {cand_var} -= 1n) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUnbounded => {
            let step_v = g.ctx.fresh_tmp("_step");
            opens.push(format!(
                "for (let {step_v} = 0n, {cand_var} = 0n; ; {step_v} += 1n, {cand_var} = ({step_v} & 1n) === 0n ? -({step_v} >> 1n) : (({step_v} + 1n) >> 1n)) {{"
            ));
            Ok(Some(1))
        }
        _ => Ok(None),
    }
}

fn emit_js_domain_step(
    g: &mut JsGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::Collection(coll) => emit_js_coll_domain_step(g, coll, cand_var, bty, opens),
        BinderDomain::Subsets { superset, strict } => {
            let ss = js_expr(g, superset)?;
            let sup_v = g.ctx.fresh_tmp("_sup");
            let mask_v = g.ctx.fresh_tmp("_mask");
            let lim_v = g.ctx.fresh_tmp("_lim");
            opens.push(format!("const {sup_v} = ({ss})._dafnySet;"));
            opens.push(format!("const {lim_v} = 1n << BigInt({sup_v}.length);"));
            opens.push(format!(
                "for (let {mask_v} = 0n; {mask_v} < {lim_v}; {mask_v} += 1n) {{"
            ));
            if *strict {
                opens.push(format!("if ({mask_v} + 1n === {lim_v}) continue;"));
            }
            opens.push(format!(
                "const {cand_var} = {{ _dafnySet: {sup_v}.filter((_, _bi) => (({mask_v} >> BigInt(_bi)) & 1n) !== 0n) }};"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntRange { .. }
        | BinderDomain::IntFrom { .. }
        | BinderDomain::IntUpTo { .. }
        | BinderDomain::IntUnbounded => emit_js_int_domain_step(g, dom, cand_var, opens),
        BinderDomain::Bool => {
            opens.push(format!("for (const {cand_var} of [false, true]) {{"));
            Ok(Some(1))
        }
        BinderDomain::Char => {
            let rng_v = g.ctx.fresh_tmp("_cr");
            let cp_v = g.ctx.fresh_tmp("_cp");
            opens.push(format!(
                "for (const {rng_v} of [[0, 0xD800], [0xE000, 0x110000]]) {{ for (let {cp_v} = {rng_v}[0]; {cp_v} < {rng_v}[1]; {cp_v}++) {{ const {cand_var} = _dafny.char(String.fromCodePoint({cp_v}));"
            ));
            Ok(Some(2))
        }
        BinderDomain::BitVec(w) => {
            opens.push(format!(
                "for (let {cand_var} = 0n; {cand_var} < (1n << {w}n); {cand_var} += 1n) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let mut items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("{dt_name}.{}()", sanitize_ident(&c.name, JS_RESERVED)))
                    .collect()
            });
            if items.is_empty() {
                let def = js_default(
                    g,
                    &Ty::Datatype {
                        id: *dt_id,
                        name: dt_name,
                        args: Vec::new(),
                    },
                )?;
                items.push(def);
            }
            opens.push(format!(
                "for (const {cand_var} of [{}]) {{",
                items.join(", ")
            ));
            Ok(Some(1))
        }
    }
}

fn emit_js_coll_domain_step(
    g: &mut JsGen<'_>,
    coll: &TypedExpr,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    let cs = js_expr(g, coll)?;
    let base = match g.ctx.cp.unwrap_ty(&coll.ty) {
        Ty::Set(_) | Ty::ISet(_) => {
            opens.push(format!("for (const {cand_var} of ({cs})._dafnySet) {{"));
            1
        }
        Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char) => {
            let ch = g.ctx.fresh_tmp("_ch");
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
            let cnt = g.ctx.fresh_tmp("_cnt");
            opens.push(format!(
                "for (const [{cand_var}, {cnt}] of ({cs})._dafnyMultiSet) {{ if ({cnt} > 0n) {{"
            ));
            2
        }
        Ty::Map(_, _) | Ty::IMap(_, _) => {
            opens.push(format!("for (const [{cand_var}] of ({cs})._dafnyMap) {{"));
            1
        }
        _ => return Ok(None),
    };
    let guard_depth = if matches!(
        g.ctx.cp.unwrap_ty(bty),
        Ty::Class { .. }
            | Ty::Trait { .. }
            | Ty::Object { nullable: false }
            | Ty::Array {
                nullable: false,
                ..
            }
    ) {
        let cond = js_is_type_expr(g, cand_var, bty, bty)?;
        opens.push(format!("if ({cond}) {{"));
        1
    } else {
        0
    };
    Ok(Some(base + guard_depth))
}

type JsDomainBodyFn<'a> = dyn FnMut(&mut JsGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_js_domain_loops(
    g: &mut JsGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut JsDomainBodyFn<'_>,
) -> Result<Option<String>, String> {
    let extra: Vec<TypedExpr> = binders
        .iter()
        .flat_map(|(id, name, ty)| binder_type_constraints(g.ctx.cp, *id, name, ty))
        .collect();
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let mut closes: usize = 0;

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let Some((dom, next_rem)) =
            extract_binder_domain(&rem, *bid, bty, &unbound, g.ctx.cp, assign_existing)
        else {
            return Ok(None);
        };
        let later_unbound: HashSet<LocalId> =
            binders[idx + 1..].iter().map(|(id, _, _)| *id).collect();
        let cand_var = if assign_existing {
            g.ctx.fresh_tmp("_cand")
        } else {
            bname.clone()
        };
        let Some(added) = emit_js_domain_step(g, &dom, &cand_var, bty, &mut opens)? else {
            return Ok(None);
        };
        closes += added;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        }
        let mut early = Vec::new();
        let mut later = Vec::new();
        for c in next_rem {
            if expr_mentions_any_local(c, &later_unbound) {
                later.push(c);
            } else {
                early.push(c);
            }
        }
        if !early.is_empty() && idx + 1 < binders.len() {
            for e in early {
                opens.push(format!("if (!({})) continue;", js_expr(g, e)?));
            }
        } else {
            later.extend(early);
        }
        rem = later;
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("({})", js_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    let inner = inner_body(g, &guard_parts)?;
    let close_str = "} ".repeat(closes);
    Ok(Some(format!("{} {inner} {close_str}", opens.join(" "))))
}

fn js_let_expr(
    g: &mut JsGen<'_>,
    is_such_that: bool,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    if !is_such_that {
        let mut bindings = Vec::new();
        for (v, r) in exec_let_bindings(vars, rhs) {
            bindings.push(format!(
                "const {} = {};",
                g.ctx.local_name(v),
                js_expr(g, r)?
            ));
        }
        let bs = js_expr(g, body)?;
        return Ok(format!(
            "(() => {{ {} return {bs}; }})()",
            bindings.join(" ")
        ));
    }
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    let mut decls = String::new();
    for (_, name, ty) in &exec_vars {
        let def = js_default(g, ty)?;
        let _ = write!(decls, "let {name} = {def}; ");
    }
    let search_s = if let Some(pred) = rhs.first()
        && !exec_vars.is_empty()
    {
        let mut conjs = Vec::new();
        collect_conjuncts(pred, &mut conjs);
        let lbl = g.ctx.fresh_tmp("_st");
        let Some(loops) = emit_js_domain_loops(g, &exec_vars, conjs, true, &mut |_g, rem| {
            if rem.is_empty() {
                Ok(format!("break {lbl};"))
            } else {
                Ok(format!("if ({}) break {lbl};", rem.join(" && ")))
            }
        })?
        else {
            return Err(
                "executable let-such-that (`:|`) with unbounded domain is not supported in JS codegen"
                    .to_owned(),
            );
        };
        format!("{lbl}: {{ {loops} }} ")
    } else {
        String::new()
    };
    let bs = js_expr(g, body)?;
    Ok(format!("(() => {{ {decls}{search_s}return {bs}; }})()"))
}

fn js_quantifier(
    g: &mut JsGen<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> Result<String, String> {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    if exec_binders.is_empty() {
        return js_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        return Ok(format!("(_dafny.len({}) === 0n)", js_expr(g, coll)?));
    }
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let Some(loops) = emit_js_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = js_expr(g, b)?;
                if parts.is_empty() {
                    Ok(format!("if (!({bs})) return false;"))
                } else {
                    Ok(format!(
                        "if (({}) && !({bs})) return false;",
                        parts.join(" && ")
                    ))
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("({})", js_expr(g, b)?));
                }
                if parts.is_empty() {
                    Ok("return true;".to_owned())
                } else {
                    Ok(format!("if ({}) return true;", parts.join(" && ")))
                }
            }
            _ => Ok(String::new()),
        }
    })?
    else {
        return Err("unbounded quantifier expression is not supported in JS codegen".to_owned());
    };
    Ok(format!("(() => {{ {loops} return {fallback}; }})()"))
}

fn js_comprehension(
    g: &mut JsGen<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in JS codegen".to_owned());
    }
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map);
    let empty = if is_map {
        "_dafny.map([])"
    } else {
        "_dafny.set([])"
    };
    if exec_binders.is_empty() {
        return Ok(empty.to_owned());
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
    let Some(loops) = emit_js_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let item_push = if is_map {
            let k = match term {
                Some(t) => js_expr(g, t)?,
                None => binder_key(),
            };
            let v = match map_val {
                Some(e) => js_expr(g, e)?,
                None => "null".to_owned(),
            };
            format!("_acc.push([{k}, {v}]);")
        } else {
            let elem = match term {
                Some(t) => js_expr(g, t)?,
                None => binder_key(),
            };
            format!("_acc.push({elem});")
        };
        Ok(wrap_js_rem_guard(rem, &item_push))
    })?
    else {
        return Err("unbounded set/map comprehension is not supported in JS codegen".to_owned());
    };
    let wrap = if is_map {
        "_dafny.map(_acc)"
    } else {
        "_dafny.set(_acc)"
    };
    Ok(format!(
        "(() => {{ const _acc = []; {loops} return {wrap}; }})()"
    ))
}

fn emit_js_such_that_multi(
    g: &mut JsGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = g.ctx.fresh_tmp("_st");
    let Some(loops) = emit_js_domain_loops(g, vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("break {lbl};"))
        } else {
            Ok(format!("if ({}) break {lbl};", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in JS codegen"
                .to_owned(),
        );
    };
    g.ctx.line(&format!("{lbl}: {{ {loops} }}"));
    Ok(())
}

fn wrap_js_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if ({}) {{ {stmt_s} }}", rem.join(" && "))
    }
}

fn emit_js_forall(
    g: &mut JsGen<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let binder_info: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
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
                let fa = g.ctx.fresh_tmp("_fa");
                let Some(loops) =
                    emit_js_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
                        let rs = js_expr(g, receiver)?;
                        let vs = js_expr(g, rhs_e)?;
                        let push = format!("{fa}.push([{rs}, {vs}]);");
                        Ok(wrap_js_rem_guard(rem, &push))
                    })?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in JS codegen".to_owned(),
                    );
                };
                let f_ident = sanitize_ident(field, JS_RESERVED);
                g.ctx.line(&format!("const {fa} = [];"));
                g.ctx.line(&loops);
                g.ctx.line(&format!(
                    "for (const _u of {fa}) {{ _u[0].{f_ident} = _u[1]; }}"
                ));
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                let fa = g.ctx.fresh_tmp("_fa");
                let Some(loops) =
                    emit_js_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
                        let rs = js_expr(g, receiver)?;
                        let idxs: Vec<String> = if indices.is_empty() {
                            vec!["0".to_owned()]
                        } else {
                            indices
                                .iter()
                                .map(|i| Ok(format!("Number({})", js_expr(g, i)?)))
                                .collect::<Result<_, String>>()?
                        };
                        let vs = js_expr(g, rhs_e)?;
                        let push = format!("{fa}.push([{rs}, {}, {vs}]);", idxs.join(", "));
                        Ok(wrap_js_rem_guard(rem, &push))
                    })?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in JS codegen".to_owned(),
                    );
                };
                let n = indices.len().max(1);
                let mut chain = String::new();
                for k in 1..=n {
                    let _ = write!(chain, "[_u[{k}]]");
                }
                g.ctx.line(&format!("const {fa} = [];"));
                g.ctx.line(&loops);
                g.ctx.line(&format!(
                    "for (const _u of {fa}) {{ _u[0]{chain} = _u[{}]; }}",
                    n + 1
                ));
                return Ok(());
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let Some(loops) = emit_js_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
        let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("  ", 256));
        let res = emit_stmt_seq(g, body, all_returns, false);
        let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
        res?;
        let body_s = body_writer.finish();
        Ok(wrap_js_rem_guard(rem, body_s.trim()))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in JS codegen".to_owned());
    };
    g.ctx.line(&loops);
    Ok(())
}
