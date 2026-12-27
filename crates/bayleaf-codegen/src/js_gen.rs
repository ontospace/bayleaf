use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, NewtypeHir, TraitHir,
    TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, ForDir, MethodKind, QuantKind, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, JS_RESERVED, LoopFrame, NamingConfig, chain_lefts, decimal_digits,
    exec_call_args, exec_ctor_args, exec_let_bindings, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, is_stable_expr, merge_or_bindings,
};
use crate::dast::{
    BinderDomain, CompiledProgram, PrintForm, SearchLimit, SearchSyntax, arrow_depth,
    binder_type_constraints, binders_type_constraints, collect_class_traits, collect_conjuncts,
    collect_free_locals, collect_ghost_locals, collect_inherited_consts, collect_transitive_traits,
    compiled_tuple_indices, dt_ctor_display_name, empty_collection_quantifier,
    enclosing_takes_tp_args, escape_char_lit, escape_string_lit, expr_has_tail_fn_call,
    extract_binder_domain, func_is_callable, grounding_ctor, infer_enclosing_type_args,
    is_compiled_noop, is_erasable_wrapper_dt, is_ghost_lhs, is_instance_ref_const,
    order_emitted_top_consts, owner_type_params, print_form, quantifier_domain_parts,
    sanitize_ident, search_needs_limit, split_binder_guards, split_type_guards,
    stmts_have_tail_self_call, tail_call_rewrite_args, tail_fn_assign_call, unwrap_single_assign,
};
use crate::test_main::{TestSyntax, TestTarget, emit_tests};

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
    unicode_char: bool,
}

impl JsGen<'_> {
    fn this_name(&self) -> &str {
        self.this_override.as_deref().unwrap_or("this")
    }
}

fn is_char_seq(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(cp.unwrap_ty(ty), Ty::Seq(inner) if matches!(cp.unwrap_ty(inner), Ty::Char))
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
    const chars = typeof s === "string" ? _dafny.units(s) : s.map(_dafny.charVal);
    return "\"" + chars.map(_dafny.escapeChar).join("") + "\"";
  },
  // A string holds a seq<char>. Its elements are code points, or UTF-16 code units with
  // --unicode-char:false. Cache code-point arrays in a bounded Map for O(1) indexing/slicing/length.
  _strUnitsCache: new Map(),
  units(s) {
    if (!_dafny._unicodeChar) return s.split("");
    let cached = _dafny._strUnitsCache.get(s);
    if (cached === undefined && s.length >= 32) {
      cached = Array.from(s);
      if (_dafny._strUnitsCache.size >= 256) _dafny._strUnitsCache.clear();
      _dafny._strUnitsCache.set(s, cached);
    }
    return cached !== undefined ? cached : Array.from(s);
  },
  // The elements of a sequence, which can be a string.
  elems(s) { return typeof s === "string" ? _dafny.units(s).map(_dafny.char) : s; },
  strLen(s) {
    if (typeof s !== "string" || !_dafny._unicodeChar) return BigInt(s.length);
    const cached = _dafny._strUnitsCache.get(s);
    if (cached !== undefined) return BigInt(cached.length);
    let n = 0;
    for (const _ of s) n++;
    return BigInt(n);
  },
  strAt(s, i) {
    if (typeof s === "string") {
      if (!_dafny._unicodeChar) return _dafny.char(s[Number(i)]);
      return _dafny.char(_dafny.units(s)[Number(i)]);
    }
    return _dafny.char(s[Number(i)]);
  },
  seqAt(s, i) {
    if (typeof s === "string") {
      if (!_dafny._unicodeChar) return _dafny.char(s[Number(i)]);
      return _dafny.char(_dafny.units(s)[Number(i)]);
    }
    return s[Number(i)];
  },
  strSlice(s, lo, hi) {
    if (typeof s === "string") {
      if (!_dafny._unicodeChar) return hi === undefined ? s.slice(lo) : s.slice(lo, hi);
      const a = _dafny.units(s);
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
  realFromF64(v) {
    const buf = new ArrayBuffer(8);
    const view = new DataView(buf);
    view.setFloat64(0, v, false);
    const bits = view.getBigUint64(0, false);
    const neg = (bits >> 63n) !== 0n;
    const expBits = Number((bits >> 52n) & 0x7ffn);
    const frac = bits & ((1n << 52n) - 1n);
    let mant = expBits === 0 ? frac : ((1n << 52n) | frac);
    let exp = expBits === 0 ? -1074 : expBits - 1023 - 52;
    if (mant === 0n) return _dafny.real(0n, 1n);
    while ((mant & 1n) === 0n && exp < 0) { mant >>= 1n; exp++; }
    const signed = neg ? -mant : mant;
    return exp >= 0 ? _dafny.real(signed << BigInt(exp), 1n) : _dafny.real(signed, 1n << BigInt(-exp));
  },
  _ratToFp(num, den, prec, emax, minSub) {
    if (num === 0n) return 0;
    const neg = num < 0n;
    const a = neg ? -num : num;
    const b = den < 0n ? -den : den;
    const bl = (x) => x.toString(2).length;
    let e = bl(a) - bl(b);
    if (!(e >= 0 ? a >= (b << BigInt(e)) : (a << BigInt(-e)) >= b)) e--;
    if (e > emax) return neg ? -Infinity : Infinity;
    if (e < minSub - 1) return neg ? -0 : 0;
    const shift = Math.max(e - (prec - 1), minSub);
    const numS = shift >= 0 ? a : (a << BigInt(-shift));
    const denS = shift >= 0 ? (b << BigInt(shift)) : b;
    let q = numS / denS;
    const rem = numS % denS;
    const twice = rem << 1n;
    if (twice > denS || (twice === denS && (q & 1n) === 1n)) q += 1n;
    const mag = Number(q) * Math.pow(2, shift);
    return neg ? -mag : mag;
  },
  realToF64(r) { return _dafny._ratToFp(r.num, r.den, 53, 1023, -1074); },
  realToF32(r) { return Math.fround(_dafny._ratToFp(r.num, r.den, 24, 127, -149)); },
  fpRoundRne(x) {
    if (!Number.isFinite(x)) return x;
    const f = Math.floor(x);
    const d = x - f;
    const r = d === 0.5 ? (f % 2 === 0 ? f : f + 1) : Math.round(x);
    return r === 0 && (Object.is(x, -0) || x < 0) ? -0 : r;
  },
  // Uses the least common denominator and does not reduce the result, as Dafny does.
  realAdd(a, b) {
    if (a.num === 0n) return b;
    if (b.num === 0n) return a;
    let g = a.den, r = b.den;
    while (r !== 0n) [g, r] = [r, g % r];
    const yy = b.den / g;
    return _dafny.real(a.num * yy + b.num * (a.den / g), a.den * yy);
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
    if (typeof a === "string" && Array.isArray(b)) a = _dafny.elems(a);
    else if (typeof b === "string" && Array.isArray(a)) b = _dafny.elems(b);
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
      if (a instanceof _dafny.MainArgs) return false;
      return a.length === b.length && a.every((v, i) => _dafny.eq(v, b[i]));
    }
    if (a._dafnyDt && b._dafnyDt) {
      if (a._tag !== b._tag || a._fields.length !== b._fields.length) return false;
      return a._fields.every((k) => _dafny.eq(a[k], b[k]));
    }
    return false;
  },
  toString(v) {
    v = _dafny.force(v);
    if (v === null) return "null";
    if (typeof v === "boolean") return v ? "true" : "false";
    if (typeof v === "bigint") return v.toString();
    if (typeof v === "number") return Number.isInteger(v) ? v.toFixed(1) : String(v);
    if (v && v._dafnyReal) return _dafny.realToString(v);
    if (typeof v === "string" && !_dafny._unicodeChar) return v;
    if (typeof v === "string") return "[" + _dafny.units(v).map((c) => "'" + _dafny.escapeChar(c) + "'").join(", ") + "]";
    if (v && v._dafnyChar !== undefined && !_dafny._unicodeChar) return v._dafnyChar;
    if (v && v._dafnyChar !== undefined) return "'" + _dafny.escapeChar(v._dafnyChar) + "'";
    if (v && v._dafnySet) {
      return "{" + v._dafnySet.map(_dafny.toString).join(", ") + "}";
    }
    if (v && v._dafnyMultiSet) {
      const items = [];
      for (const [k, c] of v._dafnyMultiSet) {
        for (let i = 0n; i < c; i++) items.push(_dafny.toString(k));
      }
      return "multiset{" + items.join(", ") + "}";
    }
    if (v && v._dafnyMap) {
      return "map[" + v._dafnyMap.map(([k, val]) => _dafny.toString(k) + " := " + _dafny.toString(val)).join(", ") + "]";
    }
    if (v && v._dafnyDt) {
      if (v._unwrapped && v._fields.length === 1) return _dafny.toString(v[v._fields[0]]);
      const label = v._display || (v._dafnyDt + "." + v._tag);
      if (v._isCo || v._fields.length === 0) return label;
      return label + "(" + v._fields.map((k) => (_dafny._unicodeChar && v._strFields && v._strFields[k] ? _dafny.escapeStr(v[k]) : _dafny.toString(v[k]))).join(", ") + ")";
    }
    if (v && v._dafnyClass) return v._dafnyClass;
    if (Array.isArray(v)) {
      if (v._isTuple) {
        if (v.length === 1) {
          return _dafny._optimizeWrappers ? _dafny.toString(v[0]) : "(" + _dafny.toString(v[0]) + ")";
        }
        return "(" + v.map(_dafny.toString).join(", ") + ")";
      }
      if (v instanceof _dafny.MainArgs) return Array.from(v, _dafny.toString).join(",");
      return "[" + v.map(_dafny.toString).join(", ") + "]";
    }
    return String(v);
  },
  _optimizeWrappers: true,
  _unicodeChar: true,
  ZERO: 0n,
  // The value in each erased wrapper around `v`.
  unwrap(v) {
    while (v && v._dafnyDt && v._unwrapped && v._fields.length === 1) v = v[v._fields[0]];
    return v;
  },
  toRawString(v) {
    v = _dafny.unwrap(v);
    if (typeof v === "string") return v;
    if (!_dafny._unicodeChar && v && v._dafnyChar !== undefined) return v._dafnyChar;
    return _dafny.toString(v);
  },
  printStr(v) {
    v = _dafny.unwrap(v);
    if (Array.isArray(v)) return v.map(_dafny.charVal).join("");
    return _dafny.toRawString(v);
  },
  // Shows a string as its characters, because its static type is not a string.
  printValue(v) {
    v = _dafny.unwrap(v);
    // Without Unicode characters a string is a host string in Dafny too, and prints as one.
    return typeof v === "string" && _dafny._unicodeChar ? _dafny.toString(v) : _dafny.toRawString(v);
  },
  // Whether Dafny holds `v` as a host string. Only without Unicode characters.
  isHostString(v) { return typeof v === "string" || (v && v._dafnyChar !== undefined); },
  // `Array.join("")` in Dafny's code.
  hostJoin(v) {
    const part = (c) => (Array.isArray(c) ? c.map(part).join(",") : _dafny.toRawString(c));
    return v.map(part).join("");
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
  // Dafny computes on parts of 53 bits, but the operators of JavaScript use only 32 bits, with a
  // sign. The results below are those of Dafny, also where they are not the mathematical ones.
  bitParts(a, b, op) {
    let res = 0n;
    let shift = 0n;
    for (; a !== 0n && b !== 0n; shift += 53n) {
      res += BigInt(op(Number(BigInt.asUintN(53, a)), Number(BigInt.asUintN(53, b)))) << shift;
      a /= 1n << 53n;
      b /= 1n << 53n;
    }
    return [res, BigInt(Number(a) | Number(b)) << shift];
  },
  bitAnd(a, b) { return _dafny.bitParts(a, b, (x, y) => x & y)[0]; },
  bitOr(a, b) {
    const [low, high] = _dafny.bitParts(a, b, (x, y) => x | y);
    return low + high;
  },
  bitXor(a, b) {
    const [low, high] = _dafny.bitParts(a, b, (x, y) => x ^ y);
    return low + high;
  },
  bitNot(a, width) {
    let res = 0n;
    for (let i = 0n; i < width; i++) {
      if (a % 2n === 0n) res += 1n << i;
      a /= 2n;
    }
    return res;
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
    return [].concat(a, b);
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
    arr = _dafny.elems(arr);
    arr._isDafnyArray = true;
    return arr;
  },
  seqPrefix(a, b, strict) {
    if (typeof a !== typeof b) { a = _dafny.elems(a); b = _dafny.elems(b); }
    if (strict ? a.length >= b.length : a.length > b.length) return false;
    if (typeof a === "string" && typeof b === "string") return b.startsWith(a);
    for (let i = 0; i < a.length; i++) {
      if (!_dafny.eq(a[i], b[i])) return false;
    }
    return true;
  },
  seqUpdate(s, idx, val) {
    const i = Number(idx);
    if (typeof s === "string") {
      const a = _dafny.units(s);
      a[i] = _dafny.charVal(val);
      return a.join("");
    }
    const copy = s.slice();
    copy[i] = val;
    return copy;
  },
  seqHas(s, x) {
    return typeof s === "string" ? s.includes(_dafny.charVal(x)) : s.some((e) => _dafny.eq(e, x));
  },
  set(elems) {
    const arr = [];
    for (const e of elems) _dafny.setAdd(arr, e);
    return { _dafnySet: arr };
  },
  // Takes ownership of a fresh array that has no duplicates under eq.
  setOfUnique(arr) { return { _dafnySet: arr }; },
  setAdd(arr, e) {
    if (!arr.some((x) => _dafny.eq(x, e))) arr.push(e);
  },
  setHas(s, x) { return s._dafnySet.some((e) => _dafny.eq(e, x)); },
  setUnion(a, b) {
    const arr = a._dafnySet.slice();
    for (const e of b._dafnySet) _dafny.setAdd(arr, e);
    return { _dafnySet: arr };
  },
  setInter(a, b) { return { _dafnySet: a._dafnySet.filter((x) => _dafny.setHas(b, x)) }; },
  setDiff(a, b) { return { _dafnySet: a._dafnySet.filter((x) => !_dafny.setHas(b, x)) }; },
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
      if (c > 0n) _dafny.msAdd(res, k, c);
    }
    return { _dafnyMultiSet: res };
  },
  // Replaces the pair instead of mutating it: pairs can be shared between multisets.
  msAdd(pairs, k, c) {
    const idx = pairs.findIndex(([ek]) => _dafny.eq(ek, k));
    if (idx >= 0) pairs[idx] = [pairs[idx][0], pairs[idx][1] + c];
    else pairs.push([k, c]);
  },
  msUnion(a, b) {
    const res = a._dafnyMultiSet.slice();
    for (const [k, c] of b._dafnyMultiSet) _dafny.msAdd(res, k, c);
    return { _dafnyMultiSet: res };
  },
  msDiff(a, b) {
    const pairs = a._dafnyMultiSet.map(([k, c]) => [k, c - _dafny.msCount(b, k)]);
    return { _dafnyMultiSet: pairs.filter(([, c]) => c > 0n) };
  },
  msInter(a, b) {
    const pairs = a._dafnyMultiSet.map(([k, c]) => {
      const bc = _dafny.msCount(b, k);
      return [k, c < bc ? c : bc];
    });
    return { _dafnyMultiSet: pairs.filter(([, c]) => c > 0n) };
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
    if (idx < 0 && c === 0n) return m;
    // An element with multiplicity 0 keeps its place in the print order, as in Dafny.
    const pairs = m._dafnyMultiSet.slice();
    if (idx >= 0) pairs[idx] = [k, c];
    else pairs.push([k, c]);
    return { _dafnyMultiSet: pairs };
  },
  map(entries) {
    const res = [];
    for (const [k, v] of entries) _dafny.mapPut(res, k, v);
    return { _dafnyMap: res };
  },
  // A later equal key replaces both the key and the value, in place.
  mapPut(entries, k, v) {
    const idx = entries.findIndex(([ek]) => _dafny.eq(ek, k));
    if (idx >= 0) entries[idx] = [k, v];
    else entries.push([k, v]);
  },
  mapHas(m, k) { return m._dafnyMap.some(([ek]) => _dafny.eq(ek, k)); },
  mapGet(m, k) {
    const hit = m._dafnyMap.find(([ek]) => _dafny.eq(ek, k));
    if (!hit) throw new Error("map key missing");
    return hit[1];
  },
  mapUpdate(m, k, v) {
    const res = m._dafnyMap.slice();
    _dafny.mapPut(res, k, v);
    return { _dafnyMap: res };
  },
  mapUnion(a, b) {
    // The entries of the right side come first, as in Dafny.
    const res = b._dafnyMap.slice();
    for (const [k, v] of a._dafnyMap) if (!_dafny.mapHas(b, k)) res.push([k, v]);
    return { _dafnyMap: res };
  },
  mapDiff(a, keys) {
    return { _dafnyMap: a._dafnyMap.filter(([k]) => !_dafny.setHas(keys, k)) };
  },
  HaltException: class HaltException extends Error {},
  runMain(main) {
    try {
      main(_dafny.mainArgs());
    } catch (e) {
      if (!(e instanceof _dafny.HaltException)) throw e;
      process.stdout.write("[Program halted] " + e.message + "\n");
      process.exitCode = 1;
    }
  },
  // Dafny gives the arguments of `Main` as a plain array, which prints without brackets. A slice or
  // an update of this array is also a plain array.
  MainArgs: class MainArgs extends Array {},
  mainArgs() {
    const [node, script, ...rest] = process.argv;
    return _dafny.MainArgs.from([node + " " + script, ...rest]);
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
        unicode_char: opts.unicode_char,
    };
    g.ctx.writer.push_str(JS_PRELUDE);
    g.ctx.blank();
    if !opts.optimize_erasable_datatype_wrappers {
        g.ctx.line("_dafny._optimizeWrappers = false;");
    }
    if !opts.unicode_char {
        g.ctx.line("_dafny._unicodeChar = false;");
    }

    for dt in (cp.program.datatypes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        emit_datatype(&mut g, dt)?;
    }
    for tr in (cp.program.traits.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        emit_trait(&mut g, tr)?;
    }
    for nt in (cp.program.newtypes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        emit_newtype(&mut g, nt)?;
    }
    for cls in (cp.program.classes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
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

    emit_js_entry(&mut g, opts)?;
    Ok(g.ctx.writer.finish())
}

impl<'a> TestTarget<'a> for JsGen<'a> {
    const SYNTAX: TestSyntax = TestSyntax {
        begin: r"let _success = true;",
        try_open: r"try {",
        catch: &[
            r"} catch (_e) {",
            r"    if (!(_e instanceof _dafny.HaltException)) throw _e;",
            r#"    process.stdout.write("FAILED\n\t" + _e.message + "\n");"#,
            r"    _success = false;",
            r"}",
        ],
        if_open: (r"if (", r") {"),
        if_else: r"} else {",
        if_close: r"}",
        fail: r"_success = false;",
        finish: (
            r#"if (!_success) throw new _dafny.HaltException(""#,
            r#"");"#,
        ),
    };

    fn ctx(&mut self) -> &mut CodegenCtx<'a> {
        &mut self.ctx
    }

    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String> {
        emit_stmt_seq(self, stmts, &[], false)
    }

    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String> {
        js_expr(self, e)
    }
}

fn emit_js_entry(g: &mut JsGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    if opts.test_mode {
        g.ctx.line("_dafny.runMain(_args => {");
        g.ctx.indent();
        emit_tests(g)?;
        g.ctx.dedent();
        g.ctx.line("});");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        let mname = g.ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "_args"
        } else {
            ""
        };
        let callee = match main_m.enclosing_datatype {
            Some(cid) if main_m.is_static => format!("{}.{mname}", g.ctx.ty_name(cid)),
            Some(cid) => format!("(new {}()).{mname}", g.ctx.ty_name(cid)),
            None => mname,
        };
        g.ctx
            .line(&format!("_dafny.runMain(_args => {callee}({arg}));"));
    }
    Ok(())
}

fn identity_type_args(tps: &[TypeParamHir]) -> Vec<Ty> {
    tps.iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect()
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
        let display_name = escape_string_lit(&dt_ctor_display_name(dt, ctor), false);
        let non_ghost_params: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        let non_ghost: Vec<String> = non_ghost_params
            .iter()
            .map(|p| sanitize_ident(&p.name, JS_RESERVED))
            .collect();
        let str_fields: Vec<String> = non_ghost_params
            .iter()
            .filter(|p| is_char_seq(g.ctx.cp, &p.ty))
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
        // `this` is the class. A parameter can have the name of the class.
        g.ctx.line(&format!(
            "static {cname}({params_s}) {{ return Object.freeze(Object.assign(Object.create(this.prototype), {{ _dafnyDt: \"{dt_name}\", _tag: \"{raw_cname}\", _display: \"{display_name}\"{unwrapped_prop}{co_prop}{str_fields_prop}, _fields: [{}]{body_props} }})); }}",
            fields_arr.join(", ")
        ));
    }
    emit_datatype_consts(g, dt)?;
    let traits = collect_transitive_traits(g.ctx.cp, dt.id, &[]);
    let rt_types: Vec<String> = std::iter::once(dt.id)
        .chain(traits.iter().map(|(tr, _)| tr.id))
        .map(|id| format!("\"{}\"", escape_string_lit(&g.ctx.ty_name(id), false)))
        .collect();
    g.ctx.line(&format!(
        "static _rtTypes = new Set([{}]);",
        rt_types.join(", ")
    ));
    g.ctx.line(&format!(
        "get _dafnyTypes() {{ return {dt_name}._rtTypes; }}"
    ));
    let mut seen_fns = HashSet::new();
    let inherited_fns = traits.iter().flat_map(|(tr, _)| &tr.functions);
    for (is_own, fid) in
        (dt.functions.iter().map(|id| (true, id))).chain(inherited_fns.map(|id| (false, id)))
    {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && (is_own || !f.is_static)
            && g.ctx.is_fn_emitted(f)
            && seen_fns.insert(g.ctx.fn_name(*fid))
        {
            emit_function(g, f, true)?;
        }
    }
    let mut seen_methods = HashSet::new();
    let inherited_methods = traits.iter().flat_map(|(tr, _)| &tr.methods);
    for (is_own, mid) in
        (dt.methods.iter().map(|id| (true, id))).chain(inherited_methods.map(|id| (false, id)))
    {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && (is_own || !m.is_static)
            && g.ctx.is_method_emitted(m)
            && seen_methods.insert(g.ctx.method_name(*mid))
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
    bind_td_params(g, &dt.type_params, &mut dt_td_params);
    let dt_has_auto_init = !dt_td_params.is_empty();
    let dt_td_s = dt_td_params.join(", ");
    for c in &g.ctx.cp.program.consts {
        if c.is_ghost || c.enclosing_type != Some(dt.id) {
            continue;
        }
        if c.is_static && enclosing_takes_tp_args(g.ctx.cp, dt.id, true) {
            emit_static_const_factory(g, c, &dt_td_s)?;
        } else if !c.is_static && is_instance_ref_const(g.ctx.cp, c.id).is_some() {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            let val = js_const_value(g, c)?;
            if dt_has_auto_init {
                g.ctx
                    .line(&format!("{fname}({dt_td_s}) {{ return {val}; }}"));
            } else {
                g.ctx.line(&format!("get {fname}() {{ return {val}; }}"));
            }
        }
    }
    for (c, tr, tr_args) in
        collect_inherited_consts(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params))
    {
        for (tp, arg) in tr.type_params.iter().zip(&tr_args) {
            if tp.is_auto_init {
                let td = js_default(g, arg)?;
                g.type_param_defaults.insert(tp.id, td);
            }
        }
        let fname = sanitize_ident(&c.name, JS_RESERVED);
        let val = js_const_value(g, c)?;
        g.ctx.line(&format!("get {fname}() {{ return {val}; }}"));
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

/// Binds each auto-init type parameter to a `_td_<id>` argument, appending those names to `params`.
fn bind_td_params(g: &mut JsGen<'_>, tps: &[TypeParamHir], params: &mut Vec<String>) {
    for tp in tps.iter().filter(|tp| tp.is_auto_init) {
        let td = format!("_td_{}", tp.id);
        g.type_param_defaults.insert(tp.id, td.clone());
        params.push(td);
    }
}

fn js_const_value(g: &mut JsGen<'_>, c: &ConstHir) -> Result<String, String> {
    Ok(match &c.init {
        Some(e) => js_expr(g, e)?,
        None => js_default(g, &c.ty)?,
    })
}

fn emit_static_const_factory(
    g: &mut JsGen<'_>,
    c: &ConstHir,
    td_params: &str,
) -> Result<(), String> {
    let fname = sanitize_ident(&c.name, JS_RESERVED);
    let val = js_const_value(g, c)?;
    g.ctx
        .line(&format!("static {fname}({td_params}) {{ return {val}; }}"));
    Ok(())
}

/// Emits the static consts of a generic trait or class as factories taking its type defaults.
fn emit_static_const_factories(
    g: &mut JsGen<'_>,
    owner: DefId,
    tps: &[TypeParamHir],
) -> Result<(), String> {
    if !enclosing_takes_tp_args(g.ctx.cp, owner, true) {
        return Ok(());
    }
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let mut td_params = Vec::new();
    bind_td_params(g, tps, &mut td_params);
    let td_s = td_params.join(", ");
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && c.is_static && c.enclosing_type == Some(owner) {
            emit_static_const_factory(g, c, &td_s)?;
        }
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_trait(g: &mut JsGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    g.ctx.line(&format!("class {tname} {{"));
    g.ctx.indent();
    emit_static_const_factories(g, tr.id, &tr.type_params)?;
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
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_none()
        }) {
            let fname = sanitize_ident(&c.name, JS_RESERVED);
            if seen_fields.insert(fname.clone()) {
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
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_some()
        }) {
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

    emit_static_const_factories(g, cls.id, &cls.type_params)?;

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
    let e = js_const_value(g, c)?;
    g.ctx.line(&format!("const {name} = {e};"));
    Ok(())
}

fn emit_function(g: &mut JsGen<'_>, f: &FunctionHir, in_class: bool) -> Result<(), String> {
    emit_function_ex(g, f, in_class, false, None)
}

/// The parts of a function or method declaration that shape its JavaScript header.
struct JsDef<'h> {
    name: String,
    is_static: bool,
    enclosing_datatype: Option<DefId>,
    type_params: &'h [TypeParamHir],
    params: &'h [VarDeclHir],
    ghost_locals: HashSet<LocalId>,
}

/// Emits a function or method in a fresh local scope, calling `body` with the value parameter names.
fn emit_js_def(
    g: &mut JsGen<'_>,
    def: JsDef<'_>,
    in_class: bool,
    newtype_inst: bool,
    class_tds: Option<&HashMap<u32, String>>,
    body: impl FnOnce(&mut JsGen<'_>, Vec<String>) -> Result<(), String>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_tail = g.tail_target.take();
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, def.ghost_locals);

    let mut params: Vec<String> = Vec::new();
    if newtype_inst {
        params.push("_this".to_owned());
        g.this_override = Some("_this".to_owned());
    }
    if let Some(ctd) = class_tds {
        g.type_param_defaults.extend(ctd.clone());
    } else if let Some(oid) = def.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, def.is_static)
    {
        bind_td_params(g, owner_type_params(g.ctx.cp, oid), &mut params);
    }
    bind_td_params(g, def.type_params, &mut params);
    let param_names: Vec<String> = def
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| g.ctx.local_name(p))
        .collect();
    params.extend(param_names.iter().cloned());
    let prefix = if in_class {
        if def.is_static || newtype_inst {
            "static "
        } else {
            ""
        }
    } else {
        "function "
    };
    g.ctx
        .line(&format!("{prefix}{}({}) {{", def.name, params.join(", ")));
    g.ctx.indent();
    let res = body(g, param_names);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.tail_target = prev_tail;
    res
}

fn emit_function_ex(
    g: &mut JsGen<'_>,
    f: &FunctionHir,
    in_class: bool,
    newtype_inst: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    let def = JsDef {
        name: g.ctx.fn_name(f.id),
        is_static: f.is_static,
        enclosing_datatype: f.enclosing_datatype,
        type_params: &f.type_params,
        params: &f.params,
        ghost_locals: f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
            collect_ghost_locals(&f.params, f.return_var.as_slice(), stmts)
        }),
    };
    let has_this = in_class && !f.is_static;
    emit_js_def(g, def, in_class, newtype_inst, class_tds, |g, names| {
        emit_function_body(g, f, has_this, newtype_inst, names)
    })
}

/// Opens the `while (true)` loop that self tail calls `continue`.
fn open_js_tail_loop(g: &mut JsGen<'_>, has_this: bool, newtype_inst: bool) {
    if has_this && !newtype_inst {
        g.ctx.line("let _this = this;");
        g.this_override = Some("_this".to_owned());
    }
    g.ctx.line("while (true) {");
    g.ctx.indent();
}

fn emit_function_body(
    g: &mut JsGen<'_>,
    f: &FunctionHir,
    has_this: bool,
    newtype_inst: bool,
    param_names: Vec<String>,
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets = f.return_var.as_slice();
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        for rv in rets {
            let rname = g.ctx.local_name(rv);
            let def = js_default(g, &rv.ty)?;
            g.ctx.line(&format!("let {rname} = {def};"));
        }
        let is_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, f.id, &ret_ids, stmts);
        if is_tail {
            g.tail_target = Some(TailTarget {
                id: f.id,
                ret_ids,
                param_names,
                has_this,
            });
            open_js_tail_loop(g, has_this, newtype_inst);
        }
        emit_stmt_seq(g, stmts, rets, is_tail)?;
        if let Some(rv) = &f.return_var {
            let rname = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rname};"));
        }
        if is_tail {
            g.ctx.dedent();
            g.ctx.line("}");
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) {
            let tail = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names,
                has_this,
            };
            open_js_tail_loop(g, has_this, newtype_inst);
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
    let def = JsDef {
        name: g.ctx.method_name(m.id),
        is_static: m.is_static,
        enclosing_datatype: m.enclosing_datatype,
        type_params: &m.type_params,
        params: &m.params,
        ghost_locals: collect_ghost_locals(&m.params, &m.returns, m.body.as_deref().unwrap_or(&[])),
    };
    emit_js_def(g, def, in_class, newtype_inst, class_tds, |g, names| {
        emit_method_body(g, m, in_class, newtype_inst, names)
    })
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
        g.tail_target = Some(TailTarget {
            id: m.id,
            ret_ids,
            param_names,
            has_this,
        });
        open_js_tail_loop(g, has_this, newtype_inst);
    }
    emit_stmt_seq(g, body, &m.returns, is_tail)?;
    if !non_ghost_rets.is_empty() || is_tail {
        let names: Vec<String> = non_ghost_rets.iter().map(|r| g.ctx.local_name(r)).collect();
        emit_js_return(g, &names);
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
        return emit_js_labeled_block(g, outer_lbl.clone(), |g| {
            emit_stmt_impl(g, stmt, all_returns, in_tail, None)
        });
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
            let ms = match msg {
                Some(m) => print_arg(g, m, false)?,
                None => "\"expectation violation\"".to_owned(),
            };
            let at = escape_string_lit(&g.ctx.cp.halt_prefix(stmt.span), false);
            g.ctx.line(&format!(
                "if (!({es})) throw new _dafny.HaltException(\"{at}\" + _dafny.toRawString({ms}));"
            ));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            emit_js_loop_exit(g, label.as_deref(), *count, false)
        }
        TypedStmtKind::Continue { label, count } => {
            emit_js_loop_exit(g, label.as_deref(), *count, true)
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt_impl(g, stmt, all_returns, in_tail, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            // Dafny prints each value before it calculates the next one.
            for a in args {
                let value = print_arg(g, a, true)?;
                g.ctx.line(&format!("_dafny.print({value});"));
            }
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

/// Emits `break` / `continue`, naming the target label unless it is the innermost loop.
fn emit_js_loop_exit(
    g: &mut JsGen<'_>,
    label: Option<&str>,
    count: usize,
    is_continue: bool,
) -> Result<(), String> {
    let keyword = if is_continue { "continue" } else { "break" };
    if label.is_none() && count <= 1 {
        g.ctx.line(&format!("{keyword};"));
        return Ok(());
    }
    let frame = if is_continue {
        g.ctx.resolve_continue_target(label, count)
    } else {
        g.ctx.resolve_break_target(label, count)
    };
    let Some(frame) = frame else {
        return Err(format!("unresolved `{keyword}` target in JS codegen"));
    };
    let target = if is_continue {
        &frame.continue_label
    } else {
        &frame.break_label
    };
    let exit = format!("{keyword} {target};");
    g.ctx.line(&exit);
    Ok(())
}

/// Wraps `body` in a labelled block that a Dafny labelled `break` can target.
fn emit_js_labeled_block(
    g: &mut JsGen<'_>,
    label: String,
    body: impl FnOnce(&mut JsGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let jlbl = g.ctx.fresh_tmp("_blk");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: Some(label),
        break_label: jlbl.clone(),
        continue_label: String::new(),
        is_loop: false,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line(&format!("{jlbl}: {{"));
    g.ctx.indent();
    let res = body(g);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    res
}

fn emit_block_stmt(
    g: &mut JsGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        emit_js_labeled_block(g, lbl, |g| emit_stmt_seq(g, stmts, all_returns, in_tail))
    } else {
        emit_stmt_seq(g, stmts, all_returns, in_tail)
    }
}

/// Condition of an `if` or `while` guard. Dafny compiles `while *` to a loop that never runs, and
/// `if *` to its `then` branch only when there is an `else` branch, so `*` has the value `star`.
fn js_guard(g: &mut JsGen<'_>, cond: Option<&TypedExpr>, star: bool) -> Result<String, String> {
    cond.map_or_else(|| Ok(star.to_string()), |c| js_expr(g, c))
}

fn emit_if_stmt(
    g: &mut JsGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let cs = js_guard(g, cond, else_branch.is_some())?;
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
    let cs = js_guard(g, cond, false)?;
    let lbl = g.ctx.fresh_tmp("_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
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
    let limit = match spec.end {
        Some(end_e) => {
            let es = js_expr(g, end_e)?;
            let lim = g.ctx.fresh_tmp("_end");
            g.ctx.line(&format!("const {lim} = {es};"));
            Some(lim)
        }
        None => None,
    };
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    let up = spec.dir == ForDir::To;
    let header = match (limit, up) {
        (Some(lim), true) => format!("; {vn} < {lim}; {vn} += 1n"),
        (Some(lim), false) => format!("; {vn} > {lim}; "),
        (None, true) => format!("; ; {vn} += 1n"),
        (None, false) => "; ; ".to_owned(),
    };
    g.ctx.line(&format!("{lbl}: for ({header}) {{"));
    g.ctx.indent();
    if !up {
        // Downward loops step before the body because the lower bound is inclusive.
        g.ctx.line(&format!("{vn} -= 1n;"));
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
    if let Some(TypedVarInit::SuchThat { predicate, .. }) = init {
        let mut target_vars = Vec::with_capacity(exec_vars.len());
        for v in &exec_vars {
            let vn = g.ctx.local_name(v);
            let def = js_default(g, &v.ty)?;
            g.ctx.line(&format!("let {vn} = {def};"));
            target_vars.push((v.id, vn, v.ty.clone()));
        }
        return emit_js_such_that_multi(g, &target_vars, predicate);
    }
    let pairs = match init {
        Some(TypedVarInit::Assign(rhss)) => exec_var_decl_inits(vars, rhss),
        _ => None,
    };
    if let Some(pairs) = pairs {
        for (v, r) in pairs {
            let vn = g.ctx.local_name(v);
            let rs = js_rhs(g, r, &v.ty)?;
            g.ctx.line(&format!("let {vn} = {rs};"));
        }
    } else {
        for v in exec_vars {
            let vn = g.ctx.local_name(v);
            let def = js_default(g, &v.ty)?;
            g.ctx.line(&format!("let {vn} = {def};"));
        }
    }
    Ok(())
}

fn js_rhs(g: &mut JsGen<'_>, rhs: &TypedAssignRhs, ty: &Ty) -> Result<String, String> {
    match rhs {
        TypedAssignRhs::Expr(e) => js_expr(g, e),
        TypedAssignRhs::Havoc(_) => js_default(g, ty),
    }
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
        let new_vals = js_exprs(
            g,
            exec_call_args(f_hir.map(|f| f.params.as_slice()), fn_args),
        )?;
        return emit_js_tail_continue(g, &tt, recv, &new_vals);
    }
    let pairs: Vec<(&TypedAssignLhs, &TypedAssignRhs)> = lhs
        .iter()
        .zip(rhs.iter())
        .filter(|(l, _)| !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l))
        .collect();
    // Dafny prepares the target of a single assignment before it evaluates `new C()`, because the
    // constructor can change the heap that the target reads.
    let mut targets = Vec::with_capacity(pairs.len());
    if let ([_], [(l, _)]) = (lhs, pairs.as_slice()) {
        targets.push(prepare_js_lhs_target(g, l, true)?);
    }
    let mut tmps = Vec::with_capacity(pairs.len());
    for (l, r) in &pairs {
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = js_rhs(g, r, l.ty())?;
        g.ctx.line(&format!("const {tmp} = {rs};"));
        tmps.push(tmp);
    }
    // Evaluate all LHS receivers and index expressions before any mutation so
    // simultaneous updates (e.g. `m[a, b], a := ...`) see pre-assignment values.
    if targets.is_empty() {
        for (l, _) in &pairs {
            targets.push(prepare_js_lhs_target(g, l, false)?);
        }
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

/// Saves the parts of a target. For the target of a call, a stable part stays as it is.
fn prepare_js_lhs_target(
    g: &mut JsGen<'_>,
    lhs: &TypedAssignLhs,
    of_call: bool,
) -> Result<PreparedJsLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedJsLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let mut r_tmp = js_expr(g, receiver)?;
            if !(of_call && is_stable_expr(receiver)) {
                let tmp = g.ctx.fresh_tmp("_lhs_r");
                g.ctx.line(&format!("const {tmp} = {r_tmp};"));
                r_tmp = tmp;
            }
            Ok(PreparedJsLhs::Field {
                recv: r_tmp,
                field: sanitize_ident(field, JS_RESERVED),
            })
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let mut r_tmp = js_expr(g, receiver)?;
            if !(of_call && is_stable_expr(receiver)) {
                let tmp = g.ctx.fresh_tmp("_lhs_r");
                g.ctx.line(&format!("const {tmp} = {r_tmp};"));
                r_tmp = tmp;
            }
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("0".to_owned());
            } else {
                for ix in indices {
                    let mut idx = format!("Number({})", js_expr(g, ix)?);
                    if !(of_call && is_stable_expr(ix)) {
                        let tmp = g.ctx.fresh_tmp("_lhs_i");
                        g.ctx.line(&format!("const {tmp} = {idx};"));
                        idx = tmp;
                    }
                    idx_tmps.push(idx);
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
        let new_vals = js_exprs(g, exec_call_args(m_hir.map(|m| m.params.as_slice()), args))?;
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
            pairs.push((&r.ty, out.ty()));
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
            // The call can change the heap that the receivers and indices read.
            assigns.push((slot, prepare_js_lhs_target(g, l, true)?));
        }
        slot += 1;
    }
    if total_ret_slots == 0 || assigns.is_empty() {
        g.ctx.line(&format!("{call};"));
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("const {tmp} = {call};"));
        for (s_idx, target) in assigns {
            let val = if total_ret_slots == 1 {
                tmp.clone()
            } else {
                format!("{tmp}[{s_idx}]")
            };
            write_js_lhs_target(g, target, &val);
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut JsGen<'_>,
    values: &[TypedExpr],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let vals: Vec<String> = if values.is_empty() {
        all_returns
            .iter()
            .filter(|r| !r.is_ghost)
            .map(|r| g.ctx.local_name(r))
            .collect()
    } else {
        js_exprs(g, exec_return_values(all_returns, values))?
    };
    emit_js_return(g, &vals);
    Ok(())
}

fn emit_js_return(g: &mut JsGen<'_>, values: &[String]) {
    match values {
        [] => g.ctx.line("return;"),
        [v] => g.ctx.line(&format!("return {v};")),
        _ => g.ctx.line(&format!("return [{}];", values.join(", "))),
    }
}

fn emit_match_stmt(
    g: &mut JsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = js_forced_expr(g, scrutinee)?;
    g.ctx.line(&format!("const {sc_tmp} = {sc};"));
    for (idx, c) in cases.iter().enumerate() {
        open_js_case(g, &sc_tmp, idx, &c.pattern, "let")?;
        emit_stmt_seq(g, &c.body, all_returns, in_tail)?;
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

/// Opens the `if` / `else if` arm of a match case and declares its bindings with `decl`.
fn open_js_case(
    g: &mut JsGen<'_>,
    sc_tmp: &str,
    idx: usize,
    pattern: &TypedPattern,
    decl: &str,
) -> Result<(), String> {
    g.ctx.register_pattern_aliases(pattern);
    let mut bindings = Vec::new();
    let cond = js_pattern_cond(g, sc_tmp, pattern, &mut bindings)?;
    let kw = if idx == 0 { "if" } else { "} else if" };
    g.ctx.line(&format!("{kw} ({cond}) {{"));
    g.ctx.indent();
    for (name, val_expr) in bindings {
        g.ctx.line(&format!("{decl} {name} = {val_expr};"));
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
            let compiled: Vec<(usize, &TypedPattern)> = compiled_tuple_indices(g.ctx.cp, ty)
                .map_or_else(
                    || elems.iter().enumerate().collect(),
                    |ids| {
                        ids.into_iter()
                            .enumerate()
                            .filter_map(|(c_idx, orig_idx)| {
                                elems.get(orig_idx).map(|sub| (c_idx, sub))
                            })
                            .collect()
                    },
                );
            for (idx, subpat) in compiled {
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

fn js_default(g: &mut JsGen<'_>, ty: &Ty) -> Result<String, String> {
    js_default_at(g, ty, 0)
}

fn js_default_at(g: &mut JsGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("null".to_owned());
    }
    let cp = g.ctx.cp;
    let witness = match ty {
        Ty::Subset { id, .. } => cp.subsets.get(id).map(|sub| &sub.witness),
        Ty::Newtype { id, .. } => cp.newtypes.get(id).map(|nt| &nt.witness),
        Ty::Ghost(inner) => return js_default_at(g, inner, depth),
        _ => None,
    };
    if let Some(TypedWitness::Expr(w)) = witness {
        return js_expr(g, w);
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("false".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("0n".to_owned()),
        Ty::Real => Ok("_dafny.real(0n, 1n)".to_owned()),
        Ty::Fp32 | Ty::Fp64 => Ok("0.0".to_owned()),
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
            let Some(ctor) = grounding_ctor(cp, dt) else {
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
            for p in ctor.params.iter().filter(|_| !ctor.is_ghost) {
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
            if dt.is_codatatype && !ctor.is_ghost {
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

#[allow(clippy::too_many_lines)]
fn js_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Assigned(_) => Ok("true".to_owned()),
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("{}n", clean_js_int_lit(s))),
        TypedExprKind::RealLit(s) => {
            let fmt_f64 = |v: f64| {
                if v.is_nan() {
                    "NaN".to_owned()
                } else if v.is_infinite() {
                    if v.is_sign_negative() {
                        "(-Infinity)".to_owned()
                    } else {
                        "Infinity".to_owned()
                    }
                } else {
                    format!("({v})")
                }
            };
            match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Fp32 => Ok(fmt_f64(f64::from(f32::from_bits(
                    crate::common::fp_lit_bits32(s, false),
                )))),
                Ty::Fp64 => Ok(fmt_f64(f64::from_bits(crate::common::fp_lit_bits64(
                    s, false,
                )))),
                _ => Ok(format!("_dafny.realFromStr(\"{}\")", decimal_digits(s))),
            }
        }
        TypedExprKind::ApproxLit { text, is_neg } => {
            let fmt_lit = |v: f64, is_f32: bool| {
                if v.is_nan() {
                    "NaN".to_owned()
                } else if v.is_infinite() {
                    if v.is_sign_negative() {
                        "(-Infinity)".to_owned()
                    } else {
                        "Infinity".to_owned()
                    }
                } else if v == 0.0 && *is_neg {
                    "(-0.0)".to_owned()
                } else if is_f32 {
                    format!("Math.fround({v})")
                } else {
                    format!("({v})")
                }
            };
            if *g.ctx.cp.unwrap_ty(&expr.ty) == Ty::Fp32 {
                Ok(fmt_lit(
                    f64::from(f32::from_bits(crate::common::fp_lit_bits32(text, *is_neg))),
                    true,
                ))
            } else {
                Ok(fmt_lit(
                    f64::from_bits(crate::common::fp_lit_bits64(text, *is_neg)),
                    false,
                ))
            }
        }
        TypedExprKind::FpConst(kind, c) => {
            let v = match kind {
                bayleaf_resolve::FpKind::Fp32 => {
                    f64::from(f32::from_bits(crate::common::fp_const_bits32(*c)))
                }
                bayleaf_resolve::FpKind::Fp64 => f64::from_bits(crate::common::fp_const_bits64(*c)),
            };
            Ok(if v.is_nan() {
                "NaN".to_owned()
            } else if v.is_infinite() {
                if v.is_sign_negative() {
                    "(-Infinity)".to_owned()
                } else {
                    "Infinity".to_owned()
                }
            } else {
                format!("({v:?})")
            })
        }
        TypedExprKind::FpBuiltin(kind, op, args) => {
            use bayleaf_resolve::{FpKind, FpOp};
            let es: Vec<String> = args
                .iter()
                .map(|a| js_expr(g, a))
                .collect::<Result<_, _>>()?;
            let a0 = es.first().map_or("0", String::as_str);
            let a1 = es.get(1).map_or("0", String::as_str);
            let wrap = |s: String| match kind {
                FpKind::Fp32 => format!("Math.fround({s})"),
                FpKind::Fp64 => s,
            };
            Ok(match op {
                FpOp::IsNaN => format!("Number.isNaN({a0})"),
                FpOp::IsFinite => format!("Number.isFinite({a0})"),
                FpOp::IsInfinite => format!("(!Number.isFinite({a0}) && !Number.isNaN({a0}))"),
                FpOp::IsNormal => format!(
                    "(Number.isFinite({a0}) && ({a0}) !== 0 && Math.abs({a0}) >= {})",
                    match kind {
                        FpKind::Fp32 => f64::from(f32::MIN_POSITIVE),
                        FpKind::Fp64 => f64::MIN_POSITIVE,
                    }
                ),
                FpOp::IsSubnormal => format!(
                    "(({a0}) !== 0 && Math.abs({a0}) < {})",
                    match kind {
                        FpKind::Fp32 => f64::from(f32::MIN_POSITIVE),
                        FpKind::Fp64 => f64::MIN_POSITIVE,
                    }
                ),
                FpOp::IsZero => format!("(({a0}) === 0)"),
                FpOp::IsNegative => format!("(({a0}) < 0 || Object.is({a0}, -0))"),
                FpOp::IsPositive => format!("(({a0}) > 0 || Object.is({a0}, 0))"),
                FpOp::Equal => format!("(({a0}) === ({a1}))"),
                FpOp::Less => format!("(({a0}) < ({a1}))"),
                FpOp::LessOrEqual => format!("(({a0}) <= ({a1}))"),
                FpOp::Greater => format!("(({a0}) > ({a1}))"),
                FpOp::GreaterOrEqual => format!("(({a0}) >= ({a1}))"),
                FpOp::Add => wrap(format!("({a0}) + ({a1})")),
                FpOp::Sub => wrap(format!("({a0}) - ({a1})")),
                FpOp::Mul => wrap(format!("({a0}) * ({a1})")),
                FpOp::Div => wrap(format!("({a0}) / ({a1})")),
                FpOp::Min => format!("Math.min({a0}, {a1})"),
                FpOp::Max => format!("Math.max({a0}, {a1})"),
                FpOp::Neg => format!("(-({a0}))"),
                FpOp::Abs => format!("Math.abs({a0})"),
                FpOp::Sqrt => wrap(format!("Math.sqrt({a0})")),
                FpOp::Floor => format!("Math.floor({a0})"),
                FpOp::Ceiling => format!("Math.ceil({a0})"),
                FpOp::Round => format!("_dafny.fpRoundRne({a0})"),
                FpOp::Truncate => format!("Math.trunc({a0})"),
                FpOp::ToInt => format!("BigInt(Math.trunc({a0}))"),
            })
        }
        TypedExprKind::CharLit(s, raw_unit) => Ok(raw_unit.as_ref().map_or_else(
            || format!("_dafny.char(\"{}\")", escape_char_lit(s, false)),
            |u| format!("_dafny.char(\"\\u{u:04x}\")"),
        )),
        TypedExprKind::StringLit(s, raw_units) => Ok(js_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            js_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(g.this_name().to_owned()),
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
            g.this_name().to_owned()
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
    let es = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
        js_exprs(g, ids.into_iter().filter_map(|i| elems.get(i)))?
    } else {
        js_exprs(g, elems)?
    };
    Ok(format!("_dafny.tuple({})", es.join(", ")))
}

fn js_exprs<'e>(
    g: &mut JsGen<'_>,
    exprs: impl IntoIterator<Item = &'e TypedExpr>,
) -> Result<Vec<String>, String> {
    exprs.into_iter().map(|e| js_expr(g, e)).collect()
}

fn js_unary_expr(
    g: &mut JsGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    result_ty: &Ty,
) -> Result<String, String> {
    let ins = js_expr(g, inner)?;
    Ok(match op {
        UnOp::Not if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::BitVec(_)) => {
            js_bv_not(&ins, &inner.ty, g.ctx.cp)
        }
        UnOp::Not => format!("!({ins})"),
        UnOp::Neg if matches!(g.ctx.cp.unwrap_ty(result_ty), Ty::Real) => {
            format!("_dafny.realNeg({ins})")
        }
        UnOp::Neg => js_mask_bv(&format!("-({ins})"), result_ty, g.ctx.cp),
        UnOp::BitNot => js_bv_not(&ins, result_ty, g.ctx.cp),
    })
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
            let es = js_exprs(g, elems)?;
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
            let es = js_exprs(g, elems)?;
            Ok(format!("_dafny.set([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es = js_exprs(g, elems)?;
            Ok(format!("_dafny.ms([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = js_expr(g, inner)?;
            match g.ctx.cp.unwrap_ty(&inner.ty) {
                Ty::Seq(elem) if matches!(g.ctx.cp.unwrap_ty(elem), Ty::Char) => {
                    Ok(format!("_dafny.ms(_dafny.elems({ins}))"))
                }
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
    // Each operand is evaluated once, and only after the comparisons before it succeed.
    let mut body = String::new();
    let mut operands = Vec::with_capacity(ops.len() + 1);
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = js_expr(g, first)?;
    let _ = write!(body, "const {first_tmp} = {first_s}; ");
    operands.push((first_tmp, &first.ty));
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let is_last = idx + 1 == ops.len();
        let lefts = chain_lefts(*op, idx);
        let mut operand = js_expr(g, rhs)?;
        if !is_last || lefts.len() > 1 {
            let tmp = g.ctx.fresh_tmp("_cr");
            let _ = write!(body, "const {tmp} = {operand}; ");
            operand = tmp;
        }
        for left in lefts {
            let (ls, lty) = &operands[left];
            let cmp = js_binary_parts(g.ctx.cp, *op, ls, lty, &operand, &rhs.ty)?;
            if is_last && left == idx {
                let _ = write!(body, "return {cmp};");
            } else {
                let _ = write!(body, "if (!({cmp})) return false; ");
            }
        }
        operands.push((operand, &rhs.ty));
    }
    Ok(format!("(() => {{ {body} }})()"))
}

fn js_cast_expr(g: &mut JsGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = js_expr(g, inner)?;
    let to_u = g.ctx.cp.unwrap_ty(to);
    match (g.ctx.cp.unwrap_ty(&inner.ty), to_u) {
        // Dafny does not truncate a value that becomes a bit-vector: the verifier checks its size.
        (Ty::Char, Ty::Int | Ty::Nat | Ty::BitVec(_)) => Ok(format!("_dafny.charCode({ins})")),
        (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::Char) => {
            Ok(format!("_dafny.char(String.fromCodePoint(Number({ins})))"))
        }
        (Ty::Char, Ty::Real) => Ok(format!("_dafny.real(_dafny.charCode({ins}), 1n)")),
        (Ty::Real, Ty::Char) => Ok(format!(
            "_dafny.char(String.fromCodePoint(Number(_dafny.realFloor({ins}))))"
        )),
        (Ty::Real, Ty::Real) | (Ty::Fp32 | Ty::Fp64, Ty::Fp64) => Ok(ins),
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => Ok(format!("_dafny.realFromF64({ins})")),
        (_, Ty::Real) => Ok(format!("_dafny.real(BigInt({ins}), 1n)")),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_)) => {
            Ok(format!("_dafny.realFloor({ins})"))
        }
        (Ty::Fp32 | Ty::Fp64, Ty::Fp32) => Ok(format!("Math.fround({ins})")),
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_)) => {
            Ok(format!("BigInt(Math.trunc({ins}))"))
        }
        (Ty::Real, Ty::Fp32) => Ok(format!("_dafny.realToF32({ins})")),
        (Ty::Real, Ty::Fp64) => Ok(format!("_dafny.realToF64({ins})")),
        (_, Ty::Fp32) => Ok(format!("Math.fround(Number({ins}))")),
        (_, Ty::Fp64) => Ok(format!("Number({ins})")),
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
            let cargs = js_exprs(g, exec_ctor_args(ctor, args).into_iter().map(|(_, a)| a))?;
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
    // The copy needs the fields of the value, not the unevaluated value of a codatatype.
    let r_s = js_forced_expr(g, receiver)?;
    let non_ghost_names: HashSet<&str> = g
        .ctx
        .cp
        .datatypes
        .get(&datatype)
        .into_iter()
        .flat_map(|dt| &dt.ctors)
        .flat_map(|c| &c.params)
        .filter(|p| !p.is_ghost)
        .map(|p| p.name.as_str())
        .collect();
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
            let as_s = js_exprs(g, args)?;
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
            if matches!(recv_u, Ty::Seq(_)) && start.is_none() && end.is_none() {
                return Ok(rs);
            }
            let is_char_arr = matches!(
                recv_u,
                Ty::Array { elem, .. } if matches!(g.ctx.cp.unwrap_ty(elem), Ty::Char)
            );
            if is_char_seq(g.ctx.cp, &receiver.ty) {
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
            // Without Unicode characters, Dafny keeps the elements in an array.
            if is_char_arr && g.unicode_char {
                Ok(format!("{slice_call}.map(_dafny.charVal).join(\"\")"))
            } else {
                Ok(slice_call)
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = js_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!(
                    "_dafny.setOfUnique(({rs})._dafnyMap.map(([k]) => k))"
                )),
                MapMemberKind::Values => {
                    Ok(format!("_dafny.set(({rs})._dafnyMap.map(([, v]) => v))"))
                }
                MapMemberKind::Items => Ok(format!(
                    "_dafny.setOfUnique(({rs})._dafnyMap.map(([k, v]) => _dafny.tuple(k, v)))"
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
    let class_tps = g
        .ctx
        .cp
        .classes
        .get(&cid)
        .map_or(&[][..], |cls| cls.type_params.as_slice());
    let cls_tds = js_tp_default_args(g, class_tps, type_args)?.join(", ");
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(format!("new {cname}({cls_tds})"));
        }
        let mname = g.ctx.method_name(ctor);
        let mut cargs = js_tp_default_args(
            g,
            ctor_hir.map_or(&[][..], |m| m.type_params.as_slice()),
            type_args.get(class_tps.len()..).unwrap_or_default(),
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
            let mut captures: Vec<String> = collect_free_locals(body, &bound)
                .into_iter()
                .filter_map(|(id, _)| {
                    let resolved = g.ctx.resolve_local_id(id);
                    g.ctx.locals.get(&resolved).cloned()
                })
                .collect();
            // A tail call assigns to the receiver, so a closure must keep its own copy.
            if let Some(this) = &g.this_override
                && crate::dast::expr_uses_this(body)
            {
                captures.push(this.clone());
            }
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
            let (stmt_s, inner_s) = with_scratch_writer(g, |g| {
                emit_stmt_impl(g, stmt, &[], false, None)?;
                js_expr(g, inner)
            })?;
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

/// Runs `emit` against an empty writer, returning what it wrote alongside its result.
fn with_scratch_writer<T>(
    g: &mut JsGen<'_>,
    emit: impl FnOnce(&mut JsGen<'_>) -> Result<T, String>,
) -> Result<(String, T), String> {
    let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("  ", 256));
    let res = emit(g);
    let scratch = std::mem::replace(&mut g.ctx.writer, saved);
    let out = res?;
    Ok((scratch.finish(), out))
}

fn js_match_expr(
    g: &mut JsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = js_forced_expr(g, scrutinee)?;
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
        BinOp::Explies => Ok(format!("(!({rs}) || ({ls}))")),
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
            Ty::Fp32 => Ok(format!("Math.fround(({ls}) + ({rs}))")),
            Ty::Fp64 => Ok(format!("(({ls}) + ({rs}))")),
            _ => Ok(js_mask_bv(&format!("(({ls}) + ({rs}))"), lty_raw, cp)),
        },
        BinOp::Sub => match lty {
            Ty::Char => Ok(format!(
                "_dafny.char(String.fromCodePoint(Number(_dafny.charCode({ls}) - _dafny.charCode({rs}))))"
            )),
            Ty::Real => Ok(format!("_dafny.realSub({ls}, {rs})")),
            Ty::Fp32 => Ok(format!("Math.fround(({ls}) - ({rs}))")),
            Ty::Fp64 => Ok(format!("(({ls}) - ({rs}))")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setDiff({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msDiff({ls}, {rs})")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("_dafny.mapDiff({ls}, {rs})")),
            _ => Ok(js_mask_bv(&format!("(({ls}) - ({rs}))"), lty_raw, cp)),
        },
        BinOp::Mul => match lty {
            Ty::Real => Ok(format!("_dafny.realMul({ls}, {rs})")),
            Ty::Fp32 => Ok(format!("Math.fround(({ls}) * ({rs}))")),
            Ty::Fp64 => Ok(format!("(({ls}) * ({rs}))")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("_dafny.setInter({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("_dafny.msInter({ls}, {rs})")),
            _ => Ok(js_mask_bv(&format!("(({ls}) * ({rs}))"), lty_raw, cp)),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("_dafny.realDiv({ls}, {rs})")),
            Ty::Fp32 => Ok(format!("Math.fround(({ls}) / ({rs}))")),
            Ty::Fp64 => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("_dafny.div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("_dafny.mod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(js_mask_bv(&format!("(({ls}) << ({rs}))"), lty_raw, cp)),
        BinOp::ShiftRight => Ok(js_mask_bv(
            &format!("(({ls}) / (1n << ({rs})))"),
            lty_raw,
            cp,
        )),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => Ok(js_bv_rotate(op, lty_raw, ls, rs, cp)),
        BinOp::BitAnd => Ok(format!("_dafny.bitAnd({ls}, {rs})")),
        BinOp::BitOr => Ok(format!("_dafny.bitOr({ls}, {rs})")),
        BinOp::BitXor => Ok(format!("_dafny.bitXor({ls}, {rs})")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            Err("decreases relation operator is not supported in executable JS codegen".to_owned())
        }
    }
}

fn js_bv_not(e: &str, ty: &Ty, cp: &CompiledProgram<'_>) -> String {
    match cp.unwrap_ty(ty) {
        Ty::BitVec(w) => format!("_dafny.bitNot({e}, {w}n)"),
        _ => format!("~({e})"),
    }
}

fn js_bv_rotate(op: BinOp, ty: &Ty, ls: &str, rs: &str, cp: &CompiledProgram<'_>) -> String {
    let Ty::BitVec(w) = cp.unwrap_ty(ty) else {
        return format!("({ls})");
    };
    let expr = if op == BinOp::BvRotateLeft {
        "BigInt.asUintN(_w, _v << _k) + _v / (1n << (BigInt(_w) - _k))"
    } else {
        "_v / (1n << _k) + BigInt.asUintN(_w, _v << (BigInt(_w) - _k))"
    };
    format!("((_v, _k, _w) => {expr})({ls}, {rs}, {w})")
}

fn js_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> Result<String, String> {
    // `sub` and `sup` order the operands for containment tests.
    let (sym, sub, sup, proper) = match op {
        BinOp::Lt => ("<", ls, rs, true),
        BinOp::Le => ("<=", ls, rs, false),
        BinOp::Gt => (">", rs, ls, true),
        BinOp::Ge => (">=", rs, ls, false),
        _ => return Err("internal error in js_cmp_binary".to_owned()),
    };
    Ok(match lty {
        Ty::Char => format!("(_dafny.charCode({ls}) {sym} _dafny.charCode({rs}))"),
        Ty::Real => format!("(_dafny.realCmp({ls}, {rs}) {sym} 0)"),
        Ty::Seq(_) if matches!(op, BinOp::Lt | BinOp::Le) => {
            format!("_dafny.seqPrefix({ls}, {rs}, {proper})")
        }
        Ty::Set(_) | Ty::ISet(_) if proper => {
            format!("(_dafny.len({ls}) {sym} _dafny.len({rs}) && _dafny.setSubset({sub}, {sup}))")
        }
        Ty::Set(_) | Ty::ISet(_) => format!("_dafny.setSubset({sub}, {sup})"),
        Ty::MultiSet(_) => format!("_dafny.msSubset({sub}, {sup}, {proper})"),
        _ => format!("(({ls}) {sym} ({rs}))"),
    })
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
    tps: &[TypeParamHir],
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

/// A value as `print` shows it, or as a halt shows it.
fn print_arg(g: &mut JsGen<'_>, arg: &TypedExpr, erase: bool) -> Result<String, String> {
    let s = js_expr(g, arg)?;
    if !g.unicode_char && !erase {
        // The message of a halt has no rule for strings.
        return Ok(format!("_dafny.toString({s})"));
    }
    if !g.unicode_char
        && let Ty::Seq(elem) = g.ctx.cp.unwrap_ty(&arg.ty)
        && matches!(g.ctx.cp.unwrap_ty(elem), Ty::TypeParam { .. })
    {
        // Dafny takes a sequence for a string if the first element is a string or a character, and
        // it calculates the value again for each use.
        return Ok(format!(
            "(Array.isArray({s}) && _dafny.isHostString(({s})[0]) ? _dafny.hostJoin({s}) : _dafny.printValue({s}))"
        ));
    }
    Ok(match print_form(g.ctx.cp, &arg.ty, erase) {
        PrintForm::Text => format!("_dafny.printStr({s})"),
        PrintForm::MaybeCharacters => format!("_dafny.printValue({s})"),
        PrintForm::Value => s,
    })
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

/// Emits `expr`, forcing it first when it is a lazily built codatatype value.
fn js_forced_expr(g: &mut JsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    let s = js_expr(g, expr)?;
    if is_codatatype_ty(g.ctx.cp, &expr.ty) {
        Ok(format!("_dafny.force({s})"))
    } else {
        Ok(s)
    }
}

fn js_receiver_or_this(g: &mut JsGen<'_>, receiver: Option<&TypedExpr>) -> Result<String, String> {
    Ok(match receiver {
        Some(r) => js_forced_expr(g, r)?,
        None => g.this_name().to_owned(),
    })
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
        let recv_s = js_receiver_or_this(g, receiver)?;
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
            js_forced_expr(g, recv)?
        ))
    } else if !is_static && enclosing.is_some() {
        Ok(format!("{}.{member_name}({args_s})", g.this_name()))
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
    let pnames: Vec<String> = (0..f.params.iter().filter(|p| !p.is_ghost).count())
        .map(|i| format!("_p{i}"))
        .collect();
    cargs.extend(pnames.iter().cloned());
    let params_s = pnames.join(", ");
    let args_s = cargs.join(", ");
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = js_receiver_or_this(g, receiver)?;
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
        let rs = js_receiver_or_this(g, receiver)?;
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
            let new_vals = js_exprs(g, exec_call_args(f_hir.map(|f| f.params.as_slice()), args))?;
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
            let sc = js_forced_expr(g, scrutinee)?;
            g.ctx.line(&format!("const {sc_tmp} = {sc};"));
            for (idx, c) in cases.iter().enumerate() {
                open_js_case(g, &sc_tmp, idx, &c.pattern, "const")?;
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
        Ty::Datatype { id, .. } if !matches!(src_u, Ty::Datatype { .. }) => {
            let tname = escape_string_lit(&g.ctx.ty_name(*id), false);
            conds.push(format!(
                "Boolean(_v && _dafny.force(_v)._dafnyTypes && _dafny.force(_v)._dafnyTypes.has(\"{tname}\"))"
            ));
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

    for c in binder_type_constraints(cp, tmp_id, "_v", target)? {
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
        BinderDomain::Exact(value) => {
            let vs = js_expr(g, value)?;
            opens.push(format!("for (const {cand_var} of [{vs}]) {{"));
            Ok(Some(1))
        }
        BinderDomain::Bool => {
            opens.push(format!("for (const {cand_var} of [false, true]) {{"));
            Ok(Some(1))
        }
        BinderDomain::Char => {
            let rng_v = g.ctx.fresh_tmp("_cr");
            let cp_v = g.ctx.fresh_tmp("_cp");
            // The second range starts where the one of Dafny's JavaScript runtime starts.
            let ranges = if g.unicode_char {
                "[[0, 0xD800], [0xE0000, 0x110000]]"
            } else {
                "[[0, 0x10000]]"
            };
            opens.push(format!(
                "for (const {rng_v} of {ranges}) {{ for (let {cp_v} = {rng_v}[0]; {cp_v} < {rng_v}[1]; {cp_v}++) {{ const {cand_var} = _dafny.char(String.fromCodePoint({cp_v}));"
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
            opens.push(format!("for (const {cand_var} of _dafny.elems({cs})) {{"));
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

const JS_SEARCH: SearchSyntax = SearchSyntax {
    start: "for (let $l = 5; ; $l *= 2) {",
    count: "let $c = $l;",
    check: "if ($c === 0) break; $c--;",
};

type JsDomainBodyFn<'a> = dyn FnMut(&mut JsGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_js_domain_loops(
    g: &mut JsGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut JsDomainBodyFn<'_>,
) -> Result<Option<String>, String> {
    let extra = binders_type_constraints(g.ctx.cp, binders)?;
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let limit = (assign_existing && search_needs_limit(g.ctx.cp, binders, &rem, &extra))
        .then(|| SearchLimit::start(g.ctx.fresh_tmp("_limit"), &JS_SEARCH, &mut opens));
    let mut closes = usize::from(limit.is_some());

    if limit.is_some() {
        SearchLimit::order_conjuncts(&mut rem, &extra);
    }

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
        let loop_start = opens.len();
        let Some(added) = emit_js_domain_step(g, &dom, &cand_var, bty, &mut opens)? else {
            return Ok(None);
        };
        closes += added;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        }
        let (mut early, mut later) = split_binder_guards(next_rem, &extra, &later_unbound);
        if let Some(limit) = &limit {
            let (types, others) = split_type_guards(early, &extra);
            for e in types {
                opens.push(format!("if (!({})) continue;", js_expr(g, e)?));
            }
            limit.count(&g.ctx.fresh_tmp("_count"), loop_start, &mut opens);
            early = others;
        }
        if idx + 1 < binders.len() {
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
        let Some(search) = js_such_that_search(g, &exec_vars, pred)? else {
            return Err(
                "executable let-such-that (`:|`) with unbounded domain is not supported in JS codegen"
                    .to_owned(),
            );
        };
        format!("{search} ")
    } else {
        String::new()
    };
    let bs = js_expr(g, body)?;
    Ok(format!("(() => {{ {decls}{search_s}return {bs}; }})()"))
}

fn js_binder_info(g: &mut JsGen<'_>, binders: &[VarDeclHir]) -> Vec<(LocalId, String, Ty)> {
    binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect()
}

fn js_quantifier(
    g: &mut JsGen<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> Result<String, String> {
    let exec_binders = js_binder_info(g, binders);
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
    let exec_binders = js_binder_info(g, binders);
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
        let elem = match term {
            Some(t) => js_expr(g, t)?,
            None => binder_key(),
        };
        let item_push = if is_map {
            let v = match map_val {
                Some(e) => js_expr(g, e)?,
                None => "null".to_owned(),
            };
            format!("_acc.push([{elem}, {v}]);")
        } else {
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

/// Builds the labelled search that leaves `vars` bound to values satisfying `pred`, or `None` when a
/// domain is unbounded.
fn js_such_that_search(
    g: &mut JsGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<Option<String>, String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = g.ctx.fresh_tmp("_st");
    let loops = emit_js_domain_loops(g, vars, conjs, true, &mut |_g, rem| {
        Ok(wrap_js_break(rem, &lbl))
    })?;
    Ok(loops.map(|loops| format!("{lbl}: {{ {loops} }}")))
}

fn wrap_js_break(rem: &[String], lbl: &str) -> String {
    if rem.is_empty() {
        format!("break {lbl};")
    } else {
        format!("if ({}) break {lbl};", rem.join(" && "))
    }
}

fn emit_js_such_that_multi(
    g: &mut JsGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let Some(search) = js_such_that_search(g, vars, pred)? else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in JS codegen"
                .to_owned(),
        );
    };
    g.ctx.line(&search);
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
    let binder_info = js_binder_info(g, binders);
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    let unbounded = || "unbounded `forall` statement is not supported in JS codegen".to_owned();
    // A single field or array-element assignment collects every update before applying any.
    if let Some((lhs, rhs)) = unwrap_single_assign(body)
        && let [target] = lhs
        && let [TypedAssignRhs::Expr(value)] = rhs
        && let TypedAssignLhs::Field { receiver, .. } | TypedAssignLhs::Index { receiver, .. } =
            target
    {
        let indices = match target {
            TypedAssignLhs::Index { indices, .. } => Some(indices),
            _ => None,
        };
        let fa = g.ctx.fresh_tmp("_fa");
        let Some(loops) = emit_js_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
            let mut items = vec![js_expr(g, receiver)?];
            if let Some(indices) = indices {
                if indices.is_empty() {
                    items.push("0".to_owned());
                }
                for i in indices {
                    items.push(format!("Number({})", js_expr(g, i)?));
                }
            }
            items.push(js_expr(g, value)?);
            let push = format!("{fa}.push([{}]);", items.join(", "));
            Ok(wrap_js_rem_guard(rem, &push))
        })?
        else {
            return Err(unbounded());
        };
        // Each update is `[receiver, ...indices, value]`.
        let (place, value_slot) = if let TypedAssignLhs::Field { field, .. } = target {
            (format!("_u[0].{}", sanitize_ident(field, JS_RESERVED)), 1)
        } else {
            let n = indices.map_or(0, Vec::len).max(1);
            let mut place = "_u[0]".to_owned();
            for k in 1..=n {
                let _ = write!(place, "[_u[{k}]]");
            }
            (place, n + 1)
        };
        g.ctx.line(&format!("const {fa} = [];"));
        g.ctx.line(&loops);
        g.ctx.line(&format!(
            "for (const _u of {fa}) {{ {place} = _u[{value_slot}]; }}"
        ));
        return Ok(());
    }
    let Some(loops) = emit_js_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
        let (body_s, ()) = with_scratch_writer(g, |g| emit_stmt_seq(g, body, all_returns, false))?;
        Ok(wrap_js_rem_guard(rem, body_s.trim()))
    })?
    else {
        return Err(unbounded());
    };
    g.ctx.line(&loops);
    Ok(())
}
