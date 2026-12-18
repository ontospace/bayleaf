use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::DafnyOptions;

use crate::prune::PrunedDecls;
use crate::wp::VcPlan;

const BASE_Z3_OPTIONS: &str = "\
(set-option :print-success false)
(set-info :smt-lib-version 2.6)
(set-option :produce-models true)
(set-option :auto_config false)
(set-option :type_check true)
(set-option :smt.qi.eager_threshold 44)
(set-option :smt.delay_units true)
(set-option :model_evaluator.completion true)
(set-option :model.completion true)
(set-option :model.compact false)
(set-option :smt.case_split 3)
(set-option :smt.mbqi false)
(set-option :model.v2 true)
(set-option :pp.bv_literals false)
(set-option :smt.arith.solver 2)
";

const CORE_SORTS: [&str; 11] = [
    "DafnyBox",
    "DafnyTy",
    "DafnyLayer",
    "DafnyChar",
    "DafnySeq",
    "DafnyMap",
    "DafnyIMap",
    "DafnyDt",
    "DafnyHandle",
    "DafnyRef",
    "DafnyField",
];

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn emit_smt2(plan: &VcPlan, pruned: &PrunedDecls<'_>, opts: &DafnyOptions) -> String {
    let mut out = String::with_capacity(8192);
    out.push_str(BASE_Z3_OPTIONS);
    if opts.disable_nonlinear_arithmetic {
        out.push_str("(set-option :smt.arith.nl false)\n");
    }

    if let Some(secs) = plan.time_limit.or(opts.verification_time_limit) {
        let ms = secs.saturating_mul(1000);
        let _ = writeln!(out, "(set-option :timeout {ms})");
    }
    if let Some(rlimit) = plan.resource_limit.or(opts.resource_limit) {
        let _ = writeln!(out, "(set-option :rlimit {rlimit})");
    }
    if let Some(seed) = opts.random_seed {
        let _ = writeln!(out, "(set-option :smt.random_seed {seed})");
    }
    for bopt in &opts.boogie_options {
        if let Some(kv) = bopt
            .strip_prefix("/proverOpt:O:")
            .or_else(|| bopt.strip_prefix("-proverOpt:O:"))
        {
            if let Some((k, v)) = kv.split_once('=') {
                let _ = writeln!(out, "(set-option :{k} {v})");
            } else {
                let _ = writeln!(out, "(set-option :{kv} true)");
            }
        } else if let Some(secs_s) = bopt
            .strip_prefix("/timeLimit:")
            .or_else(|| bopt.strip_prefix("-timeLimit:"))
            && let Ok(secs) = secs_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :timeout {})", secs.saturating_mul(1000));
        } else if let Some(rl_s) = bopt
            .strip_prefix("/rlimit:")
            .or_else(|| bopt.strip_prefix("-rlimit:"))
            && let Ok(rl) = rl_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :rlimit {rl})");
        } else if let Some(seed_s) = bopt
            .strip_prefix("/randomSeed:")
            .or_else(|| bopt.strip_prefix("-randomSeed:"))
            && let Ok(seed) = seed_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :smt.random_seed {seed})");
        }
    }
    for raw_sopt in &opts.solver_options {
        let trimmed = raw_sopt.trim().trim_matches(|c| c == '"' || c == '\'');
        let sopt = trimmed.strip_prefix("O:").unwrap_or(trimmed);
        if sopt.is_empty()
            || sopt.starts_with("PROVER_PATH=")
            || sopt.contains('%')
            || sopt.contains('\'')
            || sopt.chars().any(char::is_whitespace)
        {
            continue;
        }
        if let Some((k, v)) = sopt.split_once('=') {
            let _ = writeln!(out, "(set-option :{k} {v})");
        } else {
            let _ = writeln!(out, "(set-option :{sopt} true)");
        }
    }
    if plan_uses_int_to_bv(plan) {
        out.push_str("(set-option :smt.arith.solver 2)\n");
    }
    out.push('\n');

    // Emit core sorts + any reachable custom sorts.
    let mut declared_sorts = HashSet::new();
    for s in CORE_SORTS {
        declared_sorts.insert(s.to_owned());
        let _ = writeln!(out, "(declare-sort {s} 0)");
    }
    for decl in &pruned.decls {
        if let BoogieDecl::Sort(name) = decl
            && !matches!(
                name.as_str(),
                "Box"
                    | "Ty"
                    | "LayerType"
                    | "char"
                    | "Seq"
                    | "Map"
                    | "IMap"
                    | "DatatypeType"
                    | "HandleType"
                    | "ref"
                    | "Field"
            )
            && !declared_sorts.contains(name)
        {
            declared_sorts.insert(name.clone());
            let _ = writeln!(out, "(declare-sort {} 0)", smt_sym(name));
        }
    }

    // 1. Declare uninterpreted Consts
    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for decl in &pruned.decls {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = decl
        {
            let sym = smt_sym(name);
            let sname = smt_sort(sort);
            let _ = writeln!(out, "(declare-const {sym} {sname})");
            if *unique {
                distinct_by_sort.entry(sname).or_default().push(sym);
            }
        }
    }
    for syms in distinct_by_sort.values() {
        if syms.len() >= 2 {
            let _ = writeln!(out, "(assert (distinct {}))", syms.join(" "));
        }
    }

    // 2. Declare uninterpreted Functions (before defined functions so order never breaks).
    for decl in &pruned.decls {
        if let BoogieDecl::Function {
            name,
            params,
            ret,
            body: None,
            ..
        } = decl
        {
            if name == "Real#FromInt" {
                out.push_str("(define-fun |Real#FromInt| ((x Int)) Real (to_real x))\n");
                continue;
            }
            if name == "Real#Floor" {
                out.push_str("(define-fun |Real#Floor| ((r Real)) Int (to_int r))\n");
                continue;
            }
            let sym = smt_sym(name);
            let param_s: Vec<String> = params.iter().map(|(_, s)| smt_sort(s)).collect();
            let _ = writeln!(
                out,
                "(declare-fun {sym} ({}) {})",
                param_s.join(" "),
                smt_sort(ret)
            );
        }
    }

    // 3. Emit defined Functions (define-fun).
    for decl in &pruned.decls {
        if let BoogieDecl::Function {
            name,
            params,
            ret,
            body: Some(b),
            ..
        } = decl
        {
            let sym = smt_sym(name);
            let param_s: Vec<String> = params
                .iter()
                .map(|(n, s)| format!("({} {})", smt_sym(n), smt_sort(s)))
                .collect();
            let _ = writeln!(
                out,
                "(define-fun {sym} ({}) {} {})",
                param_s.join(" "),
                smt_sort(ret),
                smt_expr(b)
            );
        }
    }

    // 4. Emit Axioms.
    for decl in &pruned.decls {
        if let BoogieDecl::Axiom { expr, .. } = decl {
            let _ = writeln!(out, "(assert {})", smt_expr(expr));
        }
    }

    // 5. Declare DSA variables & VC reachability booleans.
    for (vname, vsort) in &plan.dsa_vars {
        let _ = writeln!(
            out,
            "(declare-const {} {})",
            smt_sym(vname),
            smt_sort(vsort)
        );
    }
    for (bname, _) in &plan.bool_defs {
        let _ = writeln!(out, "(declare-const {} Bool)", smt_sym(bname));
    }
    for (bname, bdef) in &plan.bool_defs {
        let _ = writeln!(out, "(assert (= {} {}))", smt_sym(bname), smt_expr(bdef));
    }

    let _ = writeln!(out, "(assert {})", smt_expr(&plan.goal_formula));
    out.push_str("(check-sat)\n");
    out
}

#[must_use]
pub fn smt_sym(raw: &str) -> String {
    let bare_ok = !raw.is_empty()
        && !raw.bytes().next().is_some_and(|b| b.is_ascii_digit())
        && raw
            .bytes()
            .all(|b| matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_'))
        && !is_smt2_reserved(raw);
    if bare_ok {
        raw.to_owned()
    } else {
        let mut clean = String::with_capacity(raw.len() + 4);
        clean.push('|');
        for ch in raw.chars() {
            match ch {
                '$' => clean.push_str("$$"),
                '|' => clean.push_str("$7c"),
                '\\' => clean.push_str("$5c"),
                _ => clean.push(ch),
            }
        }
        clean.push('|');
        clean
    }
}

fn is_smt2_reserved(s: &str) -> bool {
    matches!(
        s,
        "_" | "!"
            | "par"
            | "match"
            | "true"
            | "false"
            | "not"
            | "and"
            | "or"
            | "xor"
            | "ite"
            | "let"
            | "forall"
            | "exists"
            | "as"
            | "div"
            | "mod"
            | "abs"
            | "distinct"
            | "Bool"
            | "Int"
            | "Real"
            | "Array"
            | "BitVec"
            | "to_real"
            | "to_int"
            | "is_int"
            | "select"
            | "store"
            | "const"
            | "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvudiv"
            | "bvurem"
            | "bvand"
            | "bvor"
            | "bvxor"
            | "bvshl"
            | "bvlshr"
            | "bvult"
            | "bvule"
            | "bvugt"
            | "bvuge"
            | "bvnot"
            | "bvneg"
            | "bv2nat"
            | "int2bv"
            | "extract"
            | "zero_extend"
            | "sign_extend"
            | "assert"
            | "check-sat"
            | "declare-fun"
            | "declare-const"
            | "declare-sort"
            | "define-fun"
            | "set-option"
            | "set-info"
            | "set-logic"
            | "push"
            | "pop"
            | "reset"
            | "exit"
            | "echo"
            | "get-value"
            | "get-model"
            | "get-info"
            | "get-assignment"
            | "get-assertions"
            | "get-proof"
            | "get-unsat-core"
    )
}

fn smt_sort(sort: &BoogieSort) -> String {
    match sort {
        BoogieSort::Bool => "Bool".to_owned(),
        BoogieSort::Int => "Int".to_owned(),
        BoogieSort::Char => "DafnyChar".to_owned(),
        BoogieSort::Real => "Real".to_owned(),
        BoogieSort::BitVec(w) => format!("(_ BitVec {w})"),
        BoogieSort::Box => "DafnyBox".to_owned(),
        BoogieSort::LayerType => "DafnyLayer".to_owned(),
        BoogieSort::Seq => "DafnySeq".to_owned(),
        BoogieSort::Set => "(Array DafnyBox Bool)".to_owned(),
        BoogieSort::MultiSet => "(Array DafnyBox Int)".to_owned(),
        BoogieSort::Map => "DafnyMap".to_owned(),
        BoogieSort::Datatype => "DafnyDt".to_owned(),
        BoogieSort::Handle => "DafnyHandle".to_owned(),
        BoogieSort::Ref => "DafnyRef".to_owned(),
        BoogieSort::Field => "DafnyField".to_owned(),
        BoogieSort::Heap => "(Array DafnyRef (Array DafnyField DafnyBox))".to_owned(),
        BoogieSort::Named(s) => {
            if s == "(Array Box Box)" {
                "(Array DafnyBox DafnyBox)".to_owned()
            } else if s.starts_with('(') {
                s.clone()
            } else {
                smt_sym(s)
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn smt_expr(expr: &BoogieExpr) -> String {
    match expr {
        BoogieExpr::BoolLit(b) => b.to_string(),
        BoogieExpr::IntLit(s) | BoogieExpr::RealLit(s) => s.clone(),
        BoogieExpr::BvLit(val, w) => format!("(_ bv{val} {w})"),
        BoogieExpr::BvZeroExtend(k, inner) => format!("((_ zero_extend {k}) {})", smt_expr(inner)),
        BoogieExpr::BvExtract(hi, lo, inner) => {
            format!("((_ extract {hi} {lo}) {})", smt_expr(inner))
        }
        BoogieExpr::BvToInt(inner) => format!("(bv2nat {})", smt_expr(inner)),
        BoogieExpr::IntToBv(w, inner) => format!("((_ int2bv {w}) {})", smt_expr(inner)),
        BoogieExpr::Var(name) => smt_sym(name),
        BoogieExpr::App(name, args) => {
            if args.is_empty() {
                smt_sym(name)
            } else {
                let rendered: Vec<String> = args.iter().map(smt_expr).collect();
                format!("({} {})", smt_sym(name), rendered.join(" "))
            }
        }
        BoogieExpr::Unary(op, inner) => match op {
            BUnOp::Not => format!("(not {})", smt_expr(inner)),
            BUnOp::Neg => format!("(- {})", smt_expr(inner)),
            BUnOp::BvNot => format!("(bvnot {})", smt_expr(inner)),
            BUnOp::BvNeg => format!("(bvneg {})", smt_expr(inner)),
        },
        BoogieExpr::Binary(op, l, r) => {
            let sym = match op {
                BBinOp::Equiv | BBinOp::Eq => "=",
                BBinOp::Implies => "=>",
                BBinOp::And => "and",
                BBinOp::Or => "or",
                BBinOp::Neq => {
                    return format!("(distinct {} {})", smt_expr(l), smt_expr(r));
                }
                BBinOp::Lt => "<",
                BBinOp::Le => "<=",
                BBinOp::Gt => ">",
                BBinOp::Ge => ">=",
                BBinOp::Add => "+",
                BBinOp::Sub => "-",
                BBinOp::Mul => "*",
                BBinOp::Div => "div",
                BBinOp::RealDiv => "/",
                BBinOp::Mod => "mod",
                BBinOp::BvAdd => "bvadd",
                BBinOp::BvSub => "bvsub",
                BBinOp::BvMul => "bvmul",
                BBinOp::BvUDiv => "bvudiv",
                BBinOp::BvURem => "bvurem",
                BBinOp::BvAnd => "bvand",
                BBinOp::BvOr => "bvor",
                BBinOp::BvXor => "bvxor",
                BBinOp::BvShl => "bvshl",
                BBinOp::BvLShr => "bvlshr",
                BBinOp::BvULt => "bvult",
                BBinOp::BvULe => "bvule",
                BBinOp::BvUGt => "bvugt",
                BBinOp::BvUGe => "bvuge",
            };
            format!("({sym} {} {})", smt_expr(l), smt_expr(r))
        }
        BoogieExpr::Ite(c, t, e) => {
            format!("(ite {} {} {})", smt_expr(c), smt_expr(t), smt_expr(e))
        }
        BoogieExpr::Select(arr, idx) => format!("(select {} {})", smt_expr(arr), smt_expr(idx)),
        BoogieExpr::Store(arr, idx, val) => {
            format!(
                "(store {} {} {})",
                smt_expr(arr),
                smt_expr(idx),
                smt_expr(val)
            )
        }
        BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
            format!(
                "((as const (Array {} {})) {})",
                smt_sort(idx_sort),
                smt_sort(val_sort),
                smt_expr(val)
            )
        }
        BoogieExpr::Let(binds, body) => {
            let bs: Vec<String> = binds
                .iter()
                .map(|(n, v)| format!("({} {})", smt_sym(n), smt_expr(v)))
                .collect();
            format!("(let ({}) {})", bs.join(" "), smt_expr(body))
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            let body_s = smt_expr(body);
            if vars.is_empty() {
                return body_s;
            }
            let q = if *is_forall { "forall" } else { "exists" };
            let bs: Vec<String> = vars
                .iter()
                .map(|(n, s)| format!("({} {})", smt_sym(n), smt_sort(s)))
                .collect();
            let valid_triggers: Vec<Vec<String>> = triggers
                .iter()
                .filter_map(|tg| {
                    let terms: Vec<String> = tg
                        .iter()
                        .filter(|t| is_valid_smt_pattern(t))
                        .map(smt_expr)
                        .collect();
                    if terms.len() == tg.len() && !terms.is_empty() {
                        Some(terms)
                    } else {
                        None
                    }
                })
                .collect();
            let mut inner = body_s;
            if !valid_triggers.is_empty() || weight.is_some() {
                let mut ann = format!("(! {inner}");
                if let Some(w) = weight {
                    let _ = write!(ann, " :weight {w}");
                }
                for tg in valid_triggers {
                    let _ = write!(ann, " :pattern ({})", tg.join(" "));
                }
                ann.push(')');
                inner = ann;
            }
            format!("({q} ({}) {inner})", bs.join(" "))
        }
    }
}

fn is_valid_smt_pattern(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::App(_, args) => {
            !args.is_empty() && !args.iter().any(has_forbidden_pattern_node)
        }
        BoogieExpr::Select(a, i) => {
            !has_forbidden_pattern_node(a) && !has_forbidden_pattern_node(i)
        }
        _ => false,
    }
}

fn has_forbidden_pattern_node(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Quant { .. } | BoogieExpr::Let(_, _) | BoogieExpr::Ite(_, _, _) => true,
        BoogieExpr::Unary(op, e) => matches!(op, BUnOp::Not) || has_forbidden_pattern_node(e),
        BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => has_forbidden_pattern_node(e),
        BoogieExpr::Binary(op, l, r) => {
            matches!(
                op,
                BBinOp::And
                    | BBinOp::Or
                    | BBinOp::Implies
                    | BBinOp::Equiv
                    | BBinOp::Eq
                    | BBinOp::Neq
                    | BBinOp::Lt
                    | BBinOp::Le
                    | BBinOp::Gt
                    | BBinOp::Ge
                    | BBinOp::BvULt
                    | BBinOp::BvULe
                    | BBinOp::BvUGt
                    | BBinOp::BvUGe
            ) || has_forbidden_pattern_node(l)
                || has_forbidden_pattern_node(r)
        }
        BoogieExpr::App(_, args) => args.iter().any(has_forbidden_pattern_node),
        BoogieExpr::Select(a, i) => has_forbidden_pattern_node(a) || has_forbidden_pattern_node(i),
        BoogieExpr::Store(a, i, v) => {
            has_forbidden_pattern_node(a)
                || has_forbidden_pattern_node(i)
                || has_forbidden_pattern_node(v)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
    }
}

fn plan_uses_int_to_bv(plan: &VcPlan) -> bool {
    expr_uses_int_to_bv(&plan.goal_formula)
        || plan
            .bool_defs
            .iter()
            .any(|(_, def)| expr_uses_int_to_bv(def))
}

fn expr_uses_int_to_bv(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::IntToBv(_, _) => true,
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::ConstArray(_, _, e) => expr_uses_int_to_bv(e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            expr_uses_int_to_bv(l) || expr_uses_int_to_bv(r)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_uses_int_to_bv(c) || expr_uses_int_to_bv(t) || expr_uses_int_to_bv(e)
        }
        BoogieExpr::App(_, args) => args.iter().any(expr_uses_int_to_bv),
        BoogieExpr::Let(binds, body) => {
            binds.iter().any(|(_, v)| expr_uses_int_to_bv(v)) || expr_uses_int_to_bv(body)
        }
        BoogieExpr::Quant { triggers, body, .. } => {
            expr_uses_int_to_bv(body) || triggers.iter().flatten().any(expr_uses_int_to_bv)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
    }
}
