use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, NewtypeHir, TraitHir,
    TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, ForDir, MethodKind, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, GO_RESERVED, LoopFrame, NamingConfig, chain_lefts,
    compute_abstract_bodyless_callers, decimal_digits, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, is_stable_expr, merge_or_bindings,
};
use crate::dast::{
    CompiledProgram, PrintForm, arrow_depth, binder_type_constraints, collect_class_traits,
    collect_free_locals, collect_ghost_locals, collect_inherited_consts, collect_transitive_traits,
    compiled_tuple_indices, dt_ctor_display_name, enclosing_takes_tp_args, escape_string_lit,
    expr_has_tail_fn_call, func_is_callable, grounding_ctor, infer_enclosing_type_args,
    is_compiled_noop, is_erasable_wrapper_dt, is_ghost_lhs, is_instance_ref_const,
    order_emitted_top_consts, owner_type_params, print_form, stmts_have_tail_self_call,
    tail_fn_assign_call,
};
use crate::go_domain::{
    emit_go_forall, emit_go_such_that_stmt, go_comprehension, go_let_such_that, go_quantifier,
};
use crate::go_runtime::{
    GO_FP_PRELUDE, GO_PRELUDE, clean_go_int_lit, go_arrow_display_name, go_field_ident, go_ident,
    go_string_lit,
};
use crate::native_ints;
use crate::test_main::{TestSyntax, TestTarget, emit_tests};

const GO_CFG: NamingConfig = NamingConfig {
    reserved: GO_RESERVED,
    main_name: "DafnyMain",
    indent_unit: "\t",
    fn_prefix: "DafnyFn_",
    method_prefix: "DafnyMethod_",
    const_prefix: "DafnyConst_",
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

pub(crate) struct GoGen<'a> {
    pub(crate) ctx: CodegenCtx<'a>,
    ghost_locals: HashSet<LocalId>,
    abstract_dead: HashSet<DefId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    iter_yields: Vec<String>,
    pub(crate) unicode_char: bool,
}

fn go_method_name(g: &GoGen<'_>, mid: DefId) -> String {
    let raw = g.ctx.method_name(mid);
    if let Some(m) = g.ctx.cp.methods.get(&mid).copied()
        && let Some(oid) = m.enclosing_datatype
        && (m.is_static || g.ctx.cp.newtypes.contains_key(&oid))
    {
        return format!("S_{}_{raw}", g.ctx.ty_name(oid));
    }
    raw
}

fn go_fn_name(g: &GoGen<'_>, fid: DefId) -> String {
    let raw = g.ctx.fn_name(fid);
    if let Some(f) = g.ctx.cp.functions.get(&fid).copied()
        && let Some(oid) = f.enclosing_datatype
        && (f.is_static || g.ctx.cp.newtypes.contains_key(&oid))
    {
        return format!("S_{}_{raw}", g.ctx.ty_name(oid));
    }
    raw
}

fn contains_ident_token(src: &str, ident: &str) -> bool {
    let mut rest = src;
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    while let Some(pos) = rest.find(ident) {
        let prefix = rest.get(..pos).unwrap_or("");
        let after_slice = rest.get(pos + ident.len()..).unwrap_or("");
        let ok_before = prefix
            .chars()
            .next_back()
            .is_none_or(|c| !is_word(c) && c != '.');
        let ok_after = after_slice.chars().next().is_none_or(|c| !is_word(c));
        if ok_before && ok_after {
            return true;
        }
        rest = after_slice;
    }
    false
}

fn collect_go_captures(
    g: &GoGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    code: &str,
) -> Vec<String> {
    let mut caps = Vec::new();
    for (id, raw_name) in collect_free_locals(node, bound) {
        if g.ghost_locals.contains(&id) {
            continue;
        }
        let lname = g.ctx.lookup_local(id, &raw_name);
        if !caps.contains(&lname) {
            caps.push(lname);
        }
    }
    push_this_capture(g, code, &mut caps);
    caps
}

fn collect_go_captures_all_locals(g: &GoGen<'_>, code: &str) -> Vec<String> {
    let mut caps: Vec<String> = Vec::new();
    for (&id, lname) in &g.ctx.locals {
        if g.ghost_locals.contains(&id) {
            continue;
        }
        if contains_ident_token(code, lname) && !caps.contains(lname) {
            caps.push(lname.clone());
        }
    }
    push_this_capture(g, code, &mut caps);
    caps.sort();
    caps
}

fn push_this_capture(g: &GoGen<'_>, code: &str, caps: &mut Vec<String>) {
    if let Some(this) = &g.this_override
        && contains_ident_token(code, this)
        && !caps.contains(this)
    {
        caps.push(this.clone());
    }
}

fn wrap_go_with_caps(caps: &[String], body_s: &str, as_expr: bool) -> String {
    if caps.is_empty() {
        return if as_expr {
            body_s.to_owned()
        } else {
            format!("func() any {{ {body_s} }}()")
        };
    }
    let c_params: Vec<String> = caps.iter().map(|c| format!("{c} any")).collect();
    let c_args = caps.join(", ");
    if as_expr {
        format!(
            "func({}) any {{ return {body_s} }}({c_args})",
            c_params.join(", ")
        )
    } else {
        format!("func({}) any {{ {body_s} }}({c_args})", c_params.join(", "))
    }
}

pub(crate) fn wrap_go_iife_captures(
    g: &GoGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    body_s: &str,
) -> String {
    let caps = collect_go_captures(g, node, bound, body_s);
    wrap_go_with_caps(&caps, body_s, false)
}

fn wrap_go_free_captures(
    g: &GoGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    inner_expr: &str,
) -> String {
    let caps = collect_go_captures(g, node, bound, inner_expr);
    wrap_go_with_caps(&caps, inner_expr, true)
}

fn wrap_go_iife_by_scan(g: &GoGen<'_>, body_s: &str) -> String {
    let caps = collect_go_captures_all_locals(g, body_s);
    wrap_go_with_caps(&caps, body_s, false)
}

fn go_this(g: &GoGen<'_>) -> String {
    g.this_override
        .as_deref()
        .unwrap_or("_dafny_this")
        .to_owned()
}

fn go_receiver_or_this(g: &mut GoGen<'_>, receiver: Option<&TypedExpr>) -> Result<String, String> {
    Ok(match receiver {
        Some(r) => go_expr(g, r)?,
        None => go_this(g),
    })
}

/// Go type that the receiver of a member of `owner` is asserted to.
fn go_owner_type(g: &GoGen<'_>, owner: Option<DefId>) -> String {
    owner.map_or_else(
        || "any".to_owned(),
        |eid| {
            if g.ctx.cp.traits.contains_key(&eid) {
                format!("I_{}", g.ctx.ty_name(eid))
            } else if g.ctx.cp.datatypes.contains_key(&eid) {
                format!("DT_{}", g.ctx.ty_name(eid))
            } else {
                format!("*{}", g.ctx.ty_name(eid))
            }
        },
    )
}

/// Owner type used to assign through a field, and whether it needs the trait setter.
pub(crate) fn go_field_owner(g: &GoGen<'_>, receiver_ty: &Ty) -> (String, bool) {
    match g.ctx.cp.unwrap_ty(receiver_ty) {
        Ty::Class { id, .. } => (format!("*{}", g.ctx.ty_name(*id)), false),
        Ty::Trait { id, .. } => (format!("I_{}", g.ctx.ty_name(*id)), true),
        _ => ("any".to_owned(), false),
    }
}

fn is_string_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(
        cp.unwrap_ty(ty),
        Ty::Seq(inner) if matches!(cp.unwrap_ty(inner), Ty::Char)
    )
}

fn go_arrow_disp(g: &GoGen<'_>, ty: &Ty) -> String {
    match g.ctx.cp.unwrap_ty(ty) {
        Ty::Arrow { params, ret, .. } => {
            escape_string_lit(&go_arrow_display_name(g.ctx.cp, params, ret), false)
        }
        _ => "func() any".to_owned(),
    }
}

pub(crate) fn go_exprs<'e>(
    g: &mut GoGen<'_>,
    exprs: impl IntoIterator<Item = &'e TypedExpr>,
) -> Result<Vec<String>, String> {
    exprs.into_iter().map(|e| go_expr(g, e)).collect()
}

/// Declare a Go local and mark it used so the Go compiler accepts it.
fn go_declare(g: &mut GoGen<'_>, name: &str, val: &str) {
    g.ctx.line(&format!("var {name} any = {val}; _ = {name}"));
}

fn go_declare_default(g: &mut GoGen<'_>, v: &VarDeclHir) -> Result<String, String> {
    let name = g.ctx.local_name(v);
    let def = go_default(g, &v.ty)?;
    go_declare(g, &name, &def);
    Ok(name)
}

/// Run `f` against a fresh writer and return what it emitted.
pub(crate) fn go_capture<'a>(
    g: &mut GoGen<'a>,
    f: impl FnOnce(&mut GoGen<'a>) -> Result<(), String>,
) -> Result<String, String> {
    let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("\t", 128));
    let res = f(g);
    let w = std::mem::replace(&mut g.ctx.writer, saved);
    res?;
    Ok(w.finish())
}

/// Parameter declarations for the auto-initialised type parameters in `tps`.
fn td_param_decls(tps: &[TypeParamHir]) -> impl Iterator<Item = String> + '_ {
    tps.iter()
        .filter(|tp| tp.is_auto_init)
        .map(|tp| format!("_td_{} any", tp.id))
}

/// Like `td_param_decls`, also making each `_td_N` the default of its type parameter.
fn bind_td_params(g: &mut GoGen<'_>, tps: &[TypeParamHir]) -> Vec<String> {
    for tp in tps.iter().filter(|tp| tp.is_auto_init) {
        g.type_param_defaults
            .insert(tp.id, format!("_td_{}", tp.id));
    }
    td_param_decls(tps).collect()
}

/// Type parameters of the enclosing type that a member takes descriptors for.
fn owner_td_params<'a>(
    cp: &'a CompiledProgram<'a>,
    enclosing: Option<DefId>,
    is_static: bool,
) -> &'a [TypeParamHir] {
    enclosing
        .filter(|&oid| enclosing_takes_tp_args(cp, oid, is_static))
        .map_or(&[][..], |oid| owner_type_params(cp, oid))
}

fn identity_type_args(tps: &[TypeParamHir]) -> Vec<Ty> {
    tps.iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect()
}

/// Emit a complete self-contained Go file targeting Go 1.21+.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_go(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = GoGen {
        ctx: CodegenCtx::new(cp, GO_CFG),
        ghost_locals: HashSet::new(),
        abstract_dead: compute_abstract_bodyless_callers(cp),
        type_param_defaults: HashMap::new(),
        this_override: None,
        tail_target: None,
        iter_yields: Vec::new(),
        unicode_char: opts.unicode_char,
    };
    g.ctx.line("package main");
    g.ctx.blank();
    g.ctx.line("import (");
    g.ctx.indent();
    for pkg in ["fmt", "math/big", "os", "strings", "unicode/utf16"] {
        g.ctx.line(&format!("\"{pkg}\""));
    }
    g.ctx.dedent();
    g.ctx.line(")");
    g.ctx.writer.push_str(GO_PRELUDE);
    g.ctx.blank();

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
    emit_top_consts(&mut g, opts)?;
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none()
            && g.ctx.is_fn_emitted(f)
            && !g.abstract_dead.contains(&f.id)
        {
            emit_function_ex(&mut g, f, None, false, None)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none()
            && g.ctx.is_method_emitted(m)
            && !g.abstract_dead.contains(&m.id)
        {
            emit_method_ex(&mut g, m, None, false, None)?;
        }
    }

    emit_go_main(&mut g, opts)?;
    let mut out = g.ctx.writer.finish();
    // Only emit GO_FP_PRELUDE and import "math" when generated user code uses FP helpers
    // (Go rejects unused imports).
    let needs_fp = out
        .find(GO_PRELUDE)
        .and_then(|pos| out.get(pos + GO_PRELUDE.len()..))
        .is_some_and(|user| {
            [
                "math.",
                "DafnyF32(",
                "DafnyF64(",
                "DafnyRealFromF64(",
                "DafnyRealToF",
                "DafnyIntToF",
                "DafnyFpToInt(",
            ]
            .iter()
            .any(|needle| user.contains(needle))
        });
    if needs_fp && let Some(pos) = out.find(GO_PRELUDE) {
        out.insert_str(pos + GO_PRELUDE.len(), GO_FP_PRELUDE);
        out = out.replacen("\"fmt\"\n", "\"fmt\"\n\t\"math\"\n", 1);
    }
    Ok(out)
}

fn emit_top_consts(g: &mut GoGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    let ordered: Vec<&ConstHir> = order_emitted_top_consts(g.ctx.cp, &g.ctx.reachable)
        .into_iter()
        .filter(|c| {
            !(c.is_static
                && c.enclosing_type
                    .is_some_and(|oid| enclosing_takes_tp_args(g.ctx.cp, oid, true)))
        })
        .collect();
    for c in &ordered {
        let name = g.ctx.const_name(c.id);
        g.ctx.line(&format!("var {name} any"));
    }
    g.ctx.line("func init() {");
    g.ctx.indent();
    g.ctx.line(&format!(
        "_optimizeWrappers = {}",
        opts.optimize_erasable_datatype_wrappers
    ));
    g.ctx.line(&format!("_unicodeChar = {}", opts.unicode_char));
    for c in &ordered {
        let name = g.ctx.const_name(c.id);
        let val = go_const_value(g, c)?;
        g.ctx.line(&format!("{name} = {val}"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn go_const_value(g: &mut GoGen<'_>, c: &ConstHir) -> Result<String, String> {
    match &c.init {
        Some(e) => go_expr(g, e),
        None => go_default(g, &c.ty),
    }
}

/// Emit the `S_{owner}_const_{name}` accessors for the static consts of a generic type.
fn emit_static_consts(
    g: &mut GoGen<'_>,
    owner: DefId,
    owner_name: &str,
    tps: &[TypeParamHir],
) -> Result<(), String> {
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let td_s = bind_td_params(g, tps).join(", ");
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && c.is_static && c.enclosing_type == Some(owner) {
            let fname = go_ident(&c.name);
            let val = go_const_value(g, c)?;
            g.ctx.line(&format!(
                "func S_{owner_name}_const_{fname}({td_s}) any {{ return {val} }}"
            ));
        }
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

impl<'a> TestTarget<'a> for GoGen<'a> {
    const SYNTAX: TestSyntax = TestSyntax {
        begin: r"_success := true",
        try_open: r"DafnyTry(func() {",
        catch: &[
            r"}, func(_msg string) {",
            r#"    fmt.Print("FAILED\n\t" + _msg + "\n")"#,
            r"    _success = false",
            r"})",
        ],
        if_open: (r"if DafnyBool(", r") {"),
        if_else: r"} else {",
        if_close: r"}",
        fail: r"_success = false",
        finish: (r#"if !_success { panic(DafnyHalt(""#, r#"")) }"#),
    };

    fn ctx(&mut self) -> &mut CodegenCtx<'a> {
        &mut self.ctx
    }

    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String> {
        emit_stmt_seq(self, stmts, &[], false)
    }

    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String> {
        go_expr(self, e)
    }
}

fn emit_go_main(g: &mut GoGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    g.ctx.line("func main() {");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("defer DafnyCatchHalt()");
        emit_tests(g)?;
    } else if let Some(main_m) = g.ctx.cp.main_method {
        g.ctx.line("defer DafnyCatchHalt()");
        let mname = go_method_name(g, main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "DafnyMainArgs()"
        } else {
            ""
        };
        if let Some(cid) = main_m.enclosing_datatype
            && !main_m.is_static
        {
            let cname = g.ctx.ty_name(cid);
            g.ctx.line(&format!("New_{cname}().{mname}({arg})"));
        } else {
            g.ctx.line(&format!("{mname}({arg})"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_datatype(g: &mut GoGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(g.ctx.cp, dt);
    let traits = collect_transitive_traits(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params));
    let mut rt_entries = vec![format!("\"{}\": true", escape_string_lit(&dt_name, false))];
    for (tr, _) in &traits {
        let tn = g.ctx.ty_name(tr.id);
        rt_entries.push(format!("\"{}\": true", escape_string_lit(&tn, false)));
    }
    let rt_var = format!("_rt_{dt_name}");
    g.ctx.line(&format!(
        "var {rt_var} = map[string]bool{{ {} }}",
        rt_entries.join(", ")
    ));

    let mut all_fields = BTreeSet::new();
    for ctor in &dt.ctors {
        for p in &ctor.params {
            if !p.is_ghost {
                all_fields.insert(go_ident(&p.name));
            }
        }
    }

    g.ctx.line(&format!("type DT_{dt_name} interface {{"));
    g.ctx.indent();
    g.ctx.line("DafnyDt");
    for fname in &all_fields {
        g.ctx.line(&format!("_get_{fname}() any"));
    }
    emit_datatype_interface_members(g, dt, &traits);
    g.ctx.dedent();
    g.ctx.line("}");

    if enclosing_takes_tp_args(g.ctx.cp, dt.id, true) {
        emit_static_consts(g, dt.id, &dt_name, &dt.type_params)?;
    }
    emit_datatype_static_members(g, dt)?;
    for ctor in &dt.ctors {
        emit_datatype_ctor(g, dt, &dt_name, ctor, &rt_var, unwrapped, &all_fields)?;
    }
    Ok(())
}

fn emit_datatype_interface_members(
    g: &mut GoGen<'_>,
    dt: &DatatypeHir,
    traits: &[(&TraitHir, Vec<Ty>)],
) {
    let mut seen_consts = HashSet::new();
    let ps = td_param_decls(owner_td_params(g.ctx.cp, Some(dt.id), false))
        .collect::<Vec<_>>()
        .join(", ");
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost
            && !c.is_static
            && c.enclosing_type == Some(dt.id)
            && is_instance_ref_const(g.ctx.cp, c.id).is_some()
        {
            let fname = go_ident(&c.name);
            if seen_consts.insert(fname.clone()) {
                g.ctx.line(&format!("_get_{fname}({ps}) any"));
            }
        }
    }
    for (c, _, _) in collect_inherited_consts(g.ctx.cp, dt.id, &[]) {
        let fname = go_ident(&c.name);
        if seen_consts.insert(fname.clone()) {
            g.ctx.line(&format!("_get_{fname}() any"));
        }
    }
    let mut seen_fns = HashSet::new();
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && !f.is_static
            && g.ctx.is_fn_emitted(f)
            && seen_fns.insert(g.ctx.fn_name(f.id))
        {
            emit_go_iface_fn(g, f);
        }
    }
    let mut seen_methods = HashSet::new();
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && !m.is_static
            && g.ctx.is_method_emitted(m)
            && seen_methods.insert(g.ctx.method_name(m.id))
        {
            emit_go_iface_method(g, m);
        }
    }
    for (tr, _) in traits {
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_ghost
                && !f.is_static
                && seen_fns.insert(g.ctx.fn_name(f.id))
            {
                emit_go_iface_fn(g, f);
            }
        }
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_ghost
                && !m.is_static
                && seen_methods.insert(g.ctx.method_name(m.id))
            {
                emit_go_iface_method(g, m);
            }
        }
    }
}

fn emit_datatype_static_members(g: &mut GoGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && f.is_static
            && g.ctx.is_fn_emitted(f)
        {
            emit_function_ex(g, f, None, false, None)?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && m.is_static
            && g.ctx.is_method_emitted(m)
        {
            emit_method_ex(g, m, None, false, None)?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_datatype_ctor(
    g: &mut GoGen<'_>,
    dt: &DatatypeHir,
    dt_name: &str,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    rt_var: &str,
    unwrapped: bool,
    all_fields: &BTreeSet<String>,
) -> Result<(), String> {
    let cname = format!("C_{dt_name}_{}", go_ident(&ctor.name));
    let raw_cname = escape_string_lit(&ctor.name, false);
    let display_name = escape_string_lit(&dt_ctor_display_name(dt, ctor), false);
    let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
    let fields: Vec<String> = non_ghost.iter().map(|p| go_ident(&p.name)).collect();
    let str_fields: Vec<String> = non_ghost
        .iter()
        .filter(|p| is_string_ty(g.ctx.cp, &p.ty))
        .map(|p| format!("\"{}\": true", escape_string_lit(&go_ident(&p.name), false)))
        .collect();
    let fnames_lit: Vec<String> = fields
        .iter()
        .map(|f| format!("\"{}\"", escape_string_lit(f, false)))
        .collect();
    let field_set: HashSet<&str> = fields.iter().map(String::as_str).collect();

    g.ctx.line(&format!("type {cname} struct {{"));
    g.ctx.indent();
    for f in &fields {
        g.ctx.line(&format!("f_{f} any"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyTypes() map[string]bool {{ return {rt_var} }}"
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyDtName() string {{ return \"{}\" }}",
        escape_string_lit(dt_name, false)
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyTag() string {{ return \"{raw_cname}\" }}"
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyDisplay() string {{ return \"{display_name}\" }}"
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyUnwrapped() bool {{ return {unwrapped} }}"
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyIsCo() bool {{ return {} }}",
        dt.is_codatatype
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyStrFields() map[string]bool {{ return map[string]bool{{ {} }} }}",
        str_fields.join(", ")
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyFieldNames() []string {{ return []string{{ {} }} }}",
        fnames_lit.join(", ")
    ));
    let fvals: Vec<String> = fields.iter().map(|f| format!("_r.f_{f}")).collect();
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyFieldValues() []any {{ return []any{{ {} }} }}",
        fvals.join(", ")
    ));
    emit_datatype_ctor_update(g, &cname, &fields);
    for fname in all_fields {
        if field_set.contains(fname.as_str()) {
            g.ctx.line(&format!(
                "func (_r *{cname}) _get_{fname}() any {{ return _r.f_{fname} }}"
            ));
        } else {
            g.ctx.line(&format!(
                "func (_r *{cname}) _get_{fname}() any {{ return nil }}"
            ));
        }
    }
    emit_datatype_ctor_methods(g, dt, &cname)?;
    Ok(())
}

fn emit_datatype_ctor_update(g: &mut GoGen<'_>, cname: &str, fields: &[String]) {
    if fields.is_empty() {
        g.ctx.line(&format!(
            "func (_r *{cname}) DafnyUpdate(updates ...DafnyPair) DafnyDt {{ return _r }}"
        ));
        return;
    }
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyUpdate(updates ...DafnyPair) DafnyDt {{"
    ));
    g.ctx.indent();
    g.ctx.line(&format!("_cp := {cname}{{"));
    g.ctx.indent();
    for f in fields {
        g.ctx.line(&format!("f_{f}: _r.f_{f},"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line("for _, _up := range updates {");
    g.ctx.indent();
    for f in fields {
        let f_esc = escape_string_lit(f, false);
        g.ctx.line(&format!(
            "if _up.Key == \"{f_esc}\" {{ _cp.f_{f} = _up.Val }}"
        ));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line("return &_cp");
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_ctor_methods(
    g: &mut GoGen<'_>,
    dt: &DatatypeHir,
    cname: &str,
) -> Result<(), String> {
    let traits = collect_transitive_traits(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params));
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let td_s = bind_td_params(g, &dt.type_params).join(", ");
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost
            && !c.is_static
            && c.enclosing_type == Some(dt.id)
            && is_instance_ref_const(g.ctx.cp, c.id).is_some()
        {
            let fname = go_ident(&c.name);
            let prev_this = g.this_override.replace("_dafny_this".to_owned());
            let val = go_const_value(g, c)?;
            g.this_override = prev_this;
            g.ctx.line(&format!(
                "func (_dafny_this *{cname}) _get_{fname}({td_s}) any {{ return {val} }}"
            ));
        }
    }
    for (c, tr, tr_args) in
        collect_inherited_consts(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params))
    {
        for (tp, arg) in tr.type_params.iter().zip(&tr_args) {
            if tp.is_auto_init {
                let td = go_default(g, arg)?;
                g.type_param_defaults.insert(tp.id, td);
            }
        }
        let fname = go_ident(&c.name);
        let prev_this = g.this_override.replace("_dafny_this".to_owned());
        let val = go_const_value(g, c)?;
        g.this_override = prev_this;
        g.ctx.line(&format!(
            "func (_dafny_this *{cname}) _get_{fname}() any {{ return {val} }}"
        ));
    }
    g.type_param_defaults = prev_td;

    let recv = format!("*{cname}");
    let mut seen_fns = HashSet::new();
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && !f.is_static
            && g.ctx.is_fn_emitted(f)
        {
            seen_fns.insert(g.ctx.fn_name(*fid));
            emit_function_ex(g, f, Some(&recv), false, None)?;
        }
    }
    let mut seen_methods = HashSet::new();
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && !m.is_static
            && g.ctx.is_method_emitted(m)
        {
            seen_methods.insert(g.ctx.method_name(*mid));
            emit_method_ex(g, m, Some(&recv), false, None)?;
        }
    }
    for (tr, _) in traits {
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && seen_fns.insert(g.ctx.fn_name(*fid))
            {
                emit_function_ex(g, f, Some(&recv), false, None)?;
            }
        }
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && seen_methods.insert(g.ctx.method_name(*mid))
            {
                emit_method_ex(g, m, Some(&recv), false, None)?;
            }
        }
    }
    Ok(())
}

fn emit_trait(g: &mut GoGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    emit_trait_interface(g, tr, &tname);
    if enclosing_takes_tp_args(g.ctx.cp, tr.id, true) {
        emit_static_consts(g, tr.id, &tname, &tr.type_params)?;
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && f.is_static
            && g.ctx.is_fn_emitted(f)
        {
            emit_function_ex(g, f, None, false, None)?;
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && m.is_static
            && g.ctx.is_method_emitted(m)
        {
            emit_method_ex(g, m, None, false, None)?;
        }
    }
    Ok(())
}

fn emit_trait_interface(g: &mut GoGen<'_>, tr: &TraitHir, tname: &str) {
    g.ctx.line(&format!("type I_{tname} interface {{"));
    g.ctx.indent();
    g.ctx.line("IDafnyTyped");
    // An expression of this type can also read the fields and constants of the parent traits.
    let parents = collect_transitive_traits(g.ctx.cp, tr.id, &identity_type_args(&tr.type_params));
    let mut seen = HashSet::new();
    for owner in std::iter::once(tr).chain(parents.iter().map(|(p, _)| *p)) {
        for fld in &owner.fields {
            if !fld.is_ghost && seen.insert(go_ident(&fld.name)) {
                let fname = go_ident(&fld.name);
                g.ctx.line(&format!("_get_{fname}() any"));
                g.ctx.line(&format!("_set_{fname}(v any)"));
            }
        }
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost
                && !c.is_static
                && c.enclosing_type == Some(owner.id)
                && seen.insert(go_ident(&c.name))
            {
                let cname = go_ident(&c.name);
                let ps = td_param_decls(owner_td_params(g.ctx.cp, Some(owner.id), false))
                    .collect::<Vec<_>>()
                    .join(", ");
                g.ctx.line(&format!("_get_{cname}({ps}) any"));
            }
        }
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && !f.is_ghost
            && !f.is_static
        {
            emit_go_iface_fn(g, f);
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && !m.is_ghost
            && !m.is_static
        {
            emit_go_iface_method(g, m);
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_newtype(g: &mut GoGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    for fid in &nt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function_ex(g, f, None, !f.is_static, None)?;
        }
    }
    for mid in &nt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method_ex(g, m, None, !m.is_static, None)?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_lines)]
fn emit_class(g: &mut GoGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    let traits = collect_class_traits(g.ctx.cp, cls);
    let display_cls = if cls.module_path.is_empty() {
        format!("_module.{}", cls.name)
    } else {
        format!("{}.{}", cls.module_path.join("."), cls.name)
    };
    let display_esc = escape_string_lit(&display_cls, false);
    let mut rt_entries = vec![format!("\"{}\": true", escape_string_lit(&cname, false))];
    for tr in &traits {
        rt_entries.push(format!(
            "\"{}\": true",
            escape_string_lit(&g.ctx.ty_name(tr.id), false)
        ));
    }
    g.ctx.line(&format!(
        "var _rt_{cname} = map[string]bool{{ {} }}",
        rt_entries.join(", ")
    ));

    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let mut ctor_td_params = Vec::new();
    let mut td_map = HashMap::new();
    let mut td_fields = Vec::new();

    for tp in &cls.type_params {
        if tp.is_auto_init {
            td_fields.push(tp.id);
            ctor_td_params.push(format!("_td_{} any", tp.id));
            g.type_param_defaults
                .insert(tp.id, format!("_o._td_{}", tp.id));
            td_map.insert(
                tp.id,
                format!("DafnyForce(_dafny_this).(*{cname})._td_{}", tp.id),
            );
        }
    }
    let identity_args = identity_type_args(&cls.type_params);
    let mut tr_td_inits = Vec::new();
    for (tr, tr_args) in collect_transitive_traits(g.ctx.cp, cls.id, &identity_args) {
        for (tr_tp, arg) in tr.type_params.iter().zip(tr_args.iter()) {
            if tr_tp.is_auto_init {
                td_fields.push(tr_tp.id);
                let val = go_default(g, arg)?;
                tr_td_inits.push((tr_tp.id, val));
                g.type_param_defaults
                    .insert(tr_tp.id, format!("_o._td_{}", tr_tp.id));
                td_map.insert(
                    tr_tp.id,
                    format!("DafnyForce(_dafny_this).(*{cname})._td_{}", tr_tp.id),
                );
            }
        }
    }

    let mut seen_fields = HashSet::new();
    let mut field_names = Vec::new();
    let mut field_inits = Vec::new();
    for fld in cls
        .fields
        .iter()
        .chain(traits.iter().flat_map(|t| t.fields.iter()))
    {
        if !fld.is_ghost {
            let fname = go_ident(&fld.name);
            if seen_fields.insert(fname.clone()) {
                field_names.push(fname.clone());
                let fdef = go_default(g, &fld.ty)?;
                field_inits.push((fname, fdef));
            }
        }
    }
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_none()
        }) {
            let fname = go_ident(&c.name);
            if seen_fields.insert(fname.clone()) {
                field_names.push(fname.clone());
                let val = go_default(g, &c.ty)?;
                field_inits.push((fname, val));
            }
        }
    }

    g.ctx.line(&format!("type {cname} struct {{"));
    g.ctx.indent();
    g.ctx.line("_id byte");
    for tid in &td_fields {
        g.ctx.line(&format!("_td_{tid} any"));
    }
    for fname in &field_names {
        g.ctx.line(&format!("f_{fname} any"));
    }
    if cls.is_iterator {
        g.ctx.line("_gen *DafnyIter");
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line(&format!(
        "func (_r *{cname}) DafnyTypes() map[string]bool {{ return _rt_{cname} }}"
    ));
    g.ctx.line(&format!(
        "func (_r *{cname}) String() string {{ return \"{display_esc}\" }}"
    ));
    for fname in &field_names {
        g.ctx.line(&format!(
            "func (_r *{cname}) _get_{fname}() any {{ return _r.f_{fname} }}"
        ));
        g.ctx.line(&format!(
            "func (_r *{cname}) _set_{fname}(v any) {{ _r.f_{fname} = v }}"
        ));
    }

    g.ctx.line(&format!(
        "func New_{cname}({}) *{cname} {{",
        ctor_td_params.join(", ")
    ));
    g.ctx.indent();
    g.ctx.line(&format!("_o := &{cname}{{}}"));
    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("_o._td_{} = _td_{}", tp.id, tp.id));
        }
    }
    for (tid, val) in tr_td_inits {
        g.ctx.line(&format!("_o._td_{tid} = {val}"));
    }
    for (fname, fdef) in field_inits {
        g.ctx.line(&format!("_o.f_{fname} = {fdef}"));
    }
    g.ctx.line("return _o");
    g.ctx.dedent();
    g.ctx.line("}");
    g.type_param_defaults = prev_td;

    emit_class_members(g, cls, &cname, &traits, &td_map)?;
    Ok(())
}

fn emit_class_members(
    g: &mut GoGen<'_>,
    cls: &ClassHir,
    cname: &str,
    traits: &[&TraitHir],
    class_tds: &HashMap<u32, String>,
) -> Result<(), String> {
    let prev_td = std::mem::replace(&mut g.type_param_defaults, class_tds.clone());
    let mut seen_getters = HashSet::new();
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_some()
        }) {
            let fname = go_ident(&c.name);
            if seen_getters.insert(fname.clone())
                && let Some(init) = &c.init
            {
                let prev_this = g.this_override.replace("_dafny_this".to_owned());
                let val = go_expr(g, init)?;
                g.this_override = prev_this;
                g.ctx.line(&format!(
                    "func (_dafny_this *{cname}) _get_{fname}() any {{ return {val} }}"
                ));
            }
        }
    }
    g.type_param_defaults = prev_td;

    if enclosing_takes_tp_args(g.ctx.cp, cls.id, true) {
        emit_static_consts(g, cls.id, cname, &cls.type_params)?;
    }

    let recv = format!("*{cname}");
    let mut seen_fns = HashSet::new();
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            seen_fns.insert(g.ctx.fn_name(*fid));
            let r = (!f.is_static).then_some(recv.as_str());
            emit_function_ex(g, f, r, false, (!f.is_static).then_some(class_tds))?;
        }
    }
    for tr in traits {
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && seen_fns.insert(g.ctx.fn_name(*fid))
            {
                emit_function_ex(g, f, Some(&recv), false, Some(class_tds))?;
            }
        }
    }
    if cls.is_iterator {
        return emit_go_iterator_methods(g, cls, cname, class_tds);
    }
    let mut seen_methods = HashSet::new();
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            seen_methods.insert(g.ctx.method_name(*mid));
            let r = (!m.is_static).then_some(recv.as_str());
            emit_method_ex(g, m, r, false, (!m.is_static).then_some(class_tds))?;
        }
    }
    for tr in traits {
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && seen_methods.insert(g.ctx.method_name(*mid))
            {
                emit_method_ex(g, m, Some(&recv), false, Some(class_tds))?;
            }
        }
    }
    Ok(())
}

fn emit_go_iterator_methods(
    g: &mut GoGen<'_>,
    cls: &ClassHir,
    cname: &str,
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
        let mut params: Vec<String> = td_param_decls(&ctor_m.type_params).collect();
        let non_ghost_p: Vec<&VarDeclHir> = ctor_m.params.iter().filter(|p| !p.is_ghost).collect();
        for p in &non_ghost_p {
            params.push(format!("{} any", g.ctx.local_name(p)));
        }
        g.ctx.line(&format!(
            "func (_dafny_this *{cname}) {mname}({}) {{",
            params.join(", ")
        ));
        g.ctx.indent();
        for p in &non_ghost_p {
            let fname = go_field_ident(&p.name);
            let lname = g.ctx.local_name(p);
            g.ctx.line(&format!("_dafny_this.{fname} = {lname}"));
        }
        g.ctx
            .line("_dafny_this._gen = DafnyNewIter(_dafny_this._IterBody)");
        g.ctx.dedent();
        g.ctx.line("}");
    }
    if let Some(body) = &cls.iterator_body {
        g.ctx.locals.clear();
        g.ctx.local_aliases.clear();
        let prev_td = std::mem::replace(&mut g.type_param_defaults, class_tds.clone());
        let prev_this = g.this_override.replace("_dafny_this".to_owned());
        let prev_yields = std::mem::replace(&mut g.iter_yields, cls.iterator_yields.clone());
        let prev_ghost =
            std::mem::replace(&mut g.ghost_locals, collect_ghost_locals(&[], &[], body));
        g.ctx.line(&format!(
            "func (_dafny_this *{cname}) _IterBody(_yield func()) {{"
        ));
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
        g.ctx
            .line(&format!("func (_dafny_this *{cname}) {mname}() any {{"));
        g.ctx.indent();
        g.ctx.line("return _dafny_this._gen.MoveNext()");
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn go_param_sig(
    g: &mut GoGen<'_>,
    enclosing: Option<DefId>,
    is_static: bool,
    type_params: &[TypeParamHir],
    params: &[VarDeclHir],
) -> String {
    let mut sig: Vec<String> =
        td_param_decls(owner_td_params(g.ctx.cp, enclosing, is_static)).collect();
    sig.extend(td_param_decls(type_params));
    for p in params.iter().filter(|p| !p.is_ghost) {
        sig.push(format!("{} any", g.ctx.local_name(p)));
    }
    sig.join(", ")
}

fn emit_go_iface_fn(g: &mut GoGen<'_>, f: &FunctionHir) {
    let fname = g.ctx.fn_name(f.id);
    let ps = go_param_sig(
        g,
        f.enclosing_datatype,
        f.is_static,
        &f.type_params,
        &f.params,
    );
    g.ctx.line(&format!("{fname}({ps}) any"));
}

fn emit_go_iface_method(g: &mut GoGen<'_>, m: &MethodHir) {
    let mname = g.ctx.method_name(m.id);
    let ps = go_param_sig(
        g,
        m.enclosing_datatype,
        m.is_static,
        &m.type_params,
        &m.params,
    );
    let rty = if m.returns.iter().any(|r| !r.is_ghost) {
        " any"
    } else {
        ""
    };
    g.ctx.line(&format!("{mname}({ps}){rty}"));
}

fn emit_function_ex(
    g: &mut GoGen<'_>,
    f: &FunctionHir,
    recv: Option<&str>,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::replace(
        &mut g.type_param_defaults,
        class_tds.cloned().unwrap_or_default(),
    );
    let fname = if recv.is_some() {
        g.ctx.fn_name(f.id)
    } else {
        go_fn_name(g, f.id)
    };
    let mut params = Vec::new();
    if explicit_self {
        params.push("_dafny_this any".to_owned());
    }
    let owner_tds = owner_td_params(g.ctx.cp, f.enclosing_datatype, f.is_static);
    params.extend(bind_td_params(g, owner_tds));
    params.extend(bind_td_params(g, &f.type_params));
    let mut tail_param_names = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("{pn} any"));
        }
    }
    let prev_this = if recv.is_some() || explicit_self {
        g.this_override.replace("_dafny_this".to_owned())
    } else {
        g.this_override.clone()
    };
    let prev_ghost = if let Some(stmts) = &f.by_method {
        std::mem::replace(
            &mut g.ghost_locals,
            collect_ghost_locals(&f.params, f.return_var.as_slice(), stmts),
        )
    } else {
        std::mem::take(&mut g.ghost_locals)
    };
    let recv_sig = recv.map_or_else(String::new, |r| format!("(_dafny_this {r}) "));
    g.ctx.line(&format!(
        "func {recv_sig}{fname}({}) any {{",
        params.join(", ")
    ));
    g.ctx.indent();
    emit_function_body(g, f, recv.is_some(), &tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_function_body(
    g: &mut GoGen<'_>,
    f: &FunctionHir,
    has_recv: bool,
    tail_param_names: &[String],
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            if !rv.is_ghost {
                go_declare_default(g, rv)?;
            }
        }
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        let has_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, f.id, &ret_ids, stmts);
        if has_tail {
            let prev_tail = g.tail_target.replace(TailTarget {
                id: f.id,
                ret_ids,
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            });
            emit_go_tco_loop(g, has_recv, |g| emit_stmt_seq(g, stmts, &rets, true))?;
            g.tail_target = prev_tail;
        } else {
            emit_stmt_seq(g, stmts, &rets, false)?;
        }
        if let Some(rv) = &f.return_var
            && !rv.is_ghost
        {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn}"));
        } else {
            g.ctx.line("return nil");
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) && !tail_param_names.is_empty() {
            let tt = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            };
            emit_go_tco_loop(g, has_recv, |g| emit_go_tail_fn_expr(g, body, &tt))?;
            g.ctx.line("return nil");
        } else {
            let b = go_expr(g, body)?;
            g.ctx.line(&format!("return {b}"));
        }
    } else {
        let def = go_default(g, &f.return_ty)?;
        g.ctx.line(&format!("return {def}"));
    }
    Ok(())
}

/// Wrap `body` in the `for _tco` loop that turns self tail calls into jumps.
fn emit_go_tco_loop<'a>(
    g: &mut GoGen<'a>,
    has_recv: bool,
    body: impl FnOnce(&mut GoGen<'a>) -> Result<(), String>,
) -> Result<(), String> {
    let prev_this = g.this_override.clone();
    if has_recv {
        g.ctx.line("var _this any = _dafny_this; _ = _this");
        g.this_override = Some("_this".to_owned());
    }
    g.ctx.line("_tco := true");
    g.ctx.line("for _tco {");
    g.ctx.indent();
    g.ctx.line("_tco = false");
    body(g)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.this_override = prev_this;
    Ok(())
}

fn emit_method_ex(
    g: &mut GoGen<'_>,
    m: &MethodHir,
    recv: Option<&str>,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::replace(
        &mut g.type_param_defaults,
        class_tds.cloned().unwrap_or_default(),
    );
    let mname = if recv.is_some() {
        g.ctx.method_name(m.id)
    } else {
        go_method_name(g, m.id)
    };
    let mut params = Vec::new();
    if explicit_self {
        params.push("_dafny_this any".to_owned());
    }
    let owner_tds = owner_td_params(g.ctx.cp, m.enclosing_datatype, m.is_static);
    params.extend(bind_td_params(g, owner_tds));
    params.extend(bind_td_params(g, &m.type_params));
    let mut tail_param_names = Vec::new();
    for p in &m.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("{pn} any"));
        }
    }
    let prev_this = if recv.is_some() || explicit_self {
        g.this_override.replace("_dafny_this".to_owned())
    } else {
        g.this_override.clone()
    };
    let prev_ghost = if let Some(body) = &m.body {
        std::mem::replace(
            &mut g.ghost_locals,
            collect_ghost_locals(&m.params, &m.returns, body),
        )
    } else {
        std::mem::take(&mut g.ghost_locals)
    };
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let rty = if rets.is_empty() { "" } else { " any" };
    let recv_sig = recv.map_or_else(String::new, |r| format!("(_dafny_this {r}) "));
    g.ctx.line(&format!(
        "func {recv_sig}{mname}({}){rty} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    emit_method_body(g, m, &rets, recv.is_some(), tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_method_body(
    g: &mut GoGen<'_>,
    m: &MethodHir,
    rets: &[&VarDeclHir],
    has_recv: bool,
    tail_param_names: Vec<String>,
) -> Result<(), String> {
    for r in rets {
        go_declare_default(g, r)?;
    }
    if let Some(body) = &m.body {
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        let has_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, m.id, &ret_ids, body);
        if has_tail {
            let prev_tail = g.tail_target.replace(TailTarget {
                id: m.id,
                ret_ids,
                param_names: tail_param_names,
                has_this: !m.is_static,
            });
            emit_go_tco_loop(g, has_recv, |g| emit_stmt_seq(g, body, &m.returns, true))?;
            g.tail_target = prev_tail;
        } else {
            emit_stmt_seq(g, body, &m.returns, false)?;
        }
    }
    if rets.len() == 1 {
        let rn = g.ctx.local_name(rets[0]);
        g.ctx.line(&format!("return {rn}"));
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return []any{{ {} }}", rs.join(", ")));
    }
    Ok(())
}

fn emit_stmt_seq(
    g: &mut GoGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let exec_stmts: Vec<&TypedStmt> = stmts
        .iter()
        .filter(|s| !is_compiled_noop(g.ctx.cp, &g.ghost_locals, s))
        .collect();
    if exec_stmts.is_empty() {
        return Ok(());
    }
    let last_idx = exec_stmts.len() - 1;
    for (idx, s) in exec_stmts.iter().enumerate() {
        if in_tail && idx == last_idx && emit_stmt_tail(g, s, all_returns)? {
            continue;
        }
        emit_stmt(g, s, all_returns, None)?;
    }
    Ok(())
}

fn emit_stmt_tail(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<bool, String> {
    let Some(tt) = g.tail_target.clone() else {
        return Ok(false);
    };
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            emit_stmt_seq(g, stmts, all_returns, true)?;
            Ok(true)
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            emit_if_stmt(
                g,
                cond.as_ref(),
                then_branch,
                else_branch.as_deref(),
                all_returns,
                true,
            )?;
            Ok(true)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            emit_match_stmt(g, scrutinee, cases, all_returns, true)?;
            Ok(true)
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } if *method == tt.id => {
            let m_hir = g.ctx.cp.methods.get(method).copied();
            let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
            let out_ids: Vec<LocalId> = exec_outs
                .iter()
                .filter_map(|l| match l {
                    TypedAssignLhs::Local(id, _, _, _) => Some(*id),
                    _ => None,
                })
                .collect();
            if out_ids != tt.ret_ids {
                return Ok(false);
            }
            let raw_args = exec_call_args(m_hir.map(|m| m.params.as_slice()), args);
            emit_go_tail_continue(g, &tt, receiver.as_ref(), &raw_args)?;
            Ok(true)
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let Some((receiver, args)) =
                tail_fn_assign_call(g.ctx.cp, &g.ghost_locals, tt.id, &tt.ret_ids, lhs, rhs)
            else {
                return Ok(false);
            };
            let f_hir = g.ctx.cp.functions.get(&tt.id).copied();
            let raw_args = exec_call_args(f_hir.map(|f| f.params.as_slice()), args);
            emit_go_tail_continue(g, &tt, receiver, &raw_args)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn emit_go_tail_continue(
    g: &mut GoGen<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    args: &[&TypedExpr],
) -> Result<(), String> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(go_expr(g, a)?);
    }
    let mut names = tt.param_names.clone();
    if tt.has_this
        && let Some(recv) = receiver
    {
        let rv = go_expr(g, recv)?;
        let this_s = go_this(g);
        if rv != this_s {
            names.insert(0, this_s);
            vals.insert(0, rv);
        }
    }
    if names.len() == 1 {
        g.ctx.line(&format!("{} = {}", names[0], vals[0]));
    } else if names.len() > 1 {
        let tmps: Vec<String> = names.iter().map(|_| g.ctx.fresh_tmp("_tp")).collect();
        for (tmp, val) in tmps.iter().zip(vals.iter()) {
            g.ctx.line(&format!("{tmp} := {val}"));
        }
        for (name, tmp) in names.iter().zip(tmps.iter()) {
            g.ctx.line(&format!("{name} = {tmp}"));
        }
    }
    g.ctx.line("_tco = true");
    g.ctx.line("continue");
    Ok(())
}

fn emit_go_tail_fn_expr(
    g: &mut GoGen<'_>,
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
            let raw_args = exec_call_args(f_hir.map(|f| f.params.as_slice()), args);
            emit_go_tail_continue(g, tt, receiver.as_deref(), &raw_args)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = format!("DafnyBool({})", go_expr(g, cond)?);
            g.ctx.line(&format!("if {cs} {{"));
            g.ctx.indent();
            emit_go_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            emit_go_tail_fn_expr(g, else_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(())
        }
        TypedExprKind::Let {
            vars,
            is_such_that: false,
            rhs,
            body,
            ..
        } => {
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = go_expr(g, r)?;
                go_declare(g, &vn, &rs);
            }
            emit_go_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => emit_go_match_chain(
            g,
            "_pm",
            scrutinee,
            cases.iter().map(|c| (&c.pattern, &c.body)),
            |g, body| emit_go_tail_fn_expr(g, body, tt),
        ),
        _ => {
            let b = go_expr(g, expr)?;
            g.ctx.line(&format!("return {b}"));
            Ok(())
        }
    }
}

pub(crate) fn emit_stmt(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt) {
        return Ok(());
    }
    if let Some(ref lbl) = dafny_label
        && !matches!(
            stmt.kind,
            TypedStmtKind::Block(_) | TypedStmtKind::While { .. } | TypedStmtKind::For { .. }
        )
    {
        return emit_go_labeled(g, lbl.clone(), |g| {
            emit_stmt_inner(g, stmt, all_returns, None)
        });
    }
    emit_stmt_inner(g, stmt, all_returns, dafny_label)
}

/// Emit `body` under `dafny_label`, adding a one-shot loop only if `body` breaks out of it.
fn emit_go_labeled<'a>(
    g: &mut GoGen<'a>,
    dafny_label: String,
    body: impl FnOnce(&mut GoGen<'a>) -> Result<(), String>,
) -> Result<(), String> {
    let brk = g.ctx.fresh_tmp("_brk");
    let once = g.ctx.fresh_tmp("_once");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: Some(dafny_label),
        break_label: brk.clone(),
        continue_label: String::new(),
        is_loop: false,
        is_rust_for_step: false,
        is_targeted: false,
    });
    let res = go_capture(g, body);
    let frame = g.ctx.loop_stack.pop();
    let body_s = res?;
    if frame.is_some_and(|f| f.is_targeted) {
        g.ctx.line(&format!(
            "{brk}: for {once} := true; {once}; {once} = false {{"
        ));
        g.ctx.writer.push_str(&body_s);
        g.ctx.line("}");
    } else {
        g.ctx.writer.push_str(&body_s);
    }
    Ok(())
}

fn emit_stmt_inner(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns, dafny_label),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs),
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            type_args,
            ..
        } => emit_method_call(g, *method, receiver.as_ref(), type_args, args, outs),
        TypedStmtKind::ExprStmt(e) => {
            let es = go_expr(g, e)?;
            g.ctx.line(&format!("_ = {es}"));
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
            false,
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
            emit_match_stmt(g, scrutinee, cases, all_returns, false)
        }
        _ => emit_stmt_misc(g, stmt, all_returns),
    }
}

fn emit_stmt_misc(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = format!("DafnyBool({})", go_expr(g, expr)?);
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => print_arg(g, m, false)?,
            };
            let at = escape_string_lit(&g.ctx.cp.halt_prefix(stmt.span), false);
            g.ctx.line(&format!(
                "if !{es} {{ panic(DafnyHalt(\"{at}\" + DafnyStrRaw({ms}))) }}"
            ));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            if label.is_none() && *count <= 1 && g.ctx.innermost_frame_is_loop() {
                g.ctx.line("break");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_break_target(label.as_deref(), *count) {
                let lbl = frame.break_label.clone();
                g.ctx.line(&format!("break {lbl}"));
                Ok(())
            } else {
                Err("unresolved `break` target in Go codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if label.is_none() && *count <= 1 && g.ctx.innermost_frame_is_loop() {
                g.ctx.line("continue");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref(), *count) {
                let lbl = frame.continue_label.clone();
                g.ctx.line(&format!("continue {lbl}"));
                Ok(())
            } else {
                Err("unresolved `continue` target in Go codegen".to_owned())
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => emit_print_stmt(g, args),
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let vars: Vec<(LocalId, String, Ty)> = lhs
                .iter()
                .filter_map(|l| match l {
                    TypedAssignLhs::Local(id, name, ty, _) if !g.ghost_locals.contains(id) => {
                        Some((*id, g.ctx.lookup_local(*id, name), ty.clone()))
                    }
                    _ => None,
                })
                .collect();
            if vars.is_empty() {
                Ok(())
            } else {
                emit_go_such_that_stmt(g, &vars, predicate)
            }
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
            emit_go_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        TypedStmtKind::Yield(values) => {
            let yf_names = g.iter_yields.clone();
            for (yf, val) in yf_names.iter().zip(values.iter()) {
                let v_s = go_expr(g, val)?;
                let f_ident = go_field_ident(yf);
                g.ctx.line(&format!("_dafny_this.{f_ident} = {v_s}"));
            }
            g.ctx.line("_yield()");
            Ok(())
        }
        _ => Ok(()),
    }
}

/// A value as `print` shows it, or as a halt shows it.
fn print_arg(g: &mut GoGen<'_>, arg: &TypedExpr, erase: bool) -> Result<String, String> {
    let s = go_expr(g, arg)?;
    if print_form(g.ctx.cp, &arg.ty, erase) == PrintForm::Text {
        Ok(format!("DafnyPrintStr({s})"))
    } else {
        Ok(s)
    }
}

fn emit_print_stmt(g: &mut GoGen<'_>, args: &[TypedExpr]) -> Result<(), String> {
    // Dafny prints each value before it calculates the next one.
    for a in args {
        let value = print_arg(g, a, true)?;
        g.ctx.line(&format!("DafnyPrint({value})"));
    }
    Ok(())
}

fn emit_block_stmt(
    g: &mut GoGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        emit_go_labeled(g, lbl, |g| emit_stmt_seq(g, stmts, all_returns, false))
    } else {
        emit_stmt_seq(g, stmts, all_returns, false)
    }
}

/// Condition of an `if` or `while` guard. Dafny compiles `while *` to a loop that never runs, and
/// `if *` to its `then` branch only when there is an `else` branch, so `*` has the value `star`.
fn go_guard(g: &mut GoGen<'_>, cond: Option<&TypedExpr>, star: bool) -> Result<String, String> {
    match cond {
        None => Ok(star.to_string()),
        Some(c) => Ok(format!("DafnyBool({})", go_expr(g, c)?)),
    }
}

fn emit_if_stmt(
    g: &mut GoGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let cs = go_guard(g, cond, else_branch.is_some())?;
    g.ctx.line(&format!("if {cs} {{"));
    g.ctx.indent();
    emit_stmt_seq(g, then_branch, all_returns, in_tail)?;
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_stmt_seq(g, std::slice::from_ref(el), all_returns, in_tail)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut GoGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "} else if" };
        let gs = format!("DafnyBool({})", go_expr(g, guard)?);
        g.ctx.line(&format!("{kw} {gs} {{"));
        g.ctx.indent();
        emit_stmt_seq(g, body, all_returns, false)?;
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut GoGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = go_guard(g, cond, false)?;
    let loop_lbl = g.ctx.fresh_tmp("_lp");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    let res = go_capture(g, |g| {
        body.map_or(Ok(()), |b| emit_stmt_seq(g, b, all_returns, false))
    });
    let frame = g.ctx.loop_stack.pop();
    let body_s = res?;
    // Go rejects a label that no statement uses.
    let prefix = if frame.is_some_and(|f| f.is_targeted) {
        format!("{loop_lbl}: ")
    } else {
        String::new()
    };
    g.ctx.line(&format!("{prefix}for {cs} {{"));
    g.ctx.writer.push_str(&body_s);
    g.ctx.line("}");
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
    g: &mut GoGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let vn = g.ctx.local_name(spec.var);
    let ss = format!("new(big.Int).Set(DafnyInt({}))", go_expr(g, spec.start)?);
    let loop_lbl = g.ctx.fresh_tmp("_lp");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    let end_decl = if let Some(end_e) = spec.end {
        let ev = g.ctx.fresh_tmp("_end");
        let es = format!("DafnyInt({})", go_expr(g, end_e)?);
        Some((ev, es))
    } else {
        None
    };
    let res = go_capture(g, |g| {
        spec.body
            .map_or(Ok(()), |b| emit_stmt_seq(g, b, all_returns, false))
    });
    let frame = g.ctx.loop_stack.pop();
    let body_s = res?;
    // Go rejects a label that no statement uses.
    let prefix = if frame.is_some_and(|f| f.is_targeted) {
        format!("{loop_lbl}: ")
    } else {
        String::new()
    };
    if let Some((ev, es)) = end_decl {
        g.ctx.line(&format!("{ev} := {es}"));
        if spec.dir == ForDir::To {
            g.ctx.line(&format!(
                "{prefix}for {vn} := {ss}; {vn}.Cmp({ev}) < 0; {vn} = new(big.Int).Add({vn}, big.NewInt(1)) {{"
            ));
        } else {
            g.ctx.line(&format!(
                "{prefix}for {vn} := new(big.Int).Sub({ss}, big.NewInt(1)); {vn}.Cmp({ev}) >= 0; {vn} = new(big.Int).Sub({vn}, big.NewInt(1)) {{"
            ));
        }
    } else if spec.dir == ForDir::To {
        g.ctx.line(&format!(
            "{prefix}for {vn} := {ss}; ; {vn} = new(big.Int).Add({vn}, big.NewInt(1)) {{"
        ));
    } else {
        g.ctx.line(&format!(
            "{prefix}for {vn} := new(big.Int).Sub({ss}, big.NewInt(1)); ; {vn} = new(big.Int).Sub({vn}, big.NewInt(1)) {{"
        ));
    }
    g.ctx.indent();
    g.ctx.line(&format!("_ = {vn}"));
    g.ctx.dedent();
    g.ctx.writer.push_str(&body_s);
    g.ctx.line("}");
    Ok(())
}

fn emit_var_decl(
    g: &mut GoGen<'_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
) -> Result<(), String> {
    let exec: Vec<&VarDeclHir> = vars
        .iter()
        .filter(|v| !v.is_ghost && !g.ghost_locals.contains(&v.id))
        .collect();
    if exec.is_empty() {
        return Ok(());
    }
    let pairs = match init {
        Some(TypedVarInit::Assign(rhss)) => exec_var_decl_inits(vars, rhss),
        _ => None,
    };
    if let Some(pairs) = pairs {
        for (v, r) in pairs {
            if g.ghost_locals.contains(&v.id) {
                continue;
            }
            let vn = g.ctx.local_name(v);
            let rs = match r {
                TypedAssignRhs::Expr(e) => go_expr(g, e)?,
                TypedAssignRhs::Havoc(_) => go_default(g, &v.ty)?,
            };
            go_declare(g, &vn, &rs);
        }
    } else {
        let mut info = Vec::with_capacity(exec.len());
        for v in exec {
            let vn = go_declare_default(g, v)?;
            info.push((v.id, vn, v.ty.clone()));
        }
        if let Some(TypedVarInit::SuchThat { predicate, .. }) = init {
            emit_go_such_that_stmt(g, &info, predicate)?;
        }
    }
    Ok(())
}

/// Saves the value of a part of a target, if this is necessary.
fn hold_go(
    g: &mut GoGen<'_>,
    e: &TypedExpr,
    of_call: bool,
    prefix: &str,
) -> Result<String, String> {
    let value = go_expr(g, e)?;
    if of_call && is_stable_expr(e) {
        return Ok(value);
    }
    let tmp = g.ctx.fresh_tmp(prefix);
    go_declare(g, &tmp, &value);
    Ok(tmp)
}

enum PreparedGoLhs {
    Local(String),
    Field(String, String, String, bool),
    Index(String, Vec<String>),
}

/// Saves the parts of a target. For the target of a call, a stable part stays as it is.
fn prepare_go_lhs(
    g: &mut GoGen<'_>,
    lhs: &TypedAssignLhs,
    of_call: bool,
) -> Result<PreparedGoLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedGoLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let r_tmp = hold_go(g, receiver, of_call, "_lr")?;
            let (owner, is_trait) = go_field_owner(g, &receiver.ty);
            Ok(PreparedGoLhs::Field(
                r_tmp,
                owner,
                go_ident(field),
                is_trait,
            ))
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let r_tmp = hold_go(g, receiver, of_call, "_lr")?;
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("big.NewInt(0)".to_owned());
            } else {
                for idx in indices {
                    idx_tmps.push(hold_go(g, idx, of_call, "_li")?);
                }
            }
            Ok(PreparedGoLhs::Index(r_tmp, idx_tmps))
        }
    }
}

fn write_go_lhs(g: &mut GoGen<'_>, target: PreparedGoLhs, val: &str) {
    match target {
        PreparedGoLhs::Local(name) => g.ctx.line(&format!("{name} = {val}")),
        PreparedGoLhs::Field(recv, owner, field, is_trait) => {
            if is_trait {
                g.ctx
                    .line(&format!("DafnyForce({recv}).({owner})._set_{field}({val})"));
            } else {
                g.ctx
                    .line(&format!("DafnyForce({recv}).({owner}).f_{field} = {val}"));
            }
        }
        PreparedGoLhs::Index(recv, idxs) => {
            g.ctx.line(&format!(
                "DafnyForce({recv}).(*DafnyArray).Set({val}, {})",
                idxs.join(", ")
            ));
        }
    }
}

fn emit_assign(
    g: &mut GoGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut pairs = Vec::with_capacity(lhs.len());
    for (i, l) in lhs.iter().enumerate() {
        if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
            continue;
        }
        let Some(r) = rhs.get(i) else { continue };
        // Dafny prepares the target of a single assignment before it evaluates `new C()`, because the
        // constructor can change the heap that the target reads.
        let first = match lhs {
            [_] => Some(prepare_go_lhs(g, l, true)?),
            _ => None,
        };
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => go_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => go_default(g, l.ty())?,
        };
        go_declare(g, &tmp, &rs);
        let target = match first {
            Some(target) => target,
            None => prepare_go_lhs(g, l, false)?,
        };
        pairs.push((target, tmp));
    }
    for (target, tmp) in pairs {
        write_go_lhs(g, target, &tmp);
    }
    Ok(())
}

/// Prepares the targets of a call before the call, because the call can change the heap that the
/// receivers and indices read. `None` marks a result that only a ghost target receives.
fn prepare_go_out_targets(
    g: &mut GoGen<'_>,
    outs: &[&TypedAssignLhs],
) -> Result<Vec<Option<PreparedGoLhs>>, String> {
    outs.iter()
        .map(|l| {
            if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                Ok(None)
            } else {
                prepare_go_lhs(g, l, true).map(Some)
            }
        })
        .collect()
}

fn emit_method_call(
    g: &mut GoGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let mname = go_method_name(g, method);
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
        for (r, o) in m.returns.iter().zip(outs.iter()) {
            pairs.push((&r.ty, o.ty()));
        }
        let enc_args = infer_enclosing_type_args(g.ctx.cp, oid, receiver, &pairs);
        cargs.extend(go_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(go_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    )?);
    for a in exec_call_args(m_hir.map(|m| m.params.as_slice()), args) {
        cargs.push(go_expr(g, a)?);
    }
    let call = go_member_call_expr(
        g,
        &mname,
        m_hir.and_then(|m| m.enclosing_datatype),
        m_hir.is_none_or(|m| m.is_static),
        receiver,
        &cargs,
    )?;
    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    let targets = prepare_go_out_targets(g, &exec_outs)?;
    if targets.is_empty() {
        g.ctx.line(&call);
    } else if targets.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        go_declare(g, &tmp, &call);
        for target in targets.into_iter().flatten() {
            write_go_lhs(g, target, &tmp);
        }
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("{tmp} := ({call}).([]any)"));
        for (i, target) in targets.into_iter().enumerate() {
            if let Some(target) = target {
                write_go_lhs(g, target, &format!("{tmp}[{i}]"));
            }
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut GoGen<'_>,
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
        go_exprs(g, exec_return_values(all_returns, values))?
    };
    match vals.as_slice() {
        [] => g.ctx.line("return"),
        [v] => g.ctx.line(&format!("return {v}")),
        _ => g
            .ctx
            .line(&format!("return []any{{ {} }}", vals.join(", "))),
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut GoGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    emit_go_match_chain(
        g,
        "_m",
        scrutinee,
        cases.iter().map(|c| (&c.pattern, &c.body)),
        |g, body| emit_stmt_seq(g, body, all_returns, in_tail),
    )
}

/// Emit a statement-position `match` as an `if` / `else if` chain.
fn emit_go_match_chain<'a, 'c, B: 'c>(
    g: &mut GoGen<'a>,
    tmp_prefix: &str,
    scrutinee: &TypedExpr,
    cases: impl IntoIterator<Item = (&'c TypedPattern, &'c B)>,
    mut emit_body: impl FnMut(&mut GoGen<'a>, &'c B) -> Result<(), String>,
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp(tmp_prefix);
    let sc = go_expr(g, scrutinee)?;
    go_declare(g, &sc_tmp, &format!("DafnyForce({sc})"));
    let mut kw = "if";
    let mut any_case = false;
    for (pattern, body) in cases {
        g.ctx.register_pattern_aliases(pattern);
        let mut binds = Vec::new();
        let cond = go_pattern_cond(g, &sc_tmp, pattern, &mut binds)?;
        g.ctx.line(&format!("{kw} {cond} {{"));
        g.ctx.indent();
        for (name, e) in binds {
            go_declare(g, &name, &e);
        }
        emit_body(g, body)?;
        g.ctx.dedent();
        kw = "} else if";
        any_case = true;
    }
    if any_case {
        g.ctx.line("}");
    }
    Ok(())
}

fn go_pattern_cond(
    g: &mut GoGen<'_>,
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
            let ls = go_expr(g, e)?;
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
                return Err("missing datatype in Go pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go pattern".to_owned());
            };
            let cname = format!("C_{dt_name}_{}", go_ident(&ctor.name));
            let mut conds = vec![format!(
                "func() bool {{ _, _ok := {scrut}.(*{cname}); return _ok }}()"
            )];
            for (f, sub) in exec_pattern_ctor_args(ctor, args) {
                let fname = go_field_ident(&f.name);
                let access = format!("DafnyForce({scrut}.(*{cname}).{fname})");
                let sub_c = go_pattern_cond(g, &access, sub, bindings)?;
                if sub_c != "true" {
                    conds.push(sub_c);
                }
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!(
                "func() bool {{ _, _ok := {scrut}.(DafnyTuple); return _ok }}()"
            )];
            let ids =
                compiled_tuple_indices(g.ctx.cp, ty).unwrap_or_else(|| (0..elems.len()).collect());
            for (c_idx, orig_idx) in ids.into_iter().enumerate() {
                if let Some(sub) = elems.get(orig_idx) {
                    let access = format!("DafnyForce({scrut}.(DafnyTuple).Elems[{c_idx}])");
                    let sub_c = go_pattern_cond(g, &access, sub, bindings)?;
                    if sub_c != "true" {
                        conds.push(sub_c);
                    }
                }
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = go_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = go_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("func() any {{ if {cond} {{ return {l_e} }}; return {r_e} }}()")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

pub(crate) fn go_default(g: &mut GoGen<'_>, ty: &Ty) -> Result<String, String> {
    go_default_at(g, ty, 0)
}

fn go_default_at(g: &mut GoGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("nil".to_owned());
    }
    let cp = g.ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return go_expr(g, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return go_expr(g, w);
            }
        }
        Ty::Ghost(inner) => return go_default_at(g, inner, depth),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("false".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("big.NewInt(0)".to_owned()),
        Ty::Real => Ok("NewDafnyReal(big.NewInt(0), big.NewInt(1))".to_owned()),
        Ty::Fp32 => Ok("float32(0)".to_owned()),
        Ty::Fp64 => Ok("float64(0)".to_owned()),
        Ty::Char => Ok("DafnyChar{Code: 'D'}".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "nil".to_owned())),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                Ok("DafnyStrFromString(\"\")".to_owned())
            } else {
                Ok("DafnySeq{Elems: []any{}}".to_owned())
            }
        }
        Ty::Set(_) | Ty::ISet(_) => Ok("DafnySet{Elems: []any{}}".to_owned()),
        Ty::MultiSet(_) => Ok("DafnyMultiSet{Pairs: []DafnyPair{}}".to_owned()),
        Ty::Map(_, _) | Ty::IMap(_, _) => Ok("DafnyMap{Entries: []DafnyPair{}}".to_owned()),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(go_default_at(g, e, depth + 1)?);
                }
            }
            Ok(format!("DafnyNewTuple({})", ds.join(", ")))
        }
        Ty::Datatype { id, args, .. } => go_default_datatype(g, *id, args, depth),
        Ty::Array {
            nullable: false,
            dims,
            ..
        } => {
            let zs = vec!["0"; (*dims).max(1)].join(", ");
            Ok(format!("NewDafnyArrayEmpty({zs})"))
        }
        Ty::Arrow {
            kind, params, ret, ..
        } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("nil".to_owned());
            }
            let rdef = go_default_at(g, ret, depth + 1)?;
            let disp = escape_string_lit(&go_arrow_display_name(cp, params, ret), false);
            let a_v = g.ctx.fresh_tmp("_args");
            Ok(format!(
                "NewDafnyFn(func({a_v} []any) any {{ return {rdef} }}, \"{disp}\")"
            ))
        }
        _ => Ok("nil".to_owned()),
    }
}

fn go_default_datatype(
    g: &mut GoGen<'_>,
    id: DefId,
    args: &[Ty],
    depth: usize,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let Some(dt) = cp.datatypes.get(&id).copied() else {
        return Ok("nil".to_owned());
    };
    let Some(ctor) = grounding_ctor(cp, dt) else {
        return Ok("nil".to_owned());
    };
    let dt_name = g.ctx.ty_name(dt.id);
    let cname = format!("C_{dt_name}_{}", go_ident(&ctor.name));
    let tp_map: Vec<(u32, Ty)> = dt
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    let mut fields = Vec::new();
    for p in ctor.params.iter().filter(|_| !ctor.is_ghost) {
        if !p.is_ghost {
            let pty = if tp_map.is_empty() {
                p.ty.clone()
            } else {
                p.ty.substitute_params(&tp_map)
            };
            let fname = go_field_ident(&p.name);
            let val = go_default_at(g, &pty, depth + 1)?;
            fields.push(format!("{fname}: {val}"));
        }
    }
    let call = format!("&{cname}{{{}}}", fields.join(", "));
    if dt.is_codatatype && !ctor.is_ghost {
        Ok(format!("NewDafnyLazy(func() any {{ return {call} }})"))
    } else {
        Ok(call)
    }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn go_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Assigned(_) => Ok("true".to_owned()),
        TypedExprKind::BoolLit(b) => Ok(if *b { "true" } else { "false" }.to_owned()),
        TypedExprKind::IntLit(s) => Ok(clean_go_int_lit(s)),
        TypedExprKind::RealLit(s) => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "math.Float32frombits(0x{:08x})",
                crate::common::fp_lit_bits32(s, false)
            )),
            Ty::Fp64 => Ok(format!(
                "math.Float64frombits(0x{:016x})",
                crate::common::fp_lit_bits64(s, false)
            )),
            _ => Ok(format!("DafnyRealFromStr(\"{}\")", decimal_digits(s))),
        },
        TypedExprKind::ApproxLit { text, is_neg } => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "math.Float32frombits(0x{:08x})",
                crate::common::fp_lit_bits32(text, *is_neg)
            )),
            _ => Ok(format!(
                "math.Float64frombits(0x{:016x})",
                crate::common::fp_lit_bits64(text, *is_neg)
            )),
        },
        TypedExprKind::FpConst(kind, c) => Ok(match kind {
            bayleaf_resolve::FpKind::Fp32 => format!(
                "math.Float32frombits(0x{:08x})",
                crate::common::fp_const_bits32(*c)
            ),
            bayleaf_resolve::FpKind::Fp64 => format!(
                "math.Float64frombits(0x{:016x})",
                crate::common::fp_const_bits64(*c)
            ),
        }),
        TypedExprKind::FpBuiltin(kind, op, args) => {
            use bayleaf_resolve::{FpKind, FpOp};
            let es: Vec<String> = args
                .iter()
                .map(|a| go_expr(g, a))
                .collect::<Result<_, _>>()?;
            let a0 = es.first().map_or("0", String::as_str);
            let a1 = es.get(1).map_or("0", String::as_str);
            let (ty, cast) = match kind {
                FpKind::Fp32 => ("float32", "DafnyF32"),
                FpKind::Fp64 => ("float64", "DafnyF64"),
            };
            let min_n = match kind {
                FpKind::Fp32 => f64::from(f32::MIN_POSITIVE),
                FpKind::Fp64 => f64::MIN_POSITIVE,
            };
            let f64 = |a: &str| format!("float64({cast}({a}))");
            let val = |a: &str| format!("{cast}({a})");
            Ok(match op {
                FpOp::IsNaN => format!("math.IsNaN({})", f64(a0)),
                FpOp::IsFinite => {
                    format!("(!math.IsNaN({}) && !math.IsInf({}, 0))", f64(a0), f64(a0))
                }
                FpOp::IsInfinite => format!("math.IsInf({}, 0)", f64(a0)),
                FpOp::IsNormal => format!(
                    "(!math.IsNaN({}) && !math.IsInf({}, 0) && {} != 0 && math.Abs({}) >= {min_n:?})",
                    f64(a0),
                    f64(a0),
                    f64(a0),
                    f64(a0)
                ),
                FpOp::IsSubnormal => {
                    format!("({} != 0 && math.Abs({}) < {min_n:?})", f64(a0), f64(a0))
                }
                FpOp::IsZero => format!("({} == 0)", f64(a0)),
                FpOp::IsNegative => {
                    format!("(!math.IsNaN({}) && math.Signbit({}))", f64(a0), f64(a0))
                }
                FpOp::IsPositive => {
                    format!("(!math.IsNaN({}) && !math.Signbit({}))", f64(a0), f64(a0))
                }
                FpOp::Equal => format!("({} == {})", val(a0), val(a1)),
                FpOp::Less => format!("({} < {})", val(a0), val(a1)),
                FpOp::LessOrEqual => format!("({} <= {})", val(a0), val(a1)),
                FpOp::Greater => format!("({} > {})", val(a0), val(a1)),
                FpOp::GreaterOrEqual => format!("({} >= {})", val(a0), val(a1)),
                FpOp::Add => format!("({} + {})", val(a0), val(a1)),
                FpOp::Sub => format!("({} - {})", val(a0), val(a1)),
                FpOp::Mul => format!("({} * {})", val(a0), val(a1)),
                FpOp::Div => format!("({} / {})", val(a0), val(a1)),
                FpOp::Min => format!("{ty}(math.Min({}, {}))", f64(a0), f64(a1)),
                FpOp::Max => format!("{ty}(math.Max({}, {}))", f64(a0), f64(a1)),
                FpOp::Neg => format!("(-{})", val(a0)),
                FpOp::Abs => format!("{ty}(math.Abs({}))", f64(a0)),
                FpOp::Sqrt => format!("{ty}(math.Sqrt({}))", f64(a0)),
                FpOp::Floor => format!("{ty}(math.Floor({}))", f64(a0)),
                FpOp::Ceiling => format!("{ty}(math.Ceil({}))", f64(a0)),
                FpOp::Round => format!("{ty}(math.RoundToEven({}))", f64(a0)),
                FpOp::Truncate => format!("{ty}(math.Trunc({}))", f64(a0)),
                FpOp::ToInt => format!("DafnyFpToInt({})", f64(a0)),
            })
        }
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = raw_unit
                .map(u32::from)
                .or_else(|| s.chars().next().map(|c| c as u32))
                .unwrap_or(0);
            Ok(format!("DafnyChar{{Code: 0x{code:x}}}"))
        }
        TypedExprKind::StringLit(s, raw_units) => Ok(go_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            go_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(go_this(g)),
        TypedExprKind::Null => Ok("nil".to_owned()),
        TypedExprKind::Tuple(elems) => go_tuple_expr(g, &expr.ty, elems),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!(
                "DafnyForce({}).(DafnyTuple).Elems[{mapped}]",
                go_expr(g, receiver)?
            ))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => go_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("DafnyLen({})", go_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => go_unary_expr(g, *op, inner, &expr.ty),
        TypedExprKind::Binary { op, left, right } => {
            let ls = go_expr(g, left)?;
            let rs = go_expr(g, right)?;
            go_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty, &expr.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => go_chained_rel(g, expr, first, ops),
        TypedExprKind::Cast { expr: inner, to } => go_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => go_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => go_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => go_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => go_control_expr(g, expr),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = go_expr(g, inner)?;
            go_is_type_expr(g, &ins, &inner.ty, target)
        }
        other => Err(format!(
            "ghost or invalid expression (`{}`) encountered in executable Go codegen",
            std::any::type_name_of_val(other)
        )),
    }
}

fn go_const_ref_expr(
    g: &mut GoGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = go_ident(&c.name);
        let owner = go_owner_type(g, c.enclosing_type);
        let recv_s = if let Some(rec) = receiver {
            format!("DafnyForce({}).({owner})", go_expr(g, rec)?)
        } else if let Some(ovr) = &g.this_override {
            format!("DafnyForce({ovr}).({owner})")
        } else {
            "_dafny_this".to_owned()
        };
        if let Some(eid) = c.enclosing_type
            && g.ctx.cp.datatypes.contains_key(&eid)
            && enclosing_takes_tp_args(g.ctx.cp, eid, false)
        {
            let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
            let tds = go_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
            return Ok(format!("{recv_s}._get_{fname}({})", tds.join(", ")));
        }
        Ok(format!("{recv_s}._get_{fname}()"))
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let fname = go_ident(&c.name);
        let tname = g.ctx.ty_name(eid);
        let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
        let tds = go_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
        Ok(format!("S_{tname}_const_{fname}({})", tds.join(", ")))
    } else {
        Ok(g.ctx.const_name(id))
    }
}

fn go_tuple_expr(g: &mut GoGen<'_>, ty: &Ty, elems: &[TypedExpr]) -> Result<String, String> {
    let ids = compiled_tuple_indices(g.ctx.cp, ty).unwrap_or_else(|| (0..elems.len()).collect());
    let es = go_exprs(g, ids.into_iter().filter_map(|i| elems.get(i)))?;
    Ok(format!("DafnyNewTuple({})", es.join(", ")))
}

fn go_unary_expr(
    g: &mut GoGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let s = go_expr(g, inner)?;
    match op {
        UnOp::Not => match g.ctx.cp.unwrap_ty(&inner.ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(new(big.Int).Not(DafnyInt({s})), {w})")),
            _ => Ok(format!("(!DafnyBool({s}))")),
        },
        UnOp::Neg => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::Fp32 => Ok(format!("(-DafnyF32({s}))")),
            Ty::Fp64 => Ok(format!("(-DafnyF64({s}))")),
            Ty::Real => Ok(format!("DafnyForce({s}).(DafnyReal).Neg()")),
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(new(big.Int).Neg(DafnyInt({s})), {w})")),
            _ => Ok(format!("new(big.Int).Neg(DafnyInt({s}))")),
        },
        UnOp::BitNot => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(new(big.Int).Not(DafnyInt({s})), {w})")),
            _ => Ok(format!("new(big.Int).Not(DafnyInt({s}))")),
        },
    }
}

fn go_collection_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es = go_exprs(g, elems)?;
            if is_string_ty(g.ctx.cp, &expr.ty) {
                let parts: Vec<String> = es
                    .into_iter()
                    .map(|e| format!("DafnyCharCode({e})"))
                    .collect();
                Ok(format!(
                    "DafnyStrFromUnits([]rune{{ {} }})",
                    parts.join(", ")
                ))
            } else {
                Ok(format!("DafnySeqFromItems({})", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = go_expr(g, len)?;
            let is = go_expr(g, init)?;
            let n_v = g.ctx.fresh_tmp("_n");
            let f_v = g.ctx.fresh_tmp("_f");
            let i_v = g.ctx.fresh_tmp("_i");
            let acc_v = g.ctx.fresh_tmp("_acc");
            let body_s = if is_string_ty(g.ctx.cp, &expr.ty) {
                format!(
                    "{n_v} := int(DafnyInt({ls}).Int64()); {f_v} := DafnyForce({is}).(*DafnyFn); {acc_v} := make([]rune, {n_v}); for {i_v} := 0; {i_v} < {n_v}; {i_v}++ {{ {acc_v}[{i_v}] = DafnyCharCode({f_v}.Apply(big.NewInt(int64({i_v})))) }}; return DafnyStrFromUnits({acc_v})"
                )
            } else {
                format!(
                    "{n_v} := int(DafnyInt({ls}).Int64()); {f_v} := DafnyForce({is}).(*DafnyFn); {acc_v} := make([]any, {n_v}); for {i_v} := 0; {i_v} < {n_v}; {i_v}++ {{ {acc_v}[{i_v}] = {f_v}.Apply(big.NewInt(int64({i_v}))) }}; return DafnySeq{{Elems: {acc_v}}}"
                )
            };
            Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Go codegen".to_owned());
            }
            let es = go_exprs(g, elems)?;
            Ok(format!("DafnySetFromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es = go_exprs(g, elems)?;
            Ok(format!("DafnyMultiSetFromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = go_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::MultiSet(_)) {
                Ok(ins)
            } else {
                Ok(format!("DafnyMultiSetFromIter(DafnyIterColl({ins}))"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Go codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    Ok(format!(
                        "DafnyPair{{Key: {}, Val: {}}}",
                        go_expr(g, k)?,
                        go_expr(g, v)?
                    ))
                })
                .collect::<Result<_, String>>()?;
            Ok(format!("DafnyMapFromPairs({})", es.join(", ")))
        }
        _ => Err("internal error in go_collection_expr".to_owned()),
    }
}

fn go_chained_rel(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = go_expr(g, first)?;
        let rs = go_expr(g, &ops[0].1)?;
        return go_binary_parts(
            g.ctx.cp,
            ops[0].0,
            &ls,
            &first.ty,
            &rs,
            &ops[0].1.ty,
            &Ty::Bool,
        );
    }
    // Each operand is evaluated once, and only after the comparisons before it succeed.
    let mut body = String::new();
    let mut operands = Vec::with_capacity(ops.len() + 1);
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = go_expr(g, first)?;
    let _ = write!(body, "var {first_tmp} any = {first_s}; _ = {first_tmp}; ");
    operands.push((first_tmp, &first.ty));
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let is_last = idx + 1 == ops.len();
        let lefts = chain_lefts(*op, idx);
        let mut operand = go_expr(g, rhs)?;
        if !is_last || lefts.len() > 1 {
            let tmp = g.ctx.fresh_tmp("_cr");
            let _ = write!(body, "var {tmp} any = {operand}; _ = {tmp}; ");
            operand = tmp;
        }
        for left in lefts {
            let (ls, lty) = &operands[left];
            let cmp = go_binary_parts(g.ctx.cp, *op, ls, lty, &operand, &rhs.ty, &Ty::Bool)?;
            if is_last && left == idx {
                let _ = write!(body, "return {cmp};");
            } else {
                let _ = write!(body, "if !DafnyBool({cmp}) {{ return false }}; ");
            }
        }
        operands.push((operand, &rhs.ty));
    }
    Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body))
}

fn go_cast_expr(g: &mut GoGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let s = go_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("big.NewInt(int64(DafnyCharCode({s})))"))
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::Char) => {
            Ok(format!("DafnyChar{{Code: rune(DafnyInt({s}).Int64())}}"))
        }
        (Ty::Real, Ty::Real) => Ok(s),
        (Ty::Char, Ty::Real) => Ok(format!(
            "NewDafnyReal(big.NewInt(int64(DafnyCharCode({s}))), big.NewInt(1))"
        )),
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => Ok(format!("DafnyRealFromF64(DafnyF64({s}))")),
        (_, Ty::Real) => Ok(format!("DafnyAsReal({s})")),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("DafnyForce({s}).(DafnyReal).Floor()"))
        }
        (Ty::Real, Ty::Char) => Ok(format!(
            "DafnyChar{{Code: rune(DafnyForce({s}).(DafnyReal).Floor().Int64())}}"
        )),
        (Ty::Fp32 | Ty::Fp64, Ty::Fp32) => Ok(format!("DafnyF32({s})")),
        (Ty::Fp32 | Ty::Fp64, Ty::Fp64) => Ok(format!("DafnyF64({s})")),
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("DafnyFpToInt(DafnyF64({s}))"))
        }
        (Ty::Real, Ty::Fp32) => Ok(format!("DafnyRealToF32(DafnyForce({s}).(DafnyReal))")),
        (Ty::Real, Ty::Fp64) => Ok(format!("DafnyRealToF64(DafnyForce({s}).(DafnyReal))")),
        (_, Ty::Fp32) => Ok(format!("DafnyIntToF32(DafnyInt({s}))")),
        (_, Ty::Fp64) => Ok(format!("DafnyIntToF64(DafnyInt({s}))")),
        (_, Ty::BitVec(w)) => Ok(format!("DafnyBvMask(DafnyInt({s}), {w})")),
        _ => Ok(s),
    }
}

fn go_datatype_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go datatype".to_owned());
            };
            let cname = format!("C_{dt_name}_{}", go_ident(&ctor.name));
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(f, a)| Ok(format!("{}: {}", go_field_ident(&f.name), go_expr(g, a)?)))
                .collect::<Result<_, String>>()?;
            let call = format!("&{cname}{{{}}}", cargs.join(", "));
            if dt.is_codatatype {
                Ok(wrap_go_free_captures(
                    g,
                    expr,
                    &HashSet::new(),
                    &format!("NewDafnyLazy(func() any {{ return {call} }})"),
                ))
            } else {
                Ok(call)
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go discriminator".to_owned());
            };
            let cname = format!("C_{dt_name}_{}", go_ident(&ctor.name));
            let rs = go_expr(g, receiver)?;
            Ok(format!(
                "func() bool {{ _, _ok := DafnyForce({rs}).(*{cname}); return _ok }}()"
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            Ok(format!(
                "DafnyForce({}).(DT_{dt_name})._get_{}()",
                go_expr(g, receiver)?,
                go_ident(field_name)
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = go_expr(g, receiver)?;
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
            let mut up_args = Vec::new();
            for (k, v) in updates {
                if non_ghost_names.is_empty() || non_ghost_names.contains(k.as_str()) {
                    let ke = escape_string_lit(&go_ident(k), false);
                    up_args.push(format!(
                        "DafnyPair{{Key: \"{ke}\", Val: {}}}",
                        go_expr(g, v)?
                    ));
                }
            }
            if up_args.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!(
                    "DafnyForce({r_s}).(DafnyDt).DafnyUpdate({})",
                    up_args.join(", ")
                ))
            }
        }
        _ => Err("internal error in go_datatype_expr".to_owned()),
    }
}

fn go_call_and_heap_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => go_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = go_expr(g, callee)?;
            let as_s = go_exprs(g, args)?;
            Ok(format!(
                "DafnyForce({cs}).(*DafnyFn).Apply({})",
                as_s.join(", ")
            ))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let rs = go_expr(g, receiver)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Ordinal => match field.as_str() {
                    "IsNat" => Ok("true".to_owned()),
                    "IsLimit" => Ok(format!("(DafnyInt({rs}).Sign() == 0)")),
                    "IsSucc" => Ok(format!("(DafnyInt({rs}).Sign() > 0)")),
                    "Offset" => Ok(format!("({rs})")),
                    _ => Err(format!("unknown ORDINAL member `{field}` in Go codegen")),
                },
                // A constant with a value, for example of a trait, has only the method.
                Ty::Class { id, .. } => Ok(format!(
                    "DafnyForce({rs}).(*{})._get_{}()",
                    g.ctx.ty_name(*id),
                    go_ident(field)
                )),
                Ty::Trait { id, .. } => Ok(format!(
                    "DafnyForce({rs}).(I_{})._get_{}()",
                    g.ctx.ty_name(*id),
                    go_ident(field)
                )),
                _ => Ok(format!(
                    "DafnyForce({rs}).(DafnyDt)._get_{}()",
                    go_ident(field)
                )),
            }
        }
        TypedExprKind::ArrayLength { receiver, dim } => Ok(format!(
            "DafnyForce({}).(*DafnyArray).Length({dim})",
            go_expr(g, receiver)?
        )),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
            ..
        } => go_new_object(g, expr, *class_id, *ctor_id, type_args, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => go_new_array(g, expr, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in go_call_and_heap_expr".to_owned()),
    }
}

fn go_fn_call_expr(
    g: &mut GoGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    let is_static = f_hir.is_none_or(|f| f.is_static);
    let fname = go_fn_name(g, func);
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return go_default(g, expr_ty);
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
        cargs.extend(go_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(go_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        type_args,
    )?);
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return go_fn_arrow_wrapper(g, f, &fname, receiver, expr_ty, &mut cargs);
    }
    for a in exec_call_args(f_hir.map(|f| f.params.as_slice()), args) {
        cargs.push(go_expr(g, a)?);
    }
    go_member_call_expr(
        g,
        &fname,
        f_hir.and_then(|f| f.enclosing_datatype),
        is_static,
        receiver,
        &cargs,
    )
}

fn go_member_call_expr(
    g: &mut GoGen<'_>,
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
        let recv_s = go_receiver_or_this(g, receiver)?;
        let all_args = if args_s.is_empty() {
            recv_s
        } else {
            format!("{recv_s}, {args_s}")
        };
        return Ok(format!("{member_name}({all_args})"));
    }
    if !is_static && (receiver.is_some() || enclosing.is_some()) {
        let owner = go_owner_type(g, enclosing);
        let recv_s = go_receiver_or_this(g, receiver)?;
        Ok(format!(
            "DafnyForce({recv_s}).({owner}).{member_name}({args_s})"
        ))
    } else {
        Ok(format!("{member_name}({args_s})"))
    }
}

fn go_fn_arrow_wrapper(
    g: &mut GoGen<'_>,
    f: &FunctionHir,
    fname: &str,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
    cargs: &mut Vec<String>,
) -> Result<String, String> {
    let disp = go_arrow_disp(g, expr_ty);
    let fa_v = g.ctx.fresh_tmp("_fa");
    let arity = f.params.iter().filter(|p| !p.is_ghost).count();
    let mut cap_vals = cargs.clone();
    cargs.extend((0..arity).map(|idx| format!("{fa_v}[{idx}]")));
    let mut cap_decls = Vec::new();
    let mut rewritten_args = cargs.join(", ");
    for (i, td) in cap_vals.iter().enumerate() {
        let ct = g.ctx.fresh_tmp(&format!("_t{i}"));
        cap_decls.push(format!("{ct} any"));
        rewritten_args = rewritten_args.replacen(td, &ct, 1);
    }
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = go_receiver_or_this(g, receiver)?;
        let rv = g.ctx.fresh_tmp("_r");
        cap_decls.push(format!("{rv} any"));
        cap_vals.push(rs);
        let all_args = if rewritten_args.is_empty() {
            rv
        } else {
            format!("{rv}, {rewritten_args}")
        };
        return Ok(format!(
            "func({}) any {{ return NewDafnyFn(func({fa_v} []any) any {{ return {fname}({all_args}) }}, \"{disp}\") }}({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ));
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = go_receiver_or_this(g, receiver)?;
        let owner = go_owner_type(g, f.enclosing_datatype);
        let rv = g.ctx.fresh_tmp("_r");
        cap_decls.push(format!("{rv} any"));
        cap_vals.push(rs);
        return Ok(format!(
            "func({}) any {{ return NewDafnyFn(func({fa_v} []any) any {{ return DafnyForce({rv}).({owner}).{fname}({rewritten_args}) }}, \"{disp}\") }}({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ));
    }
    let body = format!(
        "NewDafnyFn(func({fa_v} []any) any {{ return {fname}({rewritten_args}) }}, \"{disp}\")"
    );
    if cap_decls.is_empty() {
        Ok(body)
    } else {
        Ok(format!(
            "func({}) any {{ return {body} }}({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ))
    }
}

fn go_tp_default_args(
    g: &mut GoGen<'_>,
    tps: &[TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (i, tp) in tps.iter().enumerate() {
        if tp.is_auto_init {
            if let Some(arg) = type_args.get(i) {
                out.push(go_default(g, arg)?);
            } else {
                out.push("nil".to_owned());
            }
        }
    }
    Ok(out)
}

fn go_index_and_member_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = go_expr(g, receiver)?;
            if indices.is_empty() {
                return Ok(format!("DafnySeqAt({rs}, big.NewInt(0))"));
            }
            if indices.len() == 1 {
                let i0 = go_expr(g, &indices[0])?;
                return Ok(format!("DafnySeqAt({rs}, {i0})"));
            }
            let idxs = go_exprs(g, indices)?;
            Ok(format!(
                "DafnyForce({rs}).(*DafnyArray).Get({})",
                idxs.join(", ")
            ))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = go_expr(g, receiver)?;
            let is = go_expr(g, index)?;
            let vs = go_expr(g, value)?;
            Ok(format!("DafnySeqUpdate({rs}, {is}, {vs})"))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = go_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "nil".to_owned(),
                Some(s) => go_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "nil".to_owned(),
                Some(e) => go_expr(g, e)?,
            };
            let is_str = is_string_ty(g.ctx.cp, &expr.ty);
            Ok(format!("DafnySeqSlice({rs}, {ss}, {es}, {is_str})"))
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = go_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("DafnyForce({rs}).(DafnyMap).Keys()")),
                MapMemberKind::Values => Ok(format!("DafnyForce({rs}).(DafnyMap).Values()")),
                MapMemberKind::Items => Ok(format!("DafnyForce({rs}).(DafnyMap).Items()")),
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!(
            "DafnyForce({}).(DafnyReal).Floor()",
            go_expr(g, inner)?
        )),
        _ => Err("internal error in go_index_and_member_expr".to_owned()),
    }
}

fn go_new_object(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    type_args: &[Ty],
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("&DafnyObject{}".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    let cls_tds = go_tp_default_args(g, owner_type_params(g.ctx.cp, cid), type_args)?;
    let alloc = format!("New_{cname}({})", cls_tds.join(", "));
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(alloc);
        }
        let mname = g.ctx.method_name(ctor);
        let own = owner_type_params(g.ctx.cp, cid).len();
        let own_args = type_args.get(own..).unwrap_or_default();
        let ctor_params = ctor_hir.map_or(&[][..], |m| m.type_params.as_slice());
        let mut cargs = go_tp_default_args(g, ctor_params, own_args)?;
        cargs.extend(go_exprs(
            g,
            exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args),
        )?);
        let obj = g.ctx.fresh_tmp("_o");
        let body_s = format!(
            "{obj} := {alloc}; {obj}.{mname}({}); return {obj}",
            cargs.join(", ")
        );
        Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
    } else {
        Ok(alloc)
    }
}

/// IIFE body copying the string or sequence `es` into a new array, using `sv` as scratch.
fn go_array_from_seq(sv: &str, es: &str) -> String {
    format!(
        "{sv} := DafnyForce({es}); if _st, _ok := {sv}.(DafnyStr); _ok {{ _a := make([]any, _st.Length()); for _i := range _a {{ _a[_i] = _st.At(_i) }}; return &DafnyArray{{Data: _a, Dims: []int{{len(_a)}}}} }}; _q := {sv}.(DafnySeq); _a := make([]any, _q.Count()); copy(_a, _q.Elems); return &DafnyArray{{Data: _a, Dims: []int{{len(_a)}}}}"
    )
}

fn go_new_array(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("&DafnyArray{Data: []any{}, Dims: []int{0}}".to_owned()),
            Some(e) => {
                let sv = g.ctx.fresh_tmp("_sv");
                let es = go_expr(g, e)?;
                let body_s = go_array_from_seq(&sv, &es);
                Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
            }
        };
    }
    if dims.len() == 1 {
        let d0 = go_expr(g, &dims[0])?;
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_))
        {
            let es = go_expr(g, e)?;
            let sv = g.ctx.fresh_tmp("_s");
            let body_s = go_array_from_seq(&sv, &es);
            return Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s));
        }
        let n_v = g.ctx.fresh_tmp("_n");
        let a_v = g.ctx.fresh_tmp("_a");
        let i_v = g.ctx.fresh_tmp("_i");
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
        {
            let f_v = g.ctx.fresh_tmp("_f");
            let fs = go_expr(g, e)?;
            let body_s = format!(
                "{n_v} := int(DafnyInt({d0}).Int64()); {f_v} := DafnyForce({fs}).(*DafnyFn); {a_v} := make([]any, {n_v}); for {i_v} := 0; {i_v} < {n_v}; {i_v}++ {{ {a_v}[{i_v}] = {f_v}.Apply(big.NewInt(int64({i_v}))) }}; return &DafnyArray{{Data: {a_v}, Dims: []int{{{n_v}}}}}"
            );
            return Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s));
        }
        let val = go_default(g, elem_ty)?;
        let body_s = format!(
            "{n_v} := int(DafnyInt({d0}).Int64()); {a_v} := make([]any, {n_v}); for {i_v} := 0; {i_v} < {n_v}; {i_v}++ {{ {a_v}[{i_v}] = {val} }}; return &DafnyArray{{Data: {a_v}, Dims: []int{{{n_v}}}}}"
        );
        return Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s));
    }
    let dim_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_d{i}")))
        .collect();
    let mut decls = String::new();
    for (dv, de) in dim_vars.iter().zip(dims.iter()) {
        let ds = go_expr(g, de)?;
        let _ = write!(decls, "{dv} := int(DafnyInt({ds}).Int64()); ");
    }
    let tot_v = g.ctx.fresh_tmp("_tot");
    let a_v = g.ctx.fresh_tmp("_a");
    let _ = write!(
        decls,
        "{tot_v} := {}; {a_v} := make([]any, {tot_v}); ",
        dim_vars.join(" * ")
    );
    let idx_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_i{i}")))
        .collect();
    let p_v = g.ctx.fresh_tmp("_pos");
    let _ = write!(decls, "{p_v} := 0; ");
    let mut loops = String::new();
    for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()) {
        let _ = write!(loops, "for {iv} := 0; {iv} < {dv}; {iv}++ {{ ");
    }
    if let Some(e) = init
        && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let f_v = g.ctx.fresh_tmp("_f");
        let fs = go_expr(g, e)?;
        let _ = write!(decls, "{f_v} := DafnyForce({fs}).(*DafnyFn); ");
        let args_s: Vec<String> = idx_vars
            .iter()
            .map(|v| format!("big.NewInt(int64({v}))"))
            .collect();
        let _ = write!(
            loops,
            "{a_v}[{p_v}] = {f_v}.Apply({}); {p_v}++; ",
            args_s.join(", ")
        );
    } else {
        let val = go_default(g, elem_ty)?;
        let _ = write!(loops, "{a_v}[{p_v}] = {val}; {p_v}++; ");
    }
    loops.push_str(&"} ".repeat(dims.len()));
    let body_s = format!(
        "{decls}{loops}; return &DafnyArray{{Data: {a_v}, Dims: []int{{{}}}}}",
        dim_vars.join(", ")
    );
    Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
}

fn go_control_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = go_expr(g, cond)?;
            let ts = go_expr(g, then_branch)?;
            let es = go_expr(g, else_branch)?;
            let body_s = format!("if DafnyBool({cs}) {{ return {ts} }}; return {es}");
            Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return go_let_such_that(g, expr, vars, rhs, body);
            }
            let mut decls = String::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = go_expr(g, r)?;
                let _ = write!(decls, "var {vn} any = {rs}; _ = {vn}; ");
            }
            let bs = go_expr(g, body)?;
            if decls.is_empty() {
                Ok(bs)
            } else {
                let body_s = format!("{decls}return {bs}");
                Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body_s))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => go_match_expr(g, expr, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            let exec_p: Vec<&VarDeclHir> = params.iter().filter(|p| !p.is_ghost).collect();
            let la_v = g.ctx.fresh_tmp("_la");
            let mut decls = String::new();
            for (i, p) in exec_p.iter().enumerate() {
                let pn = g.ctx.local_name(p);
                let _ = write!(decls, "var {pn} any = {la_v}[{i}]; _ = {pn}; ");
            }
            let bs = go_expr(g, body)?;
            let disp = go_arrow_disp(g, &expr.ty);
            let fn_e =
                format!("NewDafnyFn(func({la_v} []any) any {{ {decls}return {bs} }}, \"{disp}\")");
            Ok(wrap_go_free_captures(g, body, &bound, &fn_e))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt)
            {
                return go_expr(g, inner);
            }
            let emitted = go_capture(g, |g| emit_stmt(g, stmt, &[], None))?;
            let ins = go_expr(g, inner)?;
            let body_s = format!("{}\nreturn {ins}", emitted.trim());
            Ok(wrap_go_iife_by_scan(g, &body_s))
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => go_quantifier(g, expr, *kind, binders, range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => go_comprehension(
            g,
            expr,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in go_control_expr".to_owned()),
    }
}

fn go_match_expr(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = go_expr(g, scrutinee)?;
    let scrut_var = g.ctx.fresh_tmp("_pm");
    let mut body = String::new();
    let _ = write!(
        body,
        "var {scrut_var} any = DafnyForce({sc}); _ = {scrut_var}; "
    );
    for c in cases {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = go_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let bs = go_expr(g, &c.body)?;
        let mut b_decls = String::new();
        for (n, e) in binds {
            let _ = write!(b_decls, "var {n} any = {e}; _ = {n}; ");
        }
        let _ = write!(body, "if {cond} {{ {b_decls}return {bs} }}; ");
    }
    body.push_str("panic(\"non-exhaustive match\")");
    Ok(wrap_go_iife_captures(g, expr, &HashSet::new(), &body))
}

pub(crate) fn go_is_type_expr(
    g: &mut GoGen<'_>,
    val_s: &str,
    src_ty: &Ty,
    target: &Ty,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let src_u = cp.unwrap_ty(src_ty);
    let tgt_u = cp.unwrap_ty(target);
    let v_name = g.ctx.fresh_tmp("_v");
    let tmp_id = LocalId(
        cp.program
            .next_local_id
            .saturating_add(u32::try_from(g.ctx.tmp_counter).unwrap_or(0))
            .saturating_add(1),
    );
    g.ctx.tmp_counter += 1;
    let prev_local = g.ctx.locals.insert(tmp_id, v_name.clone());

    let mut conds = Vec::new();
    match tgt_u {
        Ty::Class { id, nullable, .. } | Ty::Trait { id, nullable, .. } => {
            let tname = escape_string_lit(&g.ctx.ty_name(*id), false);
            conds.push(format!("DafnyIsTypeObj({v_name}, \"{tname}\", {nullable})"));
        }
        Ty::Datatype { id, .. } if !matches!(src_u, Ty::Datatype { .. }) => {
            let tname = escape_string_lit(&g.ctx.ty_name(*id), false);
            conds.push(format!("DafnyIsTypeObj({v_name}, \"{tname}\", false)"));
        }
        Ty::Object { nullable: false }
        | Ty::Array {
            nullable: false, ..
        } => {
            conds.push(format!("({v_name} != nil)"));
        }
        Ty::BitVec(w) => {
            if *w == 0 {
                conds.push(format!("(DafnyInt({v_name}).Sign() == 0)"));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}).Sign() >= 0 && DafnyInt({v_name}).Cmp(new(big.Int).Lsh(big.NewInt(1), {w})) < 0)"
                ));
            }
        }
        Ty::Char if !matches!(src_u, Ty::Char) => {
            if g.unicode_char {
                conds.push(format!(
                    "(DafnyInt({v_name}).Sign() >= 0 && DafnyInt({v_name}).Cmp(big.NewInt(0x10FFFF)) <= 0 && !(DafnyInt({v_name}).Cmp(big.NewInt(0xD800)) >= 0 && DafnyInt({v_name}).Cmp(big.NewInt(0xDFFF)) <= 0))"
                ));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}).Sign() >= 0 && DafnyInt({v_name}).Cmp(big.NewInt(0xFFFF)) <= 0)"
                ));
            }
        }
        _ => {}
    }
    for c in binder_type_constraints(cp, tmp_id, &v_name, target)? {
        conds.push(format!("DafnyBool({})", go_expr(g, &c)?));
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

    let body_s = if matches!(src_u, Ty::Real)
        && matches!(
            tgt_u,
            Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_) | Ty::Char
        ) {
        let r_name = g.ctx.fresh_tmp("_r");
        format!(
            "{r_name}, _ok := DafnyForce({val_s}).(DafnyReal); if !_ok || new(big.Int).Rem({r_name}.Num, {r_name}.Den).Sign() != 0 {{ return false }}; var {v_name} any = new(big.Int).Quo({r_name}.Num, {r_name}.Den); _ = {v_name}; return {check_s}"
        )
    } else if matches!(src_u, Ty::Char)
        && matches!(tgt_u, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_))
    {
        format!(
            "var {v_name} any = big.NewInt(int64(DafnyCharCode({val_s}))); _ = {v_name}; return {check_s}"
        )
    } else if !matches!(src_u, Ty::Real) && matches!(tgt_u, Ty::Real) {
        format!("var {v_name} any = DafnyAsReal({val_s}); _ = {v_name}; return {check_s}")
    } else {
        format!("var {v_name} any = {val_s}; _ = {v_name}; return {check_s}")
    };
    Ok(format!("DafnyBool({})", wrap_go_iife_by_scan(g, &body_s)))
}

#[allow(clippy::too_many_lines)]
fn go_binary_parts(
    cp: &CompiledProgram<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    rty_raw: &Ty,
    res_ty_raw: &Ty,
) -> Result<String, String> {
    let lty = cp.unwrap_ty(lty_raw);
    let rty = cp.unwrap_ty(rty_raw);
    let res_ty = cp.unwrap_ty(res_ty_raw);
    let bv_mask = |expr_s: String| match res_ty {
        Ty::BitVec(w) => format!("DafnyBvMask(DafnyInt({expr_s}), {w})"),
        _ => expr_s,
    };
    let is_prim_int = |ty: &Ty| matches!(ty, Ty::Int | Ty::Nat);
    if matches!(lty, Ty::Fp32 | Ty::Fp64) {
        let (cast, is_f32) = if *lty == Ty::Fp32 {
            ("DafnyF32", true)
        } else {
            ("DafnyF64", false)
        };
        let fp_op = match op {
            BinOp::Add => Some("+"),
            BinOp::Sub => Some("-"),
            BinOp::Mul => Some("*"),
            BinOp::Div => Some("/"),
            BinOp::Eq | BinOp::Equiv => Some("=="),
            BinOp::Neq => Some("!="),
            BinOp::Lt => Some("<"),
            BinOp::Le => Some("<="),
            BinOp::Gt => Some(">"),
            BinOp::Ge => Some(">="),
            _ => None,
        };
        if let Some(sym) = fp_op {
            let _ = is_f32;
            return Ok(format!("({cast}({ls}) {sym} {cast}({rs}))"));
        }
    }
    match op {
        BinOp::Equiv | BinOp::Eq if matches!(lty, Ty::Bool) && matches!(rty, Ty::Bool) => {
            Ok(format!("(DafnyBool({ls}) == DafnyBool({rs}))"))
        }
        BinOp::Neq if matches!(lty, Ty::Bool) && matches!(rty, Ty::Bool) => {
            Ok(format!("(DafnyBool({ls}) != DafnyBool({rs}))"))
        }
        BinOp::Equiv | BinOp::Eq => Ok(format!("DafnyEq({ls}, {rs})")),
        BinOp::Neq => Ok(format!("(!DafnyEq({ls}, {rs}))")),
        BinOp::Implies => Ok(format!("(!DafnyBool({ls}) || DafnyBool({rs}))")),
        BinOp::Explies => Ok(format!("(!DafnyBool({rs}) || DafnyBool({ls}))")),
        BinOp::And => Ok(format!("(DafnyBool({ls}) && DafnyBool({rs}))")),
        BinOp::Or => Ok(format!("(DafnyBool({ls}) || DafnyBool({rs}))")),
        BinOp::Lt if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).Cmp(DafnyInt({rs})) < 0)"))
        }
        BinOp::Le if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).Cmp(DafnyInt({rs})) <= 0)"))
        }
        BinOp::Gt if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).Cmp(DafnyInt({rs})) > 0)"))
        }
        BinOp::Ge if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).Cmp(DafnyInt({rs})) >= 0)"))
        }
        BinOp::Lt => Ok(format!("DafnyLess({ls}, {rs}, false)")),
        BinOp::Le => Ok(format!("DafnyLess({ls}, {rs}, true)")),
        BinOp::Gt => Ok(format!("DafnyLess({rs}, {ls}, false)")),
        BinOp::Ge => Ok(format!("DafnyLess({rs}, {ls}, true)")),
        BinOp::Disjoint => Ok(format!("DafnyDisjoint({ls}, {rs})")),
        BinOp::In => Ok(format!("DafnyHas({rs}, {ls})")),
        BinOp::NotIn => Ok(format!("(!DafnyHas({rs}, {ls}))")),
        BinOp::Add => Ok(bv_mask(format!("DafnyAdd({ls}, {rs})"))),
        BinOp::Sub => Ok(bv_mask(format!("DafnySub({ls}, {rs})"))),
        BinOp::Mul => Ok(bv_mask(format!("DafnyMul({ls}, {rs})"))),
        BinOp::Div => Ok(format!("DafnyDiv({ls}, {rs})")),
        BinOp::Mod => Ok(
            native_ints::signed_width_with_minimum(cp, lty_raw).map_or_else(
                || format!("DafnyMod({ls}, {rs})"),
                |width| format!("DafnyModNative({ls}, {rs}, {width})"),
            ),
        ),
        BinOp::ShiftLeft => Ok(bv_mask(format!(
            "new(big.Int).Lsh(DafnyInt({ls}), uint(DafnyInt({rs}).Int64()))"
        ))),
        BinOp::ShiftRight => Ok(bv_mask(format!(
            "new(big.Int).Rsh(DafnyInt({ls}), uint(DafnyInt({rs}).Int64()))"
        ))),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            let rot = if op == BinOp::BvRotateLeft {
                "DafnyBvRotl"
            } else {
                "DafnyBvRotr"
            };
            let w = match lty {
                Ty::BitVec(w) => *w,
                _ => 0,
            };
            Ok(format!("{rot}({ls}, {rs}, {w})"))
        }
        BinOp::BitAnd => Ok(bv_mask(format!(
            "new(big.Int).And(DafnyInt({ls}), DafnyInt({rs}))"
        ))),
        BinOp::BitOr => Ok(bv_mask(format!(
            "new(big.Int).Or(DafnyInt({ls}), DafnyInt({rs}))"
        ))),
        BinOp::BitXor => Ok(bv_mask(format!(
            "new(big.Int).Xor(DafnyInt({ls}), DafnyInt({rs}))"
        ))),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            Err("decreases relation operator is not supported in executable Go codegen".to_owned())
        }
    }
}
