use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, NewtypeHir, TraitHir,
    TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, JAVA_RESERVED, LoopFrame, NamingConfig, chain_lefts,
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
use crate::java_domain::{
    emit_java_forall, emit_java_such_that_stmt, java_comprehension, java_let_such_that,
    java_quantifier,
};
use crate::java_runtime::{JAVA_PRELUDE, clean_java_int_lit, java_ident, java_string_lit};
use crate::native_ints::native_type;
use crate::test_main::{TestSyntax, TestTarget, emit_tests};

const JAVA_CFG: NamingConfig = NamingConfig {
    reserved: JAVA_RESERVED,
    main_name: "DafnyMain",
    indent_unit: "    ",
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

pub(crate) struct JavaGen<'a> {
    pub(crate) ctx: CodegenCtx<'a>,
    ghost_locals: HashSet<LocalId>,
    abstract_dead: HashSet<DefId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    unicode_char: bool,
}

fn java_method_name(g: &JavaGen<'_>, mid: DefId) -> String {
    let raw = g.ctx.method_name(mid);
    if let Some(m) = g.ctx.cp.methods.get(&mid).copied()
        && let Some(oid) = m.enclosing_datatype
        && g.ctx.ty_name(oid) == raw
    {
        return format!("_m_{raw}");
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

fn collect_java_captures(
    g: &JavaGen<'_>,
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

fn collect_java_captures_all_locals(g: &JavaGen<'_>, code: &str) -> Vec<String> {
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

fn push_this_capture(g: &JavaGen<'_>, code: &str, caps: &mut Vec<String>) {
    if g.this_override.as_deref() == Some("_dafny_this")
        && contains_ident_token(code, "_dafny_this")
        && !caps.iter().any(|c| c == "_dafny_this")
    {
        caps.push("_dafny_this".to_owned());
    }
}

fn wrap_java_with_caps(caps: &[String], body_s: &str, as_expr: bool) -> String {
    if caps.is_empty() {
        return if as_expr {
            body_s.to_owned()
        } else {
            format!("((DafnyThunk) (() -> {{ {body_s} }})).get()")
        };
    }
    let c_params: Vec<String> = caps.iter().map(|c| format!("final Object {c}")).collect();
    let c_args = caps.join(", ");
    if as_expr {
        format!(
            "new Object() {{ Object _run({}) {{ return {body_s}; }} }}._run({c_args})",
            c_params.join(", ")
        )
    } else {
        format!(
            "new Object() {{ Object _run({}) {{ {body_s} }} }}._run({c_args})",
            c_params.join(", ")
        )
    }
}

pub(crate) fn wrap_java_thunk_captures(
    g: &JavaGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    body_s: &str,
) -> String {
    let caps = collect_java_captures(g, node, bound, body_s);
    wrap_java_with_caps(&caps, body_s, false)
}

fn wrap_java_free_captures(
    g: &JavaGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    inner_expr: &str,
) -> String {
    let caps = collect_java_captures(g, node, bound, inner_expr);
    wrap_java_with_caps(&caps, inner_expr, true)
}

fn wrap_java_thunk_by_scan(g: &JavaGen<'_>, body_s: &str) -> String {
    let caps = collect_java_captures_all_locals(g, body_s);
    wrap_java_with_caps(&caps, body_s, false)
}

fn java_this(g: &JavaGen<'_>) -> String {
    g.this_override.as_deref().unwrap_or("this").to_owned()
}

/// Java type that the receiver of a member of `owner` is cast to.
fn java_owner_type(g: &JavaGen<'_>, owner: Option<DefId>) -> String {
    owner.map_or_else(
        || "Object".to_owned(),
        |eid| {
            if g.ctx.cp.traits.contains_key(&eid) {
                format!("I_{}", g.ctx.ty_name(eid))
            } else {
                g.ctx.ty_name(eid)
            }
        },
    )
}

/// Receiver expression for an instance member of `owner`.
fn java_cast_receiver(
    g: &mut JavaGen<'_>,
    owner: Option<DefId>,
    receiver: Option<&TypedExpr>,
) -> Result<String, String> {
    let owner = java_owner_type(g, owner);
    Ok(if let Some(rec) = receiver {
        format!("(({owner}) DafnyForce({}))", java_expr(g, rec)?)
    } else if let Some(ovr) = &g.this_override {
        format!("(({owner}) DafnyForce({ovr}))")
    } else {
        "this".to_owned()
    })
}

/// Owner type used to assign through a field, and whether it needs the trait setter.
pub(crate) fn java_field_owner(g: &JavaGen<'_>, receiver_ty: &Ty) -> (String, bool) {
    match g.ctx.cp.unwrap_ty(receiver_ty) {
        Ty::Class { id, .. } => (g.ctx.ty_name(*id), false),
        Ty::Trait { id, .. } => (format!("I_{}", g.ctx.ty_name(*id)), true),
        _ => ("Object".to_owned(), false),
    }
}

fn is_string_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(
        cp.unwrap_ty(ty),
        Ty::Seq(inner) if matches!(cp.unwrap_ty(inner), Ty::Char)
    )
}

pub(crate) fn java_exprs<'e>(
    g: &mut JavaGen<'_>,
    exprs: impl IntoIterator<Item = &'e TypedExpr>,
) -> Result<Vec<String>, String> {
    exprs.into_iter().map(|e| java_expr(g, e)).collect()
}

fn java_declare(g: &mut JavaGen<'_>, name: &str, val: &str) {
    g.ctx.line(&format!("Object {name} = {val};"));
}

fn java_declare_default(g: &mut JavaGen<'_>, v: &VarDeclHir) -> Result<String, String> {
    let name = g.ctx.local_name(v);
    let def = java_default(g, &v.ty)?;
    java_declare(g, &name, &def);
    Ok(name)
}

/// Run `f` against a fresh writer and return what it emitted.
pub(crate) fn java_capture<'a>(
    g: &mut JavaGen<'a>,
    f: impl FnOnce(&mut JavaGen<'a>) -> Result<(), String>,
) -> Result<String, String> {
    let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 128));
    let res = f(g);
    let w = std::mem::replace(&mut g.ctx.writer, saved);
    res?;
    Ok(w.finish())
}

/// Parameter declarations for the auto-initialised type parameters in `tps`.
fn td_param_decls(tps: &[TypeParamHir]) -> impl Iterator<Item = String> + '_ {
    tps.iter()
        .filter(|tp| tp.is_auto_init)
        .map(|tp| format!("Object _td_{}", tp.id))
}

/// Like `td_param_decls`, also making each `_td_N` the default of its type parameter.
fn bind_td_params(g: &mut JavaGen<'_>, tps: &[TypeParamHir]) -> Vec<String> {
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

/// Emit a complete self-contained Java 17 file.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_java(
    cp: &CompiledProgram<'_>,
    opts: &CodegenOptions,
    class_name: &str,
) -> Result<String, String> {
    let mut g = JavaGen {
        ctx: CodegenCtx::new(cp, JAVA_CFG),
        ghost_locals: HashSet::new(),
        abstract_dead: compute_abstract_bodyless_callers(cp),
        type_param_defaults: HashMap::new(),
        this_override: None,
        tail_target: None,
        unicode_char: opts.unicode_char,
    };
    g.ctx.line("import java.math.BigInteger;");
    g.ctx.line("import java.util.*;");
    g.ctx.blank();
    g.ctx.line(&format!("public class {class_name} {{"));
    g.ctx.indent();
    g.ctx.writer.push_str(JAVA_PRELUDE);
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
            emit_function_ex(&mut g, f, false, false, None)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none()
            && g.ctx.is_method_emitted(m)
            && !g.abstract_dead.contains(&m.id)
        {
            emit_method_ex(&mut g, m, false, false, None)?;
        }
    }

    emit_java_main(&mut g, opts)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(g.ctx.writer.finish())
}

fn emit_top_consts(g: &mut JavaGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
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
        g.ctx.line(&format!("public static Object {name};"));
    }
    g.ctx.line("static {");
    g.ctx.indent();
    g.ctx.line(&format!(
        "_optimizeWrappers = {};",
        opts.optimize_erasable_datatype_wrappers
    ));
    g.ctx
        .line(&format!("_unicodeChar = {};", opts.unicode_char));
    for c in &ordered {
        let name = g.ctx.const_name(c.id);
        let val = java_const_value(g, c)?;
        g.ctx.line(&format!("{name} = {val};"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn java_const_value(g: &mut JavaGen<'_>, c: &ConstHir) -> Result<String, String> {
    match &c.init {
        Some(e) => java_expr(g, e),
        None => java_default(g, &c.ty),
    }
}

/// Emit the `_const_{name}` accessors for the static consts of a generic type.
fn emit_static_consts(
    g: &mut JavaGen<'_>,
    owner: DefId,
    tps: &[TypeParamHir],
) -> Result<(), String> {
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let td_s = bind_td_params(g, tps).join(", ");
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && c.is_static && c.enclosing_type == Some(owner) {
            let fname = java_ident(&c.name);
            let val = java_const_value(g, c)?;
            g.ctx.line(&format!(
                "public static Object _const_{fname}({td_s}) {{ return {val}; }}"
            ));
        }
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

/// Whether a type of the program or the text of the runtime uses the class name `name`.
pub(crate) fn is_name_used(cp: &CompiledProgram<'_>, name: &str) -> bool {
    let ctx = CodegenCtx::new(cp, JAVA_CFG);
    ctx.type_names
        .values()
        .any(|n| n == name || n.strip_prefix("I_") == Some(name))
        || JAVA_PRELUDE
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|word| word == name)
}

impl<'a> TestTarget<'a> for JavaGen<'a> {
    const SYNTAX: TestSyntax = TestSyntax {
        begin: r"boolean _success = true;",
        try_open: r"try {",
        catch: &[
            r"} catch (DafnyHalt _e) {",
            r#"    System.out.print("FAILED\n\t" + _e.getMessage() + "\n");"#,
            r"    _success = false;",
            r"}",
        ],
        if_open: (r"if (DafnyBool(", r")) {"),
        if_else: r"} else {",
        if_close: r"}",
        fail: r"_success = false;",
        finish: (r#"if (!_success) throw new DafnyHalt(""#, r#"");"#),
    };

    fn ctx(&mut self) -> &mut CodegenCtx<'a> {
        &mut self.ctx
    }

    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String> {
        emit_stmt_seq(self, stmts, &[], false)
    }

    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String> {
        java_expr(self, e)
    }
}

fn emit_java_main(g: &mut JavaGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    g.ctx.line("public static void main(String[] args) {");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("DafnyRunMain(() -> {");
        g.ctx.indent();
        emit_tests(g)?;
        g.ctx.dedent();
        g.ctx.line("});");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        let mname = g.ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "DafnyMainArgs(args)"
        } else {
            ""
        };
        let callee = match main_m.enclosing_datatype {
            Some(cid) if main_m.is_static => format!("{}.{mname}", g.ctx.ty_name(cid)),
            Some(cid) => format!("new {}().{mname}", g.ctx.ty_name(cid)),
            None => mname,
        };
        g.ctx
            .line(&format!("DafnyRunMain(() -> {{ {callee}({arg}); }});"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_datatype(g: &mut JavaGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(g.ctx.cp, dt);
    let traits = collect_transitive_traits(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params));
    let mut rt_types = vec![format!("\"{}\"", escape_string_lit(&dt_name, false))];
    let mut iface_list = Vec::new();
    for (tr, _) in &traits {
        let tn = g.ctx.ty_name(tr.id);
        rt_types.push(format!("\"{}\"", escape_string_lit(&tn, false)));
        iface_list.push(format!("I_{tn}"));
    }
    let impls = if iface_list.is_empty() {
        String::new()
    } else {
        format!(" implements {}", iface_list.join(", "))
    };

    let mut all_fields = BTreeSet::new();
    for ctor in &dt.ctors {
        for p in &ctor.params {
            if !p.is_ghost {
                all_fields.insert(java_ident(&p.name));
            }
        }
    }

    g.ctx.line(&format!(
        "public abstract static class {dt_name} extends DafnyDt{impls} {{"
    ));
    g.ctx.indent();
    g.ctx.line(&format!(
        "public static final Set<String> _rtTypes = new HashSet<>(Arrays.asList({}));",
        rt_types.join(", ")
    ));
    g.ctx
        .line("@Override public Set<String> _dafnyTypes() { return _rtTypes; }");
    for fname in &all_fields {
        g.ctx
            .line(&format!("public Object _get_{fname}() {{ return null; }}"));
    }
    emit_datatype_consts(g, dt)?;
    emit_datatype_members(g, dt, &traits)?;
    for ctor in &dt.ctors {
        emit_datatype_ctor(g, dt, &dt_name, ctor, unwrapped);
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_datatype_members(
    g: &mut JavaGen<'_>,
    dt: &DatatypeHir,
    traits: &[(&TraitHir, Vec<Ty>)],
) -> Result<(), String> {
    let mut seen_fns = HashSet::new();
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            seen_fns.insert(g.ctx.fn_name(*fid));
            emit_function_ex(g, f, true, false, None)?;
        }
    }
    let mut seen_methods = HashSet::new();
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            seen_methods.insert(g.ctx.method_name(*mid));
            emit_method_ex(g, m, true, false, None)?;
        }
    }
    for (tr, _) in traits {
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && seen_fns.insert(g.ctx.fn_name(*fid))
            {
                emit_function_ex(g, f, true, false, None)?;
            }
        }
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && seen_methods.insert(g.ctx.method_name(*mid))
            {
                emit_method_ex(g, m, true, false, None)?;
            }
        }
    }
    Ok(())
}

fn emit_datatype_ctor(
    g: &mut JavaGen<'_>,
    dt: &DatatypeHir,
    dt_name: &str,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    unwrapped: bool,
) {
    let cname = format!("_C_{}", java_ident(&ctor.name));
    let raw_cname = escape_string_lit(&ctor.name, false);
    let display_name = escape_string_lit(&dt_ctor_display_name(dt, ctor), false);
    let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
    let fields: Vec<String> = non_ghost.iter().map(|p| java_ident(&p.name)).collect();
    let str_fields: Vec<String> = non_ghost
        .iter()
        .filter(|p| is_string_ty(g.ctx.cp, &p.ty))
        .map(|p| format!("\"{}\"", escape_string_lit(&java_ident(&p.name), false)))
        .collect();
    let fnames_lit: Vec<String> = fields
        .iter()
        .map(|f| format!("\"{}\"", escape_string_lit(f, false)))
        .collect();
    let ctor_params: Vec<String> = fields.iter().map(|f| format!("Object {f}")).collect();
    let ctor_assigns: Vec<String> = fields.iter().map(|f| format!("this.{f} = {f};")).collect();
    let field_vals = fields
        .iter()
        .map(|f| format!("this.{f}"))
        .collect::<Vec<_>>()
        .join(", ");

    g.ctx.line(&format!(
        "public static final class {cname} extends {dt_name} {{"
    ));
    g.ctx.indent();
    g.ctx.line(&format!(
        "@Override public String _dafnyDt() {{ return \"{}\"; }}",
        escape_string_lit(dt_name, false)
    ));
    g.ctx.line(&format!(
        "@Override public String _tag() {{ return \"{raw_cname}\"; }}"
    ));
    let tag_index = dt.ctors.iter().position(|c| std::ptr::eq(c, ctor));
    g.ctx.line(&format!(
        "@Override public int _tagIndex() {{ return {}; }}",
        tag_index.unwrap_or(0)
    ));
    g.ctx.line(&format!(
        "@Override public String _display() {{ return \"{display_name}\"; }}"
    ));
    g.ctx.line(&format!(
        "@Override public boolean _unwrapped() {{ return {unwrapped}; }}"
    ));
    g.ctx.line(&format!(
        "@Override public boolean _isCo() {{ return {}; }}",
        dt.is_codatatype
    ));
    g.ctx.line(&format!(
        "private static final Set<String> _STR_FIELDS = new HashSet<>(Arrays.asList({}));",
        str_fields.join(", ")
    ));
    g.ctx.line(&format!(
        "private static final String[] _FIELD_NAMES = new String[]{{ {} }};",
        fnames_lit.join(", ")
    ));
    g.ctx
        .line("@Override public Set<String> _strFields() { return _STR_FIELDS; }");
    g.ctx
        .line("@Override public String[] _fieldNames() { return _FIELD_NAMES; }");
    for f in &fields {
        g.ctx.line(&format!("public final Object {f};"));
        g.ctx.line(&format!(
            "@Override public Object _get_{f}() {{ return this.{f}; }}"
        ));
    }
    g.ctx.line(&format!(
        "public {cname}({}) {{ {} }}",
        ctor_params.join(", "),
        ctor_assigns.join(" ")
    ));
    g.ctx.line(&format!(
        "@Override public Object[] _fieldValues() {{ return new Object[]{{ {field_vals} }}; }}"
    ));
    emit_datatype_update(g, &cname, &fields);
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_update(g: &mut JavaGen<'_>, cname: &str, fields: &[String]) {
    if fields.is_empty() {
        g.ctx
            .line("@Override public DafnyDt _dafnyUpdate(DafnyPair... updates) { return this; }");
        return;
    }
    let args: Vec<String> = fields.iter().map(|f| format!("_next_{f}")).collect();
    g.ctx
        .line("@Override public DafnyDt _dafnyUpdate(DafnyPair... updates) {");
    g.ctx.indent();
    for f in fields {
        g.ctx.line(&format!("Object _next_{f} = this.{f};"));
    }
    g.ctx.line("for (DafnyPair _up : updates) {");
    g.ctx.indent();
    for f in fields {
        let f_esc = escape_string_lit(f, false);
        g.ctx.line(&format!(
            "if (_up.key.equals(\"{f_esc}\")) _next_{f} = _up.val;"
        ));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx
        .line(&format!("return new {cname}({});", args.join(", ")));
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_consts(g: &mut JavaGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let td_s = bind_td_params(g, &dt.type_params).join(", ");
    for c in &g.ctx.cp.program.consts {
        if c.is_ghost || c.enclosing_type != Some(dt.id) {
            continue;
        }
        if c.is_static && enclosing_takes_tp_args(g.ctx.cp, dt.id, true) {
            let fname = java_ident(&c.name);
            let val = java_const_value(g, c)?;
            g.ctx.line(&format!(
                "public static Object _const_{fname}({td_s}) {{ return {val}; }}"
            ));
        } else if !c.is_static && is_instance_ref_const(g.ctx.cp, c.id).is_some() {
            let fname = java_ident(&c.name);
            let prev_this = g.this_override.replace("_dafny_this".to_owned());
            let val = java_const_value(g, c)?;
            g.this_override = prev_this;
            g.ctx.line(&format!(
                "public Object _get_{fname}({td_s}) {{ Object _dafny_this = this; return {val}; }}"
            ));
        }
    }
    for (c, tr, tr_args) in
        collect_inherited_consts(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params))
    {
        for (tp, arg) in tr.type_params.iter().zip(&tr_args) {
            if tp.is_auto_init {
                let td = java_default(g, arg)?;
                g.type_param_defaults.insert(tp.id, td);
            }
        }
        let fname = java_ident(&c.name);
        let prev_this = g.this_override.replace("_dafny_this".to_owned());
        let val = java_const_value(g, c)?;
        g.this_override = prev_this;
        g.ctx.line(&format!(
            "public Object _get_{fname}() {{ Object _dafny_this = this; return {val}; }}"
        ));
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_trait(g: &mut JavaGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    emit_trait_interface(g, tr, &tname);
    g.ctx.line(&format!("public static final class {tname} {{"));
    g.ctx.indent();
    if enclosing_takes_tp_args(g.ctx.cp, tr.id, true) {
        emit_static_consts(g, tr.id, &tr.type_params)?;
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && f.is_static
            && g.ctx.is_fn_emitted(f)
        {
            emit_function_ex(g, f, true, false, None)?;
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && m.is_static
            && g.ctx.is_method_emitted(m)
        {
            emit_method_ex(g, m, true, false, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_trait_interface(g: &mut JavaGen<'_>, tr: &TraitHir, tname: &str) {
    let mut parents = vec!["IDafnyTyped".to_owned()];
    let mut seen_parents = HashSet::new();
    for ext in &tr.extends {
        if let Ty::Trait { id, .. } = g.ctx.cp.unwrap_ty(ext)
            && *id != tr.id
            && seen_parents.insert(*id)
        {
            parents.push(format!("I_{}", g.ctx.ty_name(*id)));
        }
    }
    g.ctx.line(&format!(
        "public interface I_{tname} extends {} {{",
        parents.join(", ")
    ));
    g.ctx.indent();
    for fld in &tr.fields {
        if !fld.is_ghost {
            let fname = java_ident(&fld.name);
            g.ctx.line(&format!("Object _get_{fname}();"));
            g.ctx.line(&format!("void _set_{fname}(Object v);"));
        }
    }
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && !c.is_static && c.enclosing_type == Some(tr.id) {
            let cname = java_ident(&c.name);
            let ps = td_param_decls(owner_td_params(g.ctx.cp, Some(tr.id), false))
                .collect::<Vec<_>>()
                .join(", ");
            g.ctx.line(&format!("Object _get_{cname}({ps});"));
        }
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && !f.is_ghost
            && !f.is_static
        {
            let fname = g.ctx.fn_name(f.id);
            let ps = java_iface_params(&f.type_params, &f.params);
            g.ctx.line(&format!("Object {fname}({ps});"));
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && !m.is_ghost
            && !m.is_static
        {
            let mname = java_method_name(g, m.id);
            let ps = java_iface_params(&m.type_params, &m.params);
            let rty = if m.returns.iter().any(|r| !r.is_ghost) {
                "Object"
            } else {
                "void"
            };
            g.ctx.line(&format!("{rty} {mname}({ps});"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn java_iface_params(type_params: &[TypeParamHir], params: &[VarDeclHir]) -> String {
    td_param_decls(type_params)
        .chain(
            params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| format!("Object {}", java_ident(&p.name))),
        )
        .collect::<Vec<_>>()
        .join(", ")
}

fn emit_newtype(g: &mut JavaGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    let nname = g.ctx.ty_name(nt.id);
    g.ctx.line(&format!("public static final class {nname} {{"));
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

fn emit_class(g: &mut JavaGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    let traits = collect_class_traits(g.ctx.cp, cls);
    let mut ifaces = vec!["IDafnyTyped".to_owned()];
    for tr in &traits {
        ifaces.push(format!("I_{}", g.ctx.ty_name(tr.id)));
    }
    g.ctx.line(&format!(
        "public static class {cname} implements {} {{",
        ifaces.join(", ")
    ));
    g.ctx.indent();
    let class_tds = emit_class_ctor(g, cls, &cname, &traits)?;
    emit_class_members(g, cls, &traits, &class_tds)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class_ctor(
    g: &mut JavaGen<'_>,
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
    let mut rt_types = vec![format!("\"{}\"", escape_string_lit(cname, false))];
    for tr in traits {
        rt_types.push(format!(
            "\"{}\"",
            escape_string_lit(&g.ctx.ty_name(tr.id), false)
        ));
    }
    g.ctx.line(&format!(
        "public static final Set<String> _rtTypes = new HashSet<>(Arrays.asList({}));",
        rt_types.join(", ")
    ));
    g.ctx
        .line("@Override public Set<String> _dafnyTypes() { return _rtTypes; }");
    g.ctx.line(&format!(
        "@Override public String toString() {{ return \"{display_esc}\"; }}"
    ));

    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("public Object _td_{};", tp.id));
            ctor_td_params.push(format!("Object _td_{}", tp.id));
            let fref = format!("this._td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, fref.clone());
            td_map.insert(tp.id, fref);
        }
    }
    let identity_args = identity_type_args(&cls.type_params);
    let mut tr_td_inits = Vec::new();
    for (tr, tr_args) in collect_transitive_traits(g.ctx.cp, cls.id, &identity_args) {
        for (tr_tp, arg) in tr.type_params.iter().zip(tr_args.iter()) {
            if tr_tp.is_auto_init {
                g.ctx.line(&format!("public Object _td_{};", tr_tp.id));
                let val = java_default(g, arg)?;
                tr_td_inits.push((tr_tp.id, val));
                let fref = format!("this._td_{}", tr_tp.id);
                g.type_param_defaults.insert(tr_tp.id, fref.clone());
                td_map.insert(tr_tp.id, fref);
            }
        }
    }
    let mut seen_fields = HashSet::new();
    let mut field_inits = Vec::new();
    for fld in cls
        .fields
        .iter()
        .chain(traits.iter().flat_map(|t| t.fields.iter()))
    {
        if !fld.is_ghost {
            let fname = java_ident(&fld.name);
            if seen_fields.insert(fname.clone()) {
                emit_java_field(g, &fname);
                let fdef = java_default(g, &fld.ty)?;
                field_inits.push((fname, fdef));
            }
        }
    }
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_none()
        }) {
            let fname = java_ident(&c.name);
            if seen_fields.insert(fname.clone()) {
                emit_java_field(g, &fname);
                let val = java_default(g, &c.ty)?;
                field_inits.push((fname, val));
            }
        }
    }
    emit_class_ctor_body(g, cls, cname, &ctor_td_params, tr_td_inits, field_inits);
    g.type_param_defaults = prev_td;
    Ok(td_map)
}

fn emit_java_field(g: &mut JavaGen<'_>, fname: &str) {
    g.ctx.line(&format!("public Object {fname};"));
    g.ctx.line(&format!(
        "public Object _get_{fname}() {{ return this.{fname}; }}"
    ));
    g.ctx.line(&format!(
        "public void _set_{fname}(Object v) {{ this.{fname} = v; }}"
    ));
}

fn emit_class_ctor_body(
    g: &mut JavaGen<'_>,
    cls: &ClassHir,
    cname: &str,
    ctor_td_params: &[String],
    tr_td_inits: Vec<(u32, String)>,
    field_inits: Vec<(String, String)>,
) {
    g.ctx
        .line(&format!("public {cname}({}) {{", ctor_td_params.join(", ")));
    g.ctx.indent();
    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("this._td_{} = _td_{};", tp.id, tp.id));
        }
    }
    for (tid, val) in tr_td_inits {
        g.ctx.line(&format!("this._td_{tid} = {val};"));
    }
    for (fname, fdef) in field_inits {
        g.ctx.line(&format!("this.{fname} = {fdef};"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_class_members(
    g: &mut JavaGen<'_>,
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
            let fname = java_ident(&c.name);
            if seen_getters.insert(fname.clone())
                && let Some(init) = &c.init
            {
                let prev_this = g.this_override.replace("_dafny_this".to_owned());
                let val = java_expr(g, init)?;
                g.this_override = prev_this;
                g.ctx.line(&format!(
                    "public Object _get_{fname}() {{ Object _dafny_this = this; return {val}; }}"
                ));
            }
        }
    }
    g.type_param_defaults = prev_td;

    if enclosing_takes_tp_args(g.ctx.cp, cls.id, true) {
        emit_static_consts(g, cls.id, &cls.type_params)?;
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

fn emit_function_ex(
    g: &mut JavaGen<'_>,
    f: &FunctionHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::replace(
        &mut g.type_param_defaults,
        class_tds.cloned().unwrap_or_default(),
    );
    let fname = g.ctx.fn_name(f.id);
    let mut params = Vec::new();
    let is_static = !in_class || explicit_self || f.is_static;
    if explicit_self {
        params.push("Object _dafny_this".to_owned());
    }
    let owner_tds = owner_td_params(g.ctx.cp, f.enclosing_datatype, f.is_static);
    params.extend(bind_td_params(g, owner_tds));
    params.extend(bind_td_params(g, &f.type_params));
    let mut tail_param_names = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("Object {pn}"));
        }
    }
    let prev_this = if !is_static || explicit_self {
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
    let st = if is_static { "static " } else { "" };
    g.ctx.line(&format!(
        "public {st}Object {fname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    if !is_static {
        g.ctx.line("Object _dafny_this = this;");
    }
    emit_function_body(g, f, &tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn stmts_definitely_return(stmts: &[TypedStmt]) -> bool {
    for stmt in stmts.iter().rev() {
        match &stmt.kind {
            TypedStmtKind::Return { .. } => return true,
            TypedStmtKind::Block(inner) => {
                if stmts_definitely_return(inner) {
                    return true;
                }
            }
            TypedStmtKind::If {
                cond: Some(_),
                then_branch,
                else_branch: Some(el),
            } => {
                return stmts_definitely_return(then_branch)
                    && stmts_definitely_return(std::slice::from_ref(el.as_ref()));
            }
            TypedStmtKind::Assert { .. }
            | TypedStmtKind::Assume { .. }
            | TypedStmtKind::Calc { .. } => {}
            _ => return false,
        }
    }
    false
}

fn emit_function_body(
    g: &mut JavaGen<'_>,
    f: &FunctionHir,
    tail_param_names: &[String],
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            if !rv.is_ghost {
                java_declare_default(g, rv)?;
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
            emit_java_tco_loop(g, |g| emit_stmt_seq(g, stmts, &rets, true))?;
            g.tail_target = prev_tail;
        } else {
            emit_stmt_seq(g, stmts, &rets, false)?;
        }
        if has_tail || !stmts_definitely_return(stmts) {
            if let Some(rv) = &f.return_var
                && !rv.is_ghost
            {
                let rn = g.ctx.local_name(rv);
                g.ctx.line(&format!("return {rn};"));
            } else {
                g.ctx.line("return null;");
            }
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) && !tail_param_names.is_empty() {
            let tt = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            };
            emit_java_tco_loop(g, |g| emit_java_tail_fn_expr(g, body, &tt))?;
            g.ctx.line("return null;");
        } else {
            let b = java_expr(g, body)?;
            g.ctx.line(&format!("return {b};"));
        }
    } else {
        let def = java_default(g, &f.return_ty)?;
        g.ctx.line(&format!("return {def};"));
    }
    Ok(())
}

fn emit_method_ex(
    g: &mut JavaGen<'_>,
    m: &MethodHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::replace(
        &mut g.type_param_defaults,
        class_tds.cloned().unwrap_or_default(),
    );
    let mname = java_method_name(g, m.id);
    let mut params = Vec::new();
    let is_static = !in_class || explicit_self || m.is_static;
    if explicit_self {
        params.push("Object _dafny_this".to_owned());
    }
    let owner_tds = owner_td_params(g.ctx.cp, m.enclosing_datatype, m.is_static);
    params.extend(bind_td_params(g, owner_tds));
    params.extend(bind_td_params(g, &m.type_params));
    let mut tail_param_names = Vec::new();
    for p in &m.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("Object {pn}"));
        }
    }
    let prev_this = if !is_static || explicit_self {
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
    let rty = if rets.is_empty() { "void" } else { "Object" };
    let st = if is_static { "static " } else { "" };
    g.ctx.line(&format!(
        "public {st}{rty} {mname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    if !is_static {
        g.ctx.line("Object _dafny_this = this;");
    }
    emit_method_body(g, m, &rets, tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_method_body(
    g: &mut JavaGen<'_>,
    m: &MethodHir,
    rets: &[&VarDeclHir],
    tail_param_names: Vec<String>,
) -> Result<(), String> {
    for r in rets {
        java_declare_default(g, r)?;
    }
    let needs_tail_ret = if let Some(body) = &m.body {
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        let has_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, m.id, &ret_ids, body);
        if has_tail {
            let prev_tail = g.tail_target.replace(TailTarget {
                id: m.id,
                ret_ids,
                param_names: tail_param_names,
                has_this: !m.is_static,
            });
            emit_java_tco_loop(g, |g| emit_stmt_seq(g, body, &m.returns, true))?;
            g.tail_target = prev_tail;
        } else {
            emit_stmt_seq(g, body, &m.returns, false)?;
        }
        has_tail || !stmts_definitely_return(body)
    } else {
        true
    };
    if needs_tail_ret {
        if rets.len() == 1 {
            let rn = g.ctx.local_name(rets[0]);
            g.ctx.line(&format!("return {rn};"));
        } else if rets.len() > 1 {
            let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
            g.ctx
                .line(&format!("return new Object[]{{ {} }};", rs.join(", ")));
        }
    }
    Ok(())
}

/// Wrap `body` in the `while (_tco)` loop that turns self tail calls into jumps.
fn emit_java_tco_loop<'a>(
    g: &mut JavaGen<'a>,
    body: impl FnOnce(&mut JavaGen<'a>) -> Result<(), String>,
) -> Result<(), String> {
    g.ctx.line("boolean _tco = true;");
    g.ctx.line("while (_tco) {");
    g.ctx.indent();
    g.ctx.line("_tco = false;");
    body(g)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_stmt_seq(
    g: &mut JavaGen<'_>,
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
    g: &mut JavaGen<'_>,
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
            emit_java_tail_continue(g, &tt, receiver.as_ref(), &raw_args)?;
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
            emit_java_tail_continue(g, &tt, receiver, &raw_args)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn emit_java_tail_continue(
    g: &mut JavaGen<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    args: &[&TypedExpr],
) -> Result<(), String> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(java_expr(g, a)?);
    }
    let mut names = tt.param_names.clone();
    if tt.has_this
        && let Some(recv) = receiver
    {
        let rv = java_expr(g, recv)?;
        let this_s = g
            .this_override
            .as_deref()
            .unwrap_or("_dafny_this")
            .to_owned();
        if rv != this_s {
            names.insert(0, this_s);
            vals.insert(0, rv);
        }
    }
    if names.len() == 1 {
        g.ctx.line(&format!("{} = {};", names[0], vals[0]));
    } else if names.len() > 1 {
        let tmps: Vec<String> = names.iter().map(|_| g.ctx.fresh_tmp("_tp")).collect();
        for (tmp, val) in tmps.iter().zip(vals.iter()) {
            g.ctx.line(&format!("Object {tmp} = {val};"));
        }
        for (name, tmp) in names.iter().zip(tmps.iter()) {
            g.ctx.line(&format!("{name} = {tmp};"));
        }
    }
    g.ctx.line("_tco = true;");
    g.ctx.line("continue;");
    Ok(())
}

fn emit_java_tail_fn_expr(
    g: &mut JavaGen<'_>,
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
            emit_java_tail_continue(g, tt, receiver.as_deref(), &raw_args)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = format!("DafnyBool({})", java_expr(g, cond)?);
            g.ctx.line(&format!("if ({cs}) {{"));
            g.ctx.indent();
            emit_java_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            emit_java_tail_fn_expr(g, else_branch, tt)?;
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
                let rs = java_expr(g, r)?;
                java_declare(g, &vn, &rs);
            }
            emit_java_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => emit_java_match_chain(
            g,
            "_pm",
            scrutinee,
            cases.iter().map(|c| (&c.pattern, &c.body)),
            |g, body| emit_java_tail_fn_expr(g, body, tt),
        ),
        _ => {
            let b = java_expr(g, expr)?;
            g.ctx.line(&format!("return {b};"));
            Ok(())
        }
    }
}

pub(crate) fn emit_stmt(
    g: &mut JavaGen<'_>,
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
        return emit_java_labeled(g, lbl.clone(), |g| {
            emit_stmt_inner(g, stmt, all_returns, None)
        });
    }
    emit_stmt_inner(g, stmt, all_returns, dafny_label)
}

/// Emit `body` as a Java labeled block that `break` statements can target.
fn emit_java_labeled<'a>(
    g: &mut JavaGen<'a>,
    dafny_label: String,
    body: impl FnOnce(&mut JavaGen<'a>) -> Result<(), String>,
) -> Result<(), String> {
    let brk = g.ctx.fresh_tmp("_brk");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: Some(dafny_label),
        break_label: brk.clone(),
        continue_label: String::new(),
        is_loop: false,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line(&format!("{brk}: {{"));
    g.ctx.indent();
    let res = body(g);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    res
}

fn emit_stmt_inner(
    g: &mut JavaGen<'_>,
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
    g: &mut JavaGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = format!("DafnyBool({})", java_expr(g, expr)?);
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => print_arg(g, m, true)?,
            };
            let at = escape_string_lit(&g.ctx.cp.halt_prefix(stmt.span), false);
            g.ctx.line(&format!(
                "if (!{es}) throw new DafnyHalt(\"{at}\" + DafnyStrRaw({ms}));"
            ));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            if label.is_none() && *count <= 1 {
                g.ctx.line("break;");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_break_target(label.as_deref(), *count) {
                let lbl = frame.break_label.clone();
                g.ctx.line(&format!("break {lbl};"));
                Ok(())
            } else {
                Err("unresolved `break` target in Java codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if label.is_none() && *count <= 1 {
                g.ctx.line("continue;");
                Ok(())
            } else if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref(), *count) {
                let lbl = frame.continue_label.clone();
                g.ctx.line(&format!("continue {lbl};"));
                Ok(())
            } else {
                Err("unresolved `continue` target in Java codegen".to_owned())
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
                emit_java_such_that_stmt(g, &vars, predicate)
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
            emit_java_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        _ => Ok(()),
    }
}

/// A value as `print` shows it, or as a halt shows it.
fn print_arg(g: &mut JavaGen<'_>, arg: &TypedExpr, erase: bool) -> Result<String, String> {
    let s = java_expr(g, arg)?;
    if print_form(g.ctx.cp, &arg.ty, erase) == PrintForm::Text {
        Ok(format!("DafnyPrintStr({s})"))
    } else if unsigned_native_width(g.ctx.cp, &arg.ty).is_some() {
        // Only here does Dafny print the value without a sign.
        Ok(format!("DafnyInt({s})"))
    } else {
        Ok(s)
    }
}

fn emit_print_stmt(g: &mut JavaGen<'_>, args: &[TypedExpr]) -> Result<(), String> {
    // Dafny prints each value before it calculates the next one.
    for a in args {
        let value = print_arg(g, a, true)?;
        g.ctx.line(&format!("DafnyPrint({value});"));
    }
    Ok(())
}

fn emit_block_stmt(
    g: &mut JavaGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        emit_java_labeled(g, lbl, |g| emit_stmt_seq(g, stmts, all_returns, false))
    } else {
        emit_stmt_seq(g, stmts, all_returns, false)
    }
}

/// Condition of an `if` or `while` guard. Dafny compiles `while *` to a loop that never runs, and
/// `if *` to its `then` branch only when there is an `else` branch, so `*` has the value `star`.
fn java_guard(g: &mut JavaGen<'_>, cond: Option<&TypedExpr>, star: bool) -> Result<String, String> {
    match cond {
        // `while (false)` with a literal is an "unreachable statement" error in Java.
        None => Ok(if star {
            "Boolean.TRUE"
        } else {
            "Boolean.FALSE"
        }
        .to_owned()),
        Some(c) => Ok(format!("DafnyBool({})", java_expr(g, c)?)),
    }
}

fn emit_if_stmt(
    g: &mut JavaGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let cs = java_guard(g, cond, else_branch.is_some())?;
    g.ctx.line(&format!("if ({cs}) {{"));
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
    g: &mut JavaGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "} else if" };
        let gs = format!("DafnyBool({})", java_expr(g, guard)?);
        g.ctx.line(&format!("{kw} ({gs}) {{"));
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
    g: &mut JavaGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = java_guard(g, cond, false)?;
    let loop_lbl = g.ctx.fresh_tmp("_lp");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line(&format!("{loop_lbl}: while ({cs}) {{"));
    g.ctx.indent();
    if let Some(b) = body {
        emit_stmt_seq(g, b, all_returns, false)?;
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
    let vn = g.ctx.local_name(spec.var);
    let ss = format!("DafnyInt({})", java_expr(g, spec.start)?);
    let loop_lbl = g.ctx.fresh_tmp("_lp");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    // Java rejects a statement after a loop that has no condition and no `break`.
    let forever = "DafnyBool(true)";
    if let Some(end_e) = spec.end {
        let es = format!("DafnyInt({})", java_expr(g, end_e)?);
        let ev = g.ctx.fresh_tmp("_end");
        g.ctx.line(&format!("BigInteger {ev} = {es};"));
        if spec.dir == ForDir::To {
            g.ctx.line(&format!(
                "{loop_lbl}: for (BigInteger {vn} = {ss}; {vn}.compareTo({ev}) < 0; {vn} = {vn}.add(BigInteger.ONE)) {{"
            ));
        } else {
            g.ctx.line(&format!(
                "{loop_lbl}: for (BigInteger {vn} = ({ss}).subtract(BigInteger.ONE); {vn}.compareTo({ev}) >= 0; {vn} = {vn}.subtract(BigInteger.ONE)) {{"
            ));
        }
    } else if spec.dir == ForDir::To {
        g.ctx.line(&format!(
            "{loop_lbl}: for (BigInteger {vn} = {ss}; {forever}; {vn} = {vn}.add(BigInteger.ONE)) {{"
        ));
    } else {
        g.ctx.line(&format!(
            "{loop_lbl}: for (BigInteger {vn} = ({ss}).subtract(BigInteger.ONE); {forever}; {vn} = {vn}.subtract(BigInteger.ONE)) {{"
        ));
    }
    g.ctx.indent();
    if let Some(b) = spec.body {
        emit_stmt_seq(g, b, all_returns, false)?;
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
                TypedAssignRhs::Expr(e) => java_expr(g, e)?,
                TypedAssignRhs::Havoc(_) => java_default(g, &v.ty)?,
            };
            java_declare(g, &vn, &rs);
        }
    } else {
        let mut info = Vec::with_capacity(exec.len());
        for v in exec {
            let vn = java_declare_default(g, v)?;
            info.push((v.id, vn, v.ty.clone()));
        }
        if let Some(TypedVarInit::SuchThat { predicate, .. }) = init {
            emit_java_such_that_stmt(g, &info, predicate)?;
        }
    }
    Ok(())
}

/// Saves the value of a part of a target, if this is necessary.
fn hold_java(
    g: &mut JavaGen<'_>,
    e: &TypedExpr,
    of_call: bool,
    prefix: &str,
) -> Result<String, String> {
    let value = java_expr(g, e)?;
    if of_call && is_stable_expr(e) {
        return Ok(value);
    }
    let tmp = g.ctx.fresh_tmp(prefix);
    java_declare(g, &tmp, &value);
    Ok(tmp)
}

enum PreparedJavaLhs {
    Local(String),
    Field(String, String, String, bool),
    Index(String, Vec<String>),
}

/// Saves the parts of a target. For the target of a call, a stable part stays as it is.
fn prepare_java_lhs(
    g: &mut JavaGen<'_>,
    lhs: &TypedAssignLhs,
    of_call: bool,
) -> Result<PreparedJavaLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedJavaLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let r_tmp = hold_java(g, receiver, of_call, "_lr")?;
            let (owner, is_trait) = java_field_owner(g, &receiver.ty);
            Ok(PreparedJavaLhs::Field(
                r_tmp,
                owner,
                java_ident(field),
                is_trait,
            ))
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let r_tmp = hold_java(g, receiver, of_call, "_lr")?;
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("BigInteger.ZERO".to_owned());
            } else {
                for idx in indices {
                    idx_tmps.push(hold_java(g, idx, of_call, "_li")?);
                }
            }
            Ok(PreparedJavaLhs::Index(r_tmp, idx_tmps))
        }
    }
}

fn write_java_lhs(g: &mut JavaGen<'_>, target: PreparedJavaLhs, val: &str) {
    match target {
        PreparedJavaLhs::Local(name) => g.ctx.line(&format!("{name} = {val};")),
        PreparedJavaLhs::Field(recv, owner, field, is_trait) => {
            if is_trait {
                g.ctx.line(&format!(
                    "(({owner}) DafnyForce({recv}))._set_{field}({val});"
                ));
            } else {
                g.ctx
                    .line(&format!("(({owner}) DafnyForce({recv})).{field} = {val};"));
            }
        }
        PreparedJavaLhs::Index(recv, idxs) => {
            g.ctx.line(&format!(
                "((DafnyArray) DafnyForce({recv})).set({val}, {});",
                idxs.join(", ")
            ));
        }
    }
}

fn emit_assign(
    g: &mut JavaGen<'_>,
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
            [_] => Some(prepare_java_lhs(g, l, true)?),
            _ => None,
        };
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => java_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => java_default(g, l.ty())?,
        };
        java_declare(g, &tmp, &rs);
        let target = match first {
            Some(target) => target,
            None => prepare_java_lhs(g, l, false)?,
        };
        pairs.push((target, tmp));
    }
    for (target, tmp) in pairs {
        write_java_lhs(g, target, &tmp);
    }
    Ok(())
}

/// Prepares the targets of a call before the call, because the call can change the heap that the
/// receivers and indices read. `None` marks a result that only a ghost target receives.
fn prepare_java_out_targets(
    g: &mut JavaGen<'_>,
    outs: &[&TypedAssignLhs],
) -> Result<Vec<Option<PreparedJavaLhs>>, String> {
    outs.iter()
        .map(|l| {
            if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                Ok(None)
            } else {
                prepare_java_lhs(g, l, true).map(Some)
            }
        })
        .collect()
}

fn emit_method_call(
    g: &mut JavaGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = java_method_name(g, method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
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
        cargs.extend(java_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(java_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    )?);
    for a in exec_call_args(m_hir.map(|m| m.params.as_slice()), args) {
        cargs.push(java_expr(g, a)?);
    }
    let call = java_member_call_expr(
        g,
        &mname,
        m_hir.and_then(|m| m.enclosing_datatype),
        m_hir.is_none_or(|m| m.is_static),
        receiver,
        &cargs,
    )?;
    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    let targets = prepare_java_out_targets(g, &exec_outs)?;
    if targets.is_empty() {
        g.ctx.line(&format!("{call};"));
    } else if targets.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        java_declare(g, &tmp, &call);
        for target in targets.into_iter().flatten() {
            write_java_lhs(g, target, &tmp);
        }
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx
            .line(&format!("Object[] {tmp} = (Object[]) ({call});"));
        for (i, target) in targets.into_iter().enumerate() {
            if let Some(target) = target {
                write_java_lhs(g, target, &format!("{tmp}[{i}]"));
            }
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut JavaGen<'_>,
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
        java_exprs(g, exec_return_values(all_returns, values))?
    };
    match vals.as_slice() {
        [] => g.ctx.line("return;"),
        [v] => g.ctx.line(&format!("return {v};")),
        _ => g
            .ctx
            .line(&format!("return new Object[]{{ {} }};", vals.join(", "))),
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut JavaGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    emit_java_match_chain(
        g,
        "_m",
        scrutinee,
        cases.iter().map(|c| (&c.pattern, &c.body)),
        |g, body| emit_stmt_seq(g, body, all_returns, in_tail),
    )
}

/// Emit a statement-position `match` as an `if` / `else if` chain.
fn emit_java_match_chain<'a, 'c, B: 'c>(
    g: &mut JavaGen<'a>,
    tmp_prefix: &str,
    scrutinee: &TypedExpr,
    cases: impl IntoIterator<Item = (&'c TypedPattern, &'c B)>,
    mut emit_body: impl FnMut(&mut JavaGen<'a>, &'c B) -> Result<(), String>,
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp(tmp_prefix);
    let sc = java_expr(g, scrutinee)?;
    java_declare(g, &sc_tmp, &format!("DafnyForce({sc})"));
    let mut kw = "if";
    let mut any_case = false;
    for (pattern, body) in cases {
        g.ctx.register_pattern_aliases(pattern);
        let mut binds = Vec::new();
        let cond = java_pattern_cond(g, &sc_tmp, pattern, &mut binds)?;
        g.ctx.line(&format!("{kw} ({cond}) {{"));
        g.ctx.indent();
        for (name, e) in binds {
            java_declare(g, &name, &e);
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

fn java_pattern_cond(
    g: &mut JavaGen<'_>,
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
            let ls = java_expr(g, e)?;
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
                return Err("missing datatype in Java pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Java pattern".to_owned());
            };
            let cname = format!("_C_{}", java_ident(&ctor.name));
            let mut conds = vec![format!("({scrut} instanceof {dt_name}.{cname})")];
            for (f, sub) in exec_pattern_ctor_args(ctor, args) {
                let fname = java_ident(&f.name);
                let access = format!("DafnyForce((({dt_name}.{cname}) {scrut}).{fname})");
                conds.push(java_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!("({scrut} instanceof DafnyTuple)")];
            let ids =
                compiled_tuple_indices(g.ctx.cp, ty).unwrap_or_else(|| (0..elems.len()).collect());
            for (c_idx, orig_idx) in ids.into_iter().enumerate() {
                if let Some(sub) = elems.get(orig_idx) {
                    let access = format!("DafnyForce(((DafnyTuple) {scrut}).elems[{c_idx}])");
                    conds.push(java_pattern_cond(g, &access, sub, bindings)?);
                }
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = java_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = java_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("(({cond}) ? ({l_e}) : ({r_e}))")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

pub(crate) fn java_default(g: &mut JavaGen<'_>, ty: &Ty) -> Result<String, String> {
    java_default_at(g, ty, 0)
}

fn java_default_at(g: &mut JavaGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("null".to_owned());
    }
    let cp = g.ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return java_expr(g, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return java_expr(g, w);
            }
        }
        Ty::Ghost(inner) => return java_default_at(g, inner, depth),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("Boolean.FALSE".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("BigInteger.ZERO".to_owned()),
        Ty::Real => Ok("new DafnyReal(BigInteger.ZERO, BigInteger.ONE)".to_owned()),
        Ty::Fp32 => Ok("0.0f".to_owned()),
        Ty::Fp64 => Ok("0.0d".to_owned()),
        Ty::Char => Ok("new DafnyChar('D')".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "null".to_owned())),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                Ok("DafnyStr.fromString(\"\")".to_owned())
            } else {
                Ok("new DafnySeq(new ArrayList<>())".to_owned())
            }
        }
        Ty::Set(_) | Ty::ISet(_) => Ok("new DafnySet()".to_owned()),
        Ty::MultiSet(_) => Ok("new DafnyMultiSet()".to_owned()),
        Ty::Map(_, _) | Ty::IMap(_, _) => Ok("new DafnyMap()".to_owned()),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(java_default_at(g, e, depth + 1)?);
                }
            }
            Ok(format!("new DafnyTuple({})", ds.join(", ")))
        }
        Ty::Datatype { id, args, .. } => java_default_datatype(g, *id, args, depth),
        Ty::Array {
            nullable: false,
            dims,
            ..
        } => {
            let zs = vec!["0"; (*dims).max(1)].join(", ");
            Ok(format!("DafnyArray.empty({zs})"))
        }
        Ty::Arrow { kind, ret, .. } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("null".to_owned());
            }
            let rdef = java_default_at(g, ret, depth + 1)?;
            let a_v = g.ctx.fresh_tmp("_args");
            Ok(format!("new DafnyFn({a_v} -> {rdef})"))
        }
        _ => Ok("null".to_owned()),
    }
}

fn java_default_datatype(
    g: &mut JavaGen<'_>,
    id: DefId,
    args: &[Ty],
    depth: usize,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let Some(dt) = cp.datatypes.get(&id).copied() else {
        return Ok("null".to_owned());
    };
    let Some(ctor) = grounding_ctor(cp, dt) else {
        return Ok("null".to_owned());
    };
    let dt_name = g.ctx.ty_name(dt.id);
    let cname = java_ident(&ctor.name);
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
            ctor_args.push(java_default_at(g, &pty, depth + 1)?);
        }
    }
    let call = format!("new {dt_name}._C_{cname}({})", ctor_args.join(", "));
    if dt.is_codatatype && !ctor.is_ghost {
        Ok(format!("new DafnyLazy(() -> {call})"))
    } else {
        Ok(call)
    }
}

/// The bits of the native type of Java that Dafny uses for values without a sign.
fn unsigned_native_width(cp: &CompiledProgram<'_>, ty: &Ty) -> Option<u32> {
    match native_type(cp, ty)? {
        "u8" => Some(8),
        "u16" => Some(16),
        "u32" => Some(32),
        "u64" => Some(64),
        _ => None,
    }
}

pub(crate) fn java_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    let value = java_expr_value(g, expr)?;
    let is_new = matches!(
        expr.kind,
        TypedExprKind::IntLit(_)
            | TypedExprKind::Binary { .. }
            | TypedExprKind::Unary { .. }
            | TypedExprKind::Cast { .. }
    );
    match unsigned_native_width(g.ctx.cp, &expr.ty) {
        Some(width) if is_new => Ok(format!("DafnyUnsigned.of({value}, {width})")),
        _ => Ok(value),
    }
}

#[allow(clippy::too_many_lines)]
fn java_expr_value(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Assigned(_) => Ok("Boolean.TRUE".to_owned()),
        TypedExprKind::BoolLit(b) => {
            Ok(if *b { "Boolean.TRUE" } else { "Boolean.FALSE" }.to_owned())
        }
        TypedExprKind::IntLit(s) => Ok(clean_java_int_lit(s)),
        TypedExprKind::RealLit(s) => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "Float.intBitsToFloat(0x{:08x})",
                crate::common::fp_lit_bits32(s, false)
            )),
            Ty::Fp64 => Ok(format!(
                "Double.longBitsToDouble(0x{:016x}L)",
                crate::common::fp_lit_bits64(s, false)
            )),
            _ => Ok(format!("DafnyReal.fromStr(\"{}\")", decimal_digits(s))),
        },
        TypedExprKind::ApproxLit { text, is_neg } => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "Float.intBitsToFloat(0x{:08x})",
                crate::common::fp_lit_bits32(text, *is_neg)
            )),
            _ => Ok(format!(
                "Double.longBitsToDouble(0x{:016x}L)",
                crate::common::fp_lit_bits64(text, *is_neg)
            )),
        },
        TypedExprKind::FpConst(kind, c) => Ok(match kind {
            bayleaf_resolve::FpKind::Fp32 => format!(
                "Float.intBitsToFloat(0x{:08x})",
                crate::common::fp_const_bits32(*c)
            ),
            bayleaf_resolve::FpKind::Fp64 => format!(
                "Double.longBitsToDouble(0x{:016x}L)",
                crate::common::fp_const_bits64(*c)
            ),
        }),
        TypedExprKind::FpBuiltin(kind, op, args) => {
            use bayleaf_resolve::{FpKind, FpOp};
            let es: Vec<String> = args
                .iter()
                .map(|a| java_expr(g, a))
                .collect::<Result<_, _>>()?;
            let a0 = es.first().map_or("0", String::as_str);
            let a1 = es.get(1).map_or("0", String::as_str);
            let (ty, cls, min_n) = match kind {
                FpKind::Fp32 => ("float", "Float", f64::from(f32::MIN_POSITIVE)),
                FpKind::Fp64 => ("double", "Double", f64::MIN_POSITIVE),
            };
            let d = |a: &str| format!("((double) ({a}))");
            Ok(match op {
                FpOp::IsNaN => format!("{cls}.isNaN(({ty}) ({a0}))"),
                FpOp::IsFinite => format!("{cls}.isFinite(({ty}) ({a0}))"),
                FpOp::IsInfinite => format!("{cls}.isInfinite(({ty}) ({a0}))"),
                FpOp::IsNormal => format!(
                    "({cls}.isFinite(({ty}) ({a0})) && ({ty}) ({a0}) != 0 && Math.abs({}) >= {min_n:?})",
                    d(a0)
                ),
                FpOp::IsSubnormal => {
                    format!("(({ty}) ({a0}) != 0 && Math.abs({}) < {min_n:?})", d(a0))
                }
                FpOp::IsZero => format!("(({ty}) ({a0}) == 0)"),
                FpOp::IsNegative => {
                    format!(
                        "(!{cls}.isNaN(({ty}) ({a0})) && Math.copySign(1.0, {}) < 0.0)",
                        d(a0)
                    )
                }
                FpOp::IsPositive => {
                    format!(
                        "(!{cls}.isNaN(({ty}) ({a0})) && Math.copySign(1.0, {}) > 0.0)",
                        d(a0)
                    )
                }
                FpOp::Equal => format!("(({a0}) == ({a1}))"),
                FpOp::Less => format!("(({a0}) < ({a1}))"),
                FpOp::LessOrEqual => format!("(({a0}) <= ({a1}))"),
                FpOp::Greater => format!("(({a0}) > ({a1}))"),
                FpOp::GreaterOrEqual => format!("(({a0}) >= ({a1}))"),
                FpOp::Add => format!("(({ty}) (({a0}) + ({a1})))"),
                FpOp::Sub => format!("(({ty}) (({a0}) - ({a1})))"),
                FpOp::Mul => format!("(({ty}) (({a0}) * ({a1})))"),
                FpOp::Div => format!("(({ty}) (({a0}) / ({a1})))"),
                FpOp::Min => format!("Math.min({a0}, {a1})"),
                FpOp::Max => format!("Math.max({a0}, {a1})"),
                FpOp::Neg => format!("(({ty}) -({a0}))"),
                FpOp::Abs => format!("Math.abs({a0})"),
                FpOp::Sqrt => format!("(({ty}) Math.sqrt({a0}))"),
                FpOp::Floor => format!("(({ty}) Math.floor({a0}))"),
                FpOp::Ceiling => format!("(({ty}) Math.ceil({a0}))"),
                FpOp::Round => format!("(({ty}) Math.rint({a0}))"),
                FpOp::Truncate => {
                    format!("(({ty}) ((double) ({a0}) < 0 ? Math.ceil({a0}) : Math.floor({a0})))")
                }
                FpOp::ToInt => {
                    format!("java.math.BigDecimal.valueOf((double) ({a0})).toBigInteger()")
                }
            })
        }
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = raw_unit
                .map(u32::from)
                .or_else(|| s.chars().next().map(|c| c as u32))
                .unwrap_or(0);
            Ok(format!("new DafnyChar(0x{code:x})"))
        }
        TypedExprKind::StringLit(s, raw_units) => Ok(java_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            java_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(java_this(g)),
        TypedExprKind::Null => Ok("((Object) null)".to_owned()),
        TypedExprKind::Tuple(elems) => java_tuple_expr(g, &expr.ty, elems),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!(
                "((DafnyTuple) DafnyForce({})).elems[{mapped}]",
                java_expr(g, receiver)?
            ))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => java_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("DafnyLen({})", java_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => java_unary_expr(g, *op, inner, &expr.ty),
        TypedExprKind::Binary { op, left, right } => {
            let ls = java_expr(g, left)?;
            let rs = java_expr(g, right)?;
            java_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty, &expr.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => java_chained_rel(g, expr, first, ops),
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
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => java_control_expr(g, expr),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = java_expr(g, inner)?;
            java_is_type_expr(g, &ins, &inner.ty, target)
        }
        other => Err(format!(
            "ghost or invalid expression (`{}`) encountered in executable Java codegen",
            std::any::type_name_of_val(other)
        )),
    }
}

fn java_const_ref_expr(
    g: &mut JavaGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = java_ident(&c.name);
        let recv_s = java_cast_receiver(g, c.enclosing_type, receiver)?;
        if let Some(eid) = c.enclosing_type
            && g.ctx.cp.datatypes.contains_key(&eid)
            && enclosing_takes_tp_args(g.ctx.cp, eid, false)
        {
            let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
            let tds = java_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
            return Ok(format!("{recv_s}._get_{fname}({})", tds.join(", ")));
        }
        Ok(format!("{recv_s}._get_{fname}()"))
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let fname = java_ident(&c.name);
        let tname = g.ctx.ty_name(eid);
        let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
        let tds = java_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
        Ok(format!("{tname}._const_{fname}({})", tds.join(", ")))
    } else {
        Ok(g.ctx.const_name(id))
    }
}

fn java_tuple_expr(g: &mut JavaGen<'_>, ty: &Ty, elems: &[TypedExpr]) -> Result<String, String> {
    let ids = compiled_tuple_indices(g.ctx.cp, ty).unwrap_or_else(|| (0..elems.len()).collect());
    let es = java_exprs(g, ids.into_iter().filter_map(|i| elems.get(i)))?;
    Ok(format!("new DafnyTuple({})", es.join(", ")))
}

fn java_unary_expr(
    g: &mut JavaGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let s = java_expr(g, inner)?;
    match op {
        UnOp::Not => match g.ctx.cp.unwrap_ty(&inner.ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(DafnyInt({s}).not(), {w})")),
            _ => Ok(format!("(!DafnyBool({s}))")),
        },
        UnOp::Neg => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::Fp32 => Ok(format!("(-((Float) DafnyForce({s})).floatValue())")),
            Ty::Fp64 => Ok(format!("(-((Double) DafnyForce({s})).doubleValue())")),
            Ty::Real => Ok(format!("((DafnyReal) DafnyForce({s})).neg()")),
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(DafnyInt({s}).negate(), {w})")),
            _ => Ok(format!("DafnyInt({s}).negate()")),
        },
        UnOp::BitNot => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(DafnyInt({s}).not(), {w})")),
            _ => Ok(format!("DafnyInt({s}).not()")),
        },
    }
}

fn java_collection_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es = java_exprs(g, elems)?;
            if is_string_ty(g.ctx.cp, &expr.ty) {
                let parts: Vec<String> = es
                    .into_iter()
                    .map(|e| format!("DafnyCharCode({e})"))
                    .collect();
                Ok(format!(
                    "DafnyStr.fromUnits(new int[]{{ {} }})",
                    parts.join(", ")
                ))
            } else {
                Ok(format!("DafnySeq.fromItems({})", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = java_expr(g, len)?;
            let is = java_expr(g, init)?;
            let n_v = g.ctx.fresh_tmp("_n");
            let f_v = g.ctx.fresh_tmp("_f");
            let i_v = g.ctx.fresh_tmp("_i");
            let acc_v = g.ctx.fresh_tmp("_acc");
            let body_s = if is_string_ty(g.ctx.cp, &expr.ty) {
                format!(
                    "int {n_v} = DafnyInt({ls}).intValueExact(); DafnyFn {f_v} = (DafnyFn) DafnyForce({is}); int[] {acc_v} = new int[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {acc_v}[{i_v}] = DafnyCharCode({f_v}.apply(BigInteger.valueOf({i_v}))); return DafnyStr.fromUnits({acc_v});"
                )
            } else {
                format!(
                    "int {n_v} = DafnyInt({ls}).intValueExact(); DafnyFn {f_v} = (DafnyFn) DafnyForce({is}); ArrayList<Object> {acc_v} = new ArrayList<>({n_v}); for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {acc_v}.add({f_v}.apply(BigInteger.valueOf({i_v}))); return new DafnySeq({acc_v});"
                )
            };
            Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Java codegen".to_owned());
            }
            let es = java_exprs(g, elems)?;
            Ok(format!("DafnySet.fromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es = java_exprs(g, elems)?;
            Ok(format!("DafnyMultiSet.fromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = java_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::MultiSet(_)) {
                Ok(ins)
            } else {
                Ok(format!("DafnyMultiSet.fromIter(DafnyIterColl({ins}))"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Java codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    Ok(format!(
                        "new DafnyPair({}, {})",
                        java_expr(g, k)?,
                        java_expr(g, v)?
                    ))
                })
                .collect::<Result<_, String>>()?;
            Ok(format!("DafnyMap.fromPairs({})", es.join(", ")))
        }
        _ => Err("internal error in java_collection_expr".to_owned()),
    }
}

fn java_chained_rel(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("Boolean.TRUE".to_owned());
    }
    if ops.len() == 1 {
        let ls = java_expr(g, first)?;
        let rs = java_expr(g, &ops[0].1)?;
        return java_binary_parts(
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
    let first_s = java_expr(g, first)?;
    let _ = write!(body, "Object {first_tmp} = {first_s}; ");
    operands.push((first_tmp, &first.ty));
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let is_last = idx + 1 == ops.len();
        let lefts = chain_lefts(*op, idx);
        let mut operand = java_expr(g, rhs)?;
        if !is_last || lefts.len() > 1 {
            let tmp = g.ctx.fresh_tmp("_cr");
            let _ = write!(body, "Object {tmp} = {operand}; ");
            operand = tmp;
        }
        for left in lefts {
            let (ls, lty) = &operands[left];
            let cmp = java_binary_parts(g.ctx.cp, *op, ls, lty, &operand, &rhs.ty, &Ty::Bool)?;
            if is_last && left == idx {
                let _ = write!(body, "return {cmp};");
            } else {
                let _ = write!(body, "if (!DafnyBool({cmp})) return Boolean.FALSE; ");
            }
        }
        operands.push((operand, &rhs.ty));
    }
    Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body))
}

fn java_cast_expr(g: &mut JavaGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let s = java_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("BigInteger.valueOf(DafnyCharCode({s}))"))
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::Char) => {
            Ok(format!("new DafnyChar(DafnyInt({s}).intValueExact())"))
        }
        (Ty::Real, Ty::Real) => Ok(s),
        (Ty::Char, Ty::Real) => Ok(format!(
            "new DafnyReal(BigInteger.valueOf(DafnyCharCode({s})), BigInteger.ONE)"
        )),
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => Ok(format!("DafnyReal.fromF64((double) ({s}))")),
        (_, Ty::Real) => Ok(format!("DafnyAsReal({s})")),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("((DafnyReal) DafnyForce({s})).floor()"))
        }
        (Ty::Real, Ty::Char) => Ok(format!(
            "new DafnyChar(((DafnyReal) DafnyForce({s})).floor().intValueExact())"
        )),
        (Ty::Fp32 | Ty::Fp64, Ty::Fp32) => Ok(format!("((float) ({s}))")),
        (Ty::Fp32 | Ty::Fp64, Ty::Fp64) => Ok(format!("((double) ({s}))")),
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => Ok(format!(
            "java.math.BigDecimal.valueOf((double) ({s})).toBigInteger()"
        )),
        (Ty::Real, Ty::Fp32) => Ok(format!("((DafnyReal) DafnyForce({s})).toF32()")),
        (Ty::Real, Ty::Fp64) => Ok(format!("((DafnyReal) DafnyForce({s})).toF64()")),
        (_, Ty::Fp32) => Ok(format!("DafnyInt({s}).floatValue()")),
        (_, Ty::Fp64) => Ok(format!("DafnyInt({s}).doubleValue()")),
        (_, Ty::BitVec(w)) => Ok(format!("DafnyBvMask(DafnyInt({s}), {w})")),
        _ if unsigned_native_width(g.ctx.cp, &inner.ty).is_some() => Ok(format!("DafnyInt({s})")),
        _ => Ok(s),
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
            let cname = java_ident(&ctor.name);
            let cargs = java_exprs(g, exec_ctor_args(ctor, args).into_iter().map(|(_, a)| a))?;
            let call = format!("new {dt_name}._C_{cname}({})", cargs.join(", "));
            if dt.is_codatatype {
                Ok(wrap_java_free_captures(
                    g,
                    expr,
                    &HashSet::new(),
                    &format!("new DafnyLazy(() -> {call})"),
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
                return Err("missing datatype in Java discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Java discriminator".to_owned());
            };
            let cname = java_ident(&ctor.name);
            Ok(format!(
                "(DafnyForce({}) instanceof {dt_name}._C_{cname})",
                java_expr(g, receiver)?
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            Ok(format!(
                "(({dt_name}) DafnyForce({}))._get_{}()",
                java_expr(g, receiver)?,
                java_ident(field_name)
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = java_expr(g, receiver)?;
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
                    let ke = escape_string_lit(&java_ident(k), false);
                    up_args.push(format!("new DafnyPair(\"{ke}\", {})", java_expr(g, v)?));
                }
            }
            if up_args.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!(
                    "((DafnyDt) DafnyForce({r_s}))._dafnyUpdate({})",
                    up_args.join(", ")
                ))
            }
        }
        _ => Err("internal error in java_datatype_expr".to_owned()),
    }
}

fn java_call_and_heap_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => java_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = java_expr(g, callee)?;
            let as_s = java_exprs(g, args)?;
            Ok(format!(
                "((DafnyFn) DafnyForce({cs})).apply({})",
                as_s.join(", ")
            ))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let rs = java_expr(g, receiver)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Ordinal => match field.as_str() {
                    "IsNat" => Ok("Boolean.TRUE".to_owned()),
                    "IsLimit" => Ok(format!("(DafnyInt({rs}).signum() == 0)")),
                    "IsSucc" => Ok(format!("(DafnyInt({rs}).signum() > 0)")),
                    "Offset" => Ok(format!("({rs})")),
                    _ => Err(format!("unknown ORDINAL member `{field}` in Java codegen")),
                },
                // A constant with a value, for example of a trait, has only the method.
                Ty::Class { id, .. } => Ok(format!(
                    "(({}) DafnyForce({rs}))._get_{}()",
                    g.ctx.ty_name(*id),
                    java_ident(field)
                )),
                Ty::Trait { id, .. } => Ok(format!(
                    "((I_{}) DafnyForce({rs}))._get_{}()",
                    g.ctx.ty_name(*id),
                    java_ident(field)
                )),
                _ => Ok(format!(
                    "((DafnyDt) DafnyForce({rs})).{}",
                    java_ident(field)
                )),
            }
        }
        TypedExprKind::ArrayLength { receiver, dim } => Ok(format!(
            "((DafnyArray) DafnyForce({})).length({dim})",
            java_expr(g, receiver)?
        )),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
            ..
        } => java_new_object(g, expr, *class_id, *ctor_id, type_args, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => java_new_array(g, expr, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in java_call_and_heap_expr".to_owned()),
    }
}

fn java_fn_call_expr(
    g: &mut JavaGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return java_default(g, expr_ty);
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
        cargs.extend(java_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(java_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        type_args,
    )?);
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return java_fn_arrow_wrapper(g, f, &fname, receiver, &mut cargs);
    }
    for a in exec_call_args(f_hir.map(|f| f.params.as_slice()), args) {
        cargs.push(java_expr(g, a)?);
    }
    java_member_call_expr(
        g,
        &fname,
        f_hir.and_then(|f| f.enclosing_datatype),
        f_hir.is_none_or(|f| f.is_static),
        receiver,
        &cargs,
    )
}

fn java_member_call_expr(
    g: &mut JavaGen<'_>,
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
            Some(r) => java_expr(g, r)?,
            None => java_this(g),
        };
        let all_args = if args_s.is_empty() {
            recv_s
        } else {
            format!("{recv_s}, {args_s}")
        };
        return Ok(format!("{}.{member_name}({all_args})", g.ctx.ty_name(oid)));
    }
    if !is_static && (receiver.is_some() || enclosing.is_some()) {
        let recv_s = java_cast_receiver(g, enclosing, receiver)?;
        Ok(format!("{recv_s}.{member_name}({args_s})"))
    } else if let Some(oid) = enclosing {
        Ok(format!("{}.{member_name}({args_s})", g.ctx.ty_name(oid)))
    } else {
        Ok(format!("{member_name}({args_s})"))
    }
}

fn java_fn_arrow_wrapper(
    g: &mut JavaGen<'_>,
    f: &FunctionHir,
    fname: &str,
    receiver: Option<&TypedExpr>,
    cargs: &mut Vec<String>,
) -> Result<String, String> {
    let fa_v = g.ctx.fresh_tmp("_fa");
    let arity = f.params.iter().filter(|p| !p.is_ghost).count();
    let mut cap_vals = cargs.clone();
    cargs.extend((0..arity).map(|idx| format!("{fa_v}[{idx}]")));
    let mut cap_decls = Vec::new();
    let mut rewritten_args = cargs.join(", ");
    for (i, td) in cap_vals.iter().enumerate() {
        let ct = g.ctx.fresh_tmp(&format!("_t{i}"));
        cap_decls.push(format!("final Object {ct}"));
        rewritten_args = rewritten_args.replacen(td, &ct, 1);
    }
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = match receiver {
            Some(r) => java_expr(g, r)?,
            None => java_this(g),
        };
        let nname = g.ctx.ty_name(oid);
        let rv = g.ctx.fresh_tmp("_r");
        cap_decls.push(format!("final Object {rv}"));
        cap_vals.push(rs);
        let all_args = if rewritten_args.is_empty() {
            rv
        } else {
            format!("{rv}, {rewritten_args}")
        };
        return Ok(format!(
            "new Object() {{ Object _run({}) {{ return new DafnyFn({fa_v} -> {nname}.{fname}({all_args})); }} }}._run({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ));
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = match receiver {
            Some(r) => java_expr(g, r)?,
            None => java_this(g),
        };
        let owner = java_owner_type(g, f.enclosing_datatype);
        let rv = g.ctx.fresh_tmp("_r");
        cap_decls.push(format!("final Object {rv}"));
        cap_vals.push(rs);
        return Ok(format!(
            "new Object() {{ Object _run({}) {{ return new DafnyFn({fa_v} -> (({owner}) DafnyForce({rv})).{fname}({rewritten_args})); }} }}._run({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ));
    }
    let body = if let Some(oid) = f.enclosing_datatype {
        let tname = g.ctx.ty_name(oid);
        format!("new DafnyFn({fa_v} -> {tname}.{fname}({rewritten_args}))")
    } else {
        format!("new DafnyFn({fa_v} -> {fname}({rewritten_args}))")
    };
    if cap_decls.is_empty() {
        Ok(body)
    } else {
        Ok(format!(
            "new Object() {{ Object _run({}) {{ return {body}; }} }}._run({})",
            cap_decls.join(", "),
            cap_vals.join(", ")
        ))
    }
}

fn java_tp_default_args(
    g: &mut JavaGen<'_>,
    tps: &[TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (i, tp) in tps.iter().enumerate() {
        if tp.is_auto_init {
            if let Some(arg) = type_args.get(i) {
                out.push(java_default(g, arg)?);
            } else {
                out.push("null".to_owned());
            }
        }
    }
    Ok(out)
}

fn java_index_and_member_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = java_expr(g, receiver)?;
            if indices.is_empty() {
                return Ok(format!("DafnySeqAt({rs}, BigInteger.ZERO)"));
            }
            if indices.len() == 1 {
                let i0 = java_expr(g, &indices[0])?;
                return Ok(format!("DafnySeqAt({rs}, {i0})"));
            }
            let idxs = java_exprs(g, indices)?;
            Ok(format!(
                "((DafnyArray) DafnyForce({rs})).get({})",
                idxs.join(", ")
            ))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = java_expr(g, receiver)?;
            let is = java_expr(g, index)?;
            let vs = java_expr(g, value)?;
            Ok(format!("DafnySeqUpdate({rs}, {is}, {vs})"))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = java_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "null".to_owned(),
                Some(s) => java_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "null".to_owned(),
                Some(e) => java_expr(g, e)?,
            };
            let is_str = is_string_ty(g.ctx.cp, &expr.ty);
            Ok(format!("DafnySeqSlice({rs}, {ss}, {es}, {is_str})"))
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = java_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("((DafnyMap) DafnyForce({rs})).keys()")),
                MapMemberKind::Values => Ok(format!("((DafnyMap) DafnyForce({rs})).values()")),
                MapMemberKind::Items => Ok(format!("((DafnyMap) DafnyForce({rs})).items()")),
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!(
            "((DafnyReal) DafnyForce({})).floor()",
            java_expr(g, inner)?
        )),
        _ => Err("internal error in java_index_and_member_expr".to_owned()),
    }
}

fn java_new_object(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    type_args: &[Ty],
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("new Object()".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    let cls_tds = java_tp_default_args(g, owner_type_params(g.ctx.cp, cid), type_args)?;
    let alloc = format!("new {cname}({})", cls_tds.join(", "));
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(alloc);
        }
        let mname = java_method_name(g, ctor);
        let own = owner_type_params(g.ctx.cp, cid).len();
        let own_args = type_args.get(own..).unwrap_or_default();
        let ctor_params = ctor_hir.map_or(&[][..], |m| m.type_params.as_slice());
        let mut cargs = java_tp_default_args(g, ctor_params, own_args)?;
        cargs.extend(java_exprs(
            g,
            exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args),
        )?);
        let obj = g.ctx.fresh_tmp("_o");
        let body_s = format!(
            "{cname} {obj} = {alloc}; {obj}.{mname}({}); return {obj};",
            cargs.join(", ")
        );
        Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s))
    } else {
        Ok(alloc)
    }
}

/// Thunk body copying the string or sequence `es` into a new array, using `sv` as scratch.
fn java_array_from_seq(sv: &str, es: &str) -> String {
    format!(
        "Object {sv} = DafnyForce({es}); if ({sv} instanceof DafnyStr _st) {{ Object[] _a = new Object[_st.length()]; for (int _i = 0; _i < _a.length; _i++) _a[_i] = _st.at(_i); return new DafnyArray(_a, new int[]{{ _a.length }}); }} DafnySeq _q = (DafnySeq) {sv}; return new DafnyArray(_q.elems.toArray(new Object[0]), new int[]{{ _q.count() }});"
    )
}

fn java_new_array(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("new DafnyArray(new Object[0], new int[]{ 0 })".to_owned()),
            Some(e) => {
                let sv = g.ctx.fresh_tmp("_sv");
                let es = java_expr(g, e)?;
                let body_s = java_array_from_seq(&sv, &es);
                Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s))
            }
        };
    }
    if dims.len() == 1 {
        let d0 = java_expr(g, &dims[0])?;
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_))
        {
            let es = java_expr(g, e)?;
            let sv = g.ctx.fresh_tmp("_s");
            let body_s = java_array_from_seq(&sv, &es);
            return Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s));
        }
        let n_v = g.ctx.fresh_tmp("_n");
        let a_v = g.ctx.fresh_tmp("_a");
        let i_v = g.ctx.fresh_tmp("_i");
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
        {
            let f_v = g.ctx.fresh_tmp("_f");
            let fs = java_expr(g, e)?;
            let body_s = format!(
                "int {n_v} = DafnyInt({d0}).intValueExact(); DafnyFn {f_v} = (DafnyFn) DafnyForce({fs}); Object[] {a_v} = new Object[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {a_v}[{i_v}] = {f_v}.apply(BigInteger.valueOf({i_v})); return new DafnyArray({a_v}, new int[]{{ {n_v} }});"
            );
            return Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s));
        }
        let val = java_default(g, elem_ty)?;
        let body_s = format!(
            "int {n_v} = DafnyInt({d0}).intValueExact(); Object[] {a_v} = new Object[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {a_v}[{i_v}] = {val}; return new DafnyArray({a_v}, new int[]{{ {n_v} }});"
        );
        return Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s));
    }
    let dim_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_d{i}")))
        .collect();
    let mut decls = String::new();
    for (dv, de) in dim_vars.iter().zip(dims.iter()) {
        let ds = java_expr(g, de)?;
        let _ = write!(decls, "int {dv} = DafnyInt({ds}).intValueExact(); ");
    }
    let tot_v = g.ctx.fresh_tmp("_tot");
    let a_v = g.ctx.fresh_tmp("_a");
    let _ = write!(
        decls,
        "int {tot_v} = {}; Object[] {a_v} = new Object[{tot_v}]; ",
        dim_vars.join(" * ")
    );
    let idx_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_i{i}")))
        .collect();
    let p_v = g.ctx.fresh_tmp("_pos");
    let _ = write!(decls, "int {p_v} = 0; ");
    let mut loops = String::new();
    for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()) {
        let _ = write!(loops, "for (int {iv} = 0; {iv} < {dv}; {iv}++) {{ ");
    }
    if let Some(e) = init
        && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let f_v = g.ctx.fresh_tmp("_f");
        let fs = java_expr(g, e)?;
        let _ = write!(decls, "DafnyFn {f_v} = (DafnyFn) DafnyForce({fs}); ");
        let args_s: Vec<String> = idx_vars
            .iter()
            .map(|v| format!("BigInteger.valueOf({v})"))
            .collect();
        let _ = write!(
            loops,
            "{a_v}[{p_v}++] = {f_v}.apply({}); ",
            args_s.join(", ")
        );
    } else {
        let val = java_default(g, elem_ty)?;
        let _ = write!(loops, "{a_v}[{p_v}++] = {val}; ");
    }
    loops.push_str(&"} ".repeat(dims.len()));
    let body_s = format!(
        "{decls}{loops} return new DafnyArray({a_v}, new int[]{{ {} }});",
        dim_vars.join(", ")
    );
    Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s))
}

fn java_control_expr(g: &mut JavaGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(DafnyBool({}) ? ({}) : ({}))",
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
                return java_let_such_that(g, expr, vars, rhs, body);
            }
            let mut decls = String::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = java_expr(g, r)?;
                let _ = write!(decls, "Object {vn} = {rs}; ");
            }
            let bs = java_expr(g, body)?;
            if decls.is_empty() {
                Ok(bs)
            } else {
                let body_s = format!("{decls}return {bs};");
                Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body_s))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => java_match_expr(g, expr, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            let exec_p: Vec<&VarDeclHir> = params.iter().filter(|p| !p.is_ghost).collect();
            let la_v = g.ctx.fresh_tmp("_la");
            let mut decls = String::new();
            for (i, p) in exec_p.iter().enumerate() {
                let pn = g.ctx.local_name(p);
                let _ = write!(decls, "Object {pn} = {la_v}[{i}]; ");
            }
            let bs = java_expr(g, body)?;
            let fn_e = format!("new DafnyFn({la_v} -> {{ {decls}return {bs}; }})");
            Ok(wrap_java_free_captures(g, body, &bound, &fn_e))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt)
            {
                return java_expr(g, inner);
            }
            let emitted = java_capture(g, |g| emit_stmt(g, stmt, &[], None))?;
            let ins = java_expr(g, inner)?;
            let body_s = format!("{} return {ins};", emitted.trim());
            Ok(wrap_java_thunk_by_scan(g, &body_s))
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => java_quantifier(g, expr, *kind, binders, range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => java_comprehension(
            g,
            expr,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in java_control_expr".to_owned()),
    }
}

fn java_match_expr(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = java_expr(g, scrutinee)?;
    let scrut_var = g.ctx.fresh_tmp("_pm");
    let mut body = String::new();
    let _ = write!(body, "Object {scrut_var} = DafnyForce({sc}); ");
    for c in cases {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = java_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let bs = java_expr(g, &c.body)?;
        let mut b_decls = String::new();
        for (n, e) in binds {
            let _ = write!(b_decls, "Object {n} = {e}; ");
        }
        let _ = write!(body, "if ({cond}) {{ {b_decls}return {bs}; }} ");
    }
    body.push_str("throw new RuntimeException(\"non-exhaustive match\");");
    Ok(wrap_java_thunk_captures(g, expr, &HashSet::new(), &body))
}

pub(crate) fn java_is_type_expr(
    g: &mut JavaGen<'_>,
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
            conds.push(format!("({v_name} != null)"));
        }
        Ty::BitVec(w) => {
            if *w == 0 {
                conds.push(format!("(DafnyInt({v_name}).signum() == 0)"));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}).signum() >= 0 && DafnyInt({v_name}).compareTo(BigInteger.ONE.shiftLeft({w})) < 0)"
                ));
            }
        }
        Ty::Char if !matches!(src_u, Ty::Char) => {
            if g.unicode_char {
                conds.push(format!(
                    "(DafnyInt({v_name}).signum() >= 0 && DafnyInt({v_name}).compareTo(BigInteger.valueOf(0x10FFFF)) <= 0 && !(DafnyInt({v_name}).compareTo(BigInteger.valueOf(0xD800)) >= 0 && DafnyInt({v_name}).compareTo(BigInteger.valueOf(0xDFFF)) <= 0))"
                ));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}).signum() >= 0 && DafnyInt({v_name}).compareTo(BigInteger.valueOf(0xFFFF)) <= 0)"
                ));
            }
        }
        _ => {}
    }
    for c in binder_type_constraints(cp, tmp_id, &v_name, target)? {
        conds.push(format!("DafnyBool({})", java_expr(g, &c)?));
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
            "Object _rv = DafnyForce({val_s}); if (!(_rv instanceof DafnyReal {r_name}) || {r_name}.num.remainder({r_name}.den).signum() != 0) return Boolean.FALSE; Object {v_name} = {r_name}.num.divide({r_name}.den); return {check_s};"
        )
    } else if matches!(src_u, Ty::Char)
        && matches!(tgt_u, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_))
    {
        format!("Object {v_name} = BigInteger.valueOf(DafnyCharCode({val_s})); return {check_s};")
    } else if !matches!(src_u, Ty::Real) && matches!(tgt_u, Ty::Real) {
        format!("Object {v_name} = DafnyAsReal({val_s}); return {check_s};")
    } else {
        format!("Object {v_name} = {val_s}; return {check_s};")
    };
    Ok(format!(
        "DafnyBool({})",
        wrap_java_thunk_by_scan(g, &body_s)
    ))
}

fn java_binary_parts(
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
    // Dafny converts the count to the smallest type for the width, and Java's types have a sign. A
    // negative count shifts in the other direction.
    let shift_count = |rs: &str| match lty {
        Ty::BitVec(65..=255) => format!("DafnyInt({rs}).byteValue()"),
        Ty::BitVec(256..=65535) => format!("DafnyInt({rs}).shortValue()"),
        _ => format!("DafnyInt({rs}).intValue()"),
    };
    let is_prim_int = |ty: &Ty| matches!(ty, Ty::Int | Ty::Nat);
    if matches!(lty, Ty::Fp32 | Ty::Fp64) {
        let (cls, meth) = if *lty == Ty::Fp32 {
            ("Float", "floatValue")
        } else {
            ("Double", "doubleValue")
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
            return Ok(format!(
                "((({cls}) DafnyForce({ls})).{meth}() {sym} (({cls}) DafnyForce({rs})).{meth}())"
            ));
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
            Ok(format!("(DafnyInt({ls}).compareTo(DafnyInt({rs})) < 0)"))
        }
        BinOp::Le if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).compareTo(DafnyInt({rs})) <= 0)"))
        }
        BinOp::Gt if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).compareTo(DafnyInt({rs})) > 0)"))
        }
        BinOp::Ge if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(DafnyInt({ls}).compareTo(DafnyInt({rs})) >= 0)"))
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
        BinOp::Mod => Ok(format!("DafnyMod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(bv_mask(format!(
            "DafnyInt({ls}).shiftLeft({})",
            shift_count(rs)
        ))),
        BinOp::ShiftRight => Ok(format!("DafnyInt({ls}).shiftRight({})", shift_count(rs))),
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
        BinOp::BitAnd => Ok(bv_mask(format!("DafnyInt({ls}).and(DafnyInt({rs}))"))),
        BinOp::BitOr => Ok(bv_mask(format!("DafnyInt({ls}).or(DafnyInt({rs}))"))),
        BinOp::BitXor => Ok(bv_mask(format!("DafnyInt({ls}).xor(DafnyInt({rs}))"))),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Err(
            "decreases relation operator is not supported in executable Java codegen".to_owned(),
        ),
    }
}
