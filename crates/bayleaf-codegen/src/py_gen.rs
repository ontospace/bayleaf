use std::collections::{HashMap, HashSet};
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
    CodegenCtx, DAFNY_PY_RENAMED, LoopFrame, NamingConfig, PY_RESERVED, chain_lefts,
    decimal_digits, exec_call_args, exec_ctor_args, exec_let_bindings, exec_method_outs,
    exec_pattern_ctor_args, exec_return_values, exec_var_decl_inits, is_ghost_stmt_in,
    is_stable_expr, merge_or_bindings,
};
use crate::dast::{
    CompiledProgram, PrintForm, arrow_depth, binder_type_constraints, collect_class_traits,
    collect_free_locals, collect_ghost_locals, collect_inherited_consts, collect_transitive_traits,
    compiled_tuple_indices, dt_ctor_display_name, enclosing_takes_tp_args, escape_char_lit,
    escape_string_lit, expr_has_tail_fn_call, func_is_callable, grounding_ctor,
    infer_enclosing_type_args, is_compiled_noop, is_erasable_wrapper_dt, is_ghost_lhs,
    is_instance_ref_const, order_emitted_top_consts, owner_type_params, print_form,
    stmts_have_tail_self_call, tail_fn_assign_call,
};
use crate::py_domain::{
    emit_py_forall, emit_py_such_that_stmt, py_comprehension, py_let_such_that, py_quantifier,
};
use crate::py_runtime::{PY_PRELUDE, clean_py_int_lit, py_ident, py_string_lit};
use crate::test_main::{TestSyntax, TestTarget, emit_tests};

const PY_CFG: NamingConfig = NamingConfig {
    reserved: PY_RESERVED,
    main_name: "dafny_Main",
    indent_unit: "    ",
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

pub(crate) struct PyGen<'a> {
    pub(crate) ctx: CodegenCtx<'a>,
    ghost_locals: HashSet<LocalId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    iter_yields: Vec<String>,
    pub(crate) unicode_char: bool,
}

impl PyGen<'_> {
    fn this_name(&self) -> &str {
        self.this_override.as_deref().unwrap_or("self")
    }
}

pub(crate) const fn py_bool(b: bool) -> &'static str {
    if b { "True" } else { "False" }
}

fn py_quoted(s: &str) -> String {
    format!("\"{}\"", escape_string_lit(s, false))
}

fn is_char_seq(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(cp.unwrap_ty(ty), Ty::Seq(inner) if matches!(cp.unwrap_ty(inner), Ty::Char))
}

fn identity_type_args(tps: &[TypeParamHir]) -> Vec<Ty> {
    tps.iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect()
}

/// Emit a complete self-contained Python 3 source file for a resolved Dafny program.
///
/// # Errors
/// Returns an error if an unsupported construct is encountered.
pub fn emit_python(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = PyGen {
        ctx: CodegenCtx::new(cp, PY_CFG),
        ghost_locals: HashSet::new(),
        type_param_defaults: HashMap::new(),
        this_override: None,
        tail_target: None,
        iter_yields: Vec::new(),
        unicode_char: opts.unicode_char,
    };
    g.ctx.writer.push_str(PY_PRELUDE);
    g.ctx.blank();
    g.ctx.line(&format!(
        "_dafny_optimize_wrappers = {}",
        py_bool(opts.optimize_erasable_datatype_wrappers)
    ));
    g.ctx.line(&format!(
        "_dafny_unicode_char = {}",
        py_bool(opts.unicode_char)
    ));
    g.ctx
        .line("sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))");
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
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && g.ctx.is_fn_emitted(f) {
            emit_function_ex(&mut g, f, false, false, None)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method_ex(&mut g, m, false, false, None)?;
        }
    }
    // Python runs these at once, so all functions that they call must exist before them.
    for c in order_emitted_top_consts(cp, &g.ctx.reachable) {
        emit_const(&mut g, c)?;
    }

    emit_py_main(&mut g, opts)?;
    Ok(g.ctx.writer.finish())
}

impl<'a> TestTarget<'a> for PyGen<'a> {
    const SYNTAX: TestSyntax = TestSyntax {
        begin: r"_success = True",
        try_open: r"try:",
        catch: &[
            r"except _DafnyHalt as _e:",
            r#"    _dafny_print("FAILED\n\t" + str(_e) + "\n")"#,
            r"    _success = False",
        ],
        if_open: (r"if ", r":"),
        if_else: r"else:",
        if_close: r"",
        fail: r"_success = False",
        finish: (r#"if not _success: raise _DafnyHalt(""#, r#"")"#),
    };

    fn ctx(&mut self) -> &mut CodegenCtx<'a> {
        &mut self.ctx
    }

    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String> {
        emit_stmt_seq(self, stmts, &[], false)
    }

    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String> {
        py_expr(self, e)
    }
}

fn emit_py_main(g: &mut PyGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    g.ctx.line("if __name__ == \"__main__\":");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("def _run_tests(_args):");
        g.ctx.indent();
        emit_tests(g)?;
        g.ctx.dedent();
        g.ctx.line("_dafny_run_main(_run_tests)");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        let mname = g.ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "_args"
        } else {
            ""
        };
        let callee = match main_m.enclosing_datatype {
            Some(cid) if main_m.is_static => format!("{}.{mname}", g.ctx.ty_name(cid)),
            Some(cid) => format!("{}().{mname}", g.ctx.ty_name(cid)),
            None => mname,
        };
        g.ctx
            .line(&format!("_dafny_run_main(lambda _args: {callee}({arg}))"));
    } else {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    Ok(())
}

fn emit_datatype(g: &mut PyGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(g.ctx.cp, dt);
    let traits = collect_transitive_traits(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params));

    g.ctx.line(&format!("class {dt_name}:"));
    g.ctx.indent();
    emit_dafny_types(g, &dt_name, traits.iter().map(|(tr, _)| tr.id));
    g.ctx
        .line("def __eq__(self, other): return _dafny_eq(self, other)");
    g.ctx
        .line("def __ne__(self, other): return not _dafny_eq(self, other)");
    emit_datatype_consts(g, dt)?;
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
    for (tr, _) in &traits {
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
    g.ctx.dedent();
    for ctor in &dt.ctors {
        emit_datatype_ctor(g, dt, &dt_name, ctor, unwrapped);
    }
    g.ctx.blank();
    Ok(())
}

fn emit_dafny_types(g: &mut PyGen<'_>, own_name: &str, trait_ids: impl Iterator<Item = DefId>) {
    let rt_types: Vec<String> = std::iter::once(py_quoted(own_name))
        .chain(trait_ids.map(|id| py_quoted(&g.ctx.ty_name(id))))
        .collect();
    g.ctx.line(&format!(
        "_dafny_types = frozenset([{}])",
        rt_types.join(", ")
    ));
}

fn emit_datatype_ctor(
    g: &mut PyGen<'_>,
    dt: &DatatypeHir,
    dt_name: &str,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    unwrapped: bool,
) {
    let cname = py_ident(&ctor.name);
    let raw_cname = escape_string_lit(&ctor.name, false);
    let display_name = escape_string_lit(&dt_ctor_display_name(dt, ctor), false);
    let non_ghost_params: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
    let fields: Vec<String> = non_ghost_params.iter().map(|p| py_ident(&p.name)).collect();
    let str_fields: Vec<String> = non_ghost_params
        .iter()
        .filter(|p| is_char_seq(g.ctx.cp, &p.ty))
        .map(|p| py_quoted(&py_ident(&p.name)))
        .collect();
    let sub_cls = format!("_{dt_name}_{cname}");
    let fields_tuple = fields
        .iter()
        .map(|f| py_quoted(f))
        .collect::<Vec<_>>()
        .join(", ");
    let fields_tuple_lit = if fields.len() == 1 {
        format!("({fields_tuple},)")
    } else {
        format!("({fields_tuple})")
    };
    g.ctx.line(&format!("class {sub_cls}({dt_name}):"));
    g.ctx.indent();
    g.ctx.line(&format!("__slots__ = {fields_tuple_lit}"));
    g.ctx.line(&format!(
        "_dafny_dt = \"{}\"",
        escape_string_lit(dt_name, false)
    ));
    g.ctx.line(&format!("_tag = \"{raw_cname}\""));
    g.ctx.line(&format!("_display = \"{display_name}\""));
    g.ctx.line(&format!("_fields = {fields_tuple_lit}"));
    g.ctx.line(&format!(
        "_str_fields = frozenset([{}])",
        str_fields.join(", ")
    ));
    g.ctx.line(&format!("_unwrapped = {}", py_bool(unwrapped)));
    g.ctx
        .line(&format!("_is_co = {}", py_bool(dt.is_codatatype)));
    if fields.is_empty() {
        g.ctx.line("def __init__(self): pass");
    } else {
        g.ctx
            .line(&format!("def __init__(self, {}):", fields.join(", ")));
        g.ctx.indent();
        for f in &fields {
            g.ctx.line(&format!("self.{f} = {f}"));
        }
        g.ctx.dedent();
    }
    g.ctx.dedent();
    g.ctx.line(&format!("{dt_name}.{cname} = {sub_cls}"));
}

fn emit_datatype_consts(g: &mut PyGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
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
            let fname = py_ident(&c.name);
            let val = py_const_value(g, c)?;
            if dt_has_auto_init {
                g.ctx
                    .line(&format!("def {fname}(self, {dt_td_s}): return {val}"));
            } else {
                g.ctx.line("@property");
                g.ctx.line(&format!("def {fname}(self): return {val}"));
            }
        }
    }
    for (c, tr, tr_args) in
        collect_inherited_consts(g.ctx.cp, dt.id, &identity_type_args(&dt.type_params))
    {
        for (tp, arg) in tr.type_params.iter().zip(&tr_args) {
            if tp.is_auto_init {
                let td = py_default(g, arg)?;
                g.type_param_defaults.insert(tp.id, td);
            }
        }
        let fname = py_ident(&c.name);
        let val = py_const_value(g, c)?;
        g.ctx.line("@property");
        g.ctx.line(&format!("def {fname}(self): return {val}"));
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

/// Binds each auto-init type parameter to a `_td_<id>` argument, appending those names to `params`.
fn bind_td_params(g: &mut PyGen<'_>, tps: &[TypeParamHir], params: &mut Vec<String>) {
    for tp in tps.iter().filter(|tp| tp.is_auto_init) {
        let td = format!("_td_{}", tp.id);
        g.type_param_defaults.insert(tp.id, td.clone());
        params.push(td);
    }
}

fn py_const_value(g: &mut PyGen<'_>, c: &ConstHir) -> Result<String, String> {
    Ok(match &c.init {
        Some(e) => py_expr(g, e)?,
        None => py_default(g, &c.ty)?,
    })
}

fn emit_static_const_factory(
    g: &mut PyGen<'_>,
    c: &ConstHir,
    td_params: &str,
) -> Result<(), String> {
    let fname = py_ident(&c.name);
    let val = py_const_value(g, c)?;
    g.ctx.line("@staticmethod");
    g.ctx
        .line(&format!("def {fname}({td_params}): return {val}"));
    Ok(())
}

/// Emits the static consts of a generic trait or class as factories taking its type defaults.
fn emit_static_const_factories(
    g: &mut PyGen<'_>,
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

/// Whether Dafny's Python code loses the value that a constructor gives to this constant.
///
/// If a class inherits a constant from a trait and its name is a Python word, the constructor
/// writes one attribute and the getter reads another. The constant keeps its default value.
fn is_lost_trait_const(cp: &CompiledProgram<'_>, receiver: &Ty, name: &str) -> bool {
    let Ty::Class { id, .. } = cp.unwrap_ty(receiver) else {
        return false;
    };
    let Some(class) = cp.classes.get(id) else {
        return false;
    };
    let is_const_of = |id: DefId| {
        let mut consts = cp.program.consts.iter();
        consts.any(|c| c.enclosing_type == Some(id) && !c.is_static && c.name == name)
    };
    DAFNY_PY_RENAMED.contains(&name)
        && !is_const_of(class.id)
        && collect_class_traits(cp, class)
            .iter()
            .any(|t| is_const_of(t.id))
}

fn emit_trait(g: &mut PyGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    g.ctx.line(&format!("class {tname}:"));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    emit_static_const_factories(g, tr.id, &tr.type_params)?;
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
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_newtype(g: &mut PyGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    let nname = g.ctx.ty_name(nt.id);
    g.ctx.line(&format!("class {nname}:"));
    g.ctx.indent();
    let before = g.ctx.writer.len();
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
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_class(g: &mut PyGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    let traits = collect_class_traits(g.ctx.cp, cls);
    g.ctx.line(&format!("class {cname}:"));
    g.ctx.indent();
    let class_tds = emit_class_ctor(g, cls, &cname, &traits)?;
    emit_class_members(g, cls, &traits, &class_tds)?;
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_class_ctor(
    g: &mut PyGen<'_>,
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
    let mut ctor_td_params = vec!["self".to_owned()];
    let mut td_map = HashMap::new();
    for tp in &cls.type_params {
        if tp.is_auto_init {
            ctor_td_params.push(format!("_td_{}", tp.id));
            let field_ref = format!("self._td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, field_ref.clone());
            td_map.insert(tp.id, field_ref);
        }
    }
    emit_dafny_types(g, cname, traits.iter().map(|tr| tr.id));
    g.ctx.line(&format!("_dafny_class = \"{display_esc}\""));
    g.ctx
        .line(&format!("def __init__({}):", ctor_td_params.join(", ")));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("self._td_{} = _td_{}", tp.id, tp.id));
        }
    }
    let identity_args = identity_type_args(&cls.type_params);
    for (tr, tr_args) in collect_transitive_traits(g.ctx.cp, cls.id, &identity_args) {
        for (tr_tp, arg) in tr.type_params.iter().zip(tr_args.iter()) {
            if tr_tp.is_auto_init {
                let val = py_default(g, arg)?;
                g.ctx.line(&format!("self._td_{} = {val}", tr_tp.id));
                let field_ref = format!("self._td_{}", tr_tp.id);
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
            let fname = py_ident(&fld.name);
            if seen_fields.insert(fname.clone()) {
                let fdef = py_default(g, &fld.ty)?;
                g.ctx.line(&format!("self.{fname} = {fdef}"));
            }
        }
    }
    let owner_ids: Vec<DefId> = std::iter::once(cls.id)
        .chain(traits.iter().map(|t| t.id))
        .collect();
    for oid in owner_ids {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_none()
        }) {
            let fname = py_ident(&c.name);
            if seen_fields.insert(fname.clone()) {
                let val = py_default(g, &c.ty)?;
                g.ctx.line(&format!("self.{fname} = {val}"));
            }
        }
    }
    if cls.is_iterator {
        g.ctx.line("self._gen = None");
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.type_param_defaults = prev_td;
    g.ctx.dedent();
    Ok(td_map)
}

fn emit_class_members(
    g: &mut PyGen<'_>,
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
            let fname = py_ident(&c.name);
            if seen_getters.insert(fname.clone())
                && let Some(init) = &c.init
            {
                let val = py_expr(g, init)?;
                g.ctx.line("@property");
                g.ctx.line(&format!("def {fname}(self): return {val}"));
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
        return emit_py_iterator_methods(g, cls, class_tds);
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

fn emit_py_iterator_methods(
    g: &mut PyGen<'_>,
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
        let mut params = vec!["self".to_owned()];
        for tp in &ctor_m.type_params {
            if tp.is_auto_init {
                params.push(format!("_td_{}", tp.id));
            }
        }
        let non_ghost_p: Vec<&VarDeclHir> = ctor_m.params.iter().filter(|p| !p.is_ghost).collect();
        for p in &non_ghost_p {
            params.push(g.ctx.local_name(p));
        }
        g.ctx.line(&format!("def {mname}({}):", params.join(", ")));
        g.ctx.indent();
        for p in &non_ghost_p {
            let fname = py_ident(&p.name);
            let lname = g.ctx.local_name(p);
            g.ctx.line(&format!("self.{fname} = {lname}"));
        }
        g.ctx.line("self._gen = self._iter_body()");
        g.ctx.dedent();
    }
    if let Some(body) = &cls.iterator_body {
        g.ctx.locals.clear();
        g.ctx.local_aliases.clear();
        let prev_td = std::mem::replace(&mut g.type_param_defaults, class_tds.clone());
        let prev_this = g.this_override.replace("self".to_owned());
        let prev_yields = std::mem::replace(&mut g.iter_yields, cls.iterator_yields.clone());
        let prev_ghost =
            std::mem::replace(&mut g.ghost_locals, collect_ghost_locals(&[], &[], body));
        g.ctx.line("def _iter_body(self):");
        g.ctx.indent();
        // Makes this a generator also if the body has no `yield`.
        g.ctx.line("if False: yield");
        emit_py_block_body(g, body, &[])?;
        g.ctx.dedent();
        g.ghost_locals = prev_ghost;
        g.iter_yields = prev_yields;
        g.this_override = prev_this;
        g.type_param_defaults = prev_td;
    }
    if let Some(mn_m) = methods.iter().copied().find(|m| m.name == "MoveNext") {
        let mname = g.ctx.method_name(mn_m.id);
        g.ctx.line(&format!("def {mname}(self):"));
        g.ctx.indent();
        g.ctx
            .line("if self._gen is None: self._gen = self._iter_body()");
        g.ctx
            .line("return next(self._gen, _ITER_DONE) is not _ITER_DONE");
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_const(g: &mut PyGen<'_>, c: &ConstHir) -> Result<(), String> {
    if c.is_static
        && c.enclosing_type
            .is_some_and(|oid| enclosing_takes_tp_args(g.ctx.cp, oid, true))
    {
        return Ok(());
    }
    let name = g.ctx.const_name(c.id);
    let val = py_const_value(g, c)?;
    g.ctx.line(&format!("{name} = {val}"));
    Ok(())
}

/// The parts of a function or method declaration that shape its Python `def`.
struct PyDef<'h> {
    name: String,
    is_static: bool,
    enclosing_datatype: Option<DefId>,
    type_params: &'h [TypeParamHir],
    params: &'h [VarDeclHir],
    ghost_locals: HashSet<LocalId>,
}

/// Emits the `def` line in a fresh local scope, then `body` with the value parameter names.
fn emit_py_def(
    g: &mut PyGen<'_>,
    def: PyDef<'_>,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
    body: impl FnOnce(&mut PyGen<'_>, Vec<String>) -> Result<(), String>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    if let Some(tds) = class_tds {
        g.type_param_defaults.extend(tds.clone());
    }
    let mut params = Vec::new();
    let mut is_static_method = false;
    if in_class {
        if explicit_self {
            is_static_method = true;
            params.push("_self".to_owned());
        } else if def.is_static {
            is_static_method = true;
        } else {
            params.push("self".to_owned());
        }
    }
    if let Some(oid) = def.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, def.is_static)
    {
        bind_td_params(g, owner_type_params(g.ctx.cp, oid), &mut params);
    }
    bind_td_params(g, def.type_params, &mut params);
    let mut value_names = Vec::new();
    for p in def.params.iter().filter(|p| !p.is_ghost) {
        let pn = g.ctx.local_name(p);
        value_names.push(pn.clone());
        params.push(pn);
    }
    let prev_this = g.this_override.clone();
    if explicit_self {
        g.this_override = Some("_self".to_owned());
    }
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, def.ghost_locals);
    if is_static_method {
        g.ctx.line("@staticmethod");
    }
    g.ctx
        .line(&format!("def {}({}):", def.name, params.join(", ")));
    g.ctx.indent();
    body(g, value_names)?;
    g.ctx.dedent();
    g.ctx.blank();
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_function_ex(
    g: &mut PyGen<'_>,
    f: &FunctionHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    let def = PyDef {
        name: g.ctx.fn_name(f.id),
        is_static: f.is_static,
        enclosing_datatype: f.enclosing_datatype,
        type_params: &f.type_params,
        params: &f.params,
        ghost_locals: f.by_method.as_ref().map_or_else(HashSet::new, |stmts| {
            collect_ghost_locals(&f.params, f.return_var.as_slice(), stmts)
        }),
    };
    emit_py_def(g, def, in_class, explicit_self, class_tds, |g, names| {
        emit_function_body(g, f, &names)
    })
}

/// Emits a statement body, looping around it when it ends in a self tail call.
fn emit_py_tail_loop_body(
    g: &mut PyGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    target: TailTarget,
) -> Result<(), String> {
    if !stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, target.id, &target.ret_ids, stmts) {
        return emit_stmt_seq(g, stmts, all_returns, false);
    }
    let prev_tail = g.tail_target.replace(target);
    g.ctx.line("while True:");
    g.ctx.indent();
    emit_stmt_seq(g, stmts, all_returns, true)?;
    g.ctx.line("break");
    g.ctx.dedent();
    g.tail_target = prev_tail;
    Ok(())
}

fn emit_function_body(
    g: &mut PyGen<'_>,
    f: &FunctionHir,
    tail_param_names: &[String],
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets = f.return_var.as_slice();
        for rv in rets {
            if !rv.is_ghost {
                let rn = g.ctx.local_name(rv);
                let def = py_default(g, &rv.ty)?;
                g.ctx.line(&format!("{rn} = {def}"));
            }
        }
        let target = TailTarget {
            id: f.id,
            ret_ids: rets.iter().map(|r| r.id).collect(),
            param_names: tail_param_names.to_vec(),
            has_this: !f.is_static,
        };
        emit_py_tail_loop_body(g, stmts, rets, target)?;
        if let Some(rv) = &f.return_var
            && !rv.is_ghost
        {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn}"));
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) && !tail_param_names.is_empty() {
            let tt = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            };
            g.ctx.line("while True:");
            g.ctx.indent();
            emit_py_tail_fn_expr(g, body, &tt)?;
            g.ctx.dedent();
        } else {
            let b = py_expr(g, body)?;
            g.ctx.line(&format!("return {b}"));
        }
    } else {
        let def = py_default(g, &f.return_ty)?;
        g.ctx.line(&format!("return {def}"));
    }
    Ok(())
}

fn emit_method_ex(
    g: &mut PyGen<'_>,
    m: &MethodHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    let def = PyDef {
        name: g.ctx.method_name(m.id),
        is_static: m.is_static,
        enclosing_datatype: m.enclosing_datatype,
        type_params: &m.type_params,
        params: &m.params,
        ghost_locals: m.body.as_ref().map_or_else(HashSet::new, |body| {
            collect_ghost_locals(&m.params, &m.returns, body)
        }),
    };
    emit_py_def(g, def, in_class, explicit_self, class_tds, |g, names| {
        emit_method_body(g, m, names)
    })
}

fn emit_method_body(
    g: &mut PyGen<'_>,
    m: &MethodHir,
    tail_param_names: Vec<String>,
) -> Result<(), String> {
    let before = g.ctx.writer.len();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    for r in &rets {
        let rn = g.ctx.local_name(r);
        let def = py_default(g, &r.ty)?;
        g.ctx.line(&format!("{rn} = {def}"));
    }
    if let Some(body) = &m.body {
        let target = TailTarget {
            id: m.id,
            ret_ids: rets.iter().map(|r| r.id).collect(),
            param_names: tail_param_names,
            has_this: !m.is_static,
        };
        emit_py_tail_loop_body(g, body, &m.returns, target)?;
    }
    if !rets.is_empty() {
        let names: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        emit_py_return(g, &names);
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    Ok(())
}

fn emit_stmt_seq(
    g: &mut PyGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let exec_stmts: Vec<&TypedStmt> = stmts
        .iter()
        .filter(|s| !is_compiled_noop(g.ctx.cp, &g.ghost_locals, s))
        .collect();
    if exec_stmts.is_empty() {
        g.ctx.line("pass");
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
    g: &mut PyGen<'_>,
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
            let cs = py_guard(g, cond.as_ref(), else_branch.is_some())?;
            g.ctx.line(&format!("if {cs}:"));
            g.ctx.indent();
            emit_stmt_seq(g, then_branch, all_returns, true)?;
            g.ctx.dedent();
            g.ctx.line("else:");
            g.ctx.indent();
            if let Some(el) = else_branch {
                emit_stmt_seq(g, std::slice::from_ref(el), all_returns, true)?;
            } else {
                g.ctx.line("break");
            }
            g.ctx.dedent();
            Ok(true)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let sc_tmp = emit_py_scrutinee(g, "_m", scrutinee)?;
            for (idx, c) in cases.iter().enumerate() {
                open_py_case(g, &sc_tmp, idx, &c.pattern)?;
                emit_stmt_seq(g, &c.body, all_returns, true)?;
                g.ctx.dedent();
            }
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
            emit_py_tail_continue(g, &tt, receiver.as_ref(), &raw_args)?;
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
            emit_py_tail_continue(g, &tt, receiver, &raw_args)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn emit_py_tail_continue(
    g: &mut PyGen<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    args: &[&TypedExpr],
) -> Result<(), String> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(py_expr(g, a)?);
    }
    let mut names = tt.param_names.clone();
    if tt.has_this
        && let Some(recv) = receiver
    {
        let rv = py_expr(g, recv)?;
        let this_s = g.this_name().to_owned();
        if rv != this_s {
            names.insert(0, this_s);
            vals.insert(0, rv);
        }
    }
    if names.len() == 1 {
        g.ctx.line(&format!("{} = {}", names[0], vals[0]));
    } else if names.len() > 1 {
        g.ctx
            .line(&format!("({}) = ({})", names.join(", "), vals.join(", ")));
    }
    g.ctx.line("continue");
    Ok(())
}

fn emit_py_tail_fn_expr(
    g: &mut PyGen<'_>,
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
            emit_py_tail_continue(g, tt, receiver.as_deref(), &raw_args)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = py_expr(g, cond)?;
            g.ctx.line(&format!("if {cs}:"));
            g.ctx.indent();
            emit_py_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("else:");
            g.ctx.indent();
            emit_py_tail_fn_expr(g, else_branch, tt)?;
            g.ctx.dedent();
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
                let rs = py_expr(g, r)?;
                g.ctx.line(&format!("{vn} = {rs}"));
            }
            emit_py_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc_tmp = emit_py_scrutinee(g, "_pm", scrutinee)?;
            for (idx, c) in cases.iter().enumerate() {
                open_py_case(g, &sc_tmp, idx, &c.pattern)?;
                emit_py_tail_fn_expr(g, &c.body, tt)?;
                g.ctx.dedent();
            }
            Ok(())
        }
        _ => {
            let b = py_expr(g, expr)?;
            g.ctx.line(&format!("return {b}"));
            Ok(())
        }
    }
}

fn emit_py_scrutinee(
    g: &mut PyGen<'_>,
    prefix: &str,
    scrutinee: &TypedExpr,
) -> Result<String, String> {
    let tmp = g.ctx.fresh_tmp(prefix);
    let sc = py_expr(g, scrutinee)?;
    g.ctx.line(&format!("{tmp} = _dafny_force({sc})"));
    Ok(tmp)
}

/// Opens the `if`/`elif` arm of a match case, leaving the writer indented inside it.
/// Returns the writer length before the pattern bindings.
fn open_py_case(
    g: &mut PyGen<'_>,
    sc_tmp: &str,
    idx: usize,
    pattern: &TypedPattern,
) -> Result<usize, String> {
    g.ctx.register_pattern_aliases(pattern);
    let kw = if idx == 0 { "if" } else { "elif" };
    let mut binds = Vec::new();
    let cond = py_pattern_cond(g, sc_tmp, pattern, &mut binds)?;
    g.ctx.line(&format!("{kw} {cond}:"));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    for (name, e) in binds {
        g.ctx.line(&format!("{name} = {e}"));
    }
    Ok(before)
}

/// Closes the current `try` body with a handler that re-raises unless it targets `label`.
pub(crate) fn emit_py_except(g: &mut PyGen<'_>, exc: &str, var: &str, label: &str) {
    g.ctx.dedent();
    g.ctx.line(&format!("except {exc} as {var}:"));
    g.ctx.indent();
    g.ctx
        .line(&format!("if {var}.target != \"{label}\": raise"));
    g.ctx.dedent();
}

/// Wraps `body` in a `try` that a labelled `break` can target.
fn emit_py_labeled_block(
    g: &mut PyGen<'_>,
    label: String,
    prefix: &str,
    body: impl FnOnce(&mut PyGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let id = g.ctx.fresh_tmp(prefix);
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: Some(label),
        break_label: id.clone(),
        continue_label: id.clone(),
        is_loop: false,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line("try:");
    g.ctx.indent();
    let res = body(g);
    emit_py_except(g, "_PyBreak", "_b", &id);
    g.ctx.loop_stack.pop();
    res
}

pub(crate) fn emit_stmt(
    g: &mut PyGen<'_>,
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
        return emit_py_labeled_block(g, lbl.clone(), "_lbl", |g| {
            emit_stmt_inner(g, stmt, all_returns, None)
        });
    }
    emit_stmt_inner(g, stmt, all_returns, dafny_label)
}

#[allow(clippy::too_many_lines)]
fn emit_stmt_inner(
    g: &mut PyGen<'_>,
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
            let es = py_expr(g, e)?;
            g.ctx.line(&es);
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
        } => emit_for_stmt(
            g,
            var,
            start,
            *dir,
            end.as_ref(),
            body.as_deref(),
            all_returns,
            dafny_label,
        ),
        TypedStmtKind::Match { scrutinee, cases } => {
            emit_match_stmt(g, scrutinee, cases, all_returns)
        }
        TypedStmtKind::Expect { expr, msg } => {
            let call = py_expect_call(g, stmt.span, expr, msg.as_ref())?;
            g.ctx.line(&call);
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            emit_py_loop_exit(g, label.as_deref(), *count, false)
        }
        TypedStmtKind::Continue { label, count } => {
            emit_py_loop_exit(g, label.as_deref(), *count, true)
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            // Dafny prints each value before it calculates the next one.
            for a in args {
                let value = print_arg(g, a)?;
                g.ctx.line(&format!("_dafny_print({value})"));
            }
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            emit_assign_such_that_stmt(g, lhs, predicate)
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
            emit_py_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        TypedStmtKind::Yield(values) => emit_yield_stmt(g, values),
        TypedStmtKind::Forall { .. }
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Opaque { .. } => Ok(()),
    }
}

fn emit_yield_stmt(g: &mut PyGen<'_>, values: &[TypedExpr]) -> Result<(), String> {
    let yf_names = g.iter_yields.clone();
    for (yf, val) in yf_names.iter().zip(values.iter()) {
        let v_s = py_expr(g, val)?;
        let f_ident = py_ident(yf);
        g.ctx.line(&format!("self.{f_ident} = {v_s}"));
    }
    g.ctx.line("yield");
    Ok(())
}

fn emit_assign_such_that_stmt(
    g: &mut PyGen<'_>,
    lhs: &[TypedAssignLhs],
    predicate: &TypedExpr,
) -> Result<(), String> {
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
        emit_py_such_that_stmt(g, &vars, predicate)
    }
}

fn emit_block_stmt(
    g: &mut PyGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        emit_py_labeled_block(g, lbl, "_blk", |g| {
            emit_py_block_body(g, stmts, all_returns)
        })
    } else {
        emit_py_block_body(g, stmts, all_returns)
    }
}

/// A value as `print` and a halt show it.
fn print_arg(g: &mut PyGen<'_>, arg: &TypedExpr) -> Result<String, String> {
    let s = py_expr(g, arg)?;
    Ok(match print_form(g.ctx.cp, &arg.ty, true) {
        PrintForm::Text => format!("_dafny_print_str({s})"),
        PrintForm::MaybeCharacters => format!("_dafny_print_value({s})"),
        PrintForm::Value => s,
    })
}

fn py_expect_call(
    g: &mut PyGen<'_>,
    span: bayleaf_core::Span,
    expr: &TypedExpr,
    msg: Option<&TypedExpr>,
) -> Result<String, String> {
    let es = py_expr(g, expr)?;
    let ms = match msg {
        Some(m) => print_arg(g, m)?,
        None => "\"expectation violation\"".to_owned(),
    };
    let at = py_quoted(&g.ctx.cp.halt_prefix(span));
    Ok(format!("_dafny_expect({es}, {at}, lambda: {ms})"))
}

/// Condition of an `if` or `while` guard. Dafny compiles `while *` to a loop that never runs, and
/// `if *` to its `then` branch only when there is an `else` branch, so `*` has the value `star`.
fn py_guard(g: &mut PyGen<'_>, cond: Option<&TypedExpr>, star: bool) -> Result<String, String> {
    let star_s = if star { "True" } else { "False" };
    cond.map_or_else(|| Ok(star_s.to_owned()), |c| py_expr(g, c))
}

fn emit_if_stmt(
    g: &mut PyGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = py_guard(g, cond, else_branch.is_some())?;
    g.ctx.line(&format!("if {cs}:"));
    g.ctx.indent();
    emit_py_block_body(g, then_branch, all_returns)?;
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("else:");
        g.ctx.indent();
        emit_py_block_body(g, std::slice::from_ref(el), all_returns)?;
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut PyGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "elif" };
        let gs = py_expr(g, guard)?;
        g.ctx.line(&format!("{kw} {gs}:"));
        g.ctx.indent();
        emit_py_block_body(g, body, all_returns)?;
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut PyGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = py_guard(g, cond, false)?;
    let id = g.ctx.fresh_tmp("_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: id.clone(),
        continue_label: id.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line("try:");
    g.ctx.indent();
    g.ctx.line(&format!("while {cs}:"));
    g.ctx.indent();
    g.ctx.line("try:");
    g.ctx.indent();
    if let Some(b) = body {
        emit_py_block_body(g, b, all_returns)?;
    } else {
        g.ctx.line("pass");
    }
    emit_py_except(g, "_PyContinue", "_c", &id);
    g.ctx.dedent();
    emit_py_except(g, "_PyBreak", "_b", &id);
    g.ctx.loop_stack.pop();
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_for_stmt(
    g: &mut PyGen<'_>,
    var: &VarDeclHir,
    start: &TypedExpr,
    dir: ForDir,
    end: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let vn = g.ctx.local_name(var);
    let ss = py_expr(g, start)?;
    let id = g.ctx.fresh_tmp("_for");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: id.clone(),
        continue_label: id.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line("try:");
    g.ctx.indent();
    if let Some(end_e) = end {
        let es = py_expr(g, end_e)?;
        if dir == ForDir::To {
            g.ctx.line(&format!("for {vn} in range({ss}, {es}):"));
        } else {
            g.ctx
                .line(&format!("for {vn} in range(({ss}) - 1, ({es}) - 1, -1):"));
        }
        g.ctx.indent();
    } else {
        let first = g.ctx.fresh_tmp("_first");
        let (step, init_v) = if dir == ForDir::To {
            ("1", ss)
        } else {
            ("-1", format!("({ss}) - 1"))
        };
        g.ctx.line(&format!("{vn} = {init_v}"));
        g.ctx.line(&format!("{first} = True"));
        g.ctx.line("while True:");
        g.ctx.indent();
        g.ctx.line(&format!("if not {first}: {vn} += {step}"));
        g.ctx.line(&format!("{first} = False"));
    }
    g.ctx.line("try:");
    g.ctx.indent();
    if let Some(b) = body {
        emit_py_block_body(g, b, all_returns)?;
    } else {
        g.ctx.line("pass");
    }
    emit_py_except(g, "_PyContinue", "_c", &id);
    g.ctx.dedent();
    emit_py_except(g, "_PyBreak", "_b", &id);
    g.ctx.loop_stack.pop();
    Ok(())
}

/// Emits `break` / `continue`, raising to reach any loop other than the innermost.
fn emit_py_loop_exit(
    g: &mut PyGen<'_>,
    label: Option<&str>,
    count: usize,
    is_continue: bool,
) -> Result<(), String> {
    let (keyword, exc) = if is_continue {
        ("continue", "_PyContinue")
    } else {
        ("break", "_PyBreak")
    };
    if label.is_none() && count <= 1 {
        g.ctx.line(keyword);
        return Ok(());
    }
    let target = if is_continue {
        g.ctx.resolve_continue_target(label, count)
    } else {
        g.ctx.resolve_break_target(label, count)
    };
    let Some(frame) = target else {
        return Err(format!(
            "could not resolve target for `{keyword}` in Python codegen"
        ));
    };
    let dest = if is_continue {
        &frame.continue_label
    } else {
        &frame.break_label
    };
    let raise = format!("raise {exc}(\"{dest}\")");
    g.ctx.line(&raise);
    Ok(())
}

pub(crate) fn emit_py_block_body(
    g: &mut PyGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let before = g.ctx.writer.len();
    for s in stmts {
        emit_stmt(g, s, all_returns, None)?;
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    Ok(())
}

fn emit_var_decl(
    g: &mut PyGen<'_>,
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
    if let Some(TypedVarInit::SuchThat { predicate, .. }) = init {
        let var_info: Vec<(LocalId, String, Ty)> = exec
            .iter()
            .map(|v| {
                let vn = g.ctx.local_name(v);
                (v.id, vn, v.ty.clone())
            })
            .collect();
        for (_, vn, ty) in &var_info {
            let def = py_default(g, ty)?;
            g.ctx.line(&format!("{vn} = {def}"));
        }
        return emit_py_such_that_stmt(g, &var_info, predicate);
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
            let rs = py_rhs(g, r, &v.ty)?;
            g.ctx.line(&format!("{vn} = {rs}"));
        }
    } else {
        for v in exec {
            let vn = g.ctx.local_name(v);
            let def = py_default(g, &v.ty)?;
            g.ctx.line(&format!("{vn} = {def}"));
        }
    }
    Ok(())
}

fn py_rhs(g: &mut PyGen<'_>, rhs: &TypedAssignRhs, ty: &Ty) -> Result<String, String> {
    match rhs {
        TypedAssignRhs::Expr(e) => py_expr(g, e),
        TypedAssignRhs::Havoc(_) => py_default(g, ty),
    }
}

/// Saves the value of a part of a target, if this is necessary.
fn hold_py(
    g: &mut PyGen<'_>,
    e: &TypedExpr,
    of_call: bool,
    prefix: &str,
) -> Result<String, String> {
    let value = py_expr(g, e)?;
    if of_call && is_stable_expr(e) {
        return Ok(value);
    }
    let tmp = g.ctx.fresh_tmp(prefix);
    g.ctx.line(&format!("{tmp} = {value}"));
    Ok(tmp)
}

enum PreparedPyLhs {
    Local(String),
    Field(String, String),
    Index(String, Vec<String>),
}

/// Saves the parts of a target. For the target of a call, a stable part stays as it is.
fn prepare_py_lhs(
    g: &mut PyGen<'_>,
    lhs: &TypedAssignLhs,
    of_call: bool,
) -> Result<PreparedPyLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedPyLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let r_tmp = hold_py(g, receiver, of_call, "_lr")?;
            if is_lost_trait_const(g.ctx.cp, &receiver.ty, field) {
                return Ok(PreparedPyLhs::Field(r_tmp, format!("_{field}_")));
            }
            Ok(PreparedPyLhs::Field(r_tmp, py_ident(field)))
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let r_tmp = hold_py(g, receiver, of_call, "_lr")?;
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("0".to_owned());
            } else {
                for idx in indices {
                    idx_tmps.push(hold_py(g, idx, of_call, "_li")?);
                }
            }
            Ok(PreparedPyLhs::Index(r_tmp, idx_tmps))
        }
    }
}

fn write_py_lhs(g: &mut PyGen<'_>, target: PreparedPyLhs, val: &str) {
    match target {
        PreparedPyLhs::Local(name) => g.ctx.line(&format!("{name} = {val}")),
        PreparedPyLhs::Field(recv, field) => g.ctx.line(&format!("{recv}.{field} = {val}")),
        PreparedPyLhs::Index(recv, idxs) => {
            let mut chain = String::new();
            for i in &idxs {
                let _ = write!(chain, "[{i}]");
            }
            g.ctx.line(&format!("{recv}{chain} = {val}"));
        }
    }
}

fn emit_assign(
    g: &mut PyGen<'_>,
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
            [_] => Some(prepare_py_lhs(g, l, true)?),
            _ => None,
        };
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = py_rhs(g, r, l.ty())?;
        g.ctx.line(&format!("{tmp} = {rs}"));
        let target = match first {
            Some(target) => target,
            None => prepare_py_lhs(g, l, false)?,
        };
        pairs.push((target, tmp));
    }
    for (target, tmp) in pairs {
        write_py_lhs(g, target, &tmp);
    }
    Ok(())
}

/// Prepares the targets of a call before the call, because the call can change the heap that the
/// receivers and indices read. `None` marks a result that only a ghost target receives.
fn prepare_py_out_targets(
    g: &mut PyGen<'_>,
    outs: &[&TypedAssignLhs],
) -> Result<Vec<Option<PreparedPyLhs>>, String> {
    outs.iter()
        .map(|l| {
            if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                Ok(None)
            } else {
                prepare_py_lhs(g, l, true).map(Some)
            }
        })
        .collect()
}

fn emit_method_call(
    g: &mut PyGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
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
        cargs.extend(py_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(py_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    )?);
    for a in exec_call_args(m_hir.map(|m| m.params.as_slice()), args) {
        cargs.push(py_expr(g, a)?);
    }
    let call = py_member_call_expr(
        g,
        &mname,
        m_hir.and_then(|m| m.enclosing_datatype),
        m_hir.is_none_or(|m| m.is_static),
        receiver,
        &cargs,
    )?;
    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    let targets = prepare_py_out_targets(g, &exec_outs)?;
    if targets.is_empty() {
        g.ctx.line(&call);
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("{tmp} = {call}"));
        let is_single = targets.len() == 1;
        for (i, target) in targets.into_iter().enumerate() {
            if let Some(target) = target {
                let val = if is_single {
                    tmp.clone()
                } else {
                    format!("{tmp}[{i}]")
                };
                write_py_lhs(g, target, &val);
            }
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut PyGen<'_>,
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
        py_exprs(g, exec_return_values(all_returns, values))?
    };
    emit_py_return(g, &vals);
    Ok(())
}

fn emit_py_return(g: &mut PyGen<'_>, values: &[String]) {
    match values {
        [] => g.ctx.line("return"),
        [v] => g.ctx.line(&format!("return {v}")),
        _ => g.ctx.line(&format!("return ({})", values.join(", "))),
    }
}

fn emit_match_stmt(
    g: &mut PyGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = emit_py_scrutinee(g, "_m", scrutinee)?;
    for (idx, c) in cases.iter().enumerate() {
        let before = open_py_case(g, &sc_tmp, idx, &c.pattern)?;
        for s in &c.body {
            emit_stmt(g, s, all_returns, None)?;
        }
        if g.ctx.writer.len() == before {
            g.ctx.line("pass");
        }
        g.ctx.dedent();
    }
    Ok(())
}

fn py_pattern_cond(
    g: &mut PyGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("True".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                bindings.push((g.ctx.local_name(v), scrut.to_owned()));
            }
            Ok("True".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = py_expr(g, e)?;
            Ok(format!("_dafny_eq({scrut}, {ls})"))
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Python pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python pattern".to_owned());
            };
            let cname = py_ident(&ctor.name);
            let mut conds = vec![format!("isinstance({scrut}, {dt_name}.{cname})")];
            for (f, sub) in exec_pattern_ctor_args(ctor, args) {
                let fname = py_ident(&f.name);
                let access = format!("_dafny_force(({scrut}).{fname})");
                conds.push(py_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" and "))
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!("isinstance({scrut}, tuple)")];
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
            for (i, sub) in compiled {
                conds.push(py_pattern_cond(
                    g,
                    &format!("_dafny_force(({scrut})[{i}])"),
                    sub,
                    bindings,
                )?);
            }
            Ok(conds.join(" and "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = py_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = py_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("(({l_e}) if ({cond}) else ({r_e}))")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) or ({rc}))"))
        }
    }
}

pub(crate) fn py_default(g: &mut PyGen<'_>, ty: &Ty) -> Result<String, String> {
    py_default_at(g, ty, 0)
}

fn py_default_at(g: &mut PyGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("None".to_owned());
    }
    let cp = g.ctx.cp;
    let witness = match ty {
        Ty::Subset { id, .. } => cp.subsets.get(id).map(|sub| &sub.witness),
        Ty::Newtype { id, .. } => cp.newtypes.get(id).map(|nt| &nt.witness),
        Ty::Ghost(inner) => return py_default_at(g, inner, depth),
        _ => None,
    };
    if let Some(TypedWitness::Expr(w)) = witness {
        return py_expr(g, w);
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("False".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("0".to_owned()),
        Ty::Real => Ok("_dafny_real(0, 1)".to_owned()),
        Ty::Fp32 | Ty::Fp64 => Ok("0.0".to_owned()),
        Ty::Char => Ok("_DafnyChar(\"D\")".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "None".to_owned())),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                Ok("\"\"".to_owned())
            } else {
                Ok("[]".to_owned())
            }
        }
        Ty::Set(_) | Ty::ISet(_) => Ok("_DafnySet()".to_owned()),
        Ty::MultiSet(_) => Ok("_DafnyMultiSet()".to_owned()),
        Ty::Map(_, _) | Ty::IMap(_, _) => Ok("_DafnyMap()".to_owned()),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(py_default_at(g, e, depth + 1)?);
                }
            }
            Ok(format!("_dafny_tuple({})", ds.join(", ")))
        }
        Ty::Datatype { id, args, .. } => py_default_datatype(g, *id, args, depth),
        Ty::Array {
            nullable: false,
            dims,
            ..
        } => {
            if *dims <= 1 {
                Ok("_dafny_new_array([])".to_owned())
            } else {
                Ok(format!(
                    "_dafny_new_array([], ({}))",
                    vec!["0"; *dims].join(", ")
                ))
            }
        }
        Ty::Arrow { kind, ret, .. } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("None".to_owned());
            }
            let rdef = py_default_at(g, ret, depth + 1)?;
            Ok(format!("(lambda *_args: {rdef})"))
        }
        _ => Ok("None".to_owned()),
    }
}

fn py_default_datatype(
    g: &mut PyGen<'_>,
    id: DefId,
    args: &[Ty],
    depth: usize,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let Some(dt) = cp.datatypes.get(&id).copied() else {
        return Ok("None".to_owned());
    };
    let Some(ctor) = grounding_ctor(cp, dt) else {
        return Ok("None".to_owned());
    };
    let dt_name = g.ctx.ty_name(dt.id);
    let cname = py_ident(&ctor.name);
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
            ctor_args.push(py_default_at(g, &pty, depth + 1)?);
        }
    }
    let call = format!("{dt_name}.{cname}({})", ctor_args.join(", "));
    if dt.is_codatatype && !ctor.is_ghost {
        Ok(format!("_dafny_lazy(lambda: {call})"))
    } else {
        Ok(call)
    }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn py_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Assigned(_) => Ok("True".to_owned()),
        TypedExprKind::BoolLit(b) => Ok(if *b { "True" } else { "False" }.to_owned()),
        TypedExprKind::IntLit(s) => Ok(clean_py_int_lit(s)),
        TypedExprKind::RealLit(s) => {
            let fmt_f64 = |v: f64| {
                if v.is_nan() {
                    "float('nan')".to_owned()
                } else if v.is_infinite() {
                    if v.is_sign_negative() {
                        "float('-inf')".to_owned()
                    } else {
                        "float('inf')".to_owned()
                    }
                } else {
                    format!("({v:?})")
                }
            };
            match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Fp32 => Ok(fmt_f64(f64::from(f32::from_bits(
                    crate::common::fp_lit_bits32(s, false),
                )))),
                Ty::Fp64 => Ok(fmt_f64(f64::from_bits(crate::common::fp_lit_bits64(
                    s, false,
                )))),
                _ => Ok(format!("_dafny_real_from_str(\"{}\")", decimal_digits(s))),
            }
        }
        TypedExprKind::ApproxLit { text, is_neg } => {
            let v = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Fp32 => f64::from(f32::from_bits(crate::common::fp_lit_bits32(text, *is_neg))),
                _ => f64::from_bits(crate::common::fp_lit_bits64(text, *is_neg)),
            };
            Ok(if v.is_nan() {
                "float('nan')".to_owned()
            } else if v.is_infinite() {
                if v.is_sign_negative() {
                    "float('-inf')".to_owned()
                } else {
                    "float('inf')".to_owned()
                }
            } else if v == 0.0 && *is_neg {
                "(-0.0)".to_owned()
            } else {
                format!("({v:?})")
            })
        }
        TypedExprKind::FpConst(kind, c) => {
            let v = match kind {
                bayleaf_resolve::FpKind::Fp32 => {
                    f64::from(f32::from_bits(crate::common::fp_const_bits32(*c)))
                }
                bayleaf_resolve::FpKind::Fp64 => f64::from_bits(crate::common::fp_const_bits64(*c)),
            };
            Ok(if v.is_nan() {
                "float('nan')".to_owned()
            } else if v.is_infinite() {
                if v.is_sign_negative() {
                    "float('-inf')".to_owned()
                } else {
                    "float('inf')".to_owned()
                }
            } else {
                format!("({v:?})")
            })
        }
        TypedExprKind::FpBuiltin(kind, op, args) => {
            use bayleaf_resolve::{FpKind, FpOp};
            let es: Vec<String> = args
                .iter()
                .map(|a| py_expr(g, a))
                .collect::<Result<_, _>>()?;
            let a0 = es.first().map_or("0.0", String::as_str);
            let a1 = es.get(1).map_or("0.0", String::as_str);
            let min_n = match kind {
                FpKind::Fp32 => f64::from(f32::MIN_POSITIVE),
                FpKind::Fp64 => f64::MIN_POSITIVE,
            };
            let wrap = |s: String| match kind {
                FpKind::Fp32 => format!("_dafny_f32({s})"),
                FpKind::Fp64 => s,
            };
            Ok(match op {
                FpOp::IsNaN => format!("__import__('math').isnan({a0})"),
                FpOp::IsFinite => format!("__import__('math').isfinite({a0})"),
                FpOp::IsInfinite => format!("__import__('math').isinf({a0})"),
                FpOp::IsNormal => format!(
                    "(__import__('math').isfinite({a0}) and ({a0}) != 0.0 and abs({a0}) >= {min_n:?})"
                ),
                FpOp::IsSubnormal => format!("(({a0}) != 0.0 and abs({a0}) < {min_n:?})"),
                FpOp::IsZero => format!("(({a0}) == 0.0)"),
                FpOp::IsNegative => format!(
                    "(not __import__('math').isnan({a0}) and __import__('math').copysign(1.0, {a0}) < 0.0)"
                ),
                FpOp::IsPositive => format!(
                    "(not __import__('math').isnan({a0}) and __import__('math').copysign(1.0, {a0}) > 0.0)"
                ),
                FpOp::Equal => format!("(({a0}) == ({a1}))"),
                FpOp::Less => format!("(({a0}) < ({a1}))"),
                FpOp::LessOrEqual => format!("(({a0}) <= ({a1}))"),
                FpOp::Greater => format!("(({a0}) > ({a1}))"),
                FpOp::GreaterOrEqual => format!("(({a0}) >= ({a1}))"),
                FpOp::Add => wrap(format!("(({a0}) + ({a1}))")),
                FpOp::Sub => wrap(format!("(({a0}) - ({a1}))")),
                FpOp::Mul => wrap(format!("(({a0}) * ({a1}))")),
                FpOp::Div => wrap(format!("(({a0}) / ({a1}))")),
                FpOp::Min => format!("min({a0}, {a1})"),
                FpOp::Max => format!("max({a0}, {a1})"),
                FpOp::Neg => format!("(-({a0}))"),
                FpOp::Abs => format!("abs({a0})"),
                FpOp::Sqrt => wrap(format!("__import__('math').sqrt({a0})")),
                FpOp::Floor => format!("float(__import__('math').floor({a0}))"),
                FpOp::Ceiling => format!("float(__import__('math').ceil({a0}))"),
                FpOp::Round => format!("float(round({a0}))"),
                FpOp::Truncate => format!("float(__import__('math').trunc({a0}))"),
                FpOp::ToInt => format!("__import__('math').trunc({a0})"),
            })
        }
        TypedExprKind::CharLit(s, raw_unit) => Ok(raw_unit.as_ref().map_or_else(
            || format!("_DafnyChar('{}')", escape_char_lit(s, false)),
            |u| format!("_DafnyChar(0x{u:04x})"),
        )),
        TypedExprKind::StringLit(s, raw_units) => Ok(py_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            py_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(g.this_name().to_owned()),
        TypedExprKind::Null => Ok("None".to_owned()),
        TypedExprKind::Tuple(elems) => py_tuple_expr(g, &expr.ty, elems),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!("({})[{mapped}]", py_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => py_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("_dafny_len({})", py_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => py_unary_expr(g, *op, inner, &expr.ty),
        TypedExprKind::Binary { op, left, right } => {
            let ls = py_expr(g, left)?;
            let rs = py_expr(g, right)?;
            py_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty, &expr.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => py_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => py_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => py_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => py_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => py_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => py_control_expr(g, expr),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = py_expr(g, inner)?;
            py_is_type_expr(g, &ins, &inner.ty, target)
        }
        other => Err(format!(
            "ghost or invalid expression (`{}`) encountered in executable Python codegen",
            std::any::type_name_of_val(other)
        )),
    }
}

fn py_const_ref_expr(
    g: &mut PyGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = py_ident(&c.name);
        let recv_s = if let Some(rec) = receiver {
            format!("_dafny_force({})", py_expr(g, rec)?)
        } else {
            g.this_name().to_owned()
        };
        if let Some(eid) = c.enclosing_type
            && g.ctx.cp.datatypes.contains_key(&eid)
            && enclosing_takes_tp_args(g.ctx.cp, eid, false)
        {
            let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
            let tds = py_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
            return Ok(format!("{recv_s}.{fname}({})", tds.join(", ")));
        }
        Ok(format!("{recv_s}.{fname}"))
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let fname = py_ident(&c.name);
        let tname = g.ctx.ty_name(eid);
        let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
        let tds = py_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
        Ok(format!("{tname}.{fname}({})", tds.join(", ")))
    } else {
        Ok(g.ctx.const_name(id))
    }
}

fn py_tuple_expr(g: &mut PyGen<'_>, ty: &Ty, elems: &[TypedExpr]) -> Result<String, String> {
    let es = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
        py_exprs(g, ids.into_iter().filter_map(|i| elems.get(i)))?
    } else {
        py_exprs(g, elems)?
    };
    Ok(format!("_dafny_tuple({})", es.join(", ")))
}

pub(crate) fn py_exprs<'e>(
    g: &mut PyGen<'_>,
    exprs: impl IntoIterator<Item = &'e TypedExpr>,
) -> Result<Vec<String>, String> {
    exprs.into_iter().map(|e| py_expr(g, e)).collect()
}

fn py_unary_expr(
    g: &mut PyGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let s = py_expr(g, inner)?;
    match op {
        UnOp::Not => match g.ctx.cp.unwrap_ty(&inner.ty) {
            Ty::BitVec(w) => Ok(format!("_dafny_bv_mask(~({s}), {w})")),
            _ => Ok(format!("(not ({s}))")),
        },
        UnOp::Neg => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::BitVec(w) => Ok(format!("_dafny_bv_mask(-({s}), {w})")),
            _ => Ok(format!("-({s})")),
        },
        UnOp::BitNot => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::BitVec(w) => Ok(format!("_dafny_bv_mask(~({s}), {w})")),
            _ => Ok(format!("~({s})")),
        },
    }
}

fn py_collection_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es = py_exprs(g, elems)?;
            if is_char_seq(g.ctx.cp, &expr.ty) {
                let parts: Vec<String> = es
                    .into_iter()
                    .map(|e| format!("_dafny_char_val({e})"))
                    .collect();
                Ok(format!("\"\".join([{}])", parts.join(", ")))
            } else {
                Ok(format!("[{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = py_expr(g, len)?;
            let is = py_expr(g, init)?;
            let f_tmp = g.ctx.fresh_tmp("_sf");
            if is_char_seq(g.ctx.cp, &expr.ty) {
                Ok(format!(
                    "(lambda {f_tmp}: \"\".join(_dafny_char_val({f_tmp}(_i)) for _i in range({ls})))({is})"
                ))
            } else {
                Ok(format!(
                    "(lambda {f_tmp}: [{f_tmp}(_i) for _i in range({ls})])({is})"
                ))
            }
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Python codegen".to_owned());
            }
            let es = py_exprs(g, elems)?;
            Ok(format!("_DafnySet.display([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es = py_exprs(g, elems)?;
            Ok(format!("_DafnyMultiSet.from_iter([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = py_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::MultiSet(_)) {
                Ok(ins)
            } else {
                Ok(format!("_DafnyMultiSet.from_iter(_dafny_iter_coll({ins}))"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Python codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("({}, {})", py_expr(g, k)?, py_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!("_DafnyMap([{}])", es.join(", ")))
        }
        _ => Err("internal error in py_collection_expr".to_owned()),
    }
}

fn py_chained_rel(
    g: &mut PyGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("True".to_owned());
    }
    if ops.len() == 1 {
        let ls = py_expr(g, first)?;
        let rs = py_expr(g, &ops[0].1)?;
        return py_binary_parts(
            g.ctx.cp,
            ops[0].0,
            &ls,
            &first.ty,
            &rs,
            &ops[0].1.ty,
            &Ty::Bool,
        );
    }
    // Nested lambdas evaluate each operand once, and only after the comparisons before it succeed.
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let mut head = format!("(lambda {first_tmp}: ");
    let mut tail = format!(")({})", py_expr(g, first)?);
    let mut operands = vec![(first_tmp, &first.ty)];
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let is_last = idx + 1 == ops.len();
        let lefts = chain_lefts(*op, idx);
        let mut operand = py_expr(g, rhs)?;
        if !is_last || lefts.len() > 1 {
            let tmp = g.ctx.fresh_tmp("_cr");
            let _ = write!(head, "(lambda {tmp}: ");
            tail = format!(")({operand}){tail}");
            operand = tmp;
        }
        for left in lefts {
            let (ls, lty) = &operands[left];
            let cmp = py_binary_parts(g.ctx.cp, *op, ls, lty, &operand, &rhs.ty, &Ty::Bool)?;
            let and = if is_last && left == idx { "" } else { " and " };
            let _ = write!(head, "({cmp}){and}");
        }
        operands.push((operand, &rhs.ty));
    }
    Ok(head + &tail)
}

fn py_cast_expr(g: &mut PyGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let s = py_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("_dafny_char_code({s})"))
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::Char) => {
            Ok(format!("_DafnyChar({s})"))
        }
        (Ty::Real, Ty::Real) | (Ty::Fp32, Ty::Fp32 | Ty::Fp64) | (Ty::Fp64, Ty::Fp64) => Ok(s),
        (Ty::Char, Ty::Real) => Ok(format!("_dafny_real(_dafny_char_code({s}), 1)")),
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => Ok(format!("_dafny_real_from_f64({s})")),
        (_, Ty::Real) => Ok(format!("_dafny_real({s}, 1)")),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => Ok(format!("({s}).floor()")),
        (Ty::Real, Ty::Char) => Ok(format!("_DafnyChar(({s}).floor())")),
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("__import__('math').trunc({s})"))
        }
        (Ty::Real, Ty::Fp32) => Ok(format!("_dafny_real_to_f32({s})")),
        (Ty::Real, Ty::Fp64) => Ok(format!("_dafny_real_to_f64({s})")),
        (_, Ty::Fp32) => Ok(format!("_dafny_f32({s})")),
        (_, Ty::Fp64) => Ok(format!("float({s})")),
        (_, Ty::BitVec(w)) => Ok(format!("_dafny_bv_mask({s}, {w})")),
        _ => Ok(s),
    }
}

fn py_datatype_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Python constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python datatype".to_owned());
            };
            let cname = py_ident(&ctor.name);
            let cargs = py_exprs(g, exec_ctor_args(ctor, args).into_iter().map(|(_, a)| a))?;
            let call = format!("{dt_name}.{cname}({})", cargs.join(", "));
            if dt.is_codatatype {
                let cap = wrap_py_free_captures(
                    g,
                    expr,
                    &HashSet::new(),
                    &format!("_dafny_lazy(lambda: {call})"),
                );
                Ok(cap)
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
                return Err("missing datatype in Python discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python discriminator".to_owned());
            };
            let cname = py_ident(&ctor.name);
            Ok(format!(
                "isinstance(_dafny_force({}), {dt_name}.{cname})",
                py_expr(g, receiver)?
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            field_name,
            ..
        } => Ok(format!(
            "_dafny_force({}).{}",
            py_expr(g, receiver)?,
            py_ident(field_name)
        )),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = py_expr(g, receiver)?;
            let non_ghost_names: HashSet<&str> = g
                .ctx
                .cp
                .datatypes
                .get(datatype)
                .into_iter()
                .flat_map(|dt| &dt.ctors)
                .flat_map(|c| &c.params)
                .filter(|p| !p.is_ghost)
                .map(|p| p.name.as_str())
                .collect();
            let mut kw_args = Vec::new();
            for (k, v) in updates {
                if non_ghost_names.is_empty() || non_ghost_names.contains(k.as_str()) {
                    kw_args.push(format!("{}={}", py_ident(k), py_expr(g, v)?));
                }
            }
            if kw_args.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!("_dafny_dt_update({r_s}, {})", kw_args.join(", ")))
            }
        }
        _ => Err("internal error in py_datatype_expr".to_owned()),
    }
}

fn wrap_py_free_captures(
    g: &PyGen<'_>,
    node: &TypedExpr,
    bound: &HashSet<LocalId>,
    inner_expr: &str,
) -> String {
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
    // A tail call assigns to the receiver, so a closure must keep its own copy.
    if crate::dast::expr_uses_this(node) {
        caps.push(g.this_name().to_owned());
    }
    if caps.is_empty() {
        inner_expr.to_owned()
    } else {
        let cap_list = caps.join(", ");
        format!("(lambda {cap_list}: {inner_expr})({cap_list})")
    }
}

fn py_call_and_heap_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => py_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = py_expr(g, callee)?;
            let as_s = py_exprs(g, args)?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let rs = py_expr(g, receiver)?;
            if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Ordinal) {
                match field.as_str() {
                    "IsNat" => Ok("True".to_owned()),
                    "IsLimit" => Ok(format!("(({rs}) == 0)")),
                    "IsSucc" => Ok(format!("(({rs}) > 0)")),
                    "Offset" => Ok(format!("({rs})")),
                    _ => Err(format!(
                        "unknown ORDINAL member `{field}` in Python codegen"
                    )),
                }
            } else {
                Ok(format!("_dafny_force({rs}).{}", py_ident(field)))
            }
        }
        TypedExprKind::ArrayLength { receiver, dim } => {
            let rs = py_expr(g, receiver)?;
            if *dim == 0 {
                Ok(format!("len({rs})"))
            } else {
                Ok(format!("_dafny_array_len({rs}, {dim})"))
            }
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
            ..
        } => py_new_object(g, *class_id, *ctor_id, type_args, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => py_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in py_call_and_heap_expr".to_owned()),
    }
}

fn py_fn_call_expr(
    g: &mut PyGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return py_default(g, expr_ty);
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
        cargs.extend(py_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(py_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        type_args,
    )?);
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return py_fn_arrow_wrapper(g, f, &fname, receiver, &mut cargs);
    }
    for a in exec_call_args(f_hir.map(|f| f.params.as_slice()), args) {
        cargs.push(py_expr(g, a)?);
    }
    py_member_call_expr(
        g,
        &fname,
        f_hir.and_then(|f| f.enclosing_datatype),
        f_hir.is_none_or(|f| f.is_static),
        receiver,
        &cargs,
    )
}

fn py_receiver_or_this(g: &mut PyGen<'_>, receiver: Option<&TypedExpr>) -> Result<String, String> {
    Ok(match receiver {
        Some(r) => py_expr(g, r)?,
        None => g.this_name().to_owned(),
    })
}

fn py_member_call_expr(
    g: &mut PyGen<'_>,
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
        let recv_s = py_receiver_or_this(g, receiver)?;
        let all_args = if args_s.is_empty() {
            recv_s
        } else {
            format!("{recv_s}, {args_s}")
        };
        return Ok(format!("{}.{member_name}({all_args})", g.ctx.ty_name(oid)));
    }
    if !is_static && let Some(recv) = receiver {
        Ok(format!(
            "_dafny_force({}).{member_name}({args_s})",
            py_expr(g, recv)?
        ))
    } else if !is_static && enclosing.is_some() {
        Ok(format!("{}.{member_name}({args_s})", g.this_name()))
    } else if let Some(oid) = enclosing {
        Ok(format!("{}.{member_name}({args_s})", g.ctx.ty_name(oid)))
    } else {
        Ok(format!("{member_name}({args_s})"))
    }
}

fn py_fn_arrow_wrapper(
    g: &mut PyGen<'_>,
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
        let rs = py_receiver_or_this(g, receiver)?;
        let nname = g.ctx.ty_name(oid);
        let all_args = if args_s.is_empty() {
            "_r".to_owned()
        } else {
            format!("_r, {args_s}")
        };
        return Ok(format!(
            "(lambda _r: (lambda {params_s}: {nname}.{fname}({all_args})))({rs})"
        ));
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = py_receiver_or_this(g, receiver)?;
        Ok(format!(
            "(lambda _r: (lambda {params_s}: _dafny_force(_r).{fname}({args_s})))({rs})"
        ))
    } else if let Some(oid) = f.enclosing_datatype {
        let tname = g.ctx.ty_name(oid);
        Ok(format!("(lambda {params_s}: {tname}.{fname}({args_s}))"))
    } else {
        Ok(format!("(lambda {params_s}: {fname}({args_s}))"))
    }
}

fn py_tp_default_args(
    g: &mut PyGen<'_>,
    tps: &[TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (i, tp) in tps.iter().enumerate() {
        if tp.is_auto_init {
            if let Some(arg) = type_args.get(i) {
                out.push(py_default(g, arg)?);
            } else {
                out.push("None".to_owned());
            }
        }
    }
    Ok(out)
}

fn py_index_and_member_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = py_expr(g, receiver)?;
            if indices.is_empty() {
                return Ok(format!("({rs})[0]"));
            }
            if indices.len() == 1 {
                let i0 = py_expr(g, &indices[0])?;
                return match g.ctx.cp.unwrap_ty(&receiver.ty) {
                    Ty::Seq(_) => Ok(format!("_dafny_seq_at({rs}, {i0})")),
                    _ => Ok(format!("({rs})[{i0}]")),
                };
            }
            let mut acc = format!("({rs})");
            for idx in indices {
                let is = py_expr(g, idx)?;
                acc = format!("{acc}[{is}]");
            }
            Ok(acc)
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = py_expr(g, receiver)?;
            let is = py_expr(g, index)?;
            let vs = py_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) | Ty::MultiSet(_) => {
                    Ok(format!("({rs}).update({is}, {vs})"))
                }
                _ => Ok(format!("_dafny_seq_update({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = py_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => String::new(),
                Some(s) => py_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => String::new(),
                Some(e) => py_expr(g, e)?,
            };
            if is_char_seq(g.ctx.cp, &expr.ty) {
                Ok(format!(
                    "\"\".join(_dafny_char_val(_c) for _c in ({rs})[{ss}:{es}])"
                ))
            } else {
                Ok(format!("({rs})[{ss}:{es}]"))
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = py_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("({rs}).keys()")),
                MapMemberKind::Values => Ok(format!("({rs}).values()")),
                MapMemberKind::Items => Ok(format!("({rs}).items()")),
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!("({}).floor()", py_expr(g, inner)?)),
        _ => Err("internal error in py_index_and_member_expr".to_owned()),
    }
}

fn py_new_object(
    g: &mut PyGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    type_args: &[Ty],
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("object()".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    let cls_tds = py_tp_default_args(g, owner_type_params(g.ctx.cp, cid), type_args)?;
    let alloc = format!("{cname}({})", cls_tds.join(", "));
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(alloc);
        }
        let mname = g.ctx.method_name(ctor);
        let own = owner_type_params(g.ctx.cp, cid).len();
        let own_args = type_args.get(own..).unwrap_or_default();
        let ctor_params = ctor_hir.map_or(&[][..], |m| m.type_params.as_slice());
        let mut cargs = py_tp_default_args(g, ctor_params, own_args)?;
        cargs.extend(py_exprs(
            g,
            exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args),
        )?);
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "(lambda {obj}: ({obj}.{mname}({}), {obj})[1])({alloc})",
            cargs.join(", ")
        ))
    } else {
        Ok(alloc)
    }
}

fn py_new_array(
    g: &mut PyGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("_dafny_new_array([])".to_owned()),
            Some(e) => Ok(format!("_dafny_new_array({})", py_expr(g, e)?)),
        };
    }
    if dims.len() == 1 {
        let d0 = py_expr(g, &dims[0])?;
        return match init {
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_)) => {
                Ok(format!("_dafny_new_array({})", py_expr(g, e)?))
            }
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. }) => {
                let f_s = py_expr(g, e)?;
                let ft = g.ctx.fresh_tmp("_fn_init");
                Ok(format!(
                    "(lambda {ft}: _dafny_new_array([{ft}(_i) for _i in range({d0})]))({f_s})"
                ))
            }
            _ => {
                let val = py_default(g, elem_ty)?;
                Ok(format!("_dafny_new_array([{val} for _ in range({d0})])"))
            }
        };
    }
    let dim_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_d{i}")))
        .collect();
    let dim_exprs = py_exprs(g, dims)?;
    let idx_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_i{i}")))
        .collect();
    let mut param_vars = dim_vars.clone();
    let mut arg_exprs = dim_exprs;
    let mut leaf = if let Some(e) = init
        && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let ft = g.ctx.fresh_tmp("_fn_init");
        param_vars.push(ft.clone());
        arg_exprs.push(py_expr(g, e)?);
        format!("{ft}({})", idx_vars.join(", "))
    } else {
        py_default(g, elem_ty)?
    };
    for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()).rev() {
        leaf = format!("[({leaf}) for {iv} in range({dv})]");
    }
    Ok(format!(
        "(lambda {}: _dafny_new_array({leaf}, ({})))({})",
        param_vars.join(", "),
        dim_vars.join(", "),
        arg_exprs.join(", ")
    ))
}

fn py_control_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(({}) if ({}) else ({}))",
            py_expr(g, then_branch)?,
            py_expr(g, cond)?,
            py_expr(g, else_branch)?
        )),
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return py_let_such_that(g, vars, rhs, body);
            }
            let mut params = Vec::new();
            let mut args = Vec::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                params.push(g.ctx.local_name(v));
                args.push(py_expr(g, r)?);
            }
            let bs = py_expr(g, body)?;
            if params.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "(lambda {}: {bs})({})",
                    params.join(", "),
                    args.join(", ")
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => py_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| g.ctx.local_name(p))
                .collect();
            let arrow = format!("(lambda {}: {})", ps.join(", "), py_expr(g, body)?);
            Ok(wrap_py_free_captures(g, body, &bound, &arrow))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => py_stmt_expr(g, stmt, inner),
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => py_quantifier(g, *kind, binders, range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => py_comprehension(
            g,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in py_control_expr".to_owned()),
    }
}

fn py_stmt_expr(g: &mut PyGen<'_>, stmt: &TypedStmt, inner: &TypedExpr) -> Result<String, String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt) {
        return py_expr(g, inner);
    }
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let call = py_expect_call(g, stmt.span, expr, msg.as_ref())?;
            let ins = py_expr(g, inner)?;
            Ok(format!("({call}, {ins})[1]"))
        }
        TypedStmtKind::Print(args) => {
            let ps = py_exprs(g, args)?;
            let ins = py_expr(g, inner)?;
            Ok(format!("(_dafny_print({}), {ins})[1]", ps.join(", ")))
        }
        TypedStmtKind::Block(stmts) => {
            let mut acc = py_expr(g, inner)?;
            for s in stmts.iter().rev() {
                if !is_ghost_stmt_in(g.ctx.cp, s) && !is_compiled_noop(g.ctx.cp, &g.ghost_locals, s)
                {
                    acc = py_stmt_wrap_expr_str(g, s, &acc)?;
                }
            }
            Ok(acc)
        }
        TypedStmtKind::VarDecl {
            vars,
            init: Some(TypedVarInit::Assign(rhss)),
        } => {
            let ins = py_expr(g, inner)?;
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                let mut params = Vec::new();
                let mut args = Vec::new();
                for (v, r) in pairs {
                    params.push(g.ctx.local_name(v));
                    args.push(py_rhs(g, r, &v.ty)?);
                }
                if params.is_empty() {
                    Ok(ins)
                } else {
                    Ok(format!(
                        "(lambda {}: {ins})({})",
                        params.join(", "),
                        args.join(", ")
                    ))
                }
            } else {
                Ok(ins)
            }
        }
        _ => {
            Err("non-ghost statement expression is not supported in Python expressions".to_owned())
        }
    }
}

fn py_stmt_wrap_expr_str(g: &mut PyGen<'_>, stmt: &TypedStmt, acc: &str) -> Result<String, String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let call = py_expect_call(g, stmt.span, expr, msg.as_ref())?;
            Ok(format!("({call}, {acc})[1]"))
        }
        TypedStmtKind::Print(args) => {
            let ps = py_exprs(g, args)?;
            Ok(format!("(_dafny_print({}), {acc})[1]", ps.join(", ")))
        }
        _ => Ok(acc.to_owned()),
    }
}

fn py_match_expr(
    g: &mut PyGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = py_expr(g, scrutinee)?;
    let scrut_var = g.ctx.fresh_tmp("_pm");
    let mut acc = "(_dafny_expect(False, \"\", lambda: \"non-exhaustive match\"))".to_owned();
    for c in cases.iter().rev() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = py_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let body_s = py_expr(g, &c.body)?;
        let branch = if binds.is_empty() {
            body_s
        } else {
            let ps: Vec<&str> = binds.iter().map(|(n, _)| n.as_str()).collect();
            let es: Vec<&str> = binds.iter().map(|(_, e)| e.as_str()).collect();
            format!("(lambda {}: {body_s})({})", ps.join(", "), es.join(", "))
        };
        acc = format!("(({branch}) if ({cond}) else ({acc}))");
    }
    Ok(format!("(lambda {scrut_var}: {acc})(_dafny_force({sc}))"))
}

pub(crate) fn py_is_type_expr(
    g: &mut PyGen<'_>,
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
            conds.push(format!(
                "_dafny_is_type_obj(_v, \"{tname}\", {})",
                py_bool(*nullable)
            ));
        }
        Ty::Datatype { id, .. } if !matches!(src_u, Ty::Datatype { .. }) => {
            let tname = escape_string_lit(&g.ctx.ty_name(*id), false);
            conds.push(format!("_dafny_is_type_obj(_v, \"{tname}\", False)"));
        }
        Ty::Object { nullable: false }
        | Ty::Array {
            nullable: false, ..
        } => {
            conds.push("(_v is not None)".to_owned());
        }
        Ty::BitVec(w) => {
            if *w == 0 {
                conds.push("(_v == 0)".to_owned());
            } else {
                conds.push(format!("(0 <= _v < (1 << {w}))"));
            }
        }
        Ty::Char if !matches!(src_u, Ty::Char) => {
            if g.unicode_char {
                conds.push("((0 <= _v <= 0x10FFFF) and not (0xD800 <= _v <= 0xDFFF))".to_owned());
            } else {
                conds.push("(0 <= _v <= 0xFFFF)".to_owned());
            }
        }
        _ => {}
    }
    for c in binder_type_constraints(cp, tmp_id, "_v", target)? {
        conds.push(format!("({})", py_expr(g, &c)?));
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
        "True".to_owned()
    } else {
        conds.join(" and ")
    };

    if matches!(src_u, Ty::Real)
        && matches!(
            tgt_u,
            Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_) | Ty::Char
        )
    {
        Ok(format!(
            "(lambda _r: (isinstance(_r, _DafnyReal) and (_r.num % _r.den == 0) and (lambda _v: {check_s})(_r.num // _r.den)))({val_s})"
        ))
    } else if matches!(src_u, Ty::Char)
        && matches!(tgt_u, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_))
    {
        Ok(format!("(lambda _v: {check_s})(_dafny_char_code({val_s}))"))
    } else if !matches!(src_u, Ty::Real) && matches!(tgt_u, Ty::Real) {
        Ok(format!("(lambda _v: {check_s})(_dafny_real({val_s}, 1))"))
    } else {
        Ok(format!("(lambda _v: {check_s})({val_s})"))
    }
}

fn is_py_primitive_eq(lty: &Ty, rty: &Ty) -> bool {
    let is_num = |t: &Ty| matches!(t, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal);
    (matches!(lty, Ty::Bool) && matches!(rty, Ty::Bool)) || (is_num(lty) && is_num(rty))
}

fn py_binary_parts(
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
        Ty::BitVec(w) => format!("_dafny_bv_mask({expr_s}, {w})"),
        _ => expr_s,
    };
    match op {
        BinOp::Equiv | BinOp::Eq => {
            if is_py_primitive_eq(lty, rty) {
                Ok(format!("(({ls}) == ({rs}))"))
            } else {
                Ok(format!("_dafny_eq({ls}, {rs})"))
            }
        }
        BinOp::Neq => {
            if is_py_primitive_eq(lty, rty) {
                Ok(format!("(({ls}) != ({rs}))"))
            } else {
                Ok(format!("(not _dafny_eq({ls}, {rs}))"))
            }
        }
        BinOp::Implies => Ok(format!("((not ({ls})) or ({rs}))")),
        BinOp::Explies => Ok(format!("((not ({rs})) or ({ls}))")),
        BinOp::And => Ok(format!("(({ls}) and ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) or ({rs}))")),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => py_cmp_binary(op, lty, ls, rs),
        BinOp::Disjoint => Ok(format!("(({ls}).isdisjoint({rs}))")),
        BinOp::In => match rty {
            Ty::Seq(_) => Ok(format!("_dafny_seq_has({rs}, {ls})")),
            _ => Ok(format!("(({ls}) in ({rs}))")),
        },
        BinOp::NotIn => match rty {
            Ty::Seq(_) => Ok(format!("(not _dafny_seq_has({rs}, {ls}))")),
            _ => Ok(format!("(({ls}) not in ({rs}))")),
        },
        BinOp::Add => match lty {
            Ty::Seq(_) => Ok(format!("_dafny_concat({ls}, {rs})")),
            _ => Ok(bv_mask(format!("(({ls}) + ({rs}))"))),
        },
        BinOp::Sub => Ok(bv_mask(format!("(({ls}) - ({rs}))"))),
        BinOp::Mul => Ok(bv_mask(format!("(({ls}) * ({rs}))"))),
        BinOp::Div => match lty {
            Ty::Real | Ty::Fp32 | Ty::Fp64 => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("_dafny_div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("_dafny_mod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(bv_mask(format!("(({ls}) << ({rs}))"))),
        BinOp::ShiftRight => Ok(bv_mask(format!("(({ls}) >> ({rs}))"))),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            let dir = if op == BinOp::BvRotateLeft {
                "rotl"
            } else {
                "rotr"
            };
            let w = match lty {
                Ty::BitVec(w) => *w,
                _ => 0,
            };
            Ok(format!("_dafny_bv_{dir}({ls}, {rs}, {w})"))
        }
        BinOp::BitAnd => Ok(bv_mask(format!("(({ls}) & ({rs}))"))),
        BinOp::BitOr => Ok(bv_mask(format!("(({ls}) | ({rs}))"))),
        BinOp::BitXor => Ok(bv_mask(format!("(({ls}) ^ ({rs}))"))),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Err(
            "decreases relation operator is not supported in executable Python codegen".to_owned(),
        ),
    }
}

fn py_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> Result<String, String> {
    // `>` and `>=` on sequences are prefix tests with the operands swapped.
    let (sym, sub, sup, proper) = match op {
        BinOp::Lt => ("<", ls, rs, true),
        BinOp::Le => ("<=", ls, rs, false),
        BinOp::Gt => (">", rs, ls, true),
        BinOp::Ge => (">=", rs, ls, false),
        _ => return Err("internal error in py_cmp_binary".to_owned()),
    };
    if matches!(lty, Ty::Seq(_)) {
        Ok(format!(
            "_dafny_seq_prefix({sub}, {sup}, {})",
            py_bool(proper)
        ))
    } else {
        Ok(format!("(({ls}) {sym} ({rs}))"))
    }
}
