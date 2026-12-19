use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, NewtypeHir, TraitHir,
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
    TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, ForDir, MethodKind, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CS_RESERVED, CodegenCtx, LoopFrame, NamingConfig, compute_abstract_bodyless_callers,
    exec_call_args, exec_ctor_args, exec_let_bindings, exec_method_outs, exec_pattern_ctor_args,
    exec_return_values, exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::cs_domain::{
    cs_comprehension, cs_let_such_that, cs_quantifier, emit_cs_forall, emit_cs_such_that_stmt,
};
use crate::cs_runtime::{
    CS_PRELUDE, clean_cs_int_lit, cs_arrow_display_name, cs_ident, cs_string_lit,
};
use crate::dast::{
    CompiledProgram, arrow_depth, binder_type_constraints, choose_grounding_ctor,
    collect_class_traits, collect_free_locals, collect_ghost_locals, collect_transitive_traits,
    compiled_tuple_indices, dt_ctor_display_name, enclosing_takes_tp_args, escape_string_lit,
    expr_has_tail_fn_call, func_is_callable, infer_enclosing_type_args, is_compiled_noop,
    is_erasable_wrapper_dt, is_ghost_lhs, is_instance_ref_const, order_emitted_top_consts,
    owner_type_params, stmts_have_tail_self_call, tail_fn_assign_call,
};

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

#[derive(Clone)]
struct TailTarget {
    id: DefId,
    ret_ids: Vec<LocalId>,
    param_names: Vec<String>,
    has_this: bool,
}

pub(crate) struct CsGen<'a> {
    pub(crate) ctx: CodegenCtx<'a>,
    ghost_locals: HashSet<LocalId>,
    abstract_dead: HashSet<DefId>,
    type_param_defaults: HashMap<u32, String>,
    this_override: Option<String>,
    tail_target: Option<TailTarget>,
    iter_yields: Vec<String>,
    unicode_char: bool,
}

fn cs_method_name(g: &CsGen<'_>, mid: DefId) -> String {
    let raw = g.ctx.method_name(mid);
    if let Some(m) = g.ctx.cp.methods.get(&mid).copied()
        && let Some(oid) = m.enclosing_datatype
        && g.ctx.ty_name(oid) == raw
    {
        return format!("_m_{raw}");
    }
    raw
}

/// Emit a complete self-contained C# file targeting .NET 8+.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_cs(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = CsGen {
        ctx: CodegenCtx::new(cp, CS_CFG),
        ghost_locals: HashSet::new(),
        abstract_dead: compute_abstract_bodyless_callers(cp),
        type_param_defaults: HashMap::new(),
        this_override: None,
        tail_target: None,
        iter_yields: Vec::new(),
        unicode_char: opts.unicode_char,
    };
    g.ctx.line("#nullable enable");
    g.ctx.line("using System;");
    g.ctx.line("using System.Collections.Generic;");
    g.ctx.line("using System.Globalization;");
    g.ctx.line("using System.Numerics;");
    g.ctx.line("using System.Text;");
    g.ctx.blank();
    g.ctx.line("public static class DafnyProgram {");
    g.ctx.indent();
    g.ctx.writer.push_str(CS_PRELUDE);
    g.ctx.blank();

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

    emit_cs_main(&mut g, opts);
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(g.ctx.writer.finish())
}

fn emit_top_consts(g: &mut CsGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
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
        g.ctx.line(&format!("public static object? {name};"));
    }
    g.ctx.line("static DafnyProgram() {");
    g.ctx.indent();
    g.ctx.line(&format!(
        "_optimizeWrappers = {};",
        opts.optimize_erasable_datatype_wrappers
    ));
    g.ctx
        .line(&format!("_unicodeChar = {};", opts.unicode_char));
    for c in &ordered {
        let name = g.ctx.const_name(c.id);
        let val = match &c.init {
            Some(e) => cs_expr(g, e)?,
            None => cs_default(g, &c.ty)?,
        };
        g.ctx.line(&format!("{name} = {val};"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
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
        let mname = g.ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "DafnySeq.FromItems(DafnyStr.FromString(\"\"))"
        } else {
            ""
        };
        if let Some(cid) = main_m.enclosing_datatype {
            let cname = g.ctx.ty_name(cid);
            if main_m.is_static {
                g.ctx.line(&format!("{cname}.{mname}({arg});"));
            } else {
                g.ctx.line(&format!("new {cname}().{mname}({arg});"));
            }
        } else {
            g.ctx.line(&format!("{mname}({arg});"));
        }
        g.ctx.line("return 0;");
    } else {
        g.ctx.line("return 0;");
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype(g: &mut CsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    let unwrapped = is_erasable_wrapper_dt(g.ctx.cp, dt);
    let traits = collect_transitive_traits(
        g.ctx.cp,
        dt.id,
        &dt.type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect::<Vec<_>>(),
    );
    let mut rt_types = vec![format!("\"{}\"", escape_string_lit(&dt_name, false))];
    let mut iface_list = Vec::new();
    for (tr, _) in &traits {
        let tn = g.ctx.ty_name(tr.id);
        rt_types.push(format!("\"{}\"", escape_string_lit(&tn, false)));
        iface_list.push(format!("I_{tn}"));
    }
    let bases = if iface_list.is_empty() {
        "DafnyDt".to_owned()
    } else {
        format!("DafnyDt, {}", iface_list.join(", "))
    };

    // Collect all non-ghost field names across constructors for virtual accessors on base class.
    let mut all_fields = BTreeSet::new();
    for ctor in &dt.ctors {
        for p in &ctor.params {
            if !p.is_ghost {
                all_fields.insert(cs_ident(&p.name));
            }
        }
    }

    g.ctx
        .line(&format!("public abstract class {dt_name} : {bases} {{"));
    g.ctx.indent();
    g.ctx.line(&format!(
        "public static readonly HashSet<string> _rtTypes = new HashSet<string> {{ {} }};",
        rt_types.join(", ")
    ));
    g.ctx
        .line("public override HashSet<string> _dafnyTypes => _rtTypes;");
    for fname in &all_fields {
        g.ctx
            .line(&format!("public virtual object? {fname} => null;"));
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
    g: &mut CsGen<'_>,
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
    g: &mut CsGen<'_>,
    dt: &DatatypeHir,
    dt_name: &str,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    unwrapped: bool,
) {
    let cname = format!("_C_{}", cs_ident(&ctor.name));
    let raw_cname = escape_string_lit(&ctor.name, false);
    let display_name = escape_string_lit(&dt_ctor_display_name(dt, &ctor.name), false);
    let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
    let fields: Vec<String> = non_ghost.iter().map(|p| cs_ident(&p.name)).collect();
    let str_fields: Vec<String> = non_ghost
        .iter()
        .filter(|p| {
            matches!(
                g.ctx.cp.unwrap_ty(&p.ty),
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            )
        })
        .map(|p| format!("\"{}\"", escape_string_lit(&cs_ident(&p.name), false)))
        .collect();
    let fnames_lit: Vec<String> = fields
        .iter()
        .map(|f| format!("\"{}\"", escape_string_lit(f, false)))
        .collect();
    let ctor_params: Vec<String> = fields.iter().map(|f| format!("object? {f}")).collect();
    let ctor_assigns: Vec<String> = fields.iter().map(|f| format!("this.{f} = {f};")).collect();
    let field_vals = fields
        .iter()
        .map(|f| format!("this.{f}"))
        .collect::<Vec<_>>()
        .join(", ");

    g.ctx
        .line(&format!("public sealed class {cname} : {dt_name} {{"));
    g.ctx.indent();
    g.ctx.line(&format!(
        "public override string _dafnyDt => \"{}\";",
        escape_string_lit(dt_name, false)
    ));
    g.ctx
        .line(&format!("public override string _tag => \"{raw_cname}\";"));
    g.ctx.line(&format!(
        "public override string _display => \"{display_name}\";"
    ));
    g.ctx
        .line(&format!("public override bool _unwrapped => {unwrapped};"));
    g.ctx.line(&format!(
        "public override bool _isCo => {};",
        dt.is_codatatype
    ));
    g.ctx.line(&format!(
        "public override HashSet<string> _strFields => new HashSet<string> {{ {} }};",
        str_fields.join(", ")
    ));
    g.ctx.line(&format!(
        "public override string[] _fieldNames => new string[] {{ {} }};",
        fnames_lit.join(", ")
    ));
    for f in &fields {
        g.ctx
            .line(&format!("public override object? {f} {{ get; }}"));
    }
    g.ctx.line(&format!(
        "public {cname}({}) {{ {} }}",
        ctor_params.join(", "),
        ctor_assigns.join(" ")
    ));
    g.ctx.line(&format!(
        "public override object?[] _fieldValues() => new object?[] {{ {field_vals} }};"
    ));
    if fields.is_empty() {
        g.ctx.line("public override DafnyDt _dafnyUpdate(params (string Key, object? Val)[] updates) => this;");
    } else {
        let mut args = Vec::new();
        for f in &fields {
            args.push(format!("_next_{f}"));
        }
        g.ctx.line(
            "public override DafnyDt _dafnyUpdate(params (string Key, object? Val)[] updates) {",
        );
        g.ctx.indent();
        for f in &fields {
            g.ctx.line(&format!("object? _next_{f} = this.{f};"));
        }
        g.ctx.line("foreach (var _up in updates) {");
        g.ctx.indent();
        for f in &fields {
            let f_esc = escape_string_lit(f, false);
            g.ctx
                .line(&format!("if (_up.Key == \"{f_esc}\") _next_{f} = _up.Val;"));
        }
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx
            .line(&format!("return new {cname}({});", args.join(", ")));
        g.ctx.dedent();
        g.ctx.line("}");
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_consts(g: &mut CsGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let mut dt_td_params = Vec::new();
    for tp in &dt.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            dt_td_params.push(format!("object? {td}"));
        }
    }
    let dt_has_auto_init = !dt_td_params.is_empty();
    let dt_td_s = dt_td_params.join(", ");
    for c in &g.ctx.cp.program.consts {
        if c.is_ghost || c.enclosing_type != Some(dt.id) {
            continue;
        }
        if c.is_static && enclosing_takes_tp_args(g.ctx.cp, dt.id, true) {
            let fname = cs_ident(&c.name);
            let val = match &c.init {
                Some(e) => cs_expr(g, e)?,
                None => cs_default(g, &c.ty)?,
            };
            g.ctx.line(&format!(
                "public static object? {fname}({dt_td_s}) => {val};"
            ));
        } else if !c.is_static && is_instance_ref_const(g.ctx.cp, c.id).is_some() {
            let fname = cs_ident(&c.name);
            let val = match &c.init {
                Some(e) => cs_expr(g, e)?,
                None => cs_default(g, &c.ty)?,
            };
            if dt_has_auto_init {
                g.ctx
                    .line(&format!("public object? {fname}({dt_td_s}) => {val};"));
            } else {
                g.ctx.line(&format!("public object? {fname} => {val};"));
            }
        }
    }
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_trait(g: &mut CsGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let tname = g.ctx.ty_name(tr.id);
    emit_trait_interface(g, tr, &tname);
    g.ctx.line(&format!("public static class {tname} {{"));
    g.ctx.indent();
    if enclosing_takes_tp_args(g.ctx.cp, tr.id, true) {
        let prev_td = std::mem::take(&mut g.type_param_defaults);
        let mut tr_td_params = Vec::new();
        for tp in &tr.type_params {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                tr_td_params.push(format!("object? {td}"));
            }
        }
        let tr_td_s = tr_td_params.join(", ");
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && c.is_static && c.enclosing_type == Some(tr.id) {
                let fname = cs_ident(&c.name);
                let val = match &c.init {
                    Some(e) => cs_expr(g, e)?,
                    None => cs_default(g, &c.ty)?,
                };
                g.ctx.line(&format!(
                    "public static object? {fname}({tr_td_s}) => {val};"
                ));
            }
        }
        g.type_param_defaults = prev_td;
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

fn emit_trait_interface(g: &mut CsGen<'_>, tr: &TraitHir, tname: &str) {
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
        "public interface I_{tname} : {} {{",
        parents.join(", ")
    ));
    g.ctx.indent();
    for fld in &tr.fields {
        if !fld.is_ghost {
            let fname = cs_ident(&fld.name);
            g.ctx.line(&format!("object? {fname} {{ get; set; }}"));
        }
    }
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && !c.is_static && c.enclosing_type == Some(tr.id) {
            let cname = cs_ident(&c.name);
            if enclosing_takes_tp_args(g.ctx.cp, tr.id, false) {
                let mut ps = Vec::new();
                for tp in &tr.type_params {
                    if tp.is_auto_init {
                        ps.push(format!("object? _td_{}", tp.id));
                    }
                }
                g.ctx.line(&format!("object? {cname}({});", ps.join(", ")));
            } else {
                g.ctx.line(&format!("object? {cname} {{ get; }}"));
            }
        }
    }
    for fid in &tr.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && !f.is_ghost
            && !f.is_static
        {
            let fname = g.ctx.fn_name(f.id);
            let mut ps = Vec::new();
            for tp in &f.type_params {
                if tp.is_auto_init {
                    ps.push(format!("object? _td_{}", tp.id));
                }
            }
            for p in &f.params {
                if !p.is_ghost {
                    ps.push(format!("object? {}", cs_ident(&p.name)));
                }
            }
            g.ctx.line(&format!("object? {fname}({});", ps.join(", ")));
        }
    }
    for mid in &tr.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && !m.is_ghost
            && !m.is_static
        {
            let mname = cs_method_name(g, m.id);
            let mut ps = Vec::new();
            for tp in &m.type_params {
                if tp.is_auto_init {
                    ps.push(format!("object? _td_{}", tp.id));
                }
            }
            for p in &m.params {
                if !p.is_ghost {
                    ps.push(format!("object? {}", cs_ident(&p.name)));
                }
            }
            let rty = if m.returns.iter().any(|r| !r.is_ghost) {
                "object?"
            } else {
                "void"
            };
            g.ctx.line(&format!("{rty} {mname}({});", ps.join(", ")));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_newtype(g: &mut CsGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    let nname = g.ctx.ty_name(nt.id);
    g.ctx.line(&format!("public static class {nname} {{"));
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

fn emit_class(g: &mut CsGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    let traits = collect_class_traits(g.ctx.cp, cls);
    let mut ifaces = vec!["IDafnyTyped".to_owned()];
    for tr in &traits {
        ifaces.push(format!("I_{}", g.ctx.ty_name(tr.id)));
    }
    g.ctx
        .line(&format!("public class {cname} : {} {{", ifaces.join(", ")));
    g.ctx.indent();
    let class_tds = emit_class_ctor(g, cls, &cname, &traits)?;
    emit_class_members(g, cls, &traits, &class_tds)?;
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class_ctor(
    g: &mut CsGen<'_>,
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
        "public static readonly HashSet<string> _rtTypes = new HashSet<string> {{ {} }};",
        rt_types.join(", ")
    ));
    g.ctx
        .line("public HashSet<string> _dafnyTypes => _rtTypes;");
    g.ctx.line(&format!(
        "public override string ToString() => \"{display_esc}\";"
    ));

    for tp in &cls.type_params {
        if tp.is_auto_init {
            g.ctx.line(&format!("public object? _td_{};", tp.id));
            ctor_td_params.push(format!("object? _td_{}", tp.id));
            let fref = format!("this._td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, fref.clone());
            td_map.insert(tp.id, fref);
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
    let mut tr_td_inits = Vec::new();
    for (tr, tr_args) in collect_transitive_traits(g.ctx.cp, cls.id, &identity_args) {
        for (tr_tp, arg) in tr.type_params.iter().zip(tr_args.iter()) {
            if tr_tp.is_auto_init {
                g.ctx.line(&format!("public object? _td_{};", tr_tp.id));
                let val = cs_default(g, arg)?;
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
            let fname = cs_ident(&fld.name);
            if seen_fields.insert(fname.clone()) {
                g.ctx
                    .line(&format!("public object? {fname} {{ get; set; }}"));
                let fdef = cs_default(g, &fld.ty)?;
                field_inits.push((fname, fdef));
            }
        }
    }
    for oid in std::iter::once(cls.id).chain(traits.iter().map(|t| t.id)) {
        for c in g.ctx.cp.program.consts.iter().filter(|c| {
            !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) && c.init.is_none()
        }) {
            let fname = cs_ident(&c.name);
            if seen_fields.insert(fname.clone()) {
                g.ctx
                    .line(&format!("public object? {fname} {{ get; set; }}"));
                let val = cs_default(g, &c.ty)?;
                field_inits.push((fname, val));
            }
        }
    }
    emit_class_ctor_body(g, cls, cname, &ctor_td_params, tr_td_inits, field_inits);
    g.type_param_defaults = prev_td;
    Ok(td_map)
}

fn emit_class_ctor_body(
    g: &mut CsGen<'_>,
    cls: &ClassHir,
    cname: &str,
    ctor_td_params: &[String],
    tr_td_inits: Vec<(u32, String)>,
    field_inits: Vec<(String, String)>,
) {
    if cls.is_iterator {
        g.ctx.line("private IEnumerator<object?>? _gen;");
    }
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
    g: &mut CsGen<'_>,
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
            let fname = cs_ident(&c.name);
            if seen_getters.insert(fname.clone())
                && let Some(init) = &c.init
            {
                let val = cs_expr(g, init)?;
                g.ctx.line(&format!("public object? {fname} => {val};"));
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
                cls_td_params.push(format!("object? {td}"));
            }
        }
        let cls_td_s = cls_td_params.join(", ");
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && c.is_static && c.enclosing_type == Some(cls.id) {
                let fname = cs_ident(&c.name);
                let val = match &c.init {
                    Some(e) => cs_expr(g, e)?,
                    None => cs_default(g, &c.ty)?,
                };
                g.ctx.line(&format!(
                    "public static object? {fname}({cls_td_s}) => {val};"
                ));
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
        return emit_cs_iterator_methods(g, cls, class_tds);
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

fn emit_cs_iterator_methods(
    g: &mut CsGen<'_>,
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
                params.push(format!("object? _td_{}", tp.id));
            }
        }
        let non_ghost_p: Vec<&VarDeclHir> = ctor_m.params.iter().filter(|p| !p.is_ghost).collect();
        for p in &non_ghost_p {
            params.push(format!("object? {}", g.ctx.local_name(p)));
        }
        g.ctx
            .line(&format!("public void {mname}({}) {{", params.join(", ")));
        g.ctx.indent();
        for p in &non_ghost_p {
            let fname = cs_ident(&p.name);
            let lname = g.ctx.local_name(p);
            g.ctx.line(&format!("this.{fname} = {lname};"));
        }
        g.ctx.line("this._gen = this._IterBody();");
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
        g.ctx.line("private IEnumerator<object?> _IterBody() {");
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
        g.ctx.line(&format!("public object? {mname}() {{"));
        g.ctx.indent();
        g.ctx
            .line("if (this._gen is null) this._gen = this._IterBody();");
        g.ctx.line("return (object?)this._gen.MoveNext();");
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_function_ex(
    g: &mut CsGen<'_>,
    f: &FunctionHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    if let Some(tds) = class_tds {
        g.type_param_defaults.extend(tds.clone());
    }
    let fname = g.ctx.fn_name(f.id);
    let mut params = Vec::new();
    let is_static = !in_class || explicit_self || f.is_static;
    if explicit_self {
        params.push("object? _self".to_owned());
    }
    if let Some(oid) = f.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, f.is_static)
    {
        for tp in owner_type_params(g.ctx.cp, oid) {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                params.push(format!("object? {td}"));
            }
        }
    }
    for tp in &f.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            params.push(format!("object? {td}"));
        }
    }
    let mut tail_param_names = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("object? {pn}"));
        }
    }
    let prev_this = if explicit_self {
        g.this_override.replace("_self".to_owned())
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
        "public {st}object? {fname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    emit_function_body(g, f, !is_static, &tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_function_body(
    g: &mut CsGen<'_>,
    f: &FunctionHir,
    has_implicit_this: bool,
    tail_param_names: &[String],
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            if !rv.is_ghost {
                let rn = g.ctx.local_name(rv);
                let def = cs_default(g, &rv.ty)?;
                g.ctx.line(&format!("object? {rn} = {def};"));
            }
        }
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        let has_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, f.id, &ret_ids, stmts);
        if has_tail {
            let prev_this = if has_implicit_this {
                g.ctx.line("object? _this = this;");
                g.this_override.replace("_this".to_owned())
            } else {
                g.this_override.clone()
            };
            let prev_tail = g.tail_target.replace(TailTarget {
                id: f.id,
                ret_ids,
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            });
            g.ctx.line("while (true) {");
            g.ctx.indent();
            emit_stmt_seq(g, stmts, &rets, true)?;
            g.ctx.line("break;");
            g.ctx.dedent();
            g.ctx.line("}");
            g.tail_target = prev_tail;
            g.this_override = prev_this;
        } else {
            emit_stmt_seq(g, stmts, &rets, false)?;
        }
        if let Some(rv) = &f.return_var
            && !rv.is_ghost
        {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn};"));
        }
    } else if let Some(body) = &f.body {
        if expr_has_tail_fn_call(body, f.id) && !tail_param_names.is_empty() {
            let prev_this = if has_implicit_this {
                g.ctx.line("object? _this = this;");
                g.this_override.replace("_this".to_owned())
            } else {
                g.this_override.clone()
            };
            let tt = TailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names: tail_param_names.to_vec(),
                has_this: !f.is_static,
            };
            g.ctx.line("while (true) {");
            g.ctx.indent();
            emit_cs_tail_fn_expr(g, body, &tt)?;
            g.ctx.dedent();
            g.ctx.line("}");
            g.this_override = prev_this;
        } else {
            let b = cs_expr(g, body)?;
            g.ctx.line(&format!("return {b};"));
        }
    } else {
        let def = cs_default(g, &f.return_ty)?;
        g.ctx.line(&format!("return {def};"));
    }
    Ok(())
}

fn emit_method_ex(
    g: &mut CsGen<'_>,
    m: &MethodHir,
    in_class: bool,
    explicit_self: bool,
    class_tds: Option<&HashMap<u32, String>>,
) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    if let Some(tds) = class_tds {
        g.type_param_defaults.extend(tds.clone());
    }
    let mname = cs_method_name(g, m.id);
    let mut params = Vec::new();
    let is_static = !in_class || explicit_self || m.is_static;
    if explicit_self {
        params.push("object? _self".to_owned());
    }
    if let Some(oid) = m.enclosing_datatype
        && enclosing_takes_tp_args(g.ctx.cp, oid, m.is_static)
    {
        for tp in owner_type_params(g.ctx.cp, oid) {
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                g.type_param_defaults.insert(tp.id, td.clone());
                params.push(format!("object? {td}"));
            }
        }
    }
    for tp in &m.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            g.type_param_defaults.insert(tp.id, td.clone());
            params.push(format!("object? {td}"));
        }
    }
    let mut tail_param_names = Vec::new();
    for p in &m.params {
        if !p.is_ghost {
            let pn = g.ctx.local_name(p);
            tail_param_names.push(pn.clone());
            params.push(format!("object? {pn}"));
        }
    }
    let prev_this = if explicit_self {
        g.this_override.replace("_self".to_owned())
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
    let rty = if rets.is_empty() { "void" } else { "object?" };
    let st = if is_static { "static " } else { "" };
    g.ctx.line(&format!(
        "public {st}{rty} {mname}({}) {{",
        params.join(", ")
    ));
    g.ctx.indent();
    emit_method_body(g, m, &rets, !is_static, tail_param_names)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ghost_locals = prev_ghost;
    g.this_override = prev_this;
    g.type_param_defaults = prev_td;
    Ok(())
}

fn emit_method_body(
    g: &mut CsGen<'_>,
    m: &MethodHir,
    rets: &[&VarDeclHir],
    has_implicit_this: bool,
    tail_param_names: Vec<String>,
) -> Result<(), String> {
    for r in rets {
        let rn = g.ctx.local_name(r);
        let def = cs_default(g, &r.ty)?;
        g.ctx.line(&format!("object? {rn} = {def};"));
    }
    if let Some(body) = &m.body {
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        let has_tail = stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, m.id, &ret_ids, body);
        if has_tail {
            let prev_this = if has_implicit_this {
                g.ctx.line("object? _this = this;");
                g.this_override.replace("_this".to_owned())
            } else {
                g.this_override.clone()
            };
            let prev_tail = g.tail_target.replace(TailTarget {
                id: m.id,
                ret_ids,
                param_names: tail_param_names,
                has_this: !m.is_static,
            });
            g.ctx.line("while (true) {");
            g.ctx.indent();
            emit_stmt_seq(g, body, &m.returns, true)?;
            g.ctx.line("break;");
            g.ctx.dedent();
            g.ctx.line("}");
            g.tail_target = prev_tail;
            g.this_override = prev_this;
        } else {
            emit_stmt_seq(g, body, &m.returns, false)?;
        }
    }
    if rets.len() == 1 {
        let rn = g.ctx.local_name(rets[0]);
        g.ctx.line(&format!("return {rn};"));
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx
            .line(&format!("return new object?[] {{ {} }};", rs.join(", ")));
    }
    Ok(())
}

fn emit_stmt_seq(
    g: &mut CsGen<'_>,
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
    g: &mut CsGen<'_>,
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
            let cs = match cond {
                None => "true".to_owned(),
                Some(c) => format!("DafnyBool({})", cs_expr(g, c)?),
            };
            g.ctx.line(&format!("if ({cs}) {{"));
            g.ctx.indent();
            emit_stmt_seq(g, then_branch, all_returns, true)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            if let Some(el) = else_branch {
                emit_stmt_seq(g, std::slice::from_ref(el), all_returns, true)?;
            } else {
                g.ctx.line("break;");
            }
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(true)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let sc_tmp = g.ctx.fresh_tmp("_m");
            let sc = cs_expr(g, scrutinee)?;
            g.ctx.line(&format!("object? {sc_tmp} = DafnyForce({sc});"));
            for (idx, c) in cases.iter().enumerate() {
                g.ctx.register_pattern_aliases(&c.pattern);
                let kw = if idx == 0 { "if" } else { "} else if" };
                let mut binds = Vec::new();
                let cond = cs_pattern_cond(g, &sc_tmp, &c.pattern, &mut binds)?;
                g.ctx.line(&format!("{kw} ({cond}) {{"));
                g.ctx.indent();
                for (n, e) in binds {
                    g.ctx.line(&format!("object? {n} = {e};"));
                }
                emit_stmt_seq(g, &c.body, all_returns, true)?;
                g.ctx.dedent();
            }
            if !cases.is_empty() {
                g.ctx.line("}");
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
            emit_cs_tail_continue(g, &tt, receiver.as_ref(), &raw_args)?;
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
            emit_cs_tail_continue(g, &tt, receiver, &raw_args)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn emit_cs_tail_continue(
    g: &mut CsGen<'_>,
    tt: &TailTarget,
    receiver: Option<&TypedExpr>,
    args: &[&TypedExpr],
) -> Result<(), String> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(cs_expr(g, a)?);
    }
    let mut names = tt.param_names.clone();
    if tt.has_this
        && let Some(recv) = receiver
    {
        let rv = cs_expr(g, recv)?;
        let this_s = g.this_override.as_deref().unwrap_or("this").to_owned();
        if rv != this_s {
            names.push(this_s);
            vals.push(rv);
        }
    }
    if names.len() == 1 {
        g.ctx.line(&format!("{} = {};", names[0], vals[0]));
    } else if names.len() > 1 {
        g.ctx
            .line(&format!("({}) = ({});", names.join(", "), vals.join(", ")));
    }
    g.ctx.line("continue;");
    Ok(())
}

fn emit_cs_tail_fn_expr(
    g: &mut CsGen<'_>,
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
            emit_cs_tail_continue(g, tt, receiver.as_deref(), &raw_args)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = format!("DafnyBool({})", cs_expr(g, cond)?);
            g.ctx.line(&format!("if ({cs}) {{"));
            g.ctx.indent();
            emit_cs_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            emit_cs_tail_fn_expr(g, else_branch, tt)?;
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
                let rs = cs_expr(g, r)?;
                g.ctx.line(&format!("object? {vn} = {rs};"));
            }
            emit_cs_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc_tmp = g.ctx.fresh_tmp("_pm");
            let sc = cs_expr(g, scrutinee)?;
            g.ctx.line(&format!("object? {sc_tmp} = DafnyForce({sc});"));
            for (idx, c) in cases.iter().enumerate() {
                g.ctx.register_pattern_aliases(&c.pattern);
                let kw = if idx == 0 { "if" } else { "} else if" };
                let mut binds = Vec::new();
                let cond = cs_pattern_cond(g, &sc_tmp, &c.pattern, &mut binds)?;
                g.ctx.line(&format!("{kw} ({cond}) {{"));
                g.ctx.indent();
                for (n, e) in binds {
                    g.ctx.line(&format!("object? {n} = {e};"));
                }
                emit_cs_tail_fn_expr(g, &c.body, tt)?;
                g.ctx.dedent();
            }
            if !cases.is_empty() {
                g.ctx.line("}");
            }
            g.ctx.line("return null;");
            Ok(())
        }
        _ => {
            let b = cs_expr(g, expr)?;
            g.ctx.line(&format!("return {b};"));
            Ok(())
        }
    }
}

pub(crate) fn emit_stmt(
    g: &mut CsGen<'_>,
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
        let brk = g.ctx.fresh_tmp("_brk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(lbl.clone()),
            break_label: brk.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
        });
        g.ctx.line("{");
        g.ctx.indent();
        let res = emit_stmt_inner(g, stmt, all_returns, None);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("{brk}: ;"));
        g.ctx.loop_stack.pop();
        return res;
    }
    emit_stmt_inner(g, stmt, all_returns, dafny_label)
}

fn emit_stmt_inner(
    g: &mut CsGen<'_>,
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
        _ => emit_stmt_misc(g, stmt, all_returns),
    }
}

fn emit_stmt_misc(
    g: &mut CsGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = format!("DafnyBool({})", cs_expr(g, expr)?);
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
                emit_cs_such_that_stmt(g, &vars, predicate)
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
            emit_cs_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        TypedStmtKind::Yield(values) => {
            let yf_names = g.iter_yields.clone();
            for (yf, val) in yf_names.iter().zip(values.iter()) {
                let v_s = cs_expr(g, val)?;
                let f_ident = cs_ident(yf);
                g.ctx.line(&format!("this.{f_ident} = {v_s};"));
            }
            g.ctx.line("yield return null;");
            Ok(())
        }
        _ => Ok(()),
    }
}

fn emit_print_stmt(g: &mut CsGen<'_>, args: &[TypedExpr]) -> Result<(), String> {
    let ps: Vec<String> = args
        .iter()
        .map(|a| {
            let s = cs_expr(g, a)?;
            if matches!(
                g.ctx.cp.unwrap_ty(&a.ty),
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            ) {
                Ok(format!("DafnyPrintStr({s})"))
            } else {
                Ok(s)
            }
        })
        .collect::<Result<_, String>>()?;
    g.ctx.line(&format!("DafnyPrint({});", ps.join(", ")));
    Ok(())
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
        emit_stmt_seq(g, stmts, all_returns, false)?;
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("{brk}: ;"));
        g.ctx.loop_stack.pop();
    } else {
        emit_stmt_seq(g, stmts, all_returns, false)?;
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
        Some(c) => format!("DafnyBool({})", cs_expr(g, c)?),
    };
    g.ctx.line(&format!("if ({cs}) {{"));
    g.ctx.indent();
    emit_stmt_seq(g, then_branch, all_returns, false)?;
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
        let gs = format!("DafnyBool({})", cs_expr(g, guard)?);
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
    g: &mut CsGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => format!("DafnyBool({})", cs_expr(g, c)?),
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
        emit_stmt_seq(g, b, all_returns, false)?;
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
    let vn = g.ctx.local_name(spec.var);
    let ss = format!("DafnyInt({})", cs_expr(g, spec.start)?);
    let brk = g.ctx.fresh_tmp("_brk");
    let step_lbl = g.ctx.fresh_tmp("_cont");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: brk.clone(),
        continue_label: step_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    if let Some(end_e) = spec.end {
        let es = format!("DafnyInt({})", cs_expr(g, end_e)?);
        let ev = g.ctx.fresh_tmp("_end");
        g.ctx.line(&format!("BigInteger {ev} = {es};"));
        if spec.dir == ForDir::To {
            g.ctx.line(&format!(
                "for (BigInteger {vn} = {ss}; {vn} < {ev}; {vn}++) {{"
            ));
        } else {
            g.ctx.line(&format!(
                "for (BigInteger {vn} = ({ss}) - 1; {vn} >= {ev}; {vn}--) {{"
            ));
        }
    } else if spec.dir == ForDir::To {
        g.ctx
            .line(&format!("for (BigInteger {vn} = {ss}; ; {vn}++) {{"));
    } else {
        g.ctx
            .line(&format!("for (BigInteger {vn} = ({ss}) - 1; ; {vn}--) {{"));
    }
    g.ctx.indent();
    if let Some(b) = spec.body {
        emit_stmt_seq(g, b, all_returns, false)?;
    }
    g.ctx.line(&format!("{step_lbl}: ;"));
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
    let exec: Vec<&VarDeclHir> = vars
        .iter()
        .filter(|v| !v.is_ghost && !g.ghost_locals.contains(&v.id))
        .collect();
    if exec.is_empty() {
        return Ok(());
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    if g.ghost_locals.contains(&v.id) {
                        continue;
                    }
                    let vn = g.ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => cs_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => cs_default(g, &v.ty)?,
                    };
                    g.ctx.line(&format!("object? {vn} = {rs};"));
                }
            } else {
                for v in exec {
                    let vn = g.ctx.local_name(v);
                    let def = cs_default(g, &v.ty)?;
                    g.ctx.line(&format!("object? {vn} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { predicate, .. }) => {
            let mut info = Vec::with_capacity(exec.len());
            for v in exec {
                let vn = g.ctx.local_name(v);
                let def = cs_default(g, &v.ty)?;
                g.ctx.line(&format!("object? {vn} = {def};"));
                info.push((v.id, vn, v.ty.clone()));
            }
            emit_cs_such_that_stmt(g, &info, predicate)?;
        }
        None => {
            for v in exec {
                let vn = g.ctx.local_name(v);
                let def = cs_default(g, &v.ty)?;
                g.ctx.line(&format!("object? {vn} = {def};"));
            }
        }
    }
    Ok(())
}

enum PreparedCsLhs {
    Local(String),
    Field(String, String, String),
    Index(String, Vec<String>),
}

fn prepare_cs_lhs(g: &mut CsGen<'_>, lhs: &TypedAssignLhs) -> Result<PreparedCsLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            Ok(PreparedCsLhs::Local(g.ctx.lookup_local(*id, name)))
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let r_tmp = g.ctx.fresh_tmp("_lr");
            let rs = cs_expr(g, receiver)?;
            g.ctx.line(&format!("object? {r_tmp} = {rs};"));
            let owner = match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Class { id, .. } => g.ctx.ty_name(*id),
                Ty::Trait { id, .. } => format!("I_{}", g.ctx.ty_name(*id)),
                _ => "object".to_owned(),
            };
            Ok(PreparedCsLhs::Field(r_tmp, owner, cs_ident(field)))
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let r_tmp = g.ctx.fresh_tmp("_lr");
            let rs = cs_expr(g, receiver)?;
            g.ctx.line(&format!("object? {r_tmp} = {rs};"));
            let mut idx_tmps = Vec::with_capacity(indices.len().max(1));
            if indices.is_empty() {
                idx_tmps.push("(object?)0".to_owned());
            } else {
                for idx in indices {
                    let it = g.ctx.fresh_tmp("_li");
                    let is = cs_expr(g, idx)?;
                    g.ctx.line(&format!("object? {it} = {is};"));
                    idx_tmps.push(it);
                }
            }
            Ok(PreparedCsLhs::Index(r_tmp, idx_tmps))
        }
    }
}

fn write_cs_lhs(g: &mut CsGen<'_>, target: PreparedCsLhs, val: &str) {
    match target {
        PreparedCsLhs::Local(name) => g.ctx.line(&format!("{name} = {val};")),
        PreparedCsLhs::Field(recv, owner, field) => {
            g.ctx
                .line(&format!("(({owner})DafnyForce({recv})!).{field} = {val};"));
        }
        PreparedCsLhs::Index(recv, idxs) => {
            g.ctx.line(&format!(
                "((DafnyArray)DafnyForce({recv})!).Set({val}, {});",
                idxs.join(", ")
            ));
        }
    }
}

fn emit_assign(
    g: &mut CsGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut pairs = Vec::with_capacity(lhs.len());
    for (i, l) in lhs.iter().enumerate() {
        if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
            continue;
        }
        let Some(r) = rhs.get(i) else { continue };
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => cs_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => cs_default(g, l.ty())?,
        };
        g.ctx.line(&format!("object? {tmp} = {rs};"));
        pairs.push((prepare_cs_lhs(g, l)?, tmp));
    }
    for (target, tmp) in pairs {
        write_cs_lhs(g, target, &tmp);
    }
    Ok(())
}

fn emit_method_call(
    g: &mut CsGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = cs_method_name(g, method);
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
        cargs.extend(cs_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(cs_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    )?);
    for a in exec_call_args(m_hir.map(|m| m.params.as_slice()), args) {
        cargs.push(cs_expr(g, a)?);
    }
    let call = cs_member_call_expr(
        g,
        &mname,
        m_hir.and_then(|m| m.enclosing_datatype),
        m_hir.is_none_or(|m| m.is_static),
        receiver,
        &cargs,
    )?;
    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    if exec_outs.is_empty() {
        g.ctx.line(&format!("{call};"));
    } else if exec_outs.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("object? {tmp} = {call};"));
        if !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, exec_outs[0]) {
            let target = prepare_cs_lhs(g, exec_outs[0])?;
            write_cs_lhs(g, target, &tmp);
        }
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("var {tmp} = (object?[])({call})!;"));
        for (i, l) in exec_outs.iter().enumerate() {
            if !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                let target = prepare_cs_lhs(g, l)?;
                write_cs_lhs(g, target, &format!("{tmp}[{i}]"));
            }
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
            g.ctx.line(&format!(
                "return new object?[] {{ {} }};",
                exec_rets.join(", ")
            ));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let v = cs_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {v};"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| cs_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx
            .line(&format!("return new object?[] {{ {} }};", vs.join(", ")));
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
    g.ctx.line(&format!("object? {sc_tmp} = DafnyForce({sc});"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let kw = if idx == 0 { "if" } else { "} else if" };
        let mut binds = Vec::new();
        let cond = cs_pattern_cond(g, &sc_tmp, &c.pattern, &mut binds)?;
        g.ctx.line(&format!("{kw} ({cond}) {{"));
        g.ctx.indent();
        for (name, e) in binds {
            g.ctx.line(&format!("object? {name} = {e};"));
        }
        emit_stmt_seq(g, &c.body, all_returns, false)?;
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
            let cname = format!("_C_{}", cs_ident(&ctor.name));
            let mut conds = vec![format!("({scrut} is {dt_name}.{cname})")];
            for (f, sub) in exec_pattern_ctor_args(ctor, args) {
                let fname = cs_ident(&f.name);
                let access = format!("DafnyForce((({dt_name}.{cname}){scrut}!).{fname})");
                conds.push(cs_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let mut conds = vec![format!("({scrut} is DafnyTuple)")];
            if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
                for (c_idx, orig_idx) in ids.into_iter().enumerate() {
                    if let Some(sub) = elems.get(orig_idx) {
                        let access = format!("DafnyForce(((DafnyTuple){scrut}!).Elems[{c_idx}])");
                        conds.push(cs_pattern_cond(g, &access, sub, bindings)?);
                    }
                }
            } else {
                for (i, sub) in elems.iter().enumerate() {
                    let access = format!("DafnyForce(((DafnyTuple){scrut}!).Elems[{i}])");
                    conds.push(cs_pattern_cond(g, &access, sub, bindings)?);
                }
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = cs_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = cs_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("(({cond}) ? ({l_e}) : ({r_e}))")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

pub(crate) fn cs_default(g: &mut CsGen<'_>, ty: &Ty) -> Result<String, String> {
    cs_default_at(g, ty, 0)
}

fn cs_default_at(g: &mut CsGen<'_>, ty: &Ty, depth: usize) -> Result<String, String> {
    if depth >= 6 {
        return Ok("null".to_owned());
    }
    let cp = g.ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return cs_expr(g, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return cs_expr(g, w);
            }
        }
        Ty::Ghost(inner) => return cs_default_at(g, inner, depth),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => Ok("(object?)false".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("BigInteger.Zero".to_owned()),
        Ty::Real => Ok("new DafnyReal(BigInteger.Zero, BigInteger.One)".to_owned()),
        Ty::Char => Ok("new DafnyChar('D')".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "null".to_owned())),
        Ty::Seq(inner) => {
            if matches!(cp.unwrap_ty(inner), Ty::Char) {
                Ok("DafnyStr.FromString(\"\")".to_owned())
            } else {
                Ok("new DafnySeq(new List<object?>())".to_owned())
            }
        }
        Ty::Set(_) | Ty::ISet(_) => Ok("new DafnySet()".to_owned()),
        Ty::MultiSet(_) => Ok("new DafnyMultiSet()".to_owned()),
        Ty::Map(_, _) | Ty::IMap(_, _) => Ok("new DafnyMap()".to_owned()),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(cs_default_at(g, e, depth + 1)?);
                }
            }
            Ok(format!("new DafnyTuple({})", ds.join(", ")))
        }
        Ty::Datatype { id, args, .. } => cs_default_datatype(g, *id, args, depth),
        Ty::Array {
            nullable: false,
            dims,
            ..
        } => {
            let zs = vec!["0"; (*dims).max(1)].join(", ");
            Ok(format!("DafnyArray.Empty({zs})"))
        }
        Ty::Arrow {
            kind, params, ret, ..
        } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("null".to_owned());
            }
            let rdef = cs_default_at(g, ret, depth + 1)?;
            let disp = escape_string_lit(&cs_arrow_display_name(cp, params, ret), false);
            Ok(format!("new DafnyFn(_args => {rdef}, \"{disp}\")"))
        }
        _ => Ok("null".to_owned()),
    }
}

fn cs_default_datatype(
    g: &mut CsGen<'_>,
    id: DefId,
    args: &[Ty],
    depth: usize,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let Some(dt) = cp.datatypes.get(&id).copied() else {
        return Ok("null".to_owned());
    };
    let Some(ctor) = choose_grounding_ctor(cp, dt) else {
        return Ok("null".to_owned());
    };
    let dt_name = g.ctx.ty_name(dt.id);
    let cname = cs_ident(&ctor.name);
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
            ctor_args.push(cs_default_at(g, &pty, depth + 1)?);
        }
    }
    let call = format!("new {dt_name}._C_{cname}({})", ctor_args.join(", "));
    if dt.is_codatatype {
        Ok(format!("new DafnyLazy(() => {call})"))
    } else {
        Ok(call)
    }
}

pub(crate) fn cs_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(format!("(object?){b}")),
        TypedExprKind::IntLit(s) => Ok(clean_cs_int_lit(s)),
        TypedExprKind::RealLit(s) => Ok(format!(
            "DafnyReal.FromStr(\"{}\")",
            escape_string_lit(s, false)
        )),
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = raw_unit
                .map(u32::from)
                .or_else(|| s.chars().next().map(|c| c as u32))
                .unwrap_or(0);
            Ok(format!("new DafnyChar(0x{code:x})"))
        }
        TypedExprKind::StringLit(s, raw_units) => Ok(cs_string_lit(s, raw_units.as_deref())),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver) => {
            cs_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => Ok(g.this_override.as_deref().unwrap_or("this").to_owned()),
        TypedExprKind::Null => Ok("((object?)null)".to_owned()),
        TypedExprKind::Tuple(elems) => cs_tuple_expr(g, &expr.ty, elems),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!(
                "((DafnyTuple)DafnyForce({})!).Elems[{mapped}]",
                cs_expr(g, receiver)?
            ))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => cs_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("DafnyLen({})", cs_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => cs_unary_expr(g, *op, inner, &expr.ty),
        TypedExprKind::Binary { op, left, right } => {
            let ls = cs_expr(g, left)?;
            let rs = cs_expr(g, right)?;
            cs_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty, &expr.ty)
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
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => cs_control_expr(g, expr),
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let ins = cs_expr(g, inner)?;
            cs_is_type_expr(g, &ins, &inner.ty, target)
        }
        other => Err(format!(
            "ghost or invalid expression (`{}`) encountered in executable C# codegen",
            std::any::type_name_of_val(other)
        )),
    }
}

fn cs_const_ref_expr(
    g: &mut CsGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = cs_ident(&c.name);
        let owner = c.enclosing_type.map_or_else(
            || "object".to_owned(),
            |eid| {
                if g.ctx.cp.traits.contains_key(&eid) {
                    format!("I_{}", g.ctx.ty_name(eid))
                } else {
                    g.ctx.ty_name(eid)
                }
            },
        );
        let recv_s = if let Some(rec) = receiver {
            format!("(({owner})DafnyForce({})!)", cs_expr(g, rec)?)
        } else if let Some(ovr) = &g.this_override {
            format!("(({owner})DafnyForce({ovr})!)")
        } else {
            "this".to_owned()
        };
        if let Some(eid) = c.enclosing_type
            && g.ctx.cp.datatypes.contains_key(&eid)
            && enclosing_takes_tp_args(g.ctx.cp, eid, false)
        {
            let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
            let tds = cs_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
            return Ok(format!("{recv_s}.{fname}({})", tds.join(", ")));
        }
        Ok(format!("{recv_s}.{fname}"))
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let fname = cs_ident(&c.name);
        let tname = g.ctx.ty_name(eid);
        let enc_args = infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)]);
        let tds = cs_tp_default_args(g, owner_type_params(g.ctx.cp, eid), &enc_args)?;
        Ok(format!("{tname}.{fname}({})", tds.join(", ")))
    } else {
        Ok(g.ctx.const_name(id))
    }
}

fn cs_tuple_expr(g: &mut CsGen<'_>, ty: &Ty, elems: &[TypedExpr]) -> Result<String, String> {
    let es: Vec<String> = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
        let mut out = Vec::with_capacity(ids.len());
        for i in ids {
            if let Some(e) = elems.get(i) {
                out.push(cs_expr(g, e)?);
            }
        }
        out
    } else {
        elems
            .iter()
            .map(|e| cs_expr(g, e))
            .collect::<Result<_, _>>()?
    };
    Ok(format!("new DafnyTuple({})", es.join(", ")))
}

fn cs_unary_expr(
    g: &mut CsGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let s = cs_expr(g, inner)?;
    match op {
        UnOp::Not => match g.ctx.cp.unwrap_ty(&inner.ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(~DafnyInt({s}), {w})")),
            _ => Ok(format!("(object?)(!DafnyBool({s}))")),
        },
        UnOp::Neg => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::Real => Ok(format!("((DafnyReal)DafnyForce({s})!).Neg()")),
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(-DafnyInt({s}), {w})")),
            _ => Ok(format!("(-DafnyInt({s}))")),
        },
        UnOp::BitNot => match g.ctx.cp.unwrap_ty(expr_ty) {
            Ty::BitVec(w) => Ok(format!("DafnyBvMask(~DafnyInt({s}), {w})")),
            _ => Ok(format!("(~DafnyInt({s}))")),
        },
    }
}

fn cs_collection_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            if matches!(
                g.ctx.cp.unwrap_ty(&expr.ty),
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            ) {
                let parts: Vec<String> = es
                    .into_iter()
                    .map(|e| format!("DafnyCharCode({e})"))
                    .collect();
                Ok(format!(
                    "DafnyStr.FromUnits(new int[] {{ {} }})",
                    parts.join(", ")
                ))
            } else {
                Ok(format!("DafnySeq.FromItems({})", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = cs_expr(g, len)?;
            let is = cs_expr(g, init)?;
            let n_v = g.ctx.fresh_tmp("_n");
            let f_v = g.ctx.fresh_tmp("_f");
            let i_v = g.ctx.fresh_tmp("_i");
            let acc_v = g.ctx.fresh_tmp("_acc");
            let is_str = matches!(
                g.ctx.cp.unwrap_ty(&expr.ty),
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            );
            if is_str {
                Ok(format!(
                    "((Func<object?>)(() => {{ int {n_v} = (int)DafnyInt({ls}); var {f_v} = (DafnyFn)DafnyForce({is})!; var {acc_v} = new int[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {acc_v}[{i_v}] = DafnyCharCode({f_v}.Apply((BigInteger){i_v})); return DafnyStr.FromUnits({acc_v}); }}))()"
                ))
            } else {
                Ok(format!(
                    "((Func<object?>)(() => {{ int {n_v} = (int)DafnyInt({ls}); var {f_v} = (DafnyFn)DafnyForce({is})!; var {acc_v} = new List<object?>({n_v}); for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {acc_v}.Add({f_v}.Apply((BigInteger){i_v})); return new DafnySeq({acc_v}); }}))()"
                ))
            }
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in C# codegen".to_owned());
            }
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("DafnySet.FromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| cs_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("DafnyMultiSet.FromItems({})", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = cs_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::MultiSet(_)) {
                Ok(ins)
            } else {
                Ok(format!("DafnyMultiSet.FromIter(DafnyIterColl({ins}))"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in C# codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("({}, {})", cs_expr(g, k)?, cs_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!(
                "new DafnyMap(new (object?, object?)[] {{ {} }})",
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
        return Ok("(object?)true".to_owned());
    }
    if ops.len() == 1 {
        let ls = cs_expr(g, first)?;
        let rs = cs_expr(g, &ops[0].1)?;
        return cs_binary_parts(
            g.ctx.cp,
            ops[0].0,
            &ls,
            &first.ty,
            &rs,
            &ops[0].1.ty,
            &Ty::Bool,
        );
    }
    let mut decls = String::new();
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = cs_expr(g, first)?;
    let _ = write!(decls, "object? {first_tmp} = {first_s}; ");
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rs = cs_expr(g, rhs)?;
            let _ = write!(decls, "object? {tmp} = {rs}; ");
            let cmp = cs_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty, &Ty::Bool)?;
            checks.push(format!("if (!DafnyBool({cmp})) return (object?)false;"));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = cs_expr(g, rhs)?;
            let cmp = cs_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty, &Ty::Bool)?;
            checks.push(format!("return {cmp};"));
        }
    }
    Ok(format!(
        "((Func<object?>)(() => {{ {decls}{} }}))()",
        checks.join(" ")
    ))
}

fn cs_cast_expr(g: &mut CsGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let s = cs_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("((BigInteger)DafnyCharCode({s}))"))
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::Char) => {
            Ok(format!("new DafnyChar((int)DafnyInt({s}))"))
        }
        (Ty::Real, Ty::Real) => Ok(s),
        (Ty::Char, Ty::Real) => Ok(format!("new DafnyReal(DafnyCharCode({s}), BigInteger.One)")),
        (_, Ty::Real) => Ok(format!("DafnyAsReal({s})")),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal) => {
            Ok(format!("((DafnyReal)DafnyForce({s})!).Floor()"))
        }
        (Ty::Real, Ty::Char) => Ok(format!(
            "new DafnyChar((int)((DafnyReal)DafnyForce({s})!).Floor())"
        )),
        (_, Ty::BitVec(w)) => Ok(format!("DafnyBvMask(DafnyInt({s}), {w})")),
        _ => Ok(s),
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
            let cname = cs_ident(&ctor.name);
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(_, a)| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            let call = format!("new {dt_name}._C_{cname}({})", cargs.join(", "));
            if dt.is_codatatype {
                Ok(wrap_cs_free_captures(
                    g,
                    expr,
                    &HashSet::new(),
                    &format!("new DafnyLazy(() => {call})"),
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
                return Err("missing datatype in C# discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in C# discriminator".to_owned());
            };
            let cname = cs_ident(&ctor.name);
            Ok(format!(
                "(object?)(DafnyForce({}) is {dt_name}._C_{cname})",
                cs_expr(g, receiver)?
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            Ok(format!(
                "(({dt_name})DafnyForce({})!).{}",
                cs_expr(g, receiver)?,
                cs_ident(field_name)
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = cs_expr(g, receiver)?;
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
                    let ke = escape_string_lit(&cs_ident(k), false);
                    up_args.push(format!("(\"{ke}\", {})", cs_expr(g, v)?));
                }
            }
            if up_args.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!(
                    "((DafnyDt)DafnyForce({r_s})!)._dafnyUpdate({})",
                    up_args.join(", ")
                ))
            }
        }
        _ => Err("internal error in cs_datatype_expr".to_owned()),
    }
}

fn replace_ident_token(src: &str, ident: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut rest = src;
    while let Some(pos) = rest.find(ident) {
        let prefix = rest.get(..pos).unwrap_or("");
        let after_slice = rest.get(pos + ident.len()..).unwrap_or("");
        let before = prefix.chars().next_back();
        let after = after_slice.chars().next();
        let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let ok_before = before.is_none_or(|c| !is_word(c) && c != '.');
        let ok_after = after.is_none_or(|c| !is_word(c));
        if ok_before && ok_after {
            out.push_str(prefix);
            out.push_str(replacement);
        } else {
            out.push_str(rest.get(..pos + ident.len()).unwrap_or(rest));
        }
        rest = after_slice;
    }
    out.push_str(rest);
    out
}

fn wrap_cs_free_captures(
    g: &mut CsGen<'_>,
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
    if caps.is_empty() {
        return inner_expr.to_owned();
    }
    let mut rewritten = inner_expr.to_owned();
    let mut c_params = Vec::with_capacity(caps.len());
    let mut c_args = Vec::with_capacity(caps.len());
    for c in &caps {
        let ct = g.ctx.fresh_tmp("_cap");
        rewritten = replace_ident_token(&rewritten, c, &ct);
        c_params.push(format!("object? {ct}"));
        c_args.push(c.clone());
    }
    format!(
        "((Func<{}>)(({}) => {rewritten}))({})",
        vec!["object?"; caps.len() + 1].join(", "),
        c_params.join(", "),
        c_args.join(", ")
    )
}

fn cs_call_and_heap_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => cs_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = cs_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| cs_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!(
                "((DafnyFn)DafnyForce({cs})!).Apply({})",
                as_s.join(", ")
            ))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let rs = cs_expr(g, receiver)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Ordinal => match field.as_str() {
                    "IsNat" => Ok("(object?)true".to_owned()),
                    "IsLimit" => Ok(format!("(object?)(DafnyInt({rs}) == 0)")),
                    "IsSucc" => Ok(format!("(object?)(DafnyInt({rs}) > 0)")),
                    "Offset" => Ok(format!("({rs})")),
                    _ => Err(format!("unknown ORDINAL member `{field}` in C# codegen")),
                },
                Ty::Class { id, .. } => Ok(format!(
                    "(({})DafnyForce({rs})!).{}",
                    g.ctx.ty_name(*id),
                    cs_ident(field)
                )),
                Ty::Trait { id, .. } => Ok(format!(
                    "((I_{})DafnyForce({rs})!).{}",
                    g.ctx.ty_name(*id),
                    cs_ident(field)
                )),
                _ => Ok(format!("((DafnyDt)DafnyForce({rs})!).{}", cs_ident(field))),
            }
        }
        TypedExprKind::ArrayLength { receiver, dim } => Ok(format!(
            "((DafnyArray)DafnyForce({})!).Length({dim})",
            cs_expr(g, receiver)?
        )),
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
            ..
        } => cs_new_object(g, *class_id, *ctor_id, type_args, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => cs_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in cs_call_and_heap_expr".to_owned()),
    }
}

fn cs_fn_call_expr(
    g: &mut CsGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return cs_default(g, expr_ty);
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
        cargs.extend(cs_tp_default_args(
            g,
            owner_type_params(g.ctx.cp, oid),
            &enc_args,
        )?);
    }
    cargs.extend(cs_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        type_args,
    )?);
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return cs_fn_arrow_wrapper(g, f, &fname, receiver, expr_ty, &mut cargs);
    }
    for a in exec_call_args(f_hir.map(|f| f.params.as_slice()), args) {
        cargs.push(cs_expr(g, a)?);
    }
    cs_member_call_expr(
        g,
        &fname,
        f_hir.and_then(|f| f.enclosing_datatype),
        f_hir.is_none_or(|f| f.is_static),
        receiver,
        &cargs,
    )
}

fn cs_member_call_expr(
    g: &mut CsGen<'_>,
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
            Some(r) => cs_expr(g, r)?,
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
        let owner = enclosing.map_or_else(
            || "object".to_owned(),
            |eid| {
                if g.ctx.cp.traits.contains_key(&eid) {
                    format!("I_{}", g.ctx.ty_name(eid))
                } else {
                    g.ctx.ty_name(eid)
                }
            },
        );
        Ok(format!(
            "(({owner})DafnyForce({})!).{member_name}({args_s})",
            cs_expr(g, recv)?
        ))
    } else if !is_static && enclosing.is_some() {
        g.this_override.as_ref().map_or_else(
            || Ok(format!("this.{member_name}({args_s})")),
            |ovr| {
                let owner = enclosing.map_or_else(
                    || "object".to_owned(),
                    |eid| {
                        if g.ctx.cp.traits.contains_key(&eid) {
                            format!("I_{}", g.ctx.ty_name(eid))
                        } else {
                            g.ctx.ty_name(eid)
                        }
                    },
                );
                Ok(format!(
                    "(({owner})DafnyForce({ovr})!).{member_name}({args_s})"
                ))
            },
        )
    } else if let Some(oid) = enclosing {
        Ok(format!("{}.{member_name}({args_s})", g.ctx.ty_name(oid)))
    } else {
        Ok(format!("{member_name}({args_s})"))
    }
}

fn cs_fn_arrow_wrapper(
    g: &mut CsGen<'_>,
    f: &FunctionHir,
    fname: &str,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
    cargs: &mut Vec<String>,
) -> Result<String, String> {
    let disp = match g.ctx.cp.unwrap_ty(expr_ty) {
        Ty::Arrow { params, ret, .. } => {
            escape_string_lit(&cs_arrow_display_name(g.ctx.cp, params, ret), false)
        }
        _ => "Function".to_owned(),
    };
    let mut pnames = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let idx = pnames.len();
            pnames.push(format!("_fa[{idx}]"));
        }
    }
    cargs.extend(pnames);
    let args_s = cargs.join(", ");
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = match receiver {
            Some(r) => cs_expr(g, r)?,
            None => g.this_override.as_deref().unwrap_or("this").to_owned(),
        };
        let nname = g.ctx.ty_name(oid);
        let rv = g.ctx.fresh_tmp("_r");
        let all_args = if args_s.is_empty() {
            rv.clone()
        } else {
            format!("{rv}, {args_s}")
        };
        return Ok(format!(
            "((Func<object?, object?>)({rv} => new DafnyFn(_fa => {nname}.{fname}({all_args}), \"{disp}\")))({rs})"
        ));
    }
    if !f.is_static && (receiver.is_some() || f.enclosing_datatype.is_some()) {
        let rs = match receiver {
            Some(r) => cs_expr(g, r)?,
            None => g.this_override.as_deref().unwrap_or("this").to_owned(),
        };
        let owner = f.enclosing_datatype.map_or_else(
            || "object".to_owned(),
            |eid| {
                if g.ctx.cp.traits.contains_key(&eid) {
                    format!("I_{}", g.ctx.ty_name(eid))
                } else {
                    g.ctx.ty_name(eid)
                }
            },
        );
        let rv = g.ctx.fresh_tmp("_r");
        Ok(format!(
            "((Func<object?, object?>)({rv} => new DafnyFn(_fa => (({owner})DafnyForce({rv})!).{fname}({args_s}), \"{disp}\")))({rs})"
        ))
    } else if let Some(oid) = f.enclosing_datatype {
        let tname = g.ctx.ty_name(oid);
        Ok(format!(
            "new DafnyFn(_fa => {tname}.{fname}({args_s}), \"{disp}\")"
        ))
    } else {
        Ok(format!("new DafnyFn(_fa => {fname}({args_s}), \"{disp}\")"))
    }
}

fn cs_tp_default_args(
    g: &mut CsGen<'_>,
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (i, tp) in tps.iter().enumerate() {
        if tp.is_auto_init {
            if let Some(arg) = type_args.get(i) {
                out.push(cs_default(g, arg)?);
            } else {
                out.push("null".to_owned());
            }
        }
    }
    Ok(out)
}

fn cs_index_and_member_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = cs_expr(g, receiver)?;
            if indices.is_empty() {
                return Ok(format!("DafnySeqAt({rs}, BigInteger.Zero)"));
            }
            if indices.len() == 1 {
                let i0 = cs_expr(g, &indices[0])?;
                return Ok(format!("DafnySeqAt({rs}, {i0})"));
            }
            let idxs: Vec<String> = indices
                .iter()
                .map(|i| cs_expr(g, i))
                .collect::<Result<_, _>>()?;
            Ok(format!(
                "((DafnyArray)DafnyForce({rs})!).Get({})",
                idxs.join(", ")
            ))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = cs_expr(g, receiver)?;
            let is = cs_expr(g, index)?;
            let vs = cs_expr(g, value)?;
            Ok(format!("DafnySeqUpdate({rs}, {is}, {vs})"))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = cs_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => "null".to_owned(),
                Some(s) => cs_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "null".to_owned(),
                Some(e) => cs_expr(g, e)?,
            };
            let is_str = matches!(
                g.ctx.cp.unwrap_ty(&expr.ty),
                Ty::Seq(inner) if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Char)
            );
            Ok(format!("DafnySeqSlice({rs}, {ss}, {es}, {is_str})"))
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = cs_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("((DafnyMap)DafnyForce({rs})!).Keys()")),
                MapMemberKind::Values => Ok(format!("((DafnyMap)DafnyForce({rs})!).Values()")),
                MapMemberKind::Items => Ok(format!("((DafnyMap)DafnyForce({rs})!).Items()")),
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!(
            "((DafnyReal)DafnyForce({})!).Floor()",
            cs_expr(g, inner)?
        )),
        _ => Err("internal error in cs_index_and_member_expr".to_owned()),
    }
}

fn cs_new_object(
    g: &mut CsGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    type_args: &[Ty],
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("new object()".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    let cls_tds = cs_tp_default_args(g, owner_type_params(g.ctx.cp, cid), type_args)?;
    let alloc = format!("new {cname}({})", cls_tds.join(", "));
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(alloc);
        }
        let mname = cs_method_name(g, ctor);
        let cargs: Vec<String> = exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
            .into_iter()
            .map(|a| cs_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "((Func<object?>)(() => {{ var {obj} = {alloc}; {obj}.{mname}({}); return {obj}; }}))()",
            cargs.join(", ")
        ))
    } else {
        Ok(alloc)
    }
}

fn cs_new_array(
    g: &mut CsGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("new DafnyArray(Array.Empty<object?>(), new int[] { 0 })".to_owned()),
            Some(e) => {
                let sv = g.ctx.fresh_tmp("_sv");
                let es = cs_expr(g, e)?;
                Ok(format!(
                    "((Func<object?>)(() => {{ var {sv} = DafnyForce({es}); if ({sv} is DafnyStr _st) {{ var _a = new object?[_st.Length]; for (int _i = 0; _i < _a.Length; _i++) _a[_i] = _st.At(_i); return new DafnyArray(_a, new int[] {{ _a.Length }}); }} var _q = (DafnySeq){sv}!; return new DafnyArray(_q.Elems.ToArray(), new int[] {{ _q.Count }}); }}))()"
                ))
            }
        };
    }
    if dims.len() == 1 {
        let d0 = cs_expr(g, &dims[0])?;
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_))
        {
            let es = cs_expr(g, e)?;
            let sv = g.ctx.fresh_tmp("_s");
            return Ok(format!(
                "((Func<object?>)(() => {{ var {sv} = DafnyForce({es}); if ({sv} is DafnyStr _st) {{ var _a = new object?[_st.Length]; for (int _i = 0; _i < _a.Length; _i++) _a[_i] = _st.At(_i); return new DafnyArray(_a, new int[] {{ _a.Length }}); }} var _q = (DafnySeq){sv}!; return new DafnyArray(_q.Elems.ToArray(), new int[] {{ _q.Count }}); }}))()"
            ));
        }
        let n_v = g.ctx.fresh_tmp("_n");
        let a_v = g.ctx.fresh_tmp("_a");
        let i_v = g.ctx.fresh_tmp("_i");
        if let Some(e) = init
            && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
        {
            let f_v = g.ctx.fresh_tmp("_f");
            let fs = cs_expr(g, e)?;
            return Ok(format!(
                "((Func<object?>)(() => {{ int {n_v} = (int)DafnyInt({d0}); var {f_v} = (DafnyFn)DafnyForce({fs})!; var {a_v} = new object?[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {a_v}[{i_v}] = {f_v}.Apply((BigInteger){i_v}); return new DafnyArray({a_v}, new int[] {{ {n_v} }}); }}))()"
            ));
        }
        let val = cs_default(g, elem_ty)?;
        return Ok(format!(
            "((Func<object?>)(() => {{ int {n_v} = (int)DafnyInt({d0}); var {a_v} = new object?[{n_v}]; for (int {i_v} = 0; {i_v} < {n_v}; {i_v}++) {a_v}[{i_v}] = {val}; return new DafnyArray({a_v}, new int[] {{ {n_v} }}); }}))()"
        ));
    }
    let dim_vars: Vec<String> = (0..dims.len())
        .map(|i| g.ctx.fresh_tmp(&format!("_d{i}")))
        .collect();
    let mut decls = String::new();
    for (dv, de) in dim_vars.iter().zip(dims.iter()) {
        let ds = cs_expr(g, de)?;
        let _ = write!(decls, "int {dv} = (int)DafnyInt({ds}); ");
    }
    let tot_v = g.ctx.fresh_tmp("_tot");
    let a_v = g.ctx.fresh_tmp("_a");
    let _ = write!(
        decls,
        "int {tot_v} = {}; var {a_v} = new object?[{tot_v}]; ",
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
        let fs = cs_expr(g, e)?;
        let _ = write!(decls, "var {f_v} = (DafnyFn)DafnyForce({fs})!; ");
        let args_s: Vec<String> = idx_vars
            .iter()
            .map(|v| format!("(BigInteger){v}"))
            .collect();
        let _ = write!(
            loops,
            "{a_v}[{p_v}++] = {f_v}.Apply({}); ",
            args_s.join(", ")
        );
    } else {
        let val = cs_default(g, elem_ty)?;
        let _ = write!(loops, "{a_v}[{p_v}++] = {val}; ");
    }
    loops.push_str(&"} ".repeat(dims.len()));
    Ok(format!(
        "((Func<object?>)(() => {{ {decls}{loops} return new DafnyArray({a_v}, new int[] {{ {} }}); }}))()",
        dim_vars.join(", ")
    ))
}

fn cs_control_expr(g: &mut CsGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(DafnyBool({}) ? ({}) : ({}))",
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
                return cs_let_such_that(g, vars, rhs, body);
            }
            let mut decls = String::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = cs_expr(g, r)?;
                let _ = write!(decls, "object? {vn} = {rs}; ");
            }
            let bs = cs_expr(g, body)?;
            if decls.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "((Func<object?>)(() => {{ {decls}return {bs}; }}))()"
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => cs_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
            let exec_p: Vec<&VarDeclHir> = params.iter().filter(|p| !p.is_ghost).collect();
            let mut decls = String::new();
            for (i, p) in exec_p.iter().enumerate() {
                let pn = g.ctx.local_name(p);
                let _ = write!(decls, "object? {pn} = _la[{i}]; ");
            }
            let bs = cs_expr(g, body)?;
            let disp = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Arrow { params, ret, .. } => {
                    escape_string_lit(&cs_arrow_display_name(g.ctx.cp, params, ret), false)
                }
                _ => "Function".to_owned(),
            };
            let fn_e = format!("new DafnyFn(_la => {{ {decls}return {bs}; }}, \"{disp}\")");
            Ok(wrap_cs_free_captures(g, body, &bound, &fn_e))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt)
            {
                return cs_expr(g, inner);
            }
            let saved = std::mem::replace(
                &mut g.ctx.writer,
                crate::common::CodeWriter::new("    ", 128),
            );
            let res = emit_stmt(g, stmt, &[], None);
            let w = std::mem::replace(&mut g.ctx.writer, saved);
            res?;
            let ins = cs_expr(g, inner)?;
            Ok(format!(
                "((Func<object?>)(() => {{ {} return {ins}; }}))()",
                w.finish().trim()
            ))
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => cs_quantifier(g, *kind, binders, range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => cs_comprehension(
            g,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in cs_control_expr".to_owned()),
    }
}

fn cs_match_expr(
    g: &mut CsGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = cs_expr(g, scrutinee)?;
    let scrut_var = g.ctx.fresh_tmp("_pm");
    let mut body = String::new();
    let _ = write!(body, "object? {scrut_var} = DafnyForce({sc}); ");
    for c in cases {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = cs_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let bs = cs_expr(g, &c.body)?;
        let mut b_decls = String::new();
        for (n, e) in binds {
            let _ = write!(b_decls, "object? {n} = {e}; ");
        }
        let _ = write!(body, "if ({cond}) {{ {b_decls}return {bs}; }} ");
    }
    body.push_str("throw new Exception(\"non-exhaustive match\");");
    Ok(format!("((Func<object?>)(() => {{ {body} }}))()"))
}

pub(crate) fn cs_is_type_expr(
    g: &mut CsGen<'_>,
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
        Ty::Object { nullable: false }
        | Ty::Array {
            nullable: false, ..
        } => {
            conds.push(format!("({v_name} is not null)"));
        }
        Ty::BitVec(w) => {
            if *w == 0 {
                conds.push(format!("(DafnyInt({v_name}) == 0)"));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}) >= 0 && DafnyInt({v_name}) < (BigInteger.One << {w}))"
                ));
            }
        }
        Ty::Char if !matches!(src_u, Ty::Char) => {
            if g.unicode_char {
                conds.push(format!(
                    "(DafnyInt({v_name}) >= 0 && DafnyInt({v_name}) <= 0x10FFFF && !(DafnyInt({v_name}) >= 0xD800 && DafnyInt({v_name}) <= 0xDFFF))"
                ));
            } else {
                conds.push(format!(
                    "(DafnyInt({v_name}) >= 0 && DafnyInt({v_name}) <= 0xFFFF)"
                ));
            }
        }
        _ => {}
    }
    for c in binder_type_constraints(cp, tmp_id, &v_name, target) {
        conds.push(format!("DafnyBool({})", cs_expr(g, &c)?));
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
        let r_name = g.ctx.fresh_tmp("_r");
        Ok(format!(
            "((Func<bool>)(() => {{ var {r_name} = DafnyForce({val_s}) as DafnyReal; if ({r_name} is null || {r_name}.Num % {r_name}.Den != 0) return false; object? {v_name} = {r_name}.Num / {r_name}.Den; return {check_s}; }}))()"
        ))
    } else if matches!(src_u, Ty::Char)
        && matches!(tgt_u, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_))
    {
        Ok(format!(
            "((Func<bool>)(() => {{ object? {v_name} = (BigInteger)DafnyCharCode({val_s}); return {check_s}; }}))()"
        ))
    } else if !matches!(src_u, Ty::Real) && matches!(tgt_u, Ty::Real) {
        Ok(format!(
            "((Func<bool>)(() => {{ object? {v_name} = DafnyAsReal({val_s}); return {check_s}; }}))()"
        ))
    } else {
        Ok(format!(
            "((Func<bool>)(() => {{ object? {v_name} = {val_s}; return {check_s}; }}))()"
        ))
    }
}

fn cs_binary_parts(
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
    match op {
        BinOp::Equiv | BinOp::Eq if matches!(lty, Ty::Bool) && matches!(rty, Ty::Bool) => Ok(
            format!("(object?)((bool)DafnyForce({ls})! == (bool)DafnyForce({rs})!)"),
        ),
        BinOp::Neq if matches!(lty, Ty::Bool) && matches!(rty, Ty::Bool) => Ok(format!(
            "(object?)((bool)DafnyForce({ls})! != (bool)DafnyForce({rs})!)"
        )),
        BinOp::Equiv | BinOp::Eq => Ok(format!("(object?)DafnyEq({ls}, {rs})")),
        BinOp::Neq => Ok(format!("(object?)(!DafnyEq({ls}, {rs}))")),
        BinOp::Implies => Ok(format!("(object?)(!DafnyBool({ls}) || DafnyBool({rs}))")),
        BinOp::Explies => Ok(format!("(object?)(DafnyBool({ls}) || !DafnyBool({rs}))")),
        BinOp::And => Ok(format!("(object?)(DafnyBool({ls}) && DafnyBool({rs}))")),
        BinOp::Or => Ok(format!("(object?)(DafnyBool({ls}) || DafnyBool({rs}))")),
        BinOp::Lt if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(object?)(DafnyInt({ls}) < DafnyInt({rs}))"))
        }
        BinOp::Le if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(object?)(DafnyInt({ls}) <= DafnyInt({rs}))"))
        }
        BinOp::Gt if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(object?)(DafnyInt({ls}) > DafnyInt({rs}))"))
        }
        BinOp::Ge if is_prim_int(lty) && is_prim_int(rty) => {
            Ok(format!("(object?)(DafnyInt({ls}) >= DafnyInt({rs}))"))
        }
        BinOp::Lt => Ok(format!("(object?)DafnyLess({ls}, {rs}, false)")),
        BinOp::Le => Ok(format!("(object?)DafnyLess({ls}, {rs}, true)")),
        BinOp::Gt => Ok(format!("(object?)DafnyLess({rs}, {ls}, false)")),
        BinOp::Ge => Ok(format!("(object?)DafnyLess({rs}, {ls}, true)")),
        BinOp::Disjoint => Ok(format!("(object?)DafnyDisjoint({ls}, {rs})")),
        BinOp::In => Ok(format!("(object?)DafnyHas({rs}, {ls})")),
        BinOp::NotIn => Ok(format!("(object?)(!DafnyHas({rs}, {ls}))")),
        BinOp::Add => Ok(bv_mask(format!("DafnyAdd({ls}, {rs})"))),
        BinOp::Sub => Ok(bv_mask(format!("DafnySub({ls}, {rs})"))),
        BinOp::Mul => Ok(bv_mask(format!("DafnyMul({ls}, {rs})"))),
        BinOp::Div => Ok(format!("DafnyDiv({ls}, {rs})")),
        BinOp::Mod => Ok(format!("DafnyMod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(bv_mask(format!("(DafnyInt({ls}) << (int)DafnyInt({rs}))"))),
        BinOp::ShiftRight => Ok(bv_mask(format!("(DafnyInt({ls}) >> (int)DafnyInt({rs}))"))),
        BinOp::BvRotateLeft => {
            let w = match lty {
                Ty::BitVec(w) => *w,
                _ => 0,
            };
            Ok(format!("DafnyBvRotl({ls}, {rs}, {w})"))
        }
        BinOp::BvRotateRight => {
            let w = match lty {
                Ty::BitVec(w) => *w,
                _ => 0,
            };
            Ok(format!("DafnyBvRotr({ls}, {rs}, {w})"))
        }
        BinOp::BitAnd => Ok(bv_mask(format!("(DafnyInt({ls}) & DafnyInt({rs}))"))),
        BinOp::BitOr => Ok(bv_mask(format!("(DafnyInt({ls}) | DafnyInt({rs}))"))),
        BinOp::BitXor => Ok(bv_mask(format!("(DafnyInt({ls}) ^ DafnyInt({rs}))"))),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            Err("decreases relation operator is not supported in executable C# codegen".to_owned())
        }
    }
}
