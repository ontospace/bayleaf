//! Method tables for the implementors of a trait that generated Rust cannot name.
//!
//! The code of a trait value knows only the type arguments of the trait. It can name a class
//! `C<X>` behind `T<X>` and test for it directly, but not the class `G<Y>` behind a trait that
//! does not mention `Y`. The code that makes the trait value knows `Y`, so it stores a function
//! there that gives the tables of `G<Y>`: for each such trait, one function pointer per member.
//! Only these implementors have tables; for the others the direct test is faster.
//!
//! A function pointer cannot have type parameters. For a member with its own type parameters, the
//! call passes each value of such a type as a `DafnyObject`, and the entry is for that type.
//! An array or an object with such a type argument cannot be converted, so a member with one in its
//! signature has no entry, and the generator refuses it. Dafny's Rust code for it does not compile.

use std::fmt::Write as _;

use std::collections::HashMap;

use bayleaf_resolve::hir::{ConstHir, FunctionHir, MethodHir, TraitHir, TypeParamHir, VarDeclHir};
use bayleaf_resolve::types::{DefId, Ty};

use crate::common::RUST_RESERVED;
use crate::dast::{CompiledProgram, collect_transitive_traits, sanitize_ident, subst_ty_params};
use crate::rust_gen::{RustGen, fmt_type_params_decl, fmt_type_params_use, rust_ty};
use crate::rust_poly::{
    cls_has_computed_const, find_imp_function, find_imp_method, resolve_impl_for_trait,
    rust_coerce, trait_tp_subst_map,
};

enum Member<'a> {
    Const(&'a ConstHir),
    Function(&'a FunctionHir),
    Method(&'a MethodHir),
}

/// The compiled types of a function or method.
struct Signature<'a> {
    type_params: &'a [TypeParamHir],
    params: Vec<&'a VarDeclHir>,
    rets: Vec<&'a Ty>,
}

impl<'a> Signature<'a> {
    fn of_function(f: &'a FunctionHir) -> Self {
        Self {
            type_params: &f.type_params,
            params: f.params.iter().filter(|p| !p.is_ghost).collect(),
            rets: vec![&f.return_ty],
        }
    }

    fn of_method(m: &'a MethodHir) -> Self {
        let rets = m.returns.iter().filter(|r| !r.is_ghost);
        Self {
            type_params: &m.type_params,
            params: m.params.iter().filter(|p| !p.is_ghost).collect(),
            rets: rets.map(|r| &r.ty).collect(),
        }
    }

    fn is_erasable(&self) -> bool {
        let params = self.params.iter().map(|p| &p.ty);
        params
            .chain(self.rets.iter().copied())
            .all(|ty| is_erasable(ty, self.type_params))
    }

    /// The type parameters for which the code passes a default value.
    fn defaults(&self) -> impl Iterator<Item = &'a TypeParamHir> {
        self.type_params.iter().filter(|tp| tp.is_auto_init)
    }

    /// `ty` with `DafnyObject` for the type parameters of the member.
    fn erased(&self, ty: &Ty) -> Ty {
        let object = Ty::Object { nullable: true };
        let map: HashMap<u32, Ty> = (self.type_params.iter())
            .map(|tp| (tp.id, object.clone()))
            .collect();
        subst_ty_params(ty, &map)
    }
}

/// Converts between the type of a member and its type in a table. Dafny has no tables, thus it
/// refuses none of these conversions.
fn convert_erased(g: &mut RustGen<'_>, expr: &str, from: &Ty, to: &Ty) -> Result<String, String> {
    let known = g.ctx.refusals.borrow().len();
    let converted = rust_coerce(g, expr, from, to);
    g.ctx.refusals.borrow_mut().truncate(known);
    converted
}

/// Whether a value of `ty` can be converted when `type_params` become `DafnyObject`.
fn is_erasable(ty: &Ty, type_params: &[TypeParamHir]) -> bool {
    if let Ty::TypeParam { .. } = ty {
        return true;
    }
    let mut is_same = true;
    let mut parts_are_erasable = true;
    let _ = ty.map_children(&mut |child| {
        is_same &= !mentions(child, type_params);
        parts_are_erasable &= is_erasable(child, type_params);
        child.clone()
    });
    let is_converted = matches!(
        ty,
        Ty::Seq(_)
            | Ty::Set(_)
            | Ty::ISet(_)
            | Ty::MultiSet(_)
            | Ty::Map(..)
            | Ty::IMap(..)
            | Ty::Tuple(_)
            | Ty::Arrow { .. }
            | Ty::Datatype { .. }
    );
    is_same || (is_converted && parts_are_erasable)
}

fn mentions(ty: &Ty, type_params: &[TypeParamHir]) -> bool {
    if let Ty::TypeParam { id, .. } = ty {
        return type_params.iter().any(|tp| tp.id == *id);
    }
    let mut found = false;
    let _ = ty.map_children(&mut |child| {
        found |= mentions(child, type_params);
        child.clone()
    });
    found
}

/// The members that `owner` declares and an implementor must supply.
fn table_members<'a>(g: &RustGen<'a>, owner: &TraitHir) -> Vec<Member<'a>> {
    let cp = g.ctx.cp;
    let consts = (cp.program.consts.iter())
        .filter(|c| !c.is_ghost && !c.is_static && c.enclosing_type == Some(owner.id))
        .map(Member::Const);
    let functions = (owner.functions.iter())
        .filter_map(|id| cp.functions.get(id).copied())
        .filter(|f| has_function_entry(g, f))
        .map(Member::Function);
    let methods = (owner.methods.iter())
        .filter_map(|id| cp.methods.get(id).copied())
        .filter(|m| has_method_entry(g, m))
        .map(Member::Method);
    consts.chain(functions).chain(methods).collect()
}

fn has_function_entry(g: &RustGen<'_>, f: &FunctionHir) -> bool {
    needs_function_entry(g, f) && Signature::of_function(f).is_erasable()
}

fn needs_function_entry(g: &RustGen<'_>, f: &FunctionHir) -> bool {
    !f.is_static
        && !f.is_ghost
        && f.body.is_none()
        && f.by_method.is_none()
        && !g.abstract_dead.contains(&f.id)
}

fn has_method_entry(g: &RustGen<'_>, m: &MethodHir) -> bool {
    needs_method_entry(g, m) && Signature::of_method(m).is_erasable()
}

fn needs_method_entry(g: &RustGen<'_>, m: &MethodHir) -> bool {
    !m.is_static && !m.is_ghost && m.body.is_none() && !g.abstract_dead.contains(&m.id)
}

/// The traits of a class or datatype whose code cannot name it, with their type arguments.
fn unnamed_in<'a>(
    cp: &'a CompiledProgram<'a>,
    id: DefId,
    type_params: &[TypeParamHir],
) -> Vec<(&'a TraitHir, Vec<Ty>)> {
    if type_params.is_empty() {
        return Vec::new();
    }
    let args: Vec<Ty> = type_params.iter().map(type_param_ty).collect();
    let mut traits = collect_transitive_traits(cp, id, &args);
    traits.retain(|(tr, _)| resolve_impl_for_trait(cp, id, type_params, tr).is_none());
    traits
}

fn type_param_ty(tp: &TypeParamHir) -> Ty {
    Ty::TypeParam {
        id: tp.id,
        name: tp.name.clone(),
    }
}

fn type_params_of<'a>(cp: &'a CompiledProgram<'a>, id: DefId) -> &'a [TypeParamHir] {
    let class = cp.classes.get(&id).map(|c| &c.type_params);
    let datatype = || cp.datatypes.get(&id).map(|d| &d.type_params);
    class.or_else(datatype).map_or(&[], Vec::as_slice)
}

/// The tables that belong to a value of the class or datatype `id`, written `self_ty` in Rust.
pub fn tables_of(g: &RustGen<'_>, id: DefId, self_ty: &str) -> String {
    let has_table = (unnamed_in(g.ctx.cp, id, type_params_of(g.ctx.cp, id)).iter())
        .any(|(tr, _)| !table_members(g, tr).is_empty());
    if has_table {
        format!("<{self_ty}>::_dafny_tables")
    } else {
        "dafny_no_tables".to_owned()
    }
}

/// Whether some implementor of `tr` needs a table.
pub fn has_unnamed_implementor(cp: &CompiledProgram<'_>, tr: &TraitHir) -> bool {
    let classes = cp.program.classes.iter().map(|c| (c.id, &c.type_params));
    let datatypes = cp.program.datatypes.iter().map(|d| (d.id, &d.type_params));
    (classes.chain(datatypes))
        .any(|(id, tps)| unnamed_in(cp, id, tps).iter().any(|(t, _)| t.id == tr.id))
}

fn table_name(g: &RustGen<'_>, tr: &TraitHir) -> String {
    format!("_Table_{}", g.ctx.ty_name(tr.id))
}

/// The type of the table of `tr`, with the type arguments that the current substitution gives.
fn table_ty(g: &RustGen<'_>, tr: &TraitHir) -> String {
    let args: Vec<String> = (tr.type_params.iter())
        .map(|tp| rust_ty(g.ctx.cp, &g.ctx, &type_param_ty(tp)))
        .collect();
    if args.is_empty() {
        table_name(g, tr)
    } else {
        format!("{}::<{}>", table_name(g, tr), args.join(", "))
    }
}

fn const_entry(name: &str) -> String {
    format!("_get_{}", sanitize_ident(name, RUST_RESERVED))
}

/// A member that needs an entry but has a type in its signature that cannot be converted.
fn member_without_entry<'a>(g: &RustGen<'a>, tr: &TraitHir) -> Option<&'a str> {
    let cp = g.ctx.cp;
    let functions = (tr.functions.iter())
        .filter_map(|id| cp.functions.get(id).copied())
        .find(|f| needs_function_entry(g, f) && !Signature::of_function(f).is_erasable());
    let mut methods = (tr.methods.iter())
        .filter_map(|id| cp.methods.get(id).copied())
        .filter(|m| needs_method_entry(g, m) && !Signature::of_method(m).is_erasable());
    (functions.map(|f| f.name.as_str())).or_else(|| methods.next().map(|m| m.name.as_str()))
}

pub fn emit_table_struct(g: &mut RustGen<'_>, tr: &TraitHir) -> Result<(), String> {
    if !has_unnamed_implementor(g.ctx.cp, tr) {
        return Ok(());
    }
    if let Some(member) = member_without_entry(g, tr) {
        return Err(format!(
            "`{}.{member}` has an array or an object of its own type parameter in its signature, and a class with other type parameters than the trait implements it: not supported in Rust codegen",
            tr.name
        ));
    }
    let members = table_members(g, tr);
    if members.is_empty() {
        return Ok(());
    }
    let bounds = fmt_type_params_decl(&tr.type_params, ": 'static");
    let name = table_name(g, tr);
    g.ctx.line(&format!("struct {name}{bounds} {{"));
    g.ctx.indent();
    for member in members {
        let (entry, signature) = match member {
            Member::Const(c) => {
                let ty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
                let entry = const_entry(&c.name);
                g.ctx.line(&format!("{entry}: fn(&DafnyObject) -> {ty},"));
                continue;
            }
            Member::Function(f) => (g.ctx.fn_name(f.id), Signature::of_function(f)),
            Member::Method(m) => (g.ctx.method_name(m.id), Signature::of_method(m)),
        };
        let ty_of = |ty: &Ty| rust_ty(g.ctx.cp, &g.ctx, &signature.erased(ty));
        let defaults = signature.defaults().map(|_| "DafnyObject".to_owned());
        let params: Vec<String> = defaults
            .chain(signature.params.iter().map(|p| ty_of(&p.ty)))
            .collect();
        let rets: Vec<String> = signature.rets.iter().map(|ty| ty_of(ty)).collect();
        let ret = match rets.as_slice() {
            [one] => one.clone(),
            _ => format!("({})", rets.join(", ")),
        };
        let params = params.iter().fold(String::new(), |all, p| all + ", " + p);
        g.ctx
            .line(&format!("{entry}: fn(&DafnyObject{params}) -> {ret},"));
    }
    let args = fmt_type_params_use(&tr.type_params);
    g.ctx.line(&format!(
        "_phantom: std::marker::PhantomData<fn() -> {name}{args}>,"
    ));
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

/// The tables of a class or datatype, in an `impl` block of its own.
pub fn emit_tables(g: &mut RustGen<'_>, id: DefId, name: &str) {
    let cp = g.ctx.cp;
    let type_params = type_params_of(cp, id);
    let mut traits = unnamed_in(cp, id, type_params);
    traits.retain(|(tr, _)| !table_members(g, tr).is_empty());
    if traits.is_empty() {
        return;
    }
    let prev_tps = g.in_scope_type_params.clone();
    for tp in type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let bounds = fmt_type_params_decl(
        type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    let args = fmt_type_params_use(type_params);
    g.ctx.line(&format!("impl{bounds} {name}{args} {{"));
    g.ctx.indent();
    for (tr, tr_args) in &traits {
        let subst = trait_tp_subst_map(tr, tr_args);
        let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
        let ty = table_ty(g, tr);
        g.ctx.line(&format!(
            "const _TABLE_{}: &'static {ty} = &{ty} {{",
            tr.id.0
        ));
        g.ctx.indent();
        for member in table_members(g, tr) {
            let entry = table_entry(g, id, &member);
            g.ctx.line(&entry);
        }
        g.ctx.line("_phantom: std::marker::PhantomData,");
        g.ctx.dedent();
        g.ctx.line("};");
        g.ctx.tp_subst = prev_subst;
    }
    g.ctx
        .line("fn _dafny_tables(_trait: u32) -> std::option::Option<&'static dyn Any> {");
    g.ctx.indent();
    g.ctx.line("match _trait {");
    g.ctx.indent();
    for (tr, _) in &traits {
        let n = tr.id.0;
        g.ctx.line(&format!(
            "{n} => std::option::Option::Some(Self::_TABLE_{n}),"
        ));
    }
    g.ctx.line("_ => std::option::Option::None,");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.in_scope_type_params = prev_tps;
}

/// One entry of a table: it gets the implementor back from the object and calls its member.
fn table_entry(g: &RustGen<'_>, id: DefId, member: &Member<'_>) -> String {
    let cp = g.ctx.cp;
    let class = cp.classes.get(&id).copied();
    let datatype = cp.datatypes.get(&id).copied();
    let call = |name: &str, signature: Option<Signature<'_>>| {
        let params = signature
            .as_ref()
            .map_or(0, |s| s.defaults().count() + s.params.len());
        let type_args = signature.map_or(0, |s| s.type_params.len());
        let type_args = match type_args {
            0 => String::new(),
            n => format!("::<{}>", vec!["DafnyObject"; n].join(", ")),
        };
        let names: Vec<String> = (0..params).map(|i| format!("_a{i}")).collect();
        let closure_params = names.iter().fold(String::new(), |all, n| all + ", " + n);
        let this = if class.is_some() {
            "_o.downcast_ref::<Self>()"
        } else {
            "&_o.downcast_val::<Self>()"
        };
        format!("|_o{closure_params}| Self::{name}{type_args}({this}{closure_params})")
    };
    match member {
        Member::Const(c) => {
            let entry = const_entry(&c.name);
            let is_field = class.is_some() && !cls_has_computed_const(cp, id, &c.name);
            let value = if is_field {
                let field = sanitize_ident(&c.name, RUST_RESERVED);
                format!("|_o| _o.downcast_ref::<Self>().borrow().{field}.clone()")
            } else {
                call(&entry, None)
            };
            format!("{entry}: {value},")
        }
        Member::Function(f) => {
            let own = class
                .map(|c| &c.functions)
                .or_else(|| datatype.map(|d| &d.functions));
            let target = own.and_then(|fs| find_imp_function(cp, fs, &f.name));
            let name = g.ctx.fn_name(target.unwrap_or(f).id);
            let call = call(&name, Some(Signature::of_function(f)));
            format!("{}: {call},", g.ctx.fn_name(f.id))
        }
        Member::Method(m) => {
            let own = class
                .map(|c| &c.methods)
                .or_else(|| datatype.map(|d| &d.methods));
            let target = own.and_then(|ms| find_imp_method(cp, ms, &m.name));
            let name = g.ctx.method_name(target.unwrap_or(m).id);
            let call = call(&name, Some(Signature::of_method(m)));
            format!("{}: {call},", g.ctx.method_name(m.id))
        }
    }
}

/// The call through the table, for a member that `owner` declares. It follows the direct tests.
///
/// # Errors
/// Returns an error if a type cannot be written in Rust.
fn emit_table_call(
    g: &mut RustGen<'_>,
    owner: &TraitHir,
    entry: &str,
    signature: Option<&Signature<'_>>,
) -> Result<(), String> {
    let table = table_ty(g, owner);
    let prev = std::mem::replace(&mut g.erases_type_params, true);
    let conversions = signature.map_or(Ok((String::new(), None)), |s| convert_call(g, s));
    g.erases_type_params = prev;
    let (args, result) = conversions?;
    let call = format!("(_t.{entry})(&self.0{args})");
    let result = result.map_or_else(
        || format!("return {call};"),
        |result| format!("let _r = {call}; return {result};"),
    );
    g.ctx.line(&format!(
        "if let std::option::Option::Some(_t) = self.0.table::<{table}>({}) {{ {result} }}",
        owner.id.0
    ));
    Ok(())
}

/// The arguments of a call through a table, and the conversion of its result `_r` if it needs one.
fn convert_call(
    g: &mut RustGen<'_>,
    signature: &Signature<'_>,
) -> Result<(String, Option<String>), String> {
    let mut args = String::new();
    for tp in signature.defaults() {
        let ty = type_param_ty(tp);
        let default = format!("_td_{}.clone()", tp.id);
        let arg = convert_erased(g, &default, &ty, &signature.erased(&ty))?;
        let _ = write!(args, ", {arg}");
    }
    for p in &signature.params {
        let name = format!("{}.clone()", sanitize_ident(&p.name, RUST_RESERVED));
        let arg = convert_erased(g, &name, &p.ty, &signature.erased(&p.ty))?;
        let _ = write!(args, ", {arg}");
    }
    if signature.type_params.is_empty() {
        return Ok((args, None));
    }
    let result = match signature.rets.as_slice() {
        [] => None,
        [one] => Some(convert_erased(g, "_r", &signature.erased(one), one)?),
        many => {
            let mut parts = Vec::with_capacity(many.len());
            for (i, ty) in many.iter().enumerate() {
                parts.push(convert_erased(
                    g,
                    &format!("_r.{i}"),
                    &signature.erased(ty),
                    ty,
                )?);
            }
            Some(format!("({})", parts.join(", ")))
        }
    };
    Ok((args, result))
}

pub fn emit_const_table_call(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    name: &str,
) -> Result<(), String> {
    if has_unnamed_implementor(g.ctx.cp, tr) {
        emit_table_call(g, owner, &const_entry(name), None)?;
    }
    Ok(())
}

pub fn emit_function_table_call(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    f: &FunctionHir,
) -> Result<(), String> {
    if has_function_entry(g, f) && has_unnamed_implementor(g.ctx.cp, tr) {
        let entry = g.ctx.fn_name(f.id);
        emit_table_call(g, owner, &entry, Some(&Signature::of_function(f)))?;
    }
    Ok(())
}

pub fn emit_method_table_call(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    m: &MethodHir,
) -> Result<(), String> {
    if has_method_entry(g, m) && has_unnamed_implementor(g.ctx.cp, tr) {
        let entry = g.ctx.method_name(m.id);
        emit_table_call(g, owner, &entry, Some(&Signature::of_method(m)))?;
    }
    Ok(())
}
