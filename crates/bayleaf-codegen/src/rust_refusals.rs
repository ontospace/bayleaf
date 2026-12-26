//! The conversions, type tests and types that Dafny's Rust backend does not support.

use std::collections::HashMap;

use bayleaf_core::Span;
use bayleaf_resolve::expr_resolve::is_assignable_subtype;
use bayleaf_resolve::hir::{NewtypeHir, TypedExpr, TypedWitness};
use bayleaf_resolve::types::Ty;
use bayleaf_syntax::TypeVariance;

use crate::Target;
use crate::common::CodegenCtx;
use crate::compile_errors::{Pass, type_name_error};
use crate::dast::{CompiledProgram, subst_ty_params};
use crate::native_ints::{native_type, strip_subsets};
use crate::target_limits::{MAX_RUST_BV_WIDTH, feature_error, origin_of, unsupported};

/// The largest number of dimensions of an array.
const MAX_DIMS: usize = 16;

const NO_FORALL: &str = "`forall` statements that cannot be sequentialized";

impl CodegenCtx<'_> {
    /// Refuses a construct that has no location in Dafny's message.
    pub fn refuse_operation(&self, pass: Pass, operation: &str) {
        self.refuse(pass, self.at.get(), unsupported(self.cp, None, operation));
    }

    /// Refuses the construct at `at`.
    pub fn refuse_operation_at(&self, at: Span, operation: &str) {
        self.refuse(Pass::First, at, unsupported(self.cp, Some(at), operation));
    }

    pub fn refuse_feature_at(&self, at: Span, name: &str) {
        self.refuse(
            Pass::First,
            at,
            feature_error(self.cp, Target::Rs, Some(at), name),
        );
    }

    /// Refuses a feature that has no location in Dafny's message.
    pub fn refuse_feature(&self, name: &str) {
        let message = feature_error(self.cp, Target::Rs, None, name);
        self.refuse(Pass::First, self.at.get(), message);
    }

    pub fn refuse_forall(&self, at: Span) {
        self.refuse(
            Pass::First,
            at,
            feature_error(self.cp, Target::Rs, None, NO_FORALL),
        );
    }

    /// Refuses a type that Rust does not have. Only the first one in a declaration counts, because
    /// the code generator can ask for the same type again from another place.
    pub fn check_rust_type(&self, ty: &Ty) {
        let (name, class) = match ty {
            Ty::BitVec(width) if *width > MAX_RUST_BV_WIDTH => {
                (format!("bv{width}"), "BitvectorType")
            }
            Ty::Ordinal => ("ORDINAL".to_owned(), "BigOrdinalType"),
            _ => return,
        };
        if self.type_refused.replace(true) {
            return;
        }
        let at = self.at.get();
        self.refuse(Pass::First, at, type_name_error(self.cp, at, &name, class));
    }

    /// Refuses an array that has too many dimensions.
    pub fn check_new_array(&self, dims: usize) {
        if dims > MAX_DIMS {
            let operation = "Unsupported: Creation of arrays of more than 16 dimensions";
            self.refuse_operation(Pass::Second, operation);
        }
    }

    pub fn check_array_length(&self, dims: usize) {
        if dims > MAX_DIMS {
            let operation = "Array length of something not an array but <i>Array of dimensions greater than 16</i>";
            self.refuse_operation(Pass::Second, operation);
        }
    }

    pub fn check_array_assignment(&self, dims: usize, at: Span) {
        if dims > MAX_DIMS {
            // Dafny gives no hint here.
            let name = "Arrays with more than 16 dimensions";
            let message = feature_error(self.cp, Target::Cs, Some(at), name);
            self.refuse(Pass::First, at, message);
        }
    }

    /// Checks the type test `source is target`.
    pub fn check_type_test(&self, source: &TypedExpr, target: &Ty) {
        let cp = self.cp;
        let from = subst_ty_params(&source.ty, &self.tp_subst);
        let to = subst_ty_params(target, &self.tp_subst);
        if is_general_trait(cp, &from) {
            if matches!(kind(cp, &to), Kind::Reference) {
                let operation = "Source and/or target types of type test is/are not Object, Ptr, General trait or Datatype";
                self.refuse_operation(Pass::Second, operation);
            }
            return;
        }
        let (from_u, to_u) = (cp.unwrap_ty(&from), cp.unwrap_ty(&to));
        let needs_integer = matches!(from_u, Ty::Real) && !matches!(to_u, Ty::Real);
        let needs_char = matches!(to_u, Ty::Char) && !matches!(from_u, Ty::Char);
        let needs_range = match (to_u, native_type(cp, &to)) {
            (Ty::BitVec(to_width), _) => match strip_subsets(&from) {
                Ty::BitVec(from_width) => to_width < from_width,
                _ => true,
            },
            _ => false,
        } || native_type(cp, &to)
            .is_some_and(|native| native_type(cp, &from) != Some(native));
        if needs_integer || needs_char || needs_range {
            self.refuse_feature_at(origin_of(cp, source), "Type test expressions (`x is T`)");
        }
    }

    /// Checks the conversion `source as target`.
    pub fn check_cast(&self, from: &Ty, to: &Ty) {
        const NO_CONVERSION: &str = "No conversion available from";
        let cp = self.cp;
        let from = subst_ty_params(from, &self.tp_subst);
        let to = subst_ty_params(to, &self.tp_subst);
        // Dafny goes through the base types.
        let (from_name, to_name) = (
            type_name(cp, cp.unwrap_ty(&from)),
            type_name(cp, cp.unwrap_ty(&to)),
        );
        let operation = match (kind(cp, &from), kind(cp, &to)) {
            (Kind::Real, Kind::Native(to)) => {
                format!("{NO_CONVERSION} ::dafny_runtime::BigRational to {to}")
            }
            (Kind::Native(from), Kind::Real) => {
                format!("{NO_CONVERSION} {from} to ::dafny_runtime::BigRational")
            }
            (Kind::Real, Kind::Char) | (Kind::Char, Kind::Real) => {
                format!("<i>Coercion from {from_name} to {to_name}</i> not yet implemented")
            }
            (_, Kind::Reference) if is_general_trait(cp, &from) => {
                format!("<i>Coercion from {from_name} to {to_name}</i> not yet implemented")
            }
            _ => return,
        };
        self.refuse_operation(Pass::Second, &operation);
    }

    /// Checks a search through the elements of a collection for a variable of the type `variable`.
    pub fn check_elements(&self, at: Span, element: &Ty, variable: &Ty) {
        let cp = self.cp;
        let (element, variable) = (cp.unwrap_ty(element), cp.unwrap_ty(variable));
        let may_be_null = |ty: &Ty| {
            matches!(
                ty,
                Ty::Class { nullable: true, .. }
                    | Ty::Trait { nullable: true, .. }
                    | Ty::Array { nullable: true, .. }
                    | Ty::Object { nullable: true }
            )
        };
        let needs_test = matches!(kind(cp, variable), Kind::Reference)
            && !matches!(variable, Ty::Object { .. })
            && (may_be_null(element) && !may_be_null(variable)
                || !is_assignable_subtype(cp.program, element, variable));
        if needs_test {
            self.refuse_operation_at(at, "<i>TypeName</i>");
        }
    }

    /// Checks the conversions between a newtype and the subset type that it is based on.
    pub fn check_newtype_base(&self, nt: &NewtypeHir, is_constraint_compiled: bool) {
        let cp = self.cp;
        let base = &nt.base;
        if !matches!(base, Ty::Nat | Ty::Subset { .. }) {
            return;
        }
        let ty = Ty::Newtype {
            id: nt.id,
            name: nt.name.clone(),
            base: Box::new(base.clone()),
        };
        let base_name = match base {
            Ty::Subset { id, name, .. } => {
                let module = (cp.subsets.get(id)).map_or(&[][..], |s| &s.module_path);
                format!("crate::{}::{name}", module_name(module))
            }
            _ => "::dafny_runtime::_System::nat".to_owned(),
        };
        let has_witness = matches!(&nt.witness, TypedWitness::Expr(e) if !is_ghost_witness(cp, e));
        let operation = match (native_type(cp, &ty), native_type(cp, base)) {
            _ if !has_witness && !is_constraint_compiled => return,
            (Some(native), Some(_)) if has_witness => {
                format!("No conversion available from {native} to {base_name}")
            }
            (Some(native), Some(_)) if nt.constraint.is_some() => {
                format!("No conversion available from {base_name} to {native}")
            }
            (Some(_), _) => return,
            (None, _) => {
                let root = type_name(cp, cp.unwrap_ty(base));
                let (from, to) = if has_witness {
                    (root, base_name)
                } else {
                    (base_name, root)
                };
                format!("<i>Coercion from {from} to {to}</i> not yet implemented")
            }
        };
        self.refuse_operation(Pass::Second, &operation);
    }

    /// Checks the implicit conversion of a value to a supertype.
    pub fn check_coercion(&self, from: &Ty, to: &Ty) {
        let cp = self.cp;
        let is_in_collection = matches!(
            cp.unwrap_ty(from),
            Ty::Set(_) | Ty::Seq(_) | Ty::MultiSet(_) | Ty::Map(..)
        );
        let Some((from, to)) = failed_upcast(cp, from, to, &HashMap::new()) else {
            return;
        };
        // For other types, the code generator also asks for conversions that Dafny does not do.
        let peel = |ty: &Ty| match ty {
            Ty::Arrow { .. } => Some(function_name(cp, ty)),
            Ty::Tuple(_) => Some(type_name(cp, ty)),
            // With the old type system, a set of a trait can become a set of a class.
            Ty::Trait { .. } | Ty::Class { .. } if is_in_collection => Some(type_name(cp, ty)),
            _ => None,
        };
        if let (Some(from), Some(to)) = (peel(cp.unwrap_ty(&from)), peel(cp.unwrap_ty(&to))) {
            let operation = format!("<i>Coercion from {from} to {to}</i> not yet implemented");
            self.refuse_operation(Pass::Second, &operation);
        }
    }

    /// Dafny makes a conversion function for each datatype with a covariant type parameter.
    pub fn check_datatype_conversion(&self, dt: &bayleaf_resolve::hir::DatatypeHir) {
        let cp = self.cp;
        let covariant = (dt.type_params.iter()).filter(|tp| {
            let variance = cp.program.type_param_variances.get(&tp.id);
            variance == Some(&TypeVariance::Covariant)
        });
        let wider: HashMap<u32, Ty> = covariant
            .map(|tp| {
                let name = format!("{}'", tp.name);
                (
                    tp.id,
                    Ty::TypeParam {
                        id: u32::MAX - tp.id,
                        name,
                    },
                )
            })
            .collect();
        if wider.is_empty() {
            return;
        }
        for ctor in dt.ctors.iter().filter(|c| !c.is_ghost) {
            let fields = ctor.params.iter().filter(|f| !f.is_ghost);
            for (i, field) in fields.enumerate() {
                let to = subst_ty_params(&field.ty, &wider);
                if failed_upcast(cp, &field.ty, &to, &wider).is_some() {
                    let name = &dt.name;
                    let operation = format!(
                        "Could not generate coercion function for contructor {i} of {name}"
                    );
                    self.refuse_operation(Pass::SecondOverride, &operation);
                }
            }
        }
    }
}

/// What a type is for the conversions of Dafny's Rust backend.
enum Kind {
    Real,
    Char,
    /// A bit vector or a newtype with the name of the native integer type in Rust.
    Native(&'static str),
    /// A class, an array or a trait that extends `object`.
    Reference,
    Other,
}

fn kind(cp: &CompiledProgram<'_>, ty: &Ty) -> Kind {
    if let Some(native) = native_type(cp, ty) {
        return Kind::Native(native);
    }
    match cp.unwrap_ty(ty) {
        Ty::Real => Kind::Real,
        Ty::Fp32 => Kind::Native("f32"),
        Ty::Fp64 => Kind::Native("f64"),
        Ty::Char => Kind::Char,
        Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => Kind::Reference,
        Ty::Trait { .. } if !is_general_trait(cp, ty) => Kind::Reference,
        _ => Kind::Other,
    }
}

/// Whether a type is a trait that does not extend `object`.
fn is_general_trait(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(cp.unwrap_ty(ty), Ty::Trait { id, .. } if !cp.datatype_rules.is_reference_trait(*id))
}

/// The pair of types for which Dafny has no conversion, if a value of type `from` needs it to become
/// a value of type `to`. The type parameters in `wider` have a conversion.
fn failed_upcast(
    cp: &CompiledProgram<'_>,
    from: &Ty,
    to: &Ty,
    wider: &HashMap<u32, Ty>,
) -> Option<(Ty, Ty)> {
    let (from, to) = (cp.unwrap_ty(from), cp.unwrap_ty(to));
    if type_name(cp, from) == type_name(cp, to) {
        return None;
    }
    let all = |from: &[Ty], to: &[Ty]| {
        let mut pairs = from.iter().zip(to);
        pairs.find_map(|(from, to)| failed_upcast(cp, from, to, wider))
    };
    match (from, to) {
        (Ty::TypeParam { id, .. }, to) if wider.get(id) == Some(to) => None,
        (_, Ty::Trait { .. } | Ty::Object { .. }) => None,
        (Ty::Datatype { id, args, .. }, Ty::Datatype { id: to_id, args: to, .. }) if id == to_id => {
            let params = cp.datatypes.get(id).map_or(&[][..], |dt| &dt.type_params);
            let varies = |i: usize| {
                let variance = params.get(i).and_then(|tp| cp.program.type_param_variances.get(&tp.id));
                variance == Some(&TypeVariance::Covariant)
            };
            let mut pairs = args.iter().zip(to).enumerate().filter(|(i, _)| varies(*i));
            pairs.find_map(|(_, (from, to))| failed_upcast(cp, from, to, wider))
        }
        (Ty::Seq(from), Ty::Seq(to))
        | (Ty::Set(from), Ty::Set(to))
        | (Ty::ISet(from), Ty::ISet(to))
        | (Ty::MultiSet(from), Ty::MultiSet(to))
        // Dafny converts the values of a map only.
        | (Ty::Map(_, from), Ty::Map(_, to))
        | (Ty::IMap(_, from), Ty::IMap(_, to)) => all(std::slice::from_ref(from), std::slice::from_ref(to)),
        (Ty::Arrow { params, ret, .. }, Ty::Arrow { params: to_params, ret: to_ret, .. })
            if params.len() == 1
                && to_params.len() == 1
                && params.iter().map(|p| type_name(cp, p)).eq(to_params.iter().map(|p| type_name(cp, p))) =>
        {
            failed_upcast(cp, ret, to_ret, wider)
        }
        _ => Some((from.clone(), to.clone())),
    }
}

/// Whether the source has `ghost witness` before the expression.
pub fn is_ghost_witness(cp: &CompiledProgram<'_>, witness: &TypedExpr) -> bool {
    let start = usize::try_from(witness.span.start).unwrap_or(0);
    (cp.sources.and_then(|s| s.map.get(witness.span.file)))
        .and_then(|file| file.text.get(..start))
        .and_then(|text| text.trim_end().strip_suffix("witness"))
        .is_some_and(|text| text.trim_end().ends_with("ghost"))
}

fn module_name(path: &[String]) -> String {
    if path.is_empty() {
        "_module".to_owned()
    } else {
        path.join("::")
    }
}

/// The name of a type in the messages of Dafny's Rust backend.
fn type_name(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    let list = |types: &[Ty]| {
        let names: Vec<String> = types.iter().map(|t| type_name(cp, t)).collect();
        names.join(", ")
    };
    let runtime = |name: &str, args: &[&Ty]| {
        let args: Vec<String> = args.iter().map(|t| type_name(cp, t)).collect();
        if args.is_empty() {
            format!("::dafny_runtime::{name}")
        } else {
            format!("::dafny_runtime::{name}<{}>", args.join(", "))
        }
    };
    let declared = |module: &[String], name: &str, args: &[Ty]| {
        let module = module_name(module);
        let args = if args.is_empty() {
            String::new()
        } else {
            format!("<{}>", list(args))
        };
        format!("crate::{module}::{name}{args}")
    };
    match strip_subsets(ty) {
        Ty::Newtype { id, base, .. } => cp.newtypes.get(id).map_or_else(
            || type_name(cp, base),
            |nt| declared(&nt.module_path, &nt.name, &[]),
        ),
        ty => match cp.unwrap_ty(ty) {
            Ty::Bool => "bool".to_owned(),
            Ty::Int | Ty::Nat => runtime("DafnyInt", &[]),
            Ty::Real => runtime("BigRational", &[]),
            Ty::Fp32 => "f32".to_owned(),
            Ty::Fp64 => "f64".to_owned(),
            Ty::Char if cp.unicode_char => runtime("DafnyChar", &[]),
            Ty::Char => runtime("DafnyCharUTF16", &[]),
            ty @ Ty::BitVec(_) => native_type(cp, ty).unwrap_or("u8").to_owned(),
            Ty::Seq(t) => runtime("Sequence", &[t]),
            Ty::Set(t) | Ty::ISet(t) => runtime("Set", &[t]),
            Ty::MultiSet(t) => runtime("Multiset", &[t]),
            Ty::Map(k, v) | Ty::IMap(k, v) => runtime("Map", &[k, v]),
            Ty::Tuple(items) => {
                let compiled: Vec<Ty> = (items.iter())
                    .filter(|t| !matches!(t, Ty::Ghost(_)))
                    .cloned()
                    .collect();
                format!("({})", list(&compiled))
            }
            ty @ Ty::Arrow { .. } => format!("::std::rc::Rc<{}>", function_name(cp, ty)),
            Ty::Datatype { id, name, args } => {
                let module = cp.datatypes.get(id).map_or(&[][..], |d| &d.module_path);
                format!("::std::rc::Rc<{}>", declared(module, name, args))
            }
            Ty::Class { id, name, args, .. } => {
                let module = cp.classes.get(id).map_or(&[][..], |c| &c.module_path);
                format!("::dafny_runtime::Object<{}>", declared(module, name, args))
            }
            ty @ Ty::Trait { id, name, args, .. } => {
                let module = cp.traits.get(id).map_or(&[][..], |t| &t.module_path);
                let name = declared(module, name, args);
                if is_general_trait(cp, ty) {
                    format!("::std::boxed::Box<dyn {name}>")
                } else {
                    format!("::dafny_runtime::Object<dyn {name}>")
                }
            }
            Ty::Array { dims: 1, elem, .. } => {
                format!("::dafny_runtime::Object<[{}]>", type_name(cp, elem))
            }
            Ty::Array { dims, elem, .. } => {
                let elem = type_name(cp, elem);
                format!("::dafny_runtime::Object<::dafny_runtime::Array{dims}<{elem}>>")
            }
            Ty::Object { .. } => "::dafny_runtime::Object<dyn ::std::any::Any>".to_owned(),
            Ty::TypeParam { name, .. } => format!("_{name}"),
            other => other.to_string(),
        },
    }
}

/// The name of a function type without the pointer to it.
fn function_name(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    let Ty::Arrow { params, ret, .. } = ty else {
        return type_name(cp, ty);
    };
    let params: Vec<String> = params
        .iter()
        .map(|p| format!("&{}", type_name(cp, p)))
        .collect();
    let ret = type_name(cp, ret);
    format!("dyn ::std::ops::Fn({}) -> {ret}", params.join(", "))
}
