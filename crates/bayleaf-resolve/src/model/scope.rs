use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use bayleaf_core::{Diagnostic, FastHashMap, FastHashSet, FileId, Span};
use bayleaf_syntax::{BinOp, ExportDecl, UnOp};

use crate::model::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, NewtypeHir, OpaqueTypeHir,
    ResolvedProgram, SubsetTypeHir, TraitHir, TypeParamHir,
};
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::unify::TypeUnifier;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeDef {
    Datatype(DefId),
    Subset(DefId),
    Opaque(DefId),
    Synonym {
        id: DefId,
        params: Vec<crate::model::hir::TypeParamHir>,
        rhs: Ty,
    },
    Newtype {
        id: DefId,
        name: String,
        base: Ty,
    },
    Class {
        id: DefId,
        name: String,
    },
    Trait {
        id: DefId,
        name: String,
    },
}

#[derive(Debug, Clone)]
pub enum ValueDef {
    Const(DefId),
    Function(DefId),
    Method(DefId),
    Field {
        owner: DefId,
        ty: Ty,
        is_mutable: bool,
        is_ghost: bool,
    },
    DatatypeCtor {
        datatype: DefId,
        ctor_idx: usize,
        ambiguous: bool,
    },
    Overloaded(Vec<Self>),
    Module(usize),
}

impl ValueDef {
    fn meanings(&self) -> &[Self] {
        match self {
            Self::Overloaded(all) => all,
            one => std::slice::from_ref(one),
        }
    }
}

fn distinct_constructors<'a>(values: impl Iterator<Item = &'a ValueDef>) -> Vec<ValueDef> {
    let mut seen = HashSet::new();
    values
        .filter(|value| {
            matches!(value, ValueDef::DatatypeCtor { datatype, ctor_idx, .. }
                if seen.insert((*datatype, *ctor_idx)))
        })
        .cloned()
        .collect()
}

impl ModuleScope {
    pub fn insert_value(&mut self, name: String, def: ValueDef) {
        let def = match self.values.remove(&name) {
            None => def,
            Some(ValueDef::Overloaded(mut list)) => {
                list.push(def);
                ValueDef::Overloaded(list)
            }
            Some(existing) => ValueDef::Overloaded(vec![existing, def]),
        };
        self.values.insert(name, def);
    }
}

#[derive(Debug, Clone, Default)]
pub struct ModuleScope {
    pub path: Vec<String>,
    pub parent: Option<usize>,
    pub is_abstract: bool,
    pub is_replaceable: bool,
    pub is_export_view: bool,
    pub export_source_mod: Option<usize>,
    pub refined_module: Option<usize>,
    pub default_export_view: Option<usize>,
    pub compile_name: Option<String>,
    pub types: HashMap<String, TypeDef>,
    pub values: HashMap<String, ValueDef>,
    /// Also newtypes.
    pub declared_datatypes: HashSet<DefId>,
    pub revealed_datatypes: HashSet<DefId>,
    pub revealed_traits: HashSet<DefId>,
    pub submodules: HashMap<String, usize>,
    /// The names in `submodules` that come from the refined module. An import cannot start with them.
    pub inherited_submodules: HashSet<String>,
    pub opened_imports: Vec<usize>,
    pub alias_imports: HashMap<String, usize>,
    pub exports: Vec<ExportDecl>,
    pub cached_export_views: HashMap<Vec<String>, usize>,
    pub opaque_subst: Vec<(DefId, Ty)>,
    pub param_opaque_subst: Vec<(DefId, Vec<u32>, Ty)>,
}

#[derive(Debug, Clone)]
pub struct LocalBinding {
    pub id: LocalId,
    pub ty: Ty,
    pub is_ghost: bool,
    pub is_mutable: bool,
}

#[derive(Debug, Clone)]
pub struct DeferredMemberCheck {
    pub rec_ty: Ty,
    pub member: String,
    pub result_ty: Ty,
    pub is_call: bool,
    pub span: Span,
}

/// The const that a deferred member read names, once its receiver type is known.
#[derive(Debug, Clone)]
pub struct LateConst {
    pub rec_ty: Ty,
    pub name: String,
    pub id: DefId,
    pub is_static: bool,
    pub owner_args: Vec<Ty>,
}

pub type SynonymAstEntry = (
    Vec<crate::model::hir::TypeParamHir>,
    HashMap<String, u32>,
    bayleaf_syntax::TypeExpr,
);

/// The types in `e as target` or `e is target`.
#[derive(Debug, Clone)]
pub struct CastTypes {
    pub operand: Ty,
    pub target: Ty,
    pub is_test: bool,
}

/// Where a pattern is in the pattern of its `case`.
#[derive(Clone, Copy, Default)]
pub struct PatternPlace {
    /// Whether it is inside another pattern.
    pub is_part: bool,
    /// Whether it is inside a disjunctive pattern.
    pub is_alternative: bool,
}

/// A type as it is written. The resolved type does not have the synonyms and their arguments.
#[derive(Debug, Clone)]
pub struct WrittenType {
    pub span: Span,
    pub name_span: Span,
    pub name: String,
    /// The declaration of the type, if it is not a built-in type.
    pub def: Option<DefId>,
    /// The arguments with their positions. An omitted argument has a dummy position.
    pub args: Vec<(Span, Ty)>,
    pub ty: Ty,
}

/// A value without the expected type, which was reported in general terms.
#[derive(Debug, Clone)]
pub struct Mismatch {
    /// The index in the list of diagnostics.
    pub diagnostic: usize,
    pub span: Span,
    pub got: Ty,
    pub want: Ty,
    pub is_literal: bool,
}

/// Type requirements that must wait for constraints from the enclosing expression
/// and later uses of inferred variables. Keep these in resolution order.
#[derive(Debug)]
pub enum OperandCheck {
    Binary {
        op: BinOp,
        left: Ty,
        right: Ty,
        /// A type of an operand is not final.
        is_open: bool,
        span: Span,
    },
    Unary {
        op: UnOp,
        operand: Ty,
        /// The legacy resolver defaults the operand itself only after
        /// confirming the types of operators with inferred results.
        defaulted_number: bool,
        span: Span,
    },
    Arithmetic {
        op: BinOp,
        result: Ty,
        span: Span,
    },
    Subtraction {
        left: Ty,
        right: Ty,
        operator: Span,
        argument: Span,
    },
    Literal {
        kind: String,
        target: Ty,
        span: Span,
    },
}

/// The attributes of a quantifier that change the search for its triggers.
#[derive(Debug, Clone, Copy, Default)]
#[allow(clippy::struct_excessive_bools)]
pub struct TriggerAttrs {
    /// Dafny looks for no trigger: there is one, or `{:autotriggers false}`.
    pub(crate) has_own: bool,
    pub(crate) allows_loops: bool,
    pub(crate) no_rewrite: bool,
    pub(crate) no_warning: bool,
    pub(crate) no_split: bool,
}

impl TriggerAttrs {
    #[must_use]
    pub fn new(attrs: &[bayleaf_syntax::Attribute]) -> Self {
        let has = |name: &str| attrs.iter().any(|attr| attr.name == name);
        let is_off = |name: &str| {
            attrs.iter().any(|attr| {
                attr.name == name
                    && matches!(
                        attr.args.as_slice(),
                        [bayleaf_syntax::Expr::BoolLit(false, _)]
                    )
            })
        };
        Self {
            has_own: has("trigger") || is_off("autotriggers"),
            allows_loops: has("matchingloop"),
            no_rewrite: is_off("matchinglooprewrite"),
            no_warning: has("nowarn") || has("auto_generated"),
            no_split: is_off("split"),
        }
    }
}

/// In refreshed inference a strict comparison first waits for the rank
/// constraint. Operand confirmations run after common-supertype inference.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum OrderingPhase {
    /// Each partial pass of legacy inference solves subtype constraints
    /// before it checks equality of the operand types.
    Legacy {
        pass: usize,
        equatable: bool,
    },
    /// A numeric argument constrained by the destination of its operator.
    LegacyArgument,
    Guarded,
    /// Result constraints unlocked by guarded operand constraints.
    GuardedResult,
    Confirmation,
    GuardedConfirmation,
    /// Equality of numeric expressions whose types default only after
    /// matching the operands of an inner arithmetic operation.
    DefaultedEquality,
    /// A literal that still had only its numeric family when inference ended.
    DefaultedNumber,
}

/// Shared resolution state across all compilation units.
#[allow(clippy::struct_excessive_bools)]
pub struct ResolverCtx {
    pub modules: Vec<ModuleScope>,
    pub unifier: TypeUnifier,
    pub program: ResolvedProgram,
    pub diagnostics: Vec<Diagnostic>,
    pub(crate) ordering_phases: HashMap<(Span, String), (OrderingPhase, usize)>,
    legacy_pass: Option<usize>,
    pub warnings: Vec<Diagnostic>,
    pub deferred_members: Vec<DeferredMemberCheck>,
    /// Consts whose reads were resolved before the receiver type was known.
    pub late_consts: Vec<LateConst>,
    /// Expressions whose type was read while it still depended on an inferred type: the position,
    /// the type at that time, and the type with its inferred parts. A later use can widen the
    /// inferred part, for example from `nat` to `int`.
    pub provisional_types: Vec<(Span, Ty, Ty)>,
    /// The local variables without a declared type.
    pub inferred_locals: HashSet<LocalId>,
    /// The bound variables of statements, such as `y` in `y :| y in s`, that have no declared type
    /// and no use that needs a subset type, with their names. A value of such a variable has the
    /// base type.
    pub open_vars: HashMap<LocalId, Span>,
    /// Empty collection displays with unresolved non-numeric arguments
    /// before finalization, excluding parameters of the enclosing signature.
    pub(crate) open_displays: HashSet<Span>,
    /// Parameters rejected before finalization defaults unresolved types to int.
    pub(crate) open_lambda_parameters: HashSet<LocalId>,
    /// The open variables whose base type went into the type of another variable.
    pub used_open_vars: RefCell<HashSet<LocalId>>,
    /// See `ResolvedProgram::has_reading_functions`.
    pub has_reading_functions: std::cell::Cell<bool>,
    /// The variables of `var` expressions whose value has an inferred type. See `inferred_type`.
    pub kept_vars: HashSet<LocalId>,
    /// The element type of an array in a local variable, if the initial values give another type
    /// than that of the array.
    pub array_elements: HashMap<LocalId, Ty>,
    /// The calls and arrays with written type arguments, such as `F<nat>(1)`.
    pub explicit_type_args: HashSet<Span>,
    /// The `new` expressions with type arguments for the class.
    pub typed_objects: HashSet<Span>,
    pub deferred_in_bounds: Vec<(Ty, Ty, Span)>,
    /// Requirements on operands once their types are known.
    pub deferred_operands: Vec<OperandCheck>,
    pub mismatches: Vec<Mismatch>,
    /// The position of `:=`, by the position of the statement.
    pub assign_ops: HashMap<Span, Span>,
    pub export_fn_sigs: HashMap<(usize, DefId), (Vec<Ty>, Ty)>,
    pub export_method_sigs: HashMap<(usize, DefId), (Vec<Ty>, Vec<Ty>)>,
    pub export_const_tys: HashMap<(usize, DefId), Ty>,
    pub synonym_tps: HashMap<DefId, Vec<crate::model::hir::TypeParamHir>>,
    pub synonym_ast: HashMap<DefId, SynonymAstEntry>,
    pub datatype_owner_mod: HashMap<DefId, usize>,
    pub type_system_refresh: bool,
    pub general_traits: bayleaf_core::GeneralTraits,
    pub general_newtypes: bool,
    pub referrers: bool,
    pub allow_axioms: bool,
    pub allow_external_contracts: bool,
    pub warn_shadowing: bool,
    /// The warnings about the clauses of members without a body, with the places of the members.
    pub clause_warnings: Vec<(Span, Diagnostic)>,
    /// The `new` expressions without a call of a constructor: the assignment and the class.
    pub direct_allocations: Vec<(Span, DefId)>,
    /// The warnings about `{:induction}`.
    pub induction_warnings: Vec<Diagnostic>,
    /// The place of the pattern that is resolved now.
    pub pattern_place: PatternPlace,
    /// The errors that Dafny finds in all patterns of a `match` before it resolves the cases.
    pub pattern_errors: Vec<Diagnostic>,
    /// The statements of the form `assert!(..)`.
    pub negated_asserts: HashSet<Span>,
    /// The quantifiers of the form `exists x :: A ==> B`.
    pub exists_implications: HashSet<Span>,
    pub enforce_determinism: bool,
    /// With `--warn-missing-constructor-parentheses`, the patterns that need parentheses, as text.
    pub bare_patterns: Option<HashMap<Span, String>>,
    /// The attributes of quantifiers and comprehensions that change the search for triggers.
    pub trigger_attrs: HashMap<Span, TriggerAttrs>,
    pub included_files: HashSet<FileId>,
    pub library_files: FastHashSet<FileId>,
    /// All written types. A type that is resolved again is here again.
    pub written_types: Vec<WrittenType>,
    /// The byte offset of the start of each line.
    pub line_starts: HashMap<FileId, Vec<u32>>,
    pub report_unresolved_types: bool,
    /// The name of the declaration that has the type in resolution.
    pub typed_name: Span,
    /// The operand and the type of each `as` and `is`.
    pub casts: Vec<CastTypes>,
    /// Tests of variables that got the type `real` from their first value. In the old resolver of
    /// Dafny the test can give such a variable another type, so the test is not an error.
    pub inferred_real_tests: HashSet<Span>,
    /// The method and the position of each call: the parenthesis, or the name after `new`.
    pub call_positions: Vec<(DefId, Span)>,
    /// The names `T?` of traits, each with the error for a trait that is not a reference type.
    pub nullable_traits: Vec<(DefId, Span, String)>,
    /// Modules skipped because a nested or imported module failed resolution.
    pub skipped_modules: HashSet<usize>,
    /// Errors that do not stop the later stages of Dafny.
    pub late_error_spans: HashSet<Span>,
    /// The locals with a type in the text.
    pub typed_locals: HashSet<LocalId>,
    /// How many of `diagnostics` come from declarations. The others come from bodies.
    pub declaration_error_count: usize,
    pub assume_such_that_spans: HashSet<Span>,
    /// The token at which Dafny reports a call, for the span of each call statement and `new`.
    pub call_tokens: HashMap<Span, Span>,
    /// Receiver token by call parenthesis. Method resolution folds explicit
    /// and implicit `this` into the receiver-less form of calls.
    pub this_method_receivers: HashMap<Span, Span>,
    /// The token of the member name in a field read, destructor, or datatype constructor call,
    /// including uses that do not end with this name (such as `d.F<int>`).
    pub member_tokens: HashMap<Span, Span>,
    /// The `:- E;` of each expression `:- E; e`.
    pub let_or_fail_spans: HashSet<Span>,
    /// The `new;` that ends the first phase of each constructor.
    pub new_phase_spans: HashSet<Span>,
    /// The token at which Dafny reports the assignment to each target, for the span of the
    /// statement: the `:=`, or the value when there are more targets.
    pub assign_tokens: HashMap<Span, Vec<Span>>,
    /// The token of the first `modifies` expression of each loop, for the span of the loop.
    pub loop_frame_tokens: HashMap<Span, Span>,
    pub bind_or_return_info: HashMap<Span, (Ty, bool)>,
    datatype_idx: FastHashMap<DefId, usize>,
    class_idx: FastHashMap<DefId, usize>,
    trait_idx: FastHashMap<DefId, usize>,
    newtype_idx: FastHashMap<DefId, usize>,
    subset_idx: FastHashMap<DefId, usize>,
    opaque_idx: FastHashMap<DefId, usize>,
    const_idx: FastHashMap<DefId, usize>,
    function_idx: FastHashMap<DefId, usize>,
    method_idx: FastHashMap<DefId, usize>,
    method_names: HashSet<String>,
    next_def_id: u32,
    next_local_id: u32,
    next_type_param_id: u32,
}

impl Default for ResolverCtx {
    fn default() -> Self {
        Self::new()
    }
}

impl ResolverCtx {
    #[must_use]
    pub fn new() -> Self {
        Self {
            modules: vec![ModuleScope::default()],
            unifier: TypeUnifier::new(),
            program: ResolvedProgram::default(),
            diagnostics: Vec::new(),
            ordering_phases: HashMap::new(),
            legacy_pass: None,
            warnings: Vec::new(),
            deferred_members: Vec::new(),
            late_consts: Vec::new(),
            provisional_types: Vec::new(),
            inferred_locals: HashSet::new(),
            open_vars: HashMap::new(),
            open_displays: HashSet::new(),
            open_lambda_parameters: HashSet::new(),
            used_open_vars: RefCell::new(HashSet::new()),
            has_reading_functions: std::cell::Cell::new(false),
            kept_vars: HashSet::new(),
            array_elements: HashMap::new(),
            explicit_type_args: HashSet::new(),
            typed_objects: HashSet::new(),
            deferred_in_bounds: Vec::new(),
            deferred_operands: Vec::new(),
            mismatches: Vec::new(),
            assign_ops: HashMap::new(),
            export_fn_sigs: HashMap::new(),
            export_method_sigs: HashMap::new(),
            export_const_tys: HashMap::new(),
            synonym_tps: HashMap::new(),
            synonym_ast: HashMap::new(),
            datatype_owner_mod: HashMap::new(),
            type_system_refresh: true,
            general_traits: bayleaf_core::GeneralTraits::Legacy,
            general_newtypes: true,
            referrers: false,
            allow_axioms: false,
            allow_external_contracts: false,
            warn_shadowing: false,
            clause_warnings: Vec::new(),
            direct_allocations: Vec::new(),
            induction_warnings: Vec::new(),
            pattern_place: PatternPlace::default(),
            pattern_errors: Vec::new(),
            negated_asserts: HashSet::new(),
            exists_implications: HashSet::new(),
            enforce_determinism: false,
            bare_patterns: None,
            trigger_attrs: HashMap::new(),
            included_files: HashSet::new(),
            library_files: FastHashSet::default(),
            written_types: Vec::new(),
            line_starts: HashMap::new(),
            report_unresolved_types: false,
            typed_name: Span::dummy(),
            casts: Vec::new(),
            inferred_real_tests: HashSet::new(),
            call_positions: Vec::new(),
            nullable_traits: Vec::new(),
            skipped_modules: HashSet::new(),
            late_error_spans: HashSet::new(),
            typed_locals: HashSet::new(),
            declaration_error_count: 0,
            assume_such_that_spans: HashSet::new(),
            call_tokens: HashMap::new(),
            this_method_receivers: HashMap::new(),
            member_tokens: HashMap::new(),
            let_or_fail_spans: HashSet::new(),
            new_phase_spans: HashSet::new(),
            loop_frame_tokens: HashMap::new(),
            assign_tokens: HashMap::new(),
            bind_or_return_info: HashMap::new(),
            datatype_idx: FastHashMap::default(),
            class_idx: FastHashMap::default(),
            trait_idx: FastHashMap::default(),
            newtype_idx: FastHashMap::default(),
            subset_idx: FastHashMap::default(),
            opaque_idx: FastHashMap::default(),
            const_idx: FastHashMap::default(),
            function_idx: FastHashMap::default(),
            method_idx: FastHashMap::default(),
            method_names: HashSet::new(),
            next_def_id: 0,
            next_local_id: 0,
            next_type_param_id: 0,
        }
    }

    #[must_use]
    pub const fn next_def_id(&self) -> u32 {
        self.next_def_id
    }

    pub(crate) const fn set_next_local_id(&mut self, id: u32) {
        self.next_local_id = id;
    }

    #[must_use]
    pub const fn next_local_id(&self) -> u32 {
        self.next_local_id
    }

    fn register_type_variance(&mut self, id: DefId, params: &[TypeParamHir]) {
        let variant_args = params.iter().enumerate().filter_map(|(index, param)| {
            let variance = self.program.type_param_variances.get(&param.id)?;
            (*variance != bayleaf_syntax::TypeVariance::Invariant).then_some((id, index))
        });
        self.unifier.variant_type_arguments.extend(variant_args);
    }

    pub fn push_datatype(&mut self, item: DatatypeHir) {
        self.register_type_variance(item.id, &item.type_params);
        let idx = self.program.datatypes.len();
        self.datatype_idx.insert(item.id, idx);
        self.program.datatypes.push(item);
    }

    pub fn push_class(&mut self, item: ClassHir) {
        let idx = self.program.classes.len();
        self.class_idx.insert(item.id, idx);
        self.program.classes.push(item);
    }

    pub fn push_trait(&mut self, item: TraitHir) {
        let idx = self.program.traits.len();
        self.trait_idx.insert(item.id, idx);
        self.program.traits.push(item);
    }

    pub fn push_newtype(&mut self, item: NewtypeHir) {
        let idx = self.program.newtypes.len();
        self.newtype_idx.insert(item.id, idx);
        self.program.newtypes.push(item);
    }

    pub fn push_subset(&mut self, item: SubsetTypeHir) {
        let idx = self.program.subsets.len();
        self.subset_idx.insert(item.id, idx);
        self.program.subsets.push(item);
    }

    pub fn push_opaque(&mut self, item: OpaqueTypeHir) {
        self.register_type_variance(item.id, &item.type_params);
        let idx = self.program.opaques.len();
        self.opaque_idx.insert(item.id, idx);
        self.program.opaques.push(item);
    }

    pub fn push_const(&mut self, item: ConstHir) {
        let idx = self.program.consts.len();
        self.const_idx.insert(item.id, idx);
        self.program.consts.push(item);
    }

    pub fn push_function(&mut self, item: FunctionHir) {
        let idx = self.program.functions.len();
        self.function_idx.insert(item.id, idx);
        self.program.functions.push(item);
    }

    pub fn push_method(&mut self, item: MethodHir) {
        let idx = self.program.methods.len();
        self.method_idx.insert(item.id, idx);
        self.method_names.insert(item.name.clone());
        self.program.methods.push(item);
    }

    pub fn alloc_def(&mut self) -> DefId {
        let id = DefId(self.next_def_id);
        self.next_def_id = self.next_def_id.saturating_add(1);
        id
    }

    pub fn alloc_local(&mut self) -> LocalId {
        let id = LocalId(self.next_local_id);
        self.next_local_id = self.next_local_id.saturating_add(1);
        id
    }

    pub fn alloc_type_param(&mut self) -> u32 {
        let id = self.next_type_param_id;
        self.next_type_param_id = self.next_type_param_id.saturating_add(1);
        id
    }

    /// The number of the line at the start of `span`.
    #[must_use]
    pub fn line(&self, span: Span) -> Option<usize> {
        let starts = self.line_starts.get(&span.file.source())?;
        Some(starts.partition_point(|start| *start <= span.start).max(1))
    }

    pub fn error(&mut self, span: Span, msg: impl Into<String>) {
        if let Some(pass) = self.legacy_pass {
            self.operand_error(
                span,
                msg.into(),
                OrderingPhase::Legacy {
                    pass,
                    equatable: false,
                },
            );
        } else {
            self.diagnostics.push(Diagnostic::error(span, msg));
        }
    }

    pub(crate) fn equatable_error(&mut self, span: Span, msg: String) {
        let pass = *self.legacy_pass.get_or_insert(0);
        self.operand_error(
            span,
            msg,
            OrderingPhase::Legacy {
                pass,
                equatable: true,
            },
        );
    }

    pub(crate) fn finish_partial_resolution(&mut self) {
        if let Some(pass) = &mut self.legacy_pass {
            *pass += 1;
        }
    }

    pub(crate) fn ordering_error(&mut self, span: Span, msg: String, phase: OrderingPhase) {
        if self.type_system_refresh {
            self.operand_error(span, msg, phase);
        } else {
            self.error(span, msg);
        }
    }

    pub(crate) fn operand_error(&mut self, span: Span, msg: String, phase: OrderingPhase) {
        // A confirmation known immediately precedes the next deferred check.
        // Keep that registration order even if a later use fixes an operand type.
        let index = if matches!(
            phase,
            OrderingPhase::Confirmation | OrderingPhase::DefaultedNumber
        ) {
            self.deferred_operands.len()
        } else {
            0
        };
        self.ordering_phases
            .insert((span, msg.clone()), (phase, index));
        self.diagnostics.push(Diagnostic::error(span, msg));
    }

    /// Reports an error that Dafny finds before it resolves the cases of a `match`.
    pub fn pattern_error(&mut self, span: Span, msg: impl Into<String>) {
        let error = Diagnostic::error(span, msg);
        self.pattern_errors.push(error.clone());
        self.diagnostics.push(error);
    }

    /// Dafny does not resolve the cases of a `match` with `found` errors in its patterns. So this
    /// drops the other errors after the first `start` errors. The type system refresh has one pass.
    pub fn keep_pattern_errors(&mut self, start: usize, found: Vec<Diagnostic>) {
        if !self.type_system_refresh && !found.is_empty() {
            self.drop_errors(start);
            self.diagnostics.extend(found);
        }
    }

    /// Dafny does not resolve the body of a case with an error in its pattern. So this drops the
    /// errors after the first `start` errors. The type system refresh resolves the body.
    pub fn drop_case_errors(&mut self, start: usize) {
        if !self.type_system_refresh {
            self.drop_errors(start);
        }
    }

    fn drop_errors(&mut self, start: usize) {
        self.diagnostics.truncate(start);
        self.mismatches.retain(|m| m.diagnostic < start);
    }

    /// Reports an error that does not stop the later stages of Dafny.
    pub fn late_error(&mut self, span: Span, msg: impl Into<String>) {
        self.late_error_spans.insert(span);
        self.error(span, msg);
    }

    pub fn warning(&mut self, span: Span, msg: impl Into<String>) {
        self.warnings.push(Diagnostic::warning(span, msg));
    }

    pub fn get_or_create_module(&mut self, parent_idx: usize, path: &[String]) -> usize {
        let mut cur = parent_idx;
        for seg in path {
            if let Some(&existing) = self.modules[cur].submodules.get(seg) {
                cur = existing;
                continue;
            }
            let mut next_path = self.modules[cur].path.clone();
            next_path.push(seg.clone());
            let new_idx = self.modules.len();
            self.modules.push(ModuleScope {
                path: next_path,
                parent: Some(cur),
                ..ModuleScope::default()
            });
            self.modules[cur].submodules.insert(seg.clone(), new_idx);
            self.modules[cur].insert_value(seg.clone(), ValueDef::Module(new_idx));
            cur = new_idx;
        }
        cur
    }

    /// The module that `path` names in a declaration of `module`. A declaration sees only the
    /// nested and imported modules of its own module, but an import also sees the outer ones.
    #[must_use]
    pub fn visible_module_path(&self, module: usize, path: &[String]) -> Option<usize> {
        if path.is_empty() {
            return Some(module);
        }
        // `A._default` is the class with the functions and methods of the module `A`.
        let path = match path.split_last() {
            Some((last, outer)) if last == "_default" => outer,
            _ => path,
        };
        if path.is_empty() {
            return Some(module);
        }
        self.lookup_module_direct(module, path)
            .or_else(|| self.lookup_module_via_opened_submodules(module, path))
            .or_else(|| self.lookup_module_via_opened(module, path))
    }

    /// Look up the module path of an import starting from `start_mod`, checking local scope and direct
    /// sibling submodules first, then `opened_imports` and enclosing ancestor scopes.
    #[must_use]
    pub fn lookup_module_path(&self, start_mod: usize, path: &[String]) -> Option<usize> {
        if path.is_empty() {
            return Some(start_mod);
        }
        let mut chain: Vec<usize> =
            std::iter::successors(Some(start_mod), |&cur| self.parent_module(cur)).collect();
        if !chain.contains(&0) {
            chain.push(0);
        }
        let first = path.first()?;
        chain.retain(|scope| {
            let scope = self.modules.get(*scope);
            !scope.is_some_and(|scope| scope.inherited_submodules.contains(first))
        });
        if chain.first() == Some(&start_mod)
            && let Some(found) = self.lookup_module_direct(start_mod, path)
        {
            return Some(found);
        }
        if let Some(found) = self.lookup_module_via_opened_submodules(start_mod, path) {
            return Some(found);
        }
        if let Some(&parent) = chain.get(1)
            && self
                .modules
                .get(parent)
                .is_some_and(|p| p.submodules.contains_key(first))
            && let Some(found) = self.walk_submodules(parent, path)
        {
            return Some(found);
        }
        chain.iter().find_map(|&scope_mod| {
            self.lookup_module_via_opened(scope_mod, path).or_else(|| {
                if scope_mod == start_mod {
                    None
                } else {
                    self.lookup_module_direct(scope_mod, path)
                }
            })
        })
    }

    fn parent_module(&self, mod_idx: usize) -> Option<usize> {
        self.modules.get(mod_idx).and_then(|m| m.parent)
    }

    fn lookup_module_direct(&self, scope_mod: usize, path: &[String]) -> Option<usize> {
        let first = path.first()?;
        let scope = self.modules.get(scope_mod)?;
        if let Some(&alias) = scope.alias_imports.get(first)
            && let Some(found) = self.walk_submodules(alias, path.get(1..).unwrap_or(&[]))
        {
            return Some(found);
        }
        self.walk_submodules(scope_mod, path)
    }

    fn lookup_module_via_opened_submodules(
        &self,
        scope_mod: usize,
        path: &[String],
    ) -> Option<usize> {
        let first = path.first()?;
        let scope = self.modules.get(scope_mod)?;
        scope.opened_imports.iter().find_map(|&opened| {
            let &sub = self.modules.get(opened)?.submodules.get(first)?;
            self.walk_submodules(sub, path.get(1..).unwrap_or(&[]))
        })
    }

    fn lookup_module_via_opened(&self, scope_mod: usize, path: &[String]) -> Option<usize> {
        let scope = self.modules.get(scope_mod)?;
        scope
            .opened_imports
            .iter()
            .find_map(|&opened| self.walk_submodules(opened, path))
    }

    fn walk_submodules(&self, mut cur: usize, rest: &[String]) -> Option<usize> {
        for seg in rest {
            let scope = self.modules.get(cur)?;
            if let Some(&sub) = scope.submodules.get(seg) {
                cur = sub;
            } else if let Some(&alias) = scope.alias_imports.get(seg) {
                cur = alias;
            } else {
                return None;
            }
        }
        Some(cur)
    }

    #[must_use]
    pub fn effective_mod_view(&self, viewer_mod: usize, target_mod: usize) -> usize {
        if let Some(def_v) = self
            .modules
            .get(target_mod)
            .and_then(|m| m.default_export_view)
        {
            // Inside `target_mod` or its descendant submodules, full internal visibility applies.
            // simple: ancestor walk capped at 65 links.
            let inside = std::iter::successors(Some(viewer_mod), |&c| self.parent_module(c))
                .take(65)
                .any(|c| c == target_mod);
            return if inside { target_mod } else { def_v };
        }
        target_mod
    }

    #[must_use]
    pub fn module_reveals_datatype(&self, mod_idx: usize, dt_id: DefId) -> bool {
        if let Some(&owner) = self.datatype_owner_mod.get(&dt_id)
            && self
                .modules
                .get(owner)
                .is_some_and(|m| m.exports.is_empty())
        {
            return true;
        }
        let Some(m) = self.modules.get(mod_idx) else {
            return false;
        };
        m.revealed_datatypes.contains(&dt_id)
            || m.opened_imports.iter().any(|&opened| {
                self.modules
                    .get(opened)
                    .is_some_and(|om| om.revealed_datatypes.contains(&dt_id))
            })
    }

    #[must_use]
    pub fn is_trait_revealed(&self, mod_idx: usize, trait_id: DefId) -> bool {
        let Some(m) = self.modules.get(mod_idx) else {
            return false;
        };
        if m.revealed_traits.contains(&trait_id) {
            return true;
        }
        if m.opened_imports
            .iter()
            .chain(m.alias_imports.values())
            .any(|&imp| {
                self.modules
                    .get(imp)
                    .is_some_and(|im| im.revealed_traits.contains(&trait_id))
            })
        {
            return true;
        }
        let owner = self.trait_decl(trait_id).and_then(|t| {
            self.modules
                .iter()
                .position(|mm| mm.path == t.module_path && !mm.is_export_view)
        });
        owner.is_some_and(|o| o == mod_idx || self.modules[o].exports.is_empty())
    }

    #[must_use]
    pub fn lookup_type_def(&self, mod_idx: usize, path: &[String]) -> Option<TypeDef> {
        let last = path.last()?;
        if path.len() == 1 {
            return self.lookup_type_direct(mod_idx, last);
        }
        // The names of opened imports are not visible from other modules.
        let module = self.visible_module_path(mod_idx, path.get(..path.len() - 1)?)?;
        let target_mod = self.effective_mod_view(mod_idx, module);
        self.modules.get(target_mod)?.types.get(last).cloned()
    }

    fn lookup_type_direct(&self, target_mod: usize, name: &str) -> Option<TypeDef> {
        let scope = self.modules.get(target_mod)?;
        scope
            .types
            .get(name)
            .or_else(|| {
                scope
                    .opened_imports
                    .iter()
                    .find_map(|&opened| self.modules.get(opened)?.types.get(name))
            })
            .cloned()
    }

    /// Emits an ambiguity diagnostic if an unqualified type name matches >=2 distinct opened-import targets.
    pub fn check_type_ambiguity(&mut self, mod_idx: usize, path: &[String], span: Span) {
        if !self.report_unresolved_types
            || path.len() != 1
            || span == Span::dummy()
            || self.included_files.contains(&span.file.source())
        {
            return;
        }
        let Some(name) = path.first() else { return };
        let Some(scope) = self.modules.get(mod_idx) else {
            return;
        };
        if scope.types.contains_key(name) {
            return;
        }
        let check_opened_in = |m_idx: usize| -> Vec<DefId> {
            let mut ids = Vec::new();
            let Some(sc) = self.modules.get(m_idx) else {
                return ids;
            };
            for &opened in &sc.opened_imports {
                if let Some(td) = self.modules.get(opened).and_then(|m| m.types.get(name)) {
                    let key = match td {
                        TypeDef::Datatype(id)
                        | TypeDef::Subset(id)
                        | TypeDef::Opaque(id)
                        | TypeDef::Newtype { id, .. }
                        | TypeDef::Class { id, .. }
                        | TypeDef::Trait { id, .. }
                        | TypeDef::Synonym { id, .. } => *id,
                    };
                    if !ids.contains(&key) {
                        ids.push(key);
                    }
                }
            }
            ids
        };
        let ids = check_opened_in(mod_idx);
        let ambig = if ids.len() > 1 {
            true
        } else if ids.is_empty() && mod_idx != 0 && !self.modules[0].types.contains_key(name) {
            check_opened_in(0).len() > 1
        } else {
            false
        };
        if ambig {
            self.error(
                span,
                format!("The name {name} ambiguously refers to a type in multiple modules"),
            );
        }
    }

    /// Emits an ambiguity diagnostic if an unqualified value name matches >=2 distinct opened-import targets.
    pub fn check_value_ambiguity(&mut self, mod_idx: usize, name: &str, span: Span) {
        if !self.report_unresolved_types
            || span == Span::dummy()
            || self.included_files.contains(&span.file.source())
        {
            return;
        }
        let Some(scope) = self.modules.get(mod_idx) else {
            return;
        };
        if scope.values.contains_key(name) {
            return;
        }
        let mut ids: Vec<(u8, u32, usize)> = Vec::new();
        for &opened in &scope.opened_imports {
            if let Some(vd) = self.modules.get(opened).and_then(|m| m.values.get(name)) {
                let key = match vd {
                    ValueDef::Const(id) => (0, id.0, 0),
                    ValueDef::Function(id) => (1, id.0, 0),
                    ValueDef::Method(id) => (2, id.0, 0),
                    ValueDef::Field { owner, .. } => (3, owner.0, 0),
                    ValueDef::DatatypeCtor {
                        datatype, ctor_idx, ..
                    } => (4, datatype.0, *ctor_idx),
                    ValueDef::Module(mid) => (5, u32::try_from(*mid).unwrap_or(0), 0),
                    ValueDef::Overloaded(_) => (6, u32::try_from(opened).unwrap_or(0), 0),
                };
                if !ids.contains(&key) {
                    ids.push(key);
                }
            }
        }
        if ids.len() > 1 {
            self.error(
                span,
                format!("The name {name} ambiguously refers to a member in multiple modules"),
            );
        }
    }

    #[must_use]
    pub fn lookup_value_in_mod(&self, mod_idx: usize, name: &str) -> Option<ValueDef> {
        let scope = &self.modules[mod_idx];
        let mut opened = scope.opened_imports.iter();
        (scope.values.get(name))
            .or_else(|| opened.find_map(|opened| self.modules[*opened].values.get(name)))
            .cloned()
    }

    /// The meaning of `name` without a qualification in the module `mod_idx`: a member of the
    /// module, else a constructor, which must be unique, else a name of an opened import.
    pub fn lookup_bare_value(
        &mut self,
        mod_idx: usize,
        name: &str,
        span: Span,
    ) -> Option<ValueDef> {
        let scope = &self.modules[mod_idx];
        let own = scope.values.get(name).map_or(&[][..], ValueDef::meanings);
        let mut members: Vec<ValueDef> = (own.iter())
            .filter(|value| !matches!(value, ValueDef::DatatypeCtor { .. } | ValueDef::Module(_)))
            .cloned()
            .collect();
        if members.len() > 1 {
            return Some(ValueDef::Overloaded(members));
        }
        if let Some(member) = members.pop() {
            return Some(member);
        }
        let opened = (scope.opened_imports.iter())
            .filter_map(|opened| self.modules[*opened].values.get(name))
            .flat_map(ValueDef::meanings);
        let constructors = distinct_constructors(own.iter().chain(opened));
        if constructors.is_empty() {
            self.check_value_ambiguity(mod_idx, name, span);
            return self.lookup_value_in_mod(mod_idx, name);
        }
        Some(self.unique_constructor(constructors, name, "", span))
    }

    /// The meaning of `name` after the qualification with the module `mod_idx`: a constructor, which
    /// must be unique, else another member.
    pub fn lookup_qualified_value(
        &mut self,
        mod_idx: usize,
        name: &str,
        span: Span,
    ) -> Option<ValueDef> {
        let scope = &self.modules[mod_idx];
        let own = scope.values.get(name).map_or(&[][..], ValueDef::meanings);
        let constructors = distinct_constructors(own.iter());
        if constructors.is_empty() {
            // The names of opened imports are not visible from other modules.
            return scope.values.get(name).cloned();
        }
        let module = scope.path.last().map_or("", String::as_str);
        let place = format!(" in module {module}");
        Some(self.unique_constructor(constructors, name, &place, span))
    }

    /// Reports the error if `name` denotes more than one of `constructors`.
    fn unique_constructor(
        &mut self,
        mut constructors: Vec<ValueDef>,
        name: &str,
        place: &str,
        span: Span,
    ) -> ValueDef {
        if constructors.len() == 1 {
            return constructors.remove(0);
        }
        if let Some(ValueDef::DatatypeCtor { datatype, .. }) = constructors.first()
            && self.report_unresolved_types
            && !self.included_files.contains(&span.file.source())
        {
            let datatype = self.datatype(*datatype).map_or("", |d| &d.name).to_owned();
            self.error(
                span,
                format!(
                    "the name '{name}' denotes a datatype constructor{place}, but does not do so uniquely; add an explicit qualification (for example, '{datatype}.{name}')"
                ),
            );
        }
        ValueDef::Overloaded(constructors)
    }

    #[must_use]
    pub fn datatype(&self, id: DefId) -> Option<&DatatypeHir> {
        find_by_id(&self.datatype_idx, &self.program.datatypes, id, |item| {
            item.id
        })
    }

    #[must_use]
    pub fn class_decl(&self, id: DefId) -> Option<&ClassHir> {
        find_by_id(&self.class_idx, &self.program.classes, id, |item| item.id)
    }

    #[must_use]
    pub fn trait_decl(&self, id: DefId) -> Option<&TraitHir> {
        find_by_id(&self.trait_idx, &self.program.traits, id, |item| item.id)
    }

    #[must_use]
    pub fn newtype(&self, id: DefId) -> Option<&NewtypeHir> {
        find_by_id(&self.newtype_idx, &self.program.newtypes, id, |item| {
            item.id
        })
    }

    #[must_use]
    pub fn subset(&self, id: DefId) -> Option<&SubsetTypeHir> {
        find_by_id(&self.subset_idx, &self.program.subsets, id, |item| item.id)
    }

    #[must_use]
    pub fn opaque(&self, id: DefId) -> Option<&OpaqueTypeHir> {
        find_by_id(&self.opaque_idx, &self.program.opaques, id, |item| item.id)
    }

    #[must_use]
    pub fn const_decl(&self, id: DefId) -> Option<&ConstHir> {
        find_by_id(&self.const_idx, &self.program.consts, id, |item| item.id)
    }

    #[must_use]
    pub fn function(&self, id: DefId) -> Option<&FunctionHir> {
        find_by_id(&self.function_idx, &self.program.functions, id, |item| {
            item.id
        })
    }

    #[must_use]
    pub fn method(&self, id: DefId) -> Option<&MethodHir> {
        find_by_id(&self.method_idx, &self.program.methods, id, |item| item.id)
    }

    pub fn function_mut(&mut self, id: DefId) -> Option<&mut FunctionHir> {
        if let Some(&i) = self.function_idx.get(&id)
            && self.program.functions.get(i).is_some_and(|f| f.id == id)
        {
            return self.program.functions.get_mut(i);
        }
        self.program.functions.iter_mut().find(|f| f.id == id)
    }

    /// Whether any method in the program has this name.
    #[must_use]
    pub fn has_method_named(&self, name: &str) -> bool {
        self.method_names.contains(name)
    }

    pub fn method_mut(&mut self, id: DefId) -> Option<&mut MethodHir> {
        if let Some(&i) = self.method_idx.get(&id)
            && self.program.methods.get(i).is_some_and(|m| m.id == id)
        {
            return self.program.methods.get_mut(i);
        }
        self.program.methods.iter_mut().find(|m| m.id == id)
    }
}

/// The type of a local variable that is known from an earlier resolution of the same body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalLocal {
    pub ty: Ty,
    /// Another value cannot make the type wider.
    pub is_fixed: bool,
}

/// The type of the first value of a local variable.
#[derive(Debug, Clone)]
pub struct FirstType {
    /// The position of the name in the declaration.
    pub name: Span,
    pub ty: Ty,
    /// The type had no type variables at the declaration.
    pub is_known: bool,
    /// The first value was a number without a type of its own.
    pub is_number: bool,
    /// The first value was `null`.
    pub is_null: bool,
}

/// Lexical scope stack for expressions, patterns, and statements inside a module.
#[derive(Debug, Clone)]
#[allow(clippy::struct_excessive_bools)]
pub struct LocalScope {
    pub mod_idx: usize,
    pub file_id: FileId,
    pub is_included: bool,
    pub in_ghost_or_spec: bool,
    /// Is the enclosing function or method a ghost?
    pub in_ghost_code: bool,
    /// The last `while { case .. }`.
    pub case_loop: Option<Span>,
    pub in_method: bool,
    pub in_requires: bool,
    pub in_call_args: bool,
    pub current_method_id: Option<DefId>,
    /// The body that Dafny resolves again when it generates a prefix lemma.
    pub in_prefix_lemma_body: bool,
    pub type_params: HashMap<String, u32>,
    pub frames: Vec<HashMap<String, LocalBinding>>,
    pub return_vars: Vec<LocalBinding>,
    /// The types of the yield parameters in the body of an iterator.
    /// Even an iterator that yields no values cannot use a method return.
    pub yield_tys: Option<Vec<Ty>>,
    pub unannotated_locals: HashSet<LocalId>,
    /// Untyped lambda parameters in the active scopes, including captures.
    pub implicit_lambda_parameters: Vec<LocalId>,
    pub widened_locals: HashMap<LocalId, Ty>,
    /// The local variables whose uses choose the type arguments of their class.
    pub open_objects: HashSet<LocalId>,
    /// The final types of these variables.
    pub object_types: HashMap<Span, Ty>,
    /// The first value of each local variable without a declared type.
    pub first_types: HashMap<LocalId, FirstType>,
    /// Keyed by the position of the name in the declaration.
    pub final_locals: HashMap<Span, FinalLocal>,
    /// The names of bound variables that a use gives a subset type, from the last round.
    pub subset_vars: HashSet<Span>,
    pub locals_used_as_class: HashSet<LocalId>,
    pub assert_labels: HashSet<String>,
    pub enclosing_datatype: Option<DefId>,
    pub this_binding: Option<(Ty, Span)>,
}

impl LocalScope {
    #[must_use]
    pub fn new(mod_idx: usize, file_id: FileId, is_included: bool) -> Self {
        Self {
            mod_idx,
            file_id,
            is_included,
            in_ghost_or_spec: false,
            in_ghost_code: false,
            case_loop: None,
            in_method: false,
            in_requires: false,
            in_call_args: false,
            current_method_id: None,
            in_prefix_lemma_body: false,
            type_params: HashMap::new(),
            frames: vec![HashMap::new()],
            return_vars: Vec::new(),
            yield_tys: None,
            unannotated_locals: HashSet::new(),
            implicit_lambda_parameters: Vec::new(),
            widened_locals: HashMap::new(),
            open_objects: HashSet::new(),
            object_types: HashMap::new(),
            first_types: HashMap::new(),
            final_locals: HashMap::new(),
            subset_vars: HashSet::new(),
            locals_used_as_class: HashSet::new(),
            assert_labels: HashSet::new(),
            enclosing_datatype: None,
            this_binding: None,
        }
    }

    /// Takes all names out of the scope.
    pub fn pop_names(&mut self) {
        self.frames = vec![HashMap::new()];
    }

    pub fn push_frame(&mut self) {
        self.frames.push(HashMap::new());
    }

    pub fn pop_frame(&mut self) {
        if self.frames.len() > 1 {
            self.frames.pop();
        }
    }

    pub fn insert(&mut self, name: String, binding: LocalBinding) {
        if let Some(top) = self.frames.last_mut() {
            top.insert(name, binding);
        }
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<&LocalBinding> {
        self.frames.iter().rev().find_map(|frame| frame.get(name))
    }
}

/// The item with this ID. An index with all items also knows which IDs are not there.
fn find_by_id<'a, T>(
    index: &FastHashMap<DefId, usize>,
    items: &'a [T],
    id: DefId,
    id_of: impl Fn(&T) -> DefId,
) -> Option<&'a T> {
    match index.get(&id) {
        Some(position) => items.get(*position),
        None if index.len() == items.len() => None,
        None => items.iter().find(|item| id_of(item) == id),
    }
}
