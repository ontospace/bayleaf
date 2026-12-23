pub mod coinduction;
pub mod decls;
pub mod expr;
pub mod lambda_canon;
pub mod stmt;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_resolve::{
    ClassHir, DatatypeHir, DefId, FunctionHir, LocalId, MethodHir, NewtypeHir, SubsetTypeHir,
    TraitHir, Ty,
};
use bayleaf_rewrite::RewrittenProgram;

use crate::ir::ast::{
    AssertMeta, BBinOp, BoogieDecl, BoogieExpr, BoogieProc, BoogieProgram, BoogieSort,
};
use crate::ir::prelude::{build_core_theory, preprocess_prelude};

pub type LambdaCaptureKey = lambda_canon::LambdaCanonKey;
pub type SeqGenCaptureKey = (Span, Vec<LocalId>, bool, bool, bool);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SeqLitKey {
    Bool(bool),
    Int(String),
    Real(String),
    Bv(String, u32),
    Char(u32),
    Str(Vec<u32>),
    NullaryCtor(String),
}

#[allow(clippy::struct_excessive_bools)]
pub struct LowerCtx<'a> {
    pub prog: &'a RewrittenProgram,
    pub opts: &'a DafnyOptions,
    pub decls: Vec<BoogieDecl>,
    pub core_decl_count: usize,
    pub procs: Vec<BoogieProc>,
    pub datatypes_by_id: HashMap<DefId, &'a DatatypeHir>,
    pub subsets_by_id: HashMap<DefId, &'a SubsetTypeHir>,
    pub newtypes_by_id: HashMap<DefId, &'a NewtypeHir>,
    pub functions_by_id: HashMap<DefId, &'a FunctionHir>,
    pub methods_by_id: HashMap<DefId, &'a MethodHir>,
    pub classes_by_id: HashMap<DefId, &'a ClassHir>,
    pub traits_by_id: HashMap<DefId, &'a TraitHir>,
    pub heap_funcs: HashSet<DefId>,
    pub heap_methods: HashSet<DefId>,
    pub hidden_defs: HashSet<DefId>,
    pub has_hide_all: bool,
    pub auto_reveal_opacity: bool,
    pub consts_by_id: HashMap<DefId, &'a bayleaf_resolve::ConstHir>,
    pub cur_heap: BoogieExpr,
    pub old_heap: BoogieExpr,
    pub cur_this: Option<BoogieExpr>,
    pub cur_this_sort: Option<BoogieSort>,
    pub extra_fields: BTreeSet<String>,
    pub label_heaps: HashMap<String, String>,
    pub tuple_arities: BTreeSet<usize>,
    pub bv_widths: BTreeSet<u32>,
    pub apply_arities: BTreeSet<usize>,
    pub requires_arities: BTreeSet<usize>,
    pub reads_arities: BTreeSet<usize>,
    pub cur_reads_frames: Option<Vec<(BoogieExpr, Ty)>>,
    pub lambda_handles: HashMap<LambdaCaptureKey, String>,
    pub fn_handles: HashMap<(DefId, String, bool), String>,
    pub seq_gen_handles: HashMap<SeqGenCaptureKey, String>,
    pub string_lits: HashMap<Vec<u32>, String>,
    pub seq_lits: HashMap<Vec<SeqLitKey>, String>,
    pub string_lit_id_fn_emitted: bool,
    pub seq_create_emitted: bool,
    pub is_alloc_box_emitted: bool,
    pub instantiated_dt_is: HashMap<(DefId, String), String>,
    pub instantiated_dt_specs: Vec<(DefId, Vec<Ty>, String)>,
    pub def_rec_scc: Option<(Option<usize>, DefId)>,
    pub ensures_rec_scc: Option<(Option<usize>, DefId)>,
    pub prefix_pred_ctx: Option<(Option<usize>, DefId, BoogieExpr)>,
    pub focal_body_preds: Option<(HashSet<DefId>, BoogieExpr)>,
    pub lit_unroll_scc: Option<(Option<usize>, DefId)>,
    pub lit_unroll_all_rec: bool,
    pub in_codatatype_ctor: bool,
    pub heap_in_scope: bool,
    pub in_ghost_wf: bool,
    pub in_old_wf: bool,
    pub alloc_datatypes: HashSet<DefId>,
    pub type_tags: HashMap<String, i64>,
    pub concrete_ref_type_tags: std::cell::RefCell<BTreeMap<String, i64>>,
    pub type_ctor_decls: BTreeMap<String, usize>,
    pub active_type_param_tags: HashMap<u32, BoogieExpr>,
    pub active_type_param_tys: HashMap<u32, Ty>,
    pub no_ref_type_params: HashSet<u32>,
    pub no_ref_opaques: HashSet<DefId>,
    pub auto_init_type_params: HashSet<u32>,
    pub auto_init_opaques: HashSet<DefId>,
    pub induction_mode: Option<u8>,
    pub has_extreme_predicates: bool,
    next_assert_id: usize,
    next_tmp_id: usize,
}

pub(super) fn dt_destructor_name(dt: &DatatypeHir, field_name: &str) -> String {
    if dt.ctors.iter().any(|c| c.name == field_name) {
        format!("{}.dest#{field_name}", dt.boogie_name)
    } else {
        format!("{}.{field_name}", dt.boogie_name)
    }
}

#[must_use]
pub fn default_related_message(kind: &str, message: &str) -> &'static str {
    match kind {
        "postcondition violation" => "this is the postcondition that could not be proved",
        "precondition violation" if !message.starts_with("function precondition") => {
            "this is the precondition that could not be proved"
        }
        "yield-ensures violation" | "yield ensures violation" => {
            "this is the yield ensures that could not be proved"
        }
        "decreases violation" | "termination" => "this decreases clause was not satisfied",
        _ => "this proposition could not be proved",
    }
}

pub(super) fn const_boogie_name(c: &bayleaf_resolve::hir::ConstHir) -> String {
    if !c.is_static && c.enclosing_type.is_some() {
        format!("{}#const", c.boogie_name)
    } else {
        c.boogie_name.clone()
    }
}

fn collect_type_param_flags(
    prog: &bayleaf_resolve::ResolvedProgram,
) -> (HashSet<u32>, HashSet<u32>) {
    let mut no_ref = HashSet::new();
    let mut auto_init = HashSet::new();
    for tp in prog
        .datatypes
        .iter()
        .flat_map(|d| &d.type_params)
        .chain(prog.subsets.iter().flat_map(|s| &s.type_params))
        .chain(prog.newtypes.iter().flat_map(|n| &n.type_params))
        .chain(prog.opaques.iter().flat_map(|o| &o.type_params))
        .chain(prog.classes.iter().flat_map(|c| &c.type_params))
        .chain(prog.traits.iter().flat_map(|t| &t.type_params))
        .chain(prog.functions.iter().flat_map(|f| &f.type_params))
        .chain(prog.methods.iter().flat_map(|m| &m.type_params))
    {
        if tp.is_no_ref {
            no_ref.insert(tp.id);
        }
        if tp.is_auto_init {
            auto_init.insert(tp.id);
        }
    }
    (no_ref, auto_init)
}

impl<'a> LowerCtx<'a> {
    #[must_use]
    pub fn new(prog: &'a RewrittenProgram, opts: &'a DafnyOptions) -> Self {
        let datatypes_by_id = prog.program.datatypes.iter().map(|d| (d.id, d)).collect();
        let subsets_by_id = prog.program.subsets.iter().map(|s| (s.id, s)).collect();
        let newtypes_by_id = prog.program.newtypes.iter().map(|n| (n.id, n)).collect();
        let functions_by_id = prog.program.functions.iter().map(|f| (f.id, f)).collect();
        let methods_by_id = prog.program.methods.iter().map(|m| (m.id, m)).collect();
        let classes_by_id = prog.program.classes.iter().map(|c| (c.id, c)).collect();
        let traits_by_id = prog.program.traits.iter().map(|t| (t.id, t)).collect();
        let (no_ref_type_params, auto_init_type_params) = collect_type_param_flags(&prog.program);
        let no_ref_opaques = prog
            .program
            .opaques
            .iter()
            .filter(|o| o.is_no_ref)
            .map(|o| o.id)
            .collect();
        let auto_init_opaques = prog
            .program
            .opaques
            .iter()
            .filter(|o| o.is_auto_init)
            .map(|o| o.id)
            .collect();

        let has_extreme_predicates = prog.program.functions.iter().any(|f| {
            matches!(
                f.kind,
                bayleaf_syntax::FunctionKind::GreatestPredicate
                    | bayleaf_syntax::FunctionKind::LeastPredicate
            )
        });

        let decls = build_core_theory(opts.unicode_char);
        let core_decl_count = decls.len();

        Self {
            prog,
            opts,
            decls,
            core_decl_count,
            procs: Vec::new(),
            datatypes_by_id,
            subsets_by_id,
            newtypes_by_id,
            functions_by_id,
            methods_by_id,
            classes_by_id,
            traits_by_id,
            heap_funcs: HashSet::new(),
            heap_methods: HashSet::new(),
            hidden_defs: HashSet::new(),
            has_hide_all: false,
            auto_reveal_opacity: opts.default_function_opacity.as_deref()
                == Some("autoRevealDependencies"),
            consts_by_id: prog.program.consts.iter().map(|c| (c.id, c)).collect(),
            cur_heap: BoogieExpr::var("$Heap"),
            old_heap: BoogieExpr::var("$Heap_old"),
            cur_this: None,
            cur_this_sort: None,
            extra_fields: BTreeSet::new(),
            label_heaps: HashMap::new(),
            tuple_arities: BTreeSet::new(),
            bv_widths: BTreeSet::new(),
            apply_arities: (0..=6).collect(),
            requires_arities: BTreeSet::new(),
            reads_arities: BTreeSet::new(),
            cur_reads_frames: None,
            lambda_handles: HashMap::new(),
            fn_handles: HashMap::new(),
            seq_gen_handles: HashMap::new(),
            string_lits: HashMap::new(),
            seq_lits: HashMap::new(),
            string_lit_id_fn_emitted: false,
            seq_create_emitted: false,
            is_alloc_box_emitted: false,
            instantiated_dt_is: HashMap::new(),
            instantiated_dt_specs: Vec::new(),
            def_rec_scc: None,
            ensures_rec_scc: None,
            prefix_pred_ctx: None,
            focal_body_preds: None,
            lit_unroll_scc: None,
            lit_unroll_all_rec: false,
            in_codatatype_ctor: false,
            heap_in_scope: false,
            in_ghost_wf: false,
            in_old_wf: false,
            alloc_datatypes: HashSet::new(),
            type_tags: HashMap::new(),
            concrete_ref_type_tags: std::cell::RefCell::new(BTreeMap::new()),
            type_ctor_decls: BTreeMap::new(),
            active_type_param_tags: HashMap::new(),
            active_type_param_tys: HashMap::new(),
            no_ref_type_params,
            no_ref_opaques,
            auto_init_type_params,
            auto_init_opaques,
            induction_mode: opts.induction_mode,
            has_extreme_predicates,
            next_assert_id: 0,
            next_tmp_id: 0,
        }
    }

    pub fn alloc_assert(
        &mut self,
        span: Span,
        related: Option<Span>,
        message: impl Into<String>,
        kind: &'static str,
    ) -> AssertMeta {
        self.alloc_assert_full(span, related, message, kind, false, false)
    }

    pub fn alloc_assert_full(
        &mut self,
        span: Span,
        related: Option<Span>,
        message: impl Into<String>,
        kind: &'static str,
        is_split_here: bool,
        is_focus: bool,
    ) -> AssertMeta {
        let id = self.next_assert_id;
        self.next_assert_id += 1;
        let message = message.into();
        let related_message = related.map(|_| default_related_message(kind, &message).to_owned());
        AssertMeta {
            id,
            span,
            related,
            related_message,
            message,
            kind,
            is_split_here,
            is_focus,
        }
    }

    #[must_use]
    pub fn collect_trait_ancestors(&self, extends: &[Ty]) -> Vec<DefId> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        self.visit_trait_ancestors(extends, &mut seen, &mut out);
        out
    }

    fn visit_trait_ancestors(
        &self,
        extends: &[Ty],
        seen: &mut HashSet<DefId>,
        out: &mut Vec<DefId>,
    ) {
        for ty in extends {
            if let Ty::Trait { id, .. } = ty.unwrap_newtype_and_subset_base()
                && seen.insert(*id)
            {
                out.push(*id);
                if let Some(tr) = self.traits_by_id.get(id) {
                    self.visit_trait_ancestors(&tr.extends, seen, out);
                }
            }
        }
    }

    fn find_declaring_trait_field(&self, extends: &[Ty], field: &str) -> Option<String> {
        for tid in self.collect_trait_ancestors(extends).into_iter().rev() {
            if let Some(t) = self.traits_by_id.get(&tid) {
                let has_field = t.fields.iter().any(|f| f.name == field)
                    || t.consts.iter().any(|cid| {
                        self.prog
                            .program
                            .consts
                            .iter()
                            .any(|k| k.id == *cid && k.name == field)
                    });
                if has_field {
                    return Some(t.boogie_name.clone());
                }
            }
        }
        None
    }

    fn find_declaring_refined_class_field(&self, cid: DefId, field: &str) -> Option<String> {
        let mut cur = cid;
        let mut best = None;
        let mut visited = HashSet::new();
        visited.insert(cur);
        while let Some(&parent_id) = self.prog.program.refined_type_parents.get(&cur) {
            if !visited.insert(parent_id) {
                break;
            }
            if let Some(pcls) = self.classes_by_id.get(&parent_id)
                && pcls.fields.iter().any(|f| f.name == field)
            {
                best = Some(pcls.boogie_name.clone());
            }
            cur = parent_id;
        }
        best
    }

    #[must_use]
    pub fn resolve_field_boogie_name(
        &self,
        owner: Option<DefId>,
        rec_ty: &Ty,
        field: &str,
    ) -> String {
        let Some(oid) = owner.or_else(|| match rec_ty.unwrap_newtype_and_subset_base() {
            Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
            _ => None,
        }) else {
            return format!("_Field.{field}");
        };
        if let Some(c) = self.classes_by_id.get(&oid) {
            let owner_bname = self
                .find_declaring_trait_field(&c.extends, field)
                .or_else(|| self.find_declaring_refined_class_field(oid, field))
                .unwrap_or_else(|| c.boogie_name.clone());
            return format!("{owner_bname}.{field}");
        }
        if let Some(t) = self.traits_by_id.get(&oid) {
            let owner_bname = self
                .find_declaring_trait_field(&t.extends, field)
                .unwrap_or_else(|| t.boogie_name.clone());
            return format!("{owner_bname}.{field}");
        }
        format!("_Field.{field}")
    }

    pub fn field_boogie_name(&mut self, owner: Option<DefId>, rec_ty: &Ty, field: &str) -> String {
        let name = self.resolve_field_boogie_name(owner, rec_ty, field);
        self.extra_fields.insert(name.clone());
        name
    }

    pub fn fresh_var(&mut self, prefix: &str) -> String {
        let id = self.next_tmp_id;
        self.next_tmp_id += 1;
        format!("{prefix}_{id}")
    }

    fn intern_type_ctor(&mut self, name: String, args: Vec<BoogieExpr>) -> BoogieExpr {
        self.type_ctor_decls
            .entry(name.clone())
            .or_insert(args.len());
        BoogieExpr::app(name, args)
    }

    fn try_compound_type_tag(&mut self, eff_ty: &Ty) -> Option<BoogieExpr> {
        let (ctor, tag_tys): (String, Vec<&Ty>) = match eff_ty {
            Ty::Seq(inner) => ("$T_Seq".to_owned(), vec![inner]),
            Ty::Set(inner) => ("$T_Set".to_owned(), vec![inner]),
            Ty::ISet(inner) => ("$T_ISet".to_owned(), vec![inner]),
            Ty::MultiSet(inner) => ("$T_MSet".to_owned(), vec![inner]),
            Ty::Ghost(inner) => ("$T_Ghost".to_owned(), vec![inner]),
            Ty::Map(k, v) => ("$T_Map".to_owned(), vec![k, v]),
            Ty::IMap(k, v) => ("$T_IMap".to_owned(), vec![k, v]),
            Ty::Array {
                dims,
                elem,
                nullable,
            } => (
                format!("$T_Arr_{dims}_{}", usize::from(*nullable)),
                vec![elem],
            ),
            Ty::Tuple(es) if !es.is_empty() => {
                (format!("$T_Tup_{}", es.len()), es.iter().collect())
            }
            Ty::Arrow { kind, params, ret } => {
                let mut tys: Vec<&Ty> = params.iter().collect();
                tys.push(ret);
                (format!("$T_ArrFn_{kind:?}_{}", params.len()), tys)
            }
            Ty::Datatype { id, args, .. } if !args.is_empty() => {
                (format!("$T_Dt_{}", id.0), args.iter().collect())
            }
            Ty::Class {
                id, args, nullable, ..
            } if !args.is_empty() => (
                format!("$T_Cls_{}_{}", id.0, usize::from(*nullable)),
                args.iter().collect(),
            ),
            Ty::Trait {
                id, args, nullable, ..
            } if !args.is_empty() => (
                format!("$T_Tr_{}_{}", id.0, usize::from(*nullable)),
                args.iter().collect(),
            ),
            Ty::Opaque { id, args, .. } if !args.is_empty() => {
                (format!("$T_Op_{}", id.0), args.iter().collect())
            }
            Ty::Subset { id, base, args, .. } if !args.is_empty() => {
                let mut tys = vec![base.as_ref()];
                tys.extend(args.iter());
                (format!("$T_Sub_{}", id.0), tys)
            }
            _ => return None,
        };
        let tags: Vec<BoogieExpr> = tag_tys.into_iter().map(|t| self.type_tag_expr(t)).collect();
        Some(self.intern_type_ctor(ctor, tags))
    }

    pub fn type_tag_expr(&mut self, ty: &Ty) -> BoogieExpr {
        let substituted;
        let eff_ty = if self.active_type_param_tys.is_empty() {
            ty
        } else {
            let mapping: Vec<(u32, Ty)> = self
                .active_type_param_tys
                .iter()
                .map(|(&id, t)| (id, t.clone()))
                .collect();
            substituted = ty.substitute_params(&mapping);
            &substituted
        };
        if let Ty::TypeParam { id, .. } = eff_ty
            && let Some(e) = self.active_type_param_tags.get(id)
        {
            return e.clone();
        }
        if matches!(eff_ty, Ty::Nat) {
            return self.type_tag_expr(&Ty::Int);
        }
        if let Some(ctor_tag) = self.try_compound_type_tag(eff_ty) {
            return ctor_tag;
        }
        let key = canonical_ty_key(eff_ty);
        if let Some(&tag) = self.type_tags.get(&key) {
            BoogieExpr::int(tag)
        } else {
            let tag = i64::try_from(self.type_tags.len() + 1).unwrap_or(1);
            self.type_tags.insert(key, tag);
            BoogieExpr::int(tag)
        }
    }

    #[must_use]
    pub fn fn_is_reveal_guarded(&self, f: &FunctionHir) -> bool {
        f.is_opaque
            || self.has_hide_all
            || self.hidden_defs.contains(&f.id)
            || (self.auto_reveal_opacity && f.body.is_some() && !f.is_axiom)
    }

    #[must_use]
    pub fn const_is_reveal_guarded(&self, c: &bayleaf_resolve::ConstHir) -> bool {
        c.is_opaque || self.has_hide_all || self.hidden_defs.contains(&c.id)
    }

    #[must_use]
    pub fn trait_is_ref_trait(&self, id: DefId) -> bool {
        let Some(tr) = self.traits_by_id.get(&id) else {
            return false;
        };
        let has_obj = |extends: &[Ty]| {
            extends
                .iter()
                .any(|e| matches!(e.unwrap_newtype_and_subset_base(), Ty::Object { .. }))
        };
        if has_obj(&tr.extends) {
            return true;
        }
        self.collect_trait_ancestors(&tr.extends)
            .into_iter()
            .any(|aid| {
                self.traits_by_id
                    .get(&aid)
                    .is_some_and(|a| has_obj(&a.extends))
            })
    }

    #[must_use]
    pub fn is_auto_init_ty(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        self.is_auto_init_ty_rec(ty, &mut visited)
    }

    fn is_auto_init_ty_rec(&self, ty: &Ty, visited: &mut HashSet<DefId>) -> bool {
        match ty {
            Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Char
            | Ty::BitVec(_)
            | Ty::Ordinal
            | Ty::Set(_)
            | Ty::ISet(_)
            | Ty::MultiSet(_)
            | Ty::Seq(_)
            | Ty::Map(_, _)
            | Ty::IMap(_, _)
            | Ty::Ghost(_)
            | Ty::Error => true,
            Ty::Tuple(es) => es.iter().all(|e| self.is_auto_init_ty_rec(e, visited)),
            Ty::Arrow { kind, ret, .. } => match kind {
                bayleaf_syntax::ArrowKind::Pure => self.is_auto_init_ty_rec(ret, visited),
                bayleaf_syntax::ArrowKind::Partial | bayleaf_syntax::ArrowKind::Total => true,
            },
            Ty::Class { nullable, .. }
            | Ty::Array { nullable, .. }
            | Ty::Trait { nullable, .. }
            | Ty::Object { nullable } => *nullable,
            Ty::TypeParam { id, .. } => self.auto_init_type_params.contains(id),
            Ty::Opaque { id, .. } => self.auto_init_opaques.contains(id),
            Ty::Newtype { id, base, .. } => {
                if let Some(nt) = self.newtypes_by_id.get(id) {
                    !matches!(nt.witness, bayleaf_resolve::TypedWitness::Star)
                        && (matches!(nt.witness, bayleaf_resolve::TypedWitness::Expr(_))
                            || self.is_auto_init_ty_rec(&nt.base, visited))
                } else {
                    self.is_auto_init_ty_rec(base, visited)
                }
            }
            Ty::Subset { id, base, .. } => {
                if let Some(sub) = self.subsets_by_id.get(id) {
                    !matches!(sub.witness, bayleaf_resolve::TypedWitness::Star)
                        && (matches!(sub.witness, bayleaf_resolve::TypedWitness::Expr(_))
                            || self.is_auto_init_ty_rec(&sub.base, visited))
                } else {
                    self.is_auto_init_ty_rec(base, visited)
                }
            }
            Ty::Datatype { id, args, .. } => {
                if !visited.insert(*id) {
                    return false;
                }
                let ok = self.datatypes_by_id.get(id).is_some_and(|dt| {
                    let mapping: Vec<(u32, Ty)> = dt
                        .type_params
                        .iter()
                        .map(|tp| tp.id)
                        .zip(args.iter().cloned())
                        .collect();
                    dt.ctors.iter().any(|c| {
                        c.params.iter().all(|p| {
                            let fty = if mapping.is_empty() {
                                p.ty.clone()
                            } else {
                                p.ty.substitute_params(&mapping)
                            };
                            self.is_auto_init_ty_rec(&fty, visited)
                        })
                    })
                });
                visited.remove(id);
                ok
            }
            _ => false,
        }
    }

    #[must_use]
    pub fn is_ref_ty(&self, ty: &Ty) -> bool {
        match ty.unwrap_newtype_and_subset_base() {
            Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => true,
            Ty::Trait { id, .. } => self.trait_is_ref_trait(*id),
            _ => false,
        }
    }

    fn resolve_opaque_underlying<'b>(&'b self, mut ty: &'b Ty) -> &'b Ty {
        for _ in 0..8 {
            let Ty::Opaque { id, .. } = ty else {
                break;
            };
            if let Some(next) = self
                .prog
                .program
                .refined_opaque_tys
                .get(id)
                .or_else(|| self.prog.program.synonym_tys.get(id))
            {
                if matches!(next, Ty::Opaque { id: nid, .. } if nid == id) {
                    break;
                }
                ty = next;
            } else {
                break;
            }
        }
        ty
    }

    #[must_use]
    pub fn sort_of_ty(&self, ty: &Ty) -> BoogieSort {
        if let Ty::Subset { id, base, .. } = ty {
            return self
                .subsets_by_id
                .get(id)
                .map_or_else(|| self.sort_of_ty(base), |s| self.sort_of_ty(&s.base));
        }
        match ty.unwrap_subset_base() {
            Ty::Bool => BoogieSort::Bool,
            Ty::Int | Ty::Nat | Ty::Ordinal => BoogieSort::Int,
            Ty::Field => BoogieSort::Named("Field".to_owned()),
            Ty::Char => BoogieSort::Char,
            Ty::Real => BoogieSort::Real,
            Ty::BitVec(w) => {
                if *w == 0 {
                    BoogieSort::Int
                } else {
                    BoogieSort::BitVec(*w)
                }
            }
            Ty::Seq(_) => BoogieSort::Seq,
            Ty::Set(_) | Ty::ISet(_) => BoogieSort::Set,
            Ty::MultiSet(_) => BoogieSort::MultiSet,
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieSort::Map,
            Ty::Tuple(es) if es.len() == 1 => self.sort_of_ty(&es[0]),
            Ty::Datatype { .. } | Ty::Tuple(_) => BoogieSort::Datatype,
            Ty::Arrow { .. } => BoogieSort::Handle,
            Ty::Opaque { name, .. } => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    BoogieSort::Named(format!("Opaque.{name}"))
                } else {
                    self.sort_of_ty(under)
                }
            }
            Ty::Newtype { id, base, .. } => self
                .newtypes_by_id
                .get(id)
                .map_or_else(|| self.sort_of_ty(base), |nt| self.sort_of_ty(&nt.base)),
            Ty::Ghost(base) => self.sort_of_ty(base),
            Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => BoogieSort::Ref,
            Ty::Trait { id, .. } => {
                if self.trait_is_ref_trait(*id) {
                    BoogieSort::Ref
                } else {
                    BoogieSort::Box
                }
            }
            _ => BoogieSort::Box,
        }
    }

    #[must_use]
    pub fn box_expr(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match self.sort_of_ty(ty) {
            BoogieSort::Bool => BoogieExpr::app("Box_Bool", vec![expr]),
            BoogieSort::Char => BoogieExpr::app("Box_Char", vec![expr]),
            BoogieSort::Real => BoogieExpr::app("Box_Real", vec![expr]),
            BoogieSort::Seq => BoogieExpr::app("Box_Seq", vec![expr]),
            BoogieSort::Set => BoogieExpr::app("Box_Set", vec![expr]),
            BoogieSort::MultiSet => BoogieExpr::app("Box_MultiSet", vec![expr]),
            BoogieSort::Map => BoogieExpr::app("Box_Map", vec![expr]),
            BoogieSort::Datatype => BoogieExpr::app("Box_Dt", vec![expr]),
            BoogieSort::Handle => BoogieExpr::app("Box_Handle", vec![expr]),
            BoogieSort::Ref => BoogieExpr::app("Box_Ref", vec![expr]),
            BoogieSort::BitVec(w) => BoogieExpr::app(format!("Box_Bv{w}"), vec![expr]),
            BoogieSort::Box => expr,
            BoogieSort::Named(n) => BoogieExpr::app(format!("Box_{n}"), vec![expr]),
            _ => BoogieExpr::app("Box_Int", vec![expr]),
        }
    }

    #[must_use]
    pub fn coerce_to_ref(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        if self.sort_of_ty(ty) == BoogieSort::Ref {
            return expr;
        }
        if let BoogieExpr::App(ref name, ref args) = expr
            && name == "Box_Ref"
            && args.len() == 1
        {
            return args[0].clone();
        }
        let boxed = self.box_expr(expr, ty);
        BoogieExpr::app("Unbox_Ref", vec![boxed])
    }

    #[must_use]
    pub fn unbox_expr(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match self.sort_of_ty(ty) {
            BoogieSort::Bool => BoogieExpr::app("Unbox_Bool", vec![expr]),
            BoogieSort::Char => BoogieExpr::app("Unbox_Char", vec![expr]),
            BoogieSort::Real => BoogieExpr::app("Unbox_Real", vec![expr]),
            BoogieSort::Seq => BoogieExpr::app("Unbox_Seq", vec![expr]),
            BoogieSort::Set => BoogieExpr::app("Unbox_Set", vec![expr]),
            BoogieSort::MultiSet => BoogieExpr::app("Unbox_MultiSet", vec![expr]),
            BoogieSort::Map => BoogieExpr::app("Unbox_Map", vec![expr]),
            BoogieSort::Datatype => BoogieExpr::app("Unbox_Dt", vec![expr]),
            BoogieSort::Handle => BoogieExpr::app("Unbox_Handle", vec![expr]),
            BoogieSort::Ref => BoogieExpr::app("Unbox_Ref", vec![expr]),
            BoogieSort::BitVec(w) => BoogieExpr::app(format!("Unbox_Bv{w}"), vec![expr]),
            BoogieSort::Box => expr,
            BoogieSort::Named(n) => BoogieExpr::app(format!("Unbox_{n}"), vec![expr]),
            _ => BoogieExpr::app("Unbox_Int", vec![expr]),
        }
    }

    #[must_use]
    pub fn lit_wrap(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        let wrapper = match self.sort_of_ty(ty) {
            BoogieSort::Bool => "LitBool",
            BoogieSort::Int => "LitInt",
            BoogieSort::Char => "LitChar",
            BoogieSort::Real => "LitReal",
            BoogieSort::Seq => "LitSeq",
            BoogieSort::Set => "LitSet",
            BoogieSort::MultiSet => "LitMultiSet",
            BoogieSort::Map => "LitMap",
            BoogieSort::Datatype => "LitDt",
            BoogieSort::Box => "LitBox",
            _ => return expr,
        };
        if matches!(&expr, BoogieExpr::App(func, _) if func == wrapper) {
            return expr;
        }
        BoogieExpr::app(wrapper, vec![expr])
    }

    #[must_use]
    pub fn has_lit_wrap(&self, ty: &Ty) -> bool {
        matches!(
            self.sort_of_ty(ty),
            BoogieSort::Bool
                | BoogieSort::Int
                | BoogieSort::Char
                | BoogieSort::Real
                | BoogieSort::Seq
                | BoogieSort::Set
                | BoogieSort::MultiSet
                | BoogieSort::Map
                | BoogieSort::Datatype
                | BoogieSort::Box
        )
    }

    #[must_use]
    pub fn eq_expr(&self, left: BoogieExpr, right: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match ty.unwrap_subset_base() {
            Ty::Seq(_) => BoogieExpr::app("Seq#Equal", vec![left, right]),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Equal", vec![left, right]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Equal", vec![left, right]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Equal", vec![left, right]),
            Ty::Datatype { id, .. }
                if self
                    .datatypes_by_id
                    .get(id)
                    .is_some_and(|d| d.is_codatatype) =>
            {
                let bname = &self.datatypes_by_id[id].boogie_name;
                BoogieExpr::app(format!("{bname}#Equal"), vec![left, right])
            }
            _ => BoogieExpr::eq(left, right),
        }
    }

    #[must_use]
    pub fn coerce_to_expected_sort(
        &self,
        expr: BoogieExpr,
        actual_ty: &Ty,
        expected_ty: &Ty,
    ) -> BoogieExpr {
        let actual_s = self.sort_of_ty(actual_ty);
        let expected_s = self.sort_of_ty(expected_ty);
        if actual_s == expected_s {
            expr
        } else if expected_s == BoogieSort::Box {
            self.box_expr(expr, actual_ty)
        } else if actual_s == BoogieSort::Box {
            self.unbox_expr(expr, expected_ty)
        } else if matches!(actual_s, BoogieSort::Named(_))
            || matches!(expected_s, BoogieSort::Named(_))
        {
            let boxed = self.box_expr(expr, actual_ty);
            self.unbox_expr(boxed, expected_ty)
        } else {
            expr
        }
    }

    #[must_use]
    pub fn quant_binder_type_guard(expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        match ty {
            Ty::Map(_, _) | Ty::IMap(_, _) => Some(BoogieExpr::app("$IsMap", vec![expr.clone()])),
            Ty::Subset { base, .. } | Ty::Ghost(base) => Self::quant_binder_type_guard(expr, base),
            _ => None,
        }
    }

    #[must_use]
    pub fn assumption_only_type_guard(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        if let Some(guard) = Self::quant_binder_type_guard(expr, ty) {
            return Some(guard);
        }
        match ty {
            Ty::Nat if self.has_extreme_predicates => {
                Some(BoogieExpr::app("ORD#IsNat", vec![expr.clone()]))
            }
            Ty::Subset { base, .. } | Ty::Ghost(base) => {
                self.assumption_only_type_guard(expr, base)
            }
            _ => None,
        }
    }

    #[must_use]
    pub fn type_constraint(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.type_constraint_at(expr, ty, 0)
    }

    #[must_use]
    pub fn ty_has_refinement_constraint(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        self.ty_has_refinement_rec(ty, &mut visited)
    }

    fn ty_has_refinement_rec(&self, ty: &Ty, visited: &mut HashSet<(DefId, String)>) -> bool {
        match ty {
            Ty::Bool | Ty::Int | Ty::Real | Ty::Char | Ty::Ordinal | Ty::Field => false,
            Ty::BitVec(w) => *w == 0,
            Ty::Nat
            | Ty::Subset { .. }
            | Ty::Arrow { .. }
            | Ty::Class { .. }
            | Ty::Trait { .. }
            | Ty::Array { .. }
            | Ty::Object { .. }
            | Ty::Opaque { .. }
            | Ty::TypeParam { .. }
            | Ty::Proxy(_)
            | Ty::Error => true,
            Ty::Newtype { id, base, .. } => {
                self.newtypes_by_id
                    .get(id)
                    .is_some_and(|nt| nt.constraint.is_some())
                    || self.ty_has_refinement_rec(base, visited)
            }
            Ty::Seq(inner)
            | Ty::Set(inner)
            | Ty::ISet(inner)
            | Ty::MultiSet(inner)
            | Ty::Ghost(inner) => self.ty_has_refinement_rec(inner, visited),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.ty_has_refinement_rec(k, visited) || self.ty_has_refinement_rec(v, visited)
            }
            Ty::Tuple(elems) => elems.iter().any(|e| self.ty_has_refinement_rec(e, visited)),
            Ty::Datatype { id, args, .. } => {
                if args.iter().any(|a| self.ty_has_refinement_rec(a, visited)) {
                    return true;
                }
                let key = (*id, canonical_ty_list_key(args));
                if !visited.insert(key) {
                    return false;
                }
                let Some(dt) = self.datatypes_by_id.get(id) else {
                    return true;
                };
                if dt.type_params.len() != args.len() {
                    return true;
                }
                let mapping: Vec<(u32, Ty)> = dt
                    .type_params
                    .iter()
                    .zip(args.iter())
                    .map(|(tp, arg)| (tp.id, arg.clone()))
                    .collect();
                for ctor in &dt.ctors {
                    for field in &ctor.params {
                        let inst_ty = if mapping.is_empty() {
                            field.ty.clone()
                        } else {
                            field.ty.substitute_params(&mapping)
                        };
                        if self.ty_has_refinement_rec(&inst_ty, visited) {
                            return true;
                        }
                    }
                }
                false
            }
        }
    }

    #[must_use]
    pub fn assert_type_constraint(
        &self,
        expr: &BoogieExpr,
        src_ty: &Ty,
        dst_ty: &Ty,
    ) -> Option<BoogieExpr> {
        let src = unwrap_ghost_ty(src_ty);
        let dst = unwrap_ghost_ty(dst_ty);
        if !self.ty_has_refinement_constraint(dst) && same_plain_concrete_ty(src, dst) {
            return None;
        }
        self.type_constraint(expr, dst_ty)
    }

    #[allow(clippy::too_many_lines)]
    fn type_constraint_at(&self, expr: &BoogieExpr, ty: &Ty, depth: usize) -> Option<BoogieExpr> {
        match ty {
            Ty::Nat => Some(BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::int(0),
                expr.clone(),
            )),
            Ty::BitVec(0) => Some(BoogieExpr::eq(expr.clone(), BoogieExpr::int(0))),
            Ty::Subset { id, base, .. } => {
                let mut acc = self.type_constraint_at(expr, base, depth);
                if let Some(sub) = self.subsets_by_id.get(id) {
                    let p = BoogieExpr::app(
                        format!("Subset#{}.pred", sub.boogie_name),
                        vec![expr.clone()],
                    );
                    acc = Some(match acc {
                        None => p,
                        Some(prev) => BoogieExpr::and(prev, p),
                    });
                }
                acc
            }
            Ty::Newtype { id, base, .. } => {
                let mut acc = self.type_constraint_at(expr, base, depth);
                if let Some(nt) = self.newtypes_by_id.get(id)
                    && nt.constraint.is_some()
                {
                    let p = BoogieExpr::app(
                        format!("Newtype#{}.pred", nt.boogie_name),
                        vec![expr.clone()],
                    );
                    acc = Some(match acc {
                        None => p,
                        Some(prev) => BoogieExpr::and(prev, p),
                    });
                }
                acc
            }
            Ty::Seq(inner) => self
                .type_constraint_at(
                    &self.unbox_expr(
                        BoogieExpr::app(
                            "Seq#Index",
                            vec![expr.clone(), BoogieExpr::var(format!("$idx_{depth}"))],
                        ),
                        inner,
                    ),
                    inner,
                    depth + 1,
                )
                .map(|elem_c| {
                    let idx_name = format!("$idx_{depth}");
                    let idx_v = BoogieExpr::var(&idx_name);
                    BoogieExpr::forall(
                        vec![(idx_name, BoogieSort::Int)],
                        vec![vec![BoogieExpr::app(
                            "Seq#Index",
                            vec![expr.clone(), idx_v.clone()],
                        )]],
                        None,
                        BoogieExpr::implies(
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_v.clone()),
                                BoogieExpr::bin(
                                    BBinOp::Lt,
                                    idx_v,
                                    BoogieExpr::app("Seq#Length", vec![expr.clone()]),
                                ),
                            ),
                            elem_c,
                        ),
                    )
                }),
            Ty::Datatype { id, args, .. } => self.datatypes_by_id.get(id).map(|dt| {
                if !args.is_empty()
                    && let Some(inst_name) = self
                        .instantiated_dt_is
                        .get(&(*id, canonical_ty_list_key(args)))
                {
                    return BoogieExpr::app(inst_name, vec![expr.clone()]);
                }
                let mut acc =
                    BoogieExpr::app(format!("$Is_{}", dt.boogie_name), vec![expr.clone()]);
                if depth < 4
                    && !args.is_empty()
                    && dt.type_params.len() == args.len()
                    && !dt_is_self_recursive(dt)
                {
                    let mapping: Vec<(u32, Ty)> = dt
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|(tp, arg)| (tp.id, arg.clone()))
                        .collect();
                    for ctor in &dt.ctors {
                        let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
                        for field in &ctor.params {
                            let inst_ty = field.ty.substitute_params(&mapping);
                            if inst_ty == field.ty || &inst_ty == ty {
                                continue;
                            }
                            if matches!(&inst_ty, Ty::Datatype { id: fid, .. } if fid == id) {
                                continue;
                            }
                            let proj = BoogieExpr::app(
                                dt_destructor_name(dt, &field.name),
                                vec![expr.clone()],
                            );
                            let coerced = self.coerce_to_expected_sort(proj, &field.ty, &inst_ty);
                            if let Some(fc) = self.type_constraint_at(&coerced, &inst_ty, depth + 1)
                            {
                                let guarded = BoogieExpr::implies(
                                    BoogieExpr::app(&disc, vec![expr.clone()]),
                                    fc,
                                );
                                acc = BoogieExpr::and(acc, guarded);
                            }
                        }
                    }
                }
                acc
            }),
            Ty::Tuple(elems) if elems.is_empty() || elems.len() >= 2 => {
                let mut acc =
                    BoogieExpr::app(format!("$Is_Tuple{}", elems.len()), vec![expr.clone()]);
                if depth < 4 {
                    for (i, e_ty) in elems.iter().enumerate() {
                        let proj = BoogieExpr::app(
                            format!("_System.Tuple{}._{i}", elems.len()),
                            vec![expr.clone()],
                        );
                        let unboxed = self.unbox_expr(proj.clone(), e_ty);
                        if self.sort_of_ty(e_ty) != BoogieSort::Box {
                            let rt = BoogieExpr::eq(self.box_expr(unboxed.clone(), e_ty), proj);
                            acc = BoogieExpr::and(acc, rt);
                        }
                        if let Some(ec) = self.type_constraint_at(&unboxed, e_ty, depth + 1) {
                            acc = BoogieExpr::and(acc, ec);
                        }
                    }
                }
                Some(acc)
            }
            Ty::Set(elem) | Ty::ISet(elem) if depth < 4 => {
                let bx_name = format!("$bx_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                self.type_constraint_at(&self.unbox_expr(bx_v.clone(), elem), elem, depth + 1)
                    .map(|elem_c| {
                        let mem = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx_v));
                        BoogieExpr::forall(
                            vec![(bx_name, BoogieSort::Box)],
                            vec![vec![mem.clone()]],
                            None,
                            BoogieExpr::implies(mem, elem_c),
                        )
                    })
            }
            Ty::MultiSet(elem) if depth < 4 => {
                let bx_name = format!("$bx_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                self.type_constraint_at(&self.unbox_expr(bx_v.clone(), elem), elem, depth + 1)
                    .map(|elem_c| {
                        let cnt = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx_v));
                        BoogieExpr::forall(
                            vec![(bx_name, BoogieSort::Box)],
                            vec![vec![cnt.clone()]],
                            None,
                            BoogieExpr::implies(
                                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), cnt),
                                elem_c,
                            ),
                        )
                    })
            }
            Ty::Map(k, v) | Ty::IMap(k, v) if depth < 4 => {
                let bx_name = format!("$bx_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                let dom_mem = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Domain", vec![expr.clone()])),
                    Box::new(bx_v.clone()),
                );
                let val_sel = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Elements", vec![expr.clone()])),
                    Box::new(bx_v.clone()),
                );
                let kc = self.type_constraint_at(&self.unbox_expr(bx_v, k), k, depth + 1);
                let vc =
                    self.type_constraint_at(&self.unbox_expr(val_sel.clone(), v), v, depth + 1);
                let conj = match (kc, vc) {
                    (Some(a), Some(b)) => Some(BoogieExpr::and(a, b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                };
                conj.map(|c| {
                    BoogieExpr::forall(
                        vec![(bx_name, BoogieSort::Box)],
                        vec![vec![val_sel], vec![dom_mem.clone()]],
                        None,
                        BoogieExpr::implies(dom_mem, c),
                    )
                })
            }
            Ty::Arrow { params, ret, .. } if depth < 4 && params.len() <= 6 => {
                let mut qvars = Vec::with_capacity(params.len());
                let mut call_args = vec![expr.clone()];
                let mut param_guards = Vec::new();
                for (i, p_ty) in params.iter().enumerate() {
                    let pname = format!("$ap_{depth}_{i}");
                    let pv = BoogieExpr::var(&pname);
                    if let Some(pc) =
                        self.type_constraint_at(&self.unbox_expr(pv.clone(), p_ty), p_ty, depth + 1)
                    {
                        param_guards.push(pc);
                    }
                    qvars.push((pname, BoogieSort::Box));
                    call_args.push(pv);
                }
                let app = BoogieExpr::app(format!("Apply#{}", params.len()), call_args);
                let unboxed_ret = self.unbox_expr(app.clone(), ret);
                self.type_constraint_at(&unboxed_ret, ret, depth + 1)
                    .map(|rc| {
                        let body =
                            if let Some(pg) = param_guards.into_iter().reduce(BoogieExpr::and) {
                                BoogieExpr::implies(pg, rc)
                            } else {
                                rc
                            };
                        if qvars.is_empty() {
                            body
                        } else {
                            BoogieExpr::forall(qvars, vec![vec![app]], None, body)
                        }
                    })
            }
            Ty::Class {
                nullable: false, ..
            }
            | Ty::Array {
                nullable: false, ..
            }
            | Ty::Object { nullable: false } => Some(BoogieExpr::bin(
                BBinOp::Neq,
                expr.clone(),
                BoogieExpr::var("null"),
            )),
            Ty::Trait {
                id,
                nullable: false,
                ..
            } if self.trait_is_ref_trait(*id) => Some(BoogieExpr::bin(
                BBinOp::Neq,
                expr.clone(),
                BoogieExpr::var("null"),
            )),
            Ty::Opaque { .. } if depth < 8 => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    None
                } else {
                    self.type_constraint_at(expr, under, depth + 1)
                }
            }
            _ => None,
        }
    }

    fn ty_is_concrete_runtime_rec(&self, ty: &Ty, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match ty {
            Ty::TypeParam { .. } | Ty::Proxy(_) | Ty::Error => false,
            Ty::Opaque { .. } => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    false
                } else {
                    self.ty_is_concrete_runtime_rec(under, depth + 1)
                }
            }
            Ty::Subset { base, args, .. } => {
                self.ty_is_concrete_runtime_rec(base, depth + 1)
                    && args
                        .iter()
                        .all(|a| self.ty_is_concrete_runtime_rec(a, depth + 1))
            }
            Ty::Newtype { base, .. } => self.ty_is_concrete_runtime_rec(base, depth + 1),
            Ty::Seq(inner)
            | Ty::Set(inner)
            | Ty::ISet(inner)
            | Ty::MultiSet(inner)
            | Ty::Ghost(inner)
            | Ty::Array { elem: inner, .. } => self.ty_is_concrete_runtime_rec(inner, depth + 1),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.ty_is_concrete_runtime_rec(k, depth + 1)
                    && self.ty_is_concrete_runtime_rec(v, depth + 1)
            }
            Ty::Tuple(es) => es
                .iter()
                .all(|e| self.ty_is_concrete_runtime_rec(e, depth + 1)),
            Ty::Arrow { params, ret, .. } => {
                params
                    .iter()
                    .all(|p| self.ty_is_concrete_runtime_rec(p, depth + 1))
                    && self.ty_is_concrete_runtime_rec(ret, depth + 1)
            }
            Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => args
                .iter()
                .all(|a| self.ty_is_concrete_runtime_rec(a, depth + 1)),
            Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Char
            | Ty::Ordinal
            | Ty::Field
            | Ty::BitVec(_)
            | Ty::Object { .. } => true,
        }
    }

    fn norm_ref_ty_key(&self, ty: &Ty, depth: usize) -> String {
        if depth > 16 {
            return canonical_ty_key(ty);
        }
        match ty {
            Ty::Opaque { .. } => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    canonical_ty_key(ty)
                } else {
                    self.norm_ref_ty_key(under, depth + 1)
                }
            }
            Ty::Seq(inner) => format!("Seq({})", self.norm_ref_ty_key(inner, depth + 1)),
            Ty::Set(inner) => format!("Set({})", self.norm_ref_ty_key(inner, depth + 1)),
            Ty::ISet(inner) => format!("ISet({})", self.norm_ref_ty_key(inner, depth + 1)),
            Ty::MultiSet(inner) => format!("MSet({})", self.norm_ref_ty_key(inner, depth + 1)),
            Ty::Ghost(inner) => format!("Ghost({})", self.norm_ref_ty_key(inner, depth + 1)),
            Ty::Map(k, v) => format!(
                "Map({},{})",
                self.norm_ref_ty_key(k, depth + 1),
                self.norm_ref_ty_key(v, depth + 1)
            ),
            Ty::IMap(k, v) => format!(
                "IMap({},{})",
                self.norm_ref_ty_key(k, depth + 1),
                self.norm_ref_ty_key(v, depth + 1)
            ),
            Ty::Array { dims, elem, .. } => {
                format!("Arr({dims},{})", self.norm_ref_ty_key(elem, depth + 1))
            }
            Ty::Tuple(es) => format!(
                "Tup({})",
                es.iter()
                    .map(|e| self.norm_ref_ty_key(e, depth + 1))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Ty::Class { id, args, .. } => format!(
                "Cls({},{})",
                id.0,
                args.iter()
                    .map(|a| self.norm_ref_ty_key(a, depth + 1))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Ty::Trait { id, args, .. } => format!(
                "Tr({},{})",
                id.0,
                args.iter()
                    .map(|a| self.norm_ref_ty_key(a, depth + 1))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Ty::Object { .. } => "Obj".to_owned(),
            Ty::Datatype { id, args, .. } => format!(
                "Dt({},{})",
                id.0,
                args.iter()
                    .map(|a| self.norm_ref_ty_key(a, depth + 1))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Ty::Subset { id, base, args, .. } => format!(
                "Sub({},{},{})",
                id.0,
                self.norm_ref_ty_key(base, depth + 1),
                args.iter()
                    .map(|a| self.norm_ref_ty_key(a, depth + 1))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Ty::Newtype { id, base, .. } => {
                format!("Nt({},{})", id.0, self.norm_ref_ty_key(base, depth + 1))
            }
            Ty::Arrow { kind, params, ret } => format!(
                "Arrow({kind:?},{}->{})",
                params
                    .iter()
                    .map(|p| self.norm_ref_ty_key(p, depth + 1))
                    .collect::<Vec<_>>()
                    .join(","),
                self.norm_ref_ty_key(ret, depth + 1)
            ),
            _ => canonical_ty_key(ty),
        }
    }

    #[must_use]
    pub fn ref_type_tag(&self, ty: &Ty) -> Option<i64> {
        let key = match ty.unwrap_subset_base() {
            Ty::Array { dims, elem, .. } if self.ty_is_concrete_runtime_rec(elem, 0) => {
                format!("Arr:{dims}:{}", self.norm_ref_ty_key(elem, 0))
            }
            Ty::Class { id, args, .. }
                if !args.is_empty()
                    && args.iter().all(|a| self.ty_is_concrete_runtime_rec(a, 0)) =>
            {
                let args_k = args
                    .iter()
                    .map(|a| self.norm_ref_ty_key(a, 0))
                    .collect::<Vec<_>>()
                    .join(",");
                format!("Cls:{}:{args_k}", id.0)
            }
            _ => return None,
        };
        let mut map = self.concrete_ref_type_tags.borrow_mut();
        if let Some(&tag) = map.get(&key) {
            return Some(tag);
        }
        let next = i64::try_from(map.len() + 1).unwrap_or(1);
        let tag = if key.starts_with("Arr:") {
            -(1_000_000 + next)
        } else {
            1_000_000 + next
        };
        map.insert(key, tag);
        Some(tag)
    }

    fn dtype_assumption_at(&self, expr: &BoogieExpr, ty: &Ty, depth: usize) -> Option<BoogieExpr> {
        let base_ty = ty.unwrap_subset_base();
        match base_ty {
            Ty::Set(elem) | Ty::ISet(elem) if depth < 3 => {
                let bx_name = format!("$bx_d_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                let elem_e = self.unbox_expr(bx_v.clone(), elem);
                let da = self.dtype_assumption_at(&elem_e, elem, depth + 1)?;
                let mem = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx_v));
                let triggers = if self.ref_type_tag(elem).is_some() {
                    vec![vec![mem.clone()]]
                } else {
                    vec![vec![mem.clone(), BoogieExpr::app("dtype", vec![elem_e])]]
                };
                Some(BoogieExpr::forall(
                    vec![(bx_name, BoogieSort::Box)],
                    triggers,
                    Some(10),
                    BoogieExpr::implies(mem, da),
                ))
            }
            Ty::Class { id, nullable, .. } => {
                let mut eq = BoogieExpr::eq(
                    BoogieExpr::app("dtype", vec![expr.clone()]),
                    BoogieExpr::int(i64::from(id.0)),
                );
                if let Some(rtag) = self.ref_type_tag(base_ty) {
                    eq = BoogieExpr::and(
                        eq,
                        BoogieExpr::eq(
                            BoogieExpr::app("$RefTypeTag", vec![expr.clone()]),
                            BoogieExpr::int(rtag),
                        ),
                    );
                }
                if *nullable {
                    Some(BoogieExpr::implies(
                        BoogieExpr::neq(expr.clone(), BoogieExpr::var("null")),
                        eq,
                    ))
                } else {
                    Some(eq)
                }
            }
            Ty::Array { dims, nullable, .. } => {
                let mut eq = BoogieExpr::eq(
                    BoogieExpr::app("dtype", vec![expr.clone()]),
                    BoogieExpr::int(-i64::try_from(*dims).unwrap_or(1)),
                );
                if let Some(rtag) = self.ref_type_tag(base_ty) {
                    eq = BoogieExpr::and(
                        eq,
                        BoogieExpr::eq(
                            BoogieExpr::app("$RefTypeTag", vec![expr.clone()]),
                            BoogieExpr::int(rtag),
                        ),
                    );
                }
                if *nullable {
                    Some(BoogieExpr::implies(
                        BoogieExpr::neq(expr.clone(), BoogieExpr::var("null")),
                        eq,
                    ))
                } else {
                    Some(eq)
                }
            }
            _ => None,
        }
    }

    #[must_use]
    pub fn dtype_assumption(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.dtype_assumption_at(expr, ty, 0)
    }

    #[must_use]
    pub fn alloc_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
    ) -> Option<BoogieExpr> {
        self.alloc_constraint_at(expr, ty, heap, 0)
    }

    #[must_use]
    pub fn binder_alloc_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
    ) -> Option<BoogieExpr> {
        if self.is_ref_ty(ty)
            || matches!(
                ty.unwrap_subset_base(),
                Ty::Datatype { id, .. } if self.alloc_datatypes.contains(id)
            )
        {
            self.alloc_constraint(expr, ty, heap)
        } else {
            None
        }
    }

    fn alloc_constraint_at(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
        depth: usize,
    ) -> Option<BoogieExpr> {
        if self.is_ref_ty(ty) {
            return Some(BoogieExpr::or(
                BoogieExpr::eq(expr.clone(), BoogieExpr::var("null")),
                BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![heap.clone(), expr.clone(), BoogieExpr::var("alloc")],
                    )],
                ),
            ));
        }
        if depth >= 4 {
            return None;
        }
        match ty.unwrap_subset_base() {
            Ty::Set(elem) | Ty::ISet(elem) => self
                .is_ref_ty(elem)
                .then(|| BoogieExpr::app("$Alloc#SetRef", vec![heap.clone(), expr.clone()])),
            Ty::Seq(elem) => self
                .is_ref_ty(elem)
                .then(|| BoogieExpr::app("$Alloc#SeqRef", vec![heap.clone(), expr.clone()])),
            Ty::Datatype { id, args, .. } => {
                self.alloc_datatype_constraint(expr, *id, args, heap, depth)
            }
            Ty::Tuple(elems) if elems.is_empty() || elems.len() >= 2 => {
                let mut acc: Option<BoogieExpr> = None;
                for (i, e_ty) in elems.iter().enumerate() {
                    let proj = BoogieExpr::app(
                        format!("_System.Tuple{}._{i}", elems.len()),
                        vec![expr.clone()],
                    );
                    if let Some(ec) = self.alloc_constraint_at(
                        &self.unbox_expr(proj, e_ty),
                        e_ty,
                        heap,
                        depth + 1,
                    ) {
                        acc = Some(match acc {
                            None => ec,
                            Some(prev) => BoogieExpr::and(prev, ec),
                        });
                    }
                }
                acc
            }
            _ => None,
        }
    }

    fn alloc_datatype_constraint(
        &self,
        expr: &BoogieExpr,
        id: DefId,
        args: &[Ty],
        heap: &BoogieExpr,
        depth: usize,
    ) -> Option<BoogieExpr> {
        let dt = self.datatypes_by_id.get(&id)?;
        let mut acc = self.alloc_datatypes.contains(&id).then(|| {
            BoogieExpr::app(
                format!("$Alloc#{}", dt.boogie_name),
                vec![heap.clone(), expr.clone()],
            )
        });
        if !args.is_empty() && dt.type_params.len() == args.len() && !dt_is_self_recursive(dt) {
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .zip(args.iter())
                .map(|(tp, arg)| (tp.id, arg.clone()))
                .collect();
            for ctor in &dt.ctors {
                let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
                for field in &ctor.params {
                    let inst_ty = field.ty.substitute_params(&mapping);
                    if inst_ty == field.ty {
                        continue;
                    }
                    if matches!(&inst_ty, Ty::Datatype { id: fid, .. } if *fid == id) {
                        continue;
                    }
                    let proj =
                        BoogieExpr::app(dt_destructor_name(dt, &field.name), vec![expr.clone()]);
                    let coerced = self.coerce_to_expected_sort(proj, &field.ty, &inst_ty);
                    if let Some(fc) = self.alloc_constraint_at(&coerced, &inst_ty, heap, depth + 1)
                    {
                        let guarded =
                            BoogieExpr::implies(BoogieExpr::app(&disc, vec![expr.clone()]), fc);
                        acc = Some(match acc {
                            None => guarded,
                            Some(prev) => BoogieExpr::and(prev, guarded),
                        });
                    }
                }
            }
        }
        acc
    }

    #[must_use]
    pub fn box_roundtrip_assumption(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        let mut cur = ty;
        while let Ty::Subset { base, .. } | Ty::Ghost(base) = cur {
            cur = base.as_ref();
        }
        let bx = BoogieExpr::var("$bx");
        let qv = vec![("$bx".to_owned(), BoogieSort::Box)];
        match cur {
            Ty::Set(elem) | Ty::ISet(elem) if self.sort_of_ty(elem) != BoogieSort::Box => {
                let mem = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx.clone()));
                let rt = BoogieExpr::eq(self.box_expr(self.unbox_expr(bx.clone(), elem), elem), bx);
                Some(BoogieExpr::forall(
                    qv,
                    vec![vec![mem.clone()]],
                    None,
                    BoogieExpr::implies(mem, rt),
                ))
            }
            Ty::MultiSet(elem) if self.sort_of_ty(elem) != BoogieSort::Box => {
                let cnt = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx.clone()));
                let pos = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), cnt.clone());
                let rt = BoogieExpr::eq(self.box_expr(self.unbox_expr(bx.clone(), elem), elem), bx);
                Some(BoogieExpr::forall(
                    qv,
                    vec![vec![cnt]],
                    None,
                    BoogieExpr::implies(pos, rt),
                ))
            }
            Ty::Map(k, _) | Ty::IMap(k, _) if self.sort_of_ty(k) != BoogieSort::Box => {
                let mem = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Domain", vec![expr.clone()])),
                    Box::new(bx.clone()),
                );
                let rt = BoogieExpr::eq(self.box_expr(self.unbox_expr(bx.clone(), k), k), bx);
                Some(BoogieExpr::forall(
                    qv,
                    vec![vec![mem.clone()]],
                    None,
                    BoogieExpr::implies(mem, rt),
                ))
            }
            Ty::Seq(elem)
                if matches!(elem.unwrap_subset_base(), Ty::Opaque { .. })
                    && self.sort_of_ty(elem) != BoogieSort::Box =>
            {
                let contains = BoogieExpr::app("Seq#Contains", vec![expr.clone(), bx.clone()]);
                let rt = BoogieExpr::eq(self.box_expr(self.unbox_expr(bx.clone(), elem), elem), bx);
                Some(BoogieExpr::forall(
                    qv,
                    vec![vec![contains.clone()]],
                    None,
                    BoogieExpr::implies(contains, rt),
                ))
            }
            _ => None,
        }
    }

    pub fn ensure_tuple_arity(&mut self, arity: usize) {
        if arity == 0 || arity >= 2 {
            self.tuple_arities.insert(arity);
        }
    }

    #[must_use]
    pub fn is_no_references_ty(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Char
            | Ty::Ordinal
            | Ty::BitVec(_)
            | Ty::Field
            | Ty::Error => true,
            Ty::Subset { base, .. }
            | Ty::Newtype { base, .. }
            | Ty::Seq(base)
            | Ty::Set(base)
            | Ty::ISet(base)
            | Ty::MultiSet(base)
            | Ty::Ghost(base) => self.is_no_references_ty(base),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.is_no_references_ty(k) && self.is_no_references_ty(v)
            }
            Ty::Tuple(elems) => elems.iter().all(|e| self.is_no_references_ty(e)),
            Ty::TypeParam { id, .. } => self.active_type_param_tys.get(id).map_or_else(
                || self.no_ref_type_params.contains(id),
                |arg| self.is_no_references_ty(arg),
            ),
            Ty::Opaque { id, args, .. } => {
                self.no_ref_opaques.contains(id) && args.iter().all(|a| self.is_no_references_ty(a))
            }
            Ty::Datatype { id, args, .. } => {
                !self.alloc_datatypes.contains(id)
                    && args.iter().all(|a| self.is_no_references_ty(a))
            }
            Ty::Object { .. }
            | Ty::Class { .. }
            | Ty::Array { .. }
            | Ty::Trait { .. }
            | Ty::Arrow { .. }
            | Ty::Proxy(_) => false,
        }
    }

    pub fn ensure_is_alloc_box_decl(&mut self) {
        if self.is_alloc_box_emitted {
            return;
        }
        self.is_alloc_box_emitted = true;
        let fn_name = "$IsAllocBox".to_owned();
        let uses = vec![fn_name.clone()];
        self.decls.push(BoogieDecl::Function {
            name: fn_name.clone(),
            params: vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("bx".to_owned(), BoogieSort::Box),
            ],
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });
        let h = BoogieExpr::var("h");
        let k = BoogieExpr::var("k");
        let bx = BoogieExpr::var("bx");
        let heap_succ = BoogieExpr::app("$HeapSucc", vec![h.clone(), k.clone()]);
        let is_h = BoogieExpr::app(&fn_name, vec![h, bx.clone()]);
        let is_k = BoogieExpr::app(&fn_name, vec![k, bx]);
        self.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("h".to_owned(), BoogieSort::Heap),
                    ("k".to_owned(), BoogieSort::Heap),
                    ("bx".to_owned(), BoogieSort::Box),
                ],
                vec![vec![heap_succ.clone(), is_h.clone()]],
                None,
                BoogieExpr::implies(BoogieExpr::and(heap_succ, is_h), is_k),
            ),
            uses: uses.clone(),
        });
        let h2 = BoogieExpr::var("h");
        let r = BoogieExpr::var("r");
        let boxed_r = BoogieExpr::app("Box_Ref", vec![r.clone()]);
        let alloc_r = BoogieExpr::or(
            BoogieExpr::eq(r.clone(), BoogieExpr::var("null")),
            BoogieExpr::app(
                "Unbox_Bool",
                vec![BoogieExpr::app(
                    "read",
                    vec![h2.clone(), r, BoogieExpr::var("alloc")],
                )],
            ),
        );
        self.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("h".to_owned(), BoogieSort::Heap),
                    ("r".to_owned(), BoogieSort::Ref),
                ],
                vec![vec![BoogieExpr::app(
                    &fn_name,
                    vec![h2.clone(), boxed_r.clone()],
                )]],
                None,
                BoogieExpr::bin(
                    BBinOp::Equiv,
                    BoogieExpr::app(&fn_name, vec![h2, boxed_r]),
                    alloc_r,
                ),
            ),
            uses,
        });
    }
}

/// Lower a rewritten Dafny HIR program into a Boogie 3.5.5 [`BoogieProgram`].
#[must_use]
pub fn translate_to_boogie(program: &RewrittenProgram, opts: &DafnyOptions) -> BoogieProgram {
    let mut ctx = LowerCtx::new(program, opts);
    decls::lower_all_declarations(&mut ctx);
    let prelude_text = if opts.bprint.is_some() {
        preprocess_prelude(opts.unicode_char, opts.prelude.as_deref())
    } else {
        String::new()
    };
    BoogieProgram {
        prelude_text,
        core_decl_count: ctx.core_decl_count,
        decls: ctx.decls,
        procs: ctx.procs,
    }
}

pub(crate) fn canonical_ty_key(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "B".to_owned(),
        Ty::Int => "I".to_owned(),
        Ty::Nat => "N".to_owned(),
        Ty::Real => "R".to_owned(),
        Ty::Char => "C".to_owned(),
        Ty::Ordinal => "Ord".to_owned(),
        Ty::Field => "Fld".to_owned(),
        Ty::Error => "Err".to_owned(),
        Ty::BitVec(w) => format!("BV{w}"),
        Ty::Object { nullable } => format!("Obj({nullable})"),
        Ty::Seq(inner) => format!("Seq({})", canonical_ty_key(inner)),
        Ty::Set(inner) => format!("Set({})", canonical_ty_key(inner)),
        Ty::ISet(inner) => format!("ISet({})", canonical_ty_key(inner)),
        Ty::MultiSet(inner) => format!("MSet({})", canonical_ty_key(inner)),
        Ty::Ghost(inner) => format!("Ghost({})", canonical_ty_key(inner)),
        Ty::Map(k, v) => format!("Map({},{})", canonical_ty_key(k), canonical_ty_key(v)),
        Ty::IMap(k, v) => format!("IMap({},{})", canonical_ty_key(k), canonical_ty_key(v)),
        Ty::Array {
            dims,
            elem,
            nullable,
        } => format!("Arr({dims},{nullable},{})", canonical_ty_key(elem)),
        Ty::Tuple(es) => format!("Tup({})", canonical_ty_list_key(es)),
        Ty::Arrow { kind, params, ret } => format!(
            "Arrow({kind:?},{}->{})",
            canonical_ty_list_key(params),
            canonical_ty_key(ret)
        ),
        Ty::Datatype { id, args, .. } => {
            format!("Dt({},{})", id.0, canonical_ty_list_key(args))
        }
        Ty::Subset { id, base, args, .. } => format!(
            "Sub({},{},{})",
            id.0,
            canonical_ty_key(base),
            canonical_ty_list_key(args)
        ),
        Ty::Newtype { id, base, .. } => format!("Nt({},{})", id.0, canonical_ty_key(base)),
        Ty::Opaque { id, args, .. } => {
            format!("Op({},{})", id.0, canonical_ty_list_key(args))
        }
        Ty::Class {
            id, args, nullable, ..
        } => format!("Cls({},{nullable},{})", id.0, canonical_ty_list_key(args)),
        Ty::Trait {
            id, args, nullable, ..
        } => format!("Tr({},{nullable},{})", id.0, canonical_ty_list_key(args)),
        Ty::TypeParam { id, .. } => format!("Tp({id})"),
        Ty::Proxy(id) => format!("Px({id})"),
    }
}

pub(crate) fn canonical_ty_list_key(tys: &[Ty]) -> String {
    tys.iter()
        .map(canonical_ty_key)
        .collect::<Vec<_>>()
        .join(",")
}

fn ty_mentions_def(ty: &Ty, target: DefId) -> bool {
    match ty {
        Ty::Datatype { id, args, .. }
        | Ty::Opaque { id, args, .. }
        | Ty::Class { id, args, .. }
        | Ty::Trait { id, args, .. } => {
            *id == target || args.iter().any(|a| ty_mentions_def(a, target))
        }
        Ty::Subset { id, base, args, .. } => {
            *id == target
                || ty_mentions_def(base, target)
                || args.iter().any(|a| ty_mentions_def(a, target))
        }
        Ty::Newtype { id, base, .. } => *id == target || ty_mentions_def(base, target),
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner)
        | Ty::Array { elem: inner, .. } => ty_mentions_def(inner, target),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_mentions_def(k, target) || ty_mentions_def(v, target),
        Ty::Tuple(es) => es.iter().any(|e| ty_mentions_def(e, target)),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| ty_mentions_def(p, target)) || ty_mentions_def(ret, target)
        }
        _ => false,
    }
}

fn dt_is_self_recursive(dt: &DatatypeHir) -> bool {
    dt.ctors
        .iter()
        .any(|ctor| ctor.params.iter().any(|f| ty_mentions_def(&f.ty, dt.id)))
}

fn unwrap_ghost_ty(ty: &Ty) -> &Ty {
    let mut cur = ty;
    while let Ty::Ghost(inner) = cur {
        cur = inner;
    }
    cur
}

fn ty_is_concrete_without_opaque(ty: &Ty) -> bool {
    match ty {
        Ty::TypeParam { .. } | Ty::Error | Ty::Opaque { .. } | Ty::Proxy(_) => false,
        Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            args.iter().all(ty_is_concrete_without_opaque)
        }
        Ty::Subset { base, args, .. } => {
            ty_is_concrete_without_opaque(base) && args.iter().all(ty_is_concrete_without_opaque)
        }
        Ty::Newtype { base, .. }
        | Ty::Seq(base)
        | Ty::Set(base)
        | Ty::ISet(base)
        | Ty::MultiSet(base)
        | Ty::Ghost(base)
        | Ty::Array { elem: base, .. } => ty_is_concrete_without_opaque(base),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_is_concrete_without_opaque(k) && ty_is_concrete_without_opaque(v)
        }
        Ty::Tuple(elems) => elems.iter().all(ty_is_concrete_without_opaque),
        Ty::Arrow { params, ret, .. } => {
            params.iter().all(ty_is_concrete_without_opaque) && ty_is_concrete_without_opaque(ret)
        }
        _ => true,
    }
}

fn same_plain_concrete_ty(src: &Ty, dst: &Ty) -> bool {
    match (src, dst) {
        (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        ) => id1 == id2 && a1 == a2 && a1.iter().all(ty_is_concrete_without_opaque),
        (Ty::Tuple(e1), Ty::Tuple(e2)) => {
            e1.len() == e2.len() && e1 == e2 && e1.iter().all(ty_is_concrete_without_opaque)
        }
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => a == b && ty_is_concrete_without_opaque(a),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            k1 == k2
                && v1 == v2
                && ty_is_concrete_without_opaque(k1)
                && ty_is_concrete_without_opaque(v1)
        }
        _ => false,
    }
}
