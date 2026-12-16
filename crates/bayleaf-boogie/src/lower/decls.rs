use std::collections::{HashMap, HashSet};

use bayleaf_resolve::{DatatypeHir, FunctionHir, MethodHir, SubsetTypeHir, Ty};

use crate::ast::{BBinOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::LowerCtx;
use crate::lower::expr::{collect_used_tuple_arities, emit_wf_cmds, lower_expr, wf_expr};
use crate::lower::stmt::{emit_proc_wf, lower_method_impl};

pub fn lower_all_declarations(ctx: &mut LowerCtx<'_>) {
    collect_tuple_arities_in_program(ctx);
    emit_opaque_sorts(ctx);
    emit_datatypes(ctx);
    emit_tuples(ctx);
    emit_subsets(ctx);
    emit_consts(ctx);
    emit_functions(ctx);
    emit_methods(ctx);
}

fn collect_tuple_arities_in_program(ctx: &mut LowerCtx<'_>) {
    let mut arities = HashSet::new();
    for f in &ctx.prog.program.functions {
        for p in &f.params {
            collect_ty_tuples(&p.ty, &mut arities);
        }
        collect_ty_tuples(&f.return_ty, &mut arities);
        if let Some(b) = &f.body {
            collect_used_tuple_arities(b, &mut arities);
        }
        for r in &f.requires {
            collect_used_tuple_arities(&r.expr, &mut arities);
        }
        for e in &f.ensures {
            collect_used_tuple_arities(&e.expr, &mut arities);
        }
    }
    for m in &ctx.prog.program.methods {
        for p in &m.params {
            collect_ty_tuples(&p.ty, &mut arities);
        }
        for r in &m.returns {
            collect_ty_tuples(&r.ty, &mut arities);
        }
        for r in &m.requires {
            collect_used_tuple_arities(&r.expr, &mut arities);
        }
        for e in &m.ensures {
            collect_used_tuple_arities(&e.expr, &mut arities);
        }
    }
    ctx.tuple_arities = arities;
}

fn collect_ty_tuples(ty: &Ty, out: &mut HashSet<usize>) {
    match ty {
        Ty::Tuple(elems) => {
            if elems.len() >= 2 {
                out.insert(elems.len());
            }
            for e in elems {
                collect_ty_tuples(e, out);
            }
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => collect_ty_tuples(t, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_tuples(k, out);
            collect_ty_tuples(v, out);
        }
        Ty::Datatype { args, .. } | Ty::Subset { args, .. } | Ty::Opaque { args, .. } => {
            for a in args {
                collect_ty_tuples(a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_ty_tuples(p, out);
            }
            collect_ty_tuples(ret, out);
        }
        _ => {}
    }
}

fn emit_opaque_sorts(ctx: &mut LowerCtx<'_>) {
    for op in &ctx.prog.program.opaques {
        let sort_name = format!("Opaque.{}", op.name);
        ctx.decls.push(BoogieDecl::Sort(sort_name.clone()));
        let sort = BoogieSort::Named(sort_name.clone());
        let box_fn = format!("Box_{sort_name}");
        let unbox_fn = format!("Unbox_{sort_name}");
        let uses = vec![sort_name, box_fn.clone(), unbox_fn.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: box_fn.clone(),
            params: vec![("x".to_owned(), sort.clone())],
            ret: BoogieSort::Box,
            body: None,
            uses: uses.clone(),
        });
        ctx.decls.push(BoogieDecl::Function {
            name: unbox_fn.clone(),
            params: vec![("b".to_owned(), BoogieSort::Box)],
            ret: sort.clone(),
            body: None,
            uses: uses.clone(),
        });
        let x = BoogieExpr::var("x");
        let bx = BoogieExpr::app(&box_fn, vec![x.clone()]);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), sort)],
                vec![vec![bx.clone()]],
                None,
                BoogieExpr::eq(BoogieExpr::app(&unbox_fn, vec![bx]), x),
            ),
            uses,
        });
    }
}

#[allow(clippy::too_many_lines)]
fn emit_datatypes(ctx: &mut LowerCtx<'_>) {
    let datatypes: Vec<DatatypeHir> = ctx.prog.program.datatypes.clone();
    for dt in datatypes {
        let is_name = format!("$Is_{}", dt.boogie_name);
        let dt_uses = vec![dt.boogie_name.clone(), is_name.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: is_name.clone(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: dt_uses.clone(),
        });

        let mut ctor_names = Vec::with_capacity(dt.ctors.len());
        let mut disc_names = Vec::with_capacity(dt.ctors.len());
        let mut all_fields: Vec<(String, BoogieSort)> = Vec::new();
        let mut seen_fields = HashSet::new();

        for ctor in &dt.ctors {
            let c_fn = format!("{}.{}", dt.boogie_name, ctor.name);
            let ctor_disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
            ctor_names.push(c_fn.clone());
            disc_names.push(ctor_disc.clone());

            let params: Vec<(String, BoogieSort)> = ctor
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let s = ctx.sort_of_ty(&p.ty);
                    if seen_fields.insert(p.name.clone()) {
                        all_fields.push((p.name.clone(), s.clone()));
                    }
                    (format!("a{i}"), s)
                })
                .collect();

            let mut c_uses = dt_uses.clone();
            c_uses.push(c_fn.clone());
            c_uses.push(ctor_disc.clone());

            if ctor.params.is_empty() {
                ctx.decls.push(BoogieDecl::Const {
                    name: c_fn,
                    sort: BoogieSort::Datatype,
                    unique: false,
                    uses: c_uses.clone(),
                });
            } else {
                ctx.decls.push(BoogieDecl::Function {
                    name: c_fn,
                    params,
                    ret: BoogieSort::Datatype,
                    body: None,
                    uses: c_uses.clone(),
                });
            }

            ctx.decls.push(BoogieDecl::Function {
                name: ctor_disc,
                params: vec![("d".to_owned(), BoogieSort::Datatype)],
                ret: BoogieSort::Bool,
                body: None,
                uses: c_uses.clone(),
            });
        }

        // Destructors shared across constructors by field name
        for (fname, fsort) in &all_fields {
            let dest_fn = format!("{}.{}", dt.boogie_name, fname);
            let mut f_uses = dt_uses.clone();
            f_uses.push(dest_fn.clone());
            ctx.decls.push(BoogieDecl::Function {
                name: dest_fn,
                params: vec![("d".to_owned(), BoogieSort::Datatype)],
                ret: fsort.clone(),
                body: None,
                uses: f_uses,
            });
        }

        // Constructor axioms: discriminator, $Is_DT, injectivity, DtRank
        for (c_idx, ctor) in dt.ctors.iter().enumerate() {
            let c_fn = &ctor_names[c_idx];
            let disc_fn = &disc_names[c_idx];
            let arg_vars: Vec<(String, BoogieSort)> = ctor
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (format!("$a{i}"), ctx.sort_of_ty(&p.ty)))
                .collect();
            let arg_exprs: Vec<BoogieExpr> =
                arg_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
            let ctor_term = if ctor.params.is_empty() {
                BoogieExpr::var(c_fn)
            } else {
                BoogieExpr::app(c_fn, arg_exprs.clone())
            };

            let mut fact = BoogieExpr::app(disc_fn, vec![ctor_term.clone()]);
            for (o_idx, o_disc) in disc_names.iter().enumerate() {
                if o_idx != c_idx {
                    fact = BoogieExpr::and(
                        fact,
                        BoogieExpr::not(BoogieExpr::app(o_disc, vec![ctor_term.clone()])),
                    );
                }
            }
            for (f_idx, field) in ctor.params.iter().enumerate() {
                let dest_fn = format!("{}.{}", dt.boogie_name, field.name);
                let proj = BoogieExpr::app(&dest_fn, vec![ctor_term.clone()]);
                fact = BoogieExpr::and(fact, BoogieExpr::eq(proj, arg_exprs[f_idx].clone()));
                if ctx.sort_of_ty(&field.ty) == BoogieSort::Datatype {
                    fact = BoogieExpr::and(
                        fact,
                        BoogieExpr::bin(
                            BBinOp::Lt,
                            BoogieExpr::app("DtRank", vec![arg_exprs[f_idx].clone()]),
                            BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
                        ),
                    );
                } else if ctx.sort_of_ty(&field.ty) == BoogieSort::Seq {
                    fact = BoogieExpr::and(
                        fact,
                        BoogieExpr::bin(
                            BBinOp::Lt,
                            BoogieExpr::app("Seq#Rank", vec![arg_exprs[f_idx].clone()]),
                            BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
                        ),
                    );
                }
            }

            // $Is_DT propagation
            let mut prem = BoogieExpr::BoolLit(true);
            for (f_idx, field) in ctor.params.iter().enumerate() {
                if let Some(c) = ctx.type_constraint(&arg_exprs[f_idx], &field.ty) {
                    prem = BoogieExpr::and(prem, c);
                }
            }
            let is_term = BoogieExpr::app(&is_name, vec![ctor_term.clone()]);

            if arg_vars.is_empty() {
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: fact,
                    uses: dt_uses.clone(),
                });
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: is_term,
                    uses: dt_uses.clone(),
                });
            } else {
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars.clone(),
                        vec![vec![ctor_term.clone()]],
                        None,
                        fact,
                    ),
                    uses: dt_uses.clone(),
                });
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars.clone(),
                        vec![vec![ctor_term.clone()]],
                        None,
                        BoogieExpr::implies(prem, is_term),
                    ),
                    uses: dt_uses.clone(),
                });
                // LitDt propagation through constructor
                let lit_args: Vec<BoogieExpr> = ctor
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| ctx.lit_wrap(arg_exprs[i].clone(), &p.ty))
                    .collect();
                let lit_ctor = BoogieExpr::app("LitDt", vec![ctor_term]);
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars,
                        vec![vec![lit_ctor.clone()]],
                        None,
                        BoogieExpr::eq(lit_ctor, BoogieExpr::app(c_fn, lit_args)),
                    ),
                    uses: dt_uses.clone(),
                });
            }
        }

        // Exhaustiveness + field constraints under $Is_DT(d)
        let d = BoogieExpr::var("d");
        let mut disj = BoogieExpr::BoolLit(false);
        for dn in &disc_names {
            disj = BoogieExpr::or(disj, BoogieExpr::app(dn, vec![d.clone()]));
        }
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(&is_name, vec![d.clone()])]],
                None,
                BoogieExpr::implies(BoogieExpr::app(&is_name, vec![d]), disj),
            ),
            uses: dt_uses.clone(),
        });

        // Disjointness & reconstruction: if is#C(d), d == C(d.f0, ...)
        for (c_idx, ctor) in dt.ctors.iter().enumerate() {
            let dvar = BoogieExpr::var("d");
            let disc_expr = BoogieExpr::app(&disc_names[c_idx], vec![dvar.clone()]);
            let mut eqs = BoogieExpr::BoolLit(true);
            for (o_idx, o_disc) in disc_names.iter().enumerate() {
                if o_idx != c_idx {
                    eqs = BoogieExpr::and(
                        eqs,
                        BoogieExpr::not(BoogieExpr::app(o_disc, vec![dvar.clone()])),
                    );
                }
            }
            let reconstructed = if ctor.params.is_empty() {
                BoogieExpr::var(&ctor_names[c_idx])
            } else {
                let fields: Vec<BoogieExpr> = ctor
                    .params
                    .iter()
                    .map(|p| {
                        BoogieExpr::app(
                            format!("{}.{}", dt.boogie_name, p.name),
                            vec![dvar.clone()],
                        )
                    })
                    .collect();
                BoogieExpr::app(&ctor_names[c_idx], fields)
            };
            eqs = BoogieExpr::and(eqs, BoogieExpr::eq(dvar.clone(), reconstructed));
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    vec![("d".to_owned(), BoogieSort::Datatype)],
                    vec![vec![disc_expr.clone()]],
                    None,
                    BoogieExpr::implies(disc_expr, eqs),
                ),
                uses: dt_uses.clone(),
            });

            // Field type constraints when $Is_DT(d) && is#C(d)
            for field in &ctor.params {
                let f_expr = BoogieExpr::app(
                    format!("{}.{}", dt.boogie_name, field.name),
                    vec![dvar.clone()],
                );
                if let Some(fc) = ctx.type_constraint(&f_expr, &field.ty) {
                    ctx.decls.push(BoogieDecl::Axiom {
                        expr: BoogieExpr::forall(
                            vec![("d".to_owned(), BoogieSort::Datatype)],
                            vec![vec![f_expr]],
                            None,
                            BoogieExpr::implies(
                                BoogieExpr::and(
                                    BoogieExpr::app(&is_name, vec![dvar.clone()]),
                                    BoogieExpr::app(&disc_names[c_idx], vec![dvar.clone()]),
                                ),
                                fc,
                            ),
                        ),
                        uses: dt_uses.clone(),
                    });
                }
            }
        }
    }
}

fn emit_tuples(ctx: &mut LowerCtx<'_>) {
    let arities: Vec<usize> = ctx.tuple_arities.iter().copied().collect();
    for arity in arities {
        let dt_name = format!("_System.Tuple{arity}");
        let ctor_name = format!("#_System._tuple#{arity}._#Make{arity}");
        let is_name = format!("$Is_Tuple{arity}");
        let uses = vec![dt_name.clone(), ctor_name.clone(), is_name.clone()];

        let params: Vec<(String, BoogieSort)> = (0..arity)
            .map(|i| (format!("a{i}"), BoogieSort::Box))
            .collect();
        ctx.decls.push(BoogieDecl::Function {
            name: ctor_name.clone(),
            params,
            ret: BoogieSort::Datatype,
            body: None,
            uses: uses.clone(),
        });
        ctx.decls.push(BoogieDecl::Function {
            name: is_name,
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });
        for i in 0..arity {
            let proj = format!("{dt_name}._{i}");
            ctx.decls.push(BoogieDecl::Function {
                name: proj,
                params: vec![("d".to_owned(), BoogieSort::Datatype)],
                ret: BoogieSort::Box,
                body: None,
                uses: uses.clone(),
            });
        }
        let vars: Vec<(String, BoogieSort)> = (0..arity)
            .map(|i| (format!("$t{i}"), BoogieSort::Box))
            .collect();
        let arg_exprs: Vec<BoogieExpr> = vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let ctor_app = BoogieExpr::app(&ctor_name, arg_exprs.clone());
        let mut conj = BoogieExpr::BoolLit(true);
        for (i, arg) in arg_exprs.iter().enumerate() {
            let proj = BoogieExpr::app(format!("{dt_name}._{i}"), vec![ctor_app.clone()]);
            conj = BoogieExpr::and(conj, BoogieExpr::eq(proj, arg.clone()));
        }
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(vars, vec![vec![ctor_app]], None, conj),
            uses,
        });
    }
}

fn emit_subsets(ctx: &mut LowerCtx<'_>) {
    let subsets: Vec<SubsetTypeHir> = ctx.prog.program.subsets.clone();
    for sub in subsets {
        let pred_fn = format!("Subset#{}.pred", sub.boogie_name);
        let base_sort = ctx.sort_of_ty(&sub.base);
        let env = HashMap::from([(sub.binder.id, BoogieExpr::var(&sub.binder.name))]);
        let body = lower_expr(ctx, &sub.constraint, &env, None);
        ctx.decls.push(BoogieDecl::Function {
            name: pred_fn.clone(),
            params: vec![(sub.binder.name.clone(), base_sort)],
            ret: BoogieSort::Bool,
            body: Some(body),
            uses: vec![pred_fn],
        });
    }
}

fn emit_consts(ctx: &mut LowerCtx<'_>) {
    let consts = ctx.prog.program.consts.clone();
    for c in consts {
        let sort = ctx.sort_of_ty(&c.ty);
        let uses = vec![c.boogie_name.clone()];
        ctx.decls.push(BoogieDecl::Const {
            name: c.boogie_name.clone(),
            sort,
            unique: false,
            uses: uses.clone(),
        });
        let c_var = BoogieExpr::var(&c.boogie_name);
        if let Some(tc) = ctx.type_constraint(&c_var, &c.ty) {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: tc,
                uses: uses.clone(),
            });
        }
        if let Some(init) = &c.init {
            let env = HashMap::new();
            let rhs = lower_expr(ctx, init, &env, None);
            if !c.is_opaque {
                let eq = ctx.eq_expr(c_var, rhs.clone(), &c.ty);
                ctx.decls.push(BoogieDecl::Axiom { expr: eq, uses });
            }
            if !c.is_axiom {
                let mut cmds = Vec::new();
                let mut wf_guards = Vec::new();
                wf_expr(ctx, init, &env, None, &mut wf_guards);
                emit_wf_cmds(ctx, wf_guards, &mut cmds);
                if let Some(tc) = ctx.type_constraint(&rhs, &c.ty) {
                    let meta = ctx.alloc_assert(
                        init.span,
                        None,
                        format!("constant initializer must satisfy type '{}'", c.ty),
                        "well-formedness",
                    );
                    cmds.push(BoogieCmd::Assert(meta, tc));
                }
                if !cmds.is_empty() {
                    ctx.procs.push(BoogieProc {
                        name: format!("CheckWellformed$${}", c.boogie_name),
                        verbose_name: format!("{} (well-formedness)", c.name),
                        member_name: c.name,
                        kind: "well-formedness",
                        file_id: c.file_id,
                        is_included: c.is_included,
                        span: c.span,
                        params: Vec::new(),
                        locals: Vec::new(),
                        body: cmds,
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn emit_functions(ctx: &mut LowerCtx<'_>) {
    let funcs: Vec<FunctionHir> = ctx.prog.program.functions.clone();
    for f in funcs {
        let mut params: Vec<(String, BoogieSort)> = Vec::new();
        let mut param_vars: Vec<(String, BoogieSort)> = Vec::new();
        let mut env = HashMap::new();

        if f.is_recursive {
            params.push(("$ly".to_owned(), BoogieSort::LayerType));
        }
        if let Some(tp) = &f.this_param {
            let pname = format!("v_{}", tp.id.0);
            let psort = ctx.sort_of_ty(&tp.ty);
            params.push((pname.clone(), psort.clone()));
            param_vars.push((pname.clone(), psort));
            env.insert(tp.id, BoogieExpr::var(pname));
        }
        for p in &f.params {
            let pname = format!("v_{}", p.id.0);
            let psort = ctx.sort_of_ty(&p.ty);
            params.push((pname.clone(), psort.clone()));
            param_vars.push((pname.clone(), psort));
            env.insert(p.id, BoogieExpr::var(pname));
        }

        let ret_sort = ctx.sort_of_ty(&f.return_ty);
        let uses = vec![f.boogie_name.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: f.boogie_name.clone(),
            params: params.clone(),
            ret: ret_sort,
            body: None,
            uses: uses.clone(),
        });

        let can_call = format!("{}#canCall", f.boogie_name);
        ctx.decls.push(BoogieDecl::Function {
            name: can_call.clone(),
            params: param_vars.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let req_fn = format!("{}#requires", f.boogie_name);
        ctx.decls.push(BoogieDecl::Function {
            name: req_fn.clone(),
            params: param_vars.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let reveal_name = format!("reveal_{}", f.boogie_name);
        if f.is_opaque {
            ctx.decls.push(BoogieDecl::Const {
                name: reveal_name.clone(),
                sort: BoogieSort::Bool,
                unique: false,
                uses: uses.clone(),
            });
        }

        let arg_exprs: Vec<BoogieExpr> =
            param_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let can_call_app = BoogieExpr::app(&can_call, arg_exprs.clone());
        let req_app = BoogieExpr::app(&req_fn, arg_exprs.clone());

        let mut req_conj = BoogieExpr::BoolLit(true);
        for p in &f.params {
            if let Some(c) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty) {
                req_conj = BoogieExpr::and(req_conj, c);
            }
        }
        for req in &f.requires {
            req_conj = BoogieExpr::and(req_conj, lower_expr(ctx, &req.expr, &env, None));
        }

        let ly_var = BoogieExpr::var("$ly");
        let ls_ly = BoogieExpr::app("$LS", vec![ly_var.clone()]);
        let f_call_with_ly = |ly: Option<BoogieExpr>, args: Vec<BoogieExpr>| {
            let mut full = Vec::new();
            if let Some(l) = ly {
                full.push(l);
            }
            full.extend(args);
            BoogieExpr::app(&f.boogie_name, full)
        };

        // #requires axiom + #requires ==> #canCall
        if param_vars.is_empty() {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::eq(req_app.clone(), req_conj),
                uses: uses.clone(),
            });
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::implies(req_app, can_call_app.clone()),
                uses: uses.clone(),
            });
        } else {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    param_vars.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::eq(req_app.clone(), req_conj.clone()),
                ),
                uses: uses.clone(),
            });
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    param_vars.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::implies(req_app, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
            // Also trigger `#canCall` directly on valid calls so functions with satisfied
            // preconditions reduce in callers/lemmas even without explicit `#requires` calls.
            let direct_call =
                f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), arg_exprs.clone());
            let direct_qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    direct_qvars,
                    vec![vec![direct_call]],
                    None,
                    BoogieExpr::implies(req_conj, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
        }

        // Layer / fuel synonym axioms for recursive functions
        if f.is_recursive {
            let mut ls_vars = vec![("$ly".to_owned(), BoogieSort::LayerType)];
            ls_vars.extend(param_vars.clone());
            let f_step = f_call_with_ly(Some(ls_ly.clone()), arg_exprs.clone());
            let f_layer = f_call_with_ly(Some(ly_var.clone()), arg_exprs.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    ls_vars.clone(),
                    vec![vec![f_step.clone()]],
                    None,
                    BoogieExpr::eq(f_step, f_layer.clone()),
                ),
                uses: uses.clone(),
            });
            let f_bot = f_call_with_ly(
                Some(BoogieExpr::app("AsFuelBottom", vec![ly_var.clone()])),
                arg_exprs.clone(),
            );
            let f_zero = f_call_with_ly(Some(BoogieExpr::var("$LZ")), arg_exprs.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    ls_vars,
                    vec![vec![f_bot]],
                    None,
                    BoogieExpr::eq(f_layer, f_zero),
                ),
                uses: uses.clone(),
            });
        }

        // Consequence axiom (ensures + return type constraint)
        let f_conseq_call =
            f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), arg_exprs.clone());
        let mut ens_env = env.clone();
        if let Some(rv) = &f.return_var {
            ens_env.insert(rv.id, f_conseq_call.clone());
        }
        let mut conseq = ctx
            .type_constraint(&f_conseq_call, &f.return_ty)
            .unwrap_or(BoogieExpr::BoolLit(true));
        for ens in &f.ensures {
            conseq = BoogieExpr::and(conseq, lower_expr(ctx, &ens.expr, &ens_env, None));
        }
        if !matches!(conseq, BoogieExpr::BoolLit(true)) {
            let axiom_body = BoogieExpr::implies(can_call_app.clone(), conseq);
            let qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            let expr = if qvars.is_empty() {
                axiom_body
            } else {
                BoogieExpr::forall(qvars, vec![vec![f_conseq_call]], None, axiom_body)
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr,
                uses: uses.clone(),
            });
        }

        // Definition axiom (for functions with a body)
        if let Some(body) = &f.body {
            let reveal_guard = if f.is_opaque {
                BoogieExpr::var(&reveal_name)
            } else {
                BoogieExpr::BoolLit(true)
            };
            let def_lhs = f_call_with_ly(f.is_recursive.then(|| ls_ly.clone()), arg_exprs);
            ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
            let body_expr = lower_expr(ctx, body, &env, f.is_recursive.then(|| ly_var.clone()));
            ctx.def_rec_scc = None;
            let eq = ctx.eq_expr(def_lhs.clone(), body_expr, &f.return_ty);
            let def_body =
                BoogieExpr::implies(BoogieExpr::and(reveal_guard.clone(), can_call_app), eq);

            let qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            let def_axiom = if qvars.is_empty() {
                def_body
            } else {
                BoogieExpr::forall(qvars, vec![vec![def_lhs]], None, def_body)
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: def_axiom,
                uses: uses.clone(),
            });

            // Literal unrolling axiom for recursive functions (matches Dafny's `{ F($LS($ly), Lit(...)) }`)
            if f.is_recursive && !param_vars.is_empty() {
                let mut lit_args = Vec::new();
                let mut lit_env = HashMap::new();
                let mut idx = 0_usize;
                if let Some(tp) = &f.this_param {
                    let lit = ctx.lit_wrap(BoogieExpr::var(format!("v_{}", tp.id.0)), &tp.ty);
                    lit_env.insert(tp.id, lit.clone());
                    lit_args.push(lit);
                    idx += 1;
                }
                let _ = idx;
                for p in &f.params {
                    let lit = ctx.lit_wrap(BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty);
                    lit_env.insert(p.id, lit.clone());
                    lit_args.push(lit);
                }
                let lit_lhs = f_call_with_ly(Some(ls_ly.clone()), lit_args.clone());
                let lit_can_call = BoogieExpr::app(&can_call, lit_args);
                ctx.lit_unroll_scc = Some((f.scc_id, f.id));
                let lit_body = lower_expr(ctx, body, &lit_env, Some(ls_ly));
                ctx.lit_unroll_scc = None;
                let lit_eq = ctx.eq_expr(lit_lhs.clone(), lit_body, &f.return_ty);
                let mut qvars = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                qvars.extend(param_vars);
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        qvars,
                        vec![vec![lit_lhs]],
                        Some(3),
                        BoogieExpr::implies(BoogieExpr::and(reveal_guard, lit_can_call), lit_eq),
                    ),
                    uses,
                });
            }
        }

        // Well-formedness check procedure
        if !f.verify_disabled && !f.is_axiom {
            emit_proc_wf(ctx, &f);
        }

        // Optional `by method` implementation procedure
        if f.by_method.is_some() && !f.verify_disabled && !f.is_axiom {
            crate::lower::stmt::lower_function_by_method(ctx, &f);
        }
    }
}

fn emit_methods(ctx: &mut LowerCtx<'_>) {
    let methods: Vec<MethodHir> = ctx.prog.program.methods.clone();
    for m in methods {
        if !m.verify_disabled && !m.is_axiom {
            lower_method_impl(ctx, &m);
        }
    }
}
