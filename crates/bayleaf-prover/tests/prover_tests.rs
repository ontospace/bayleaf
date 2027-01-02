use bayleaf_boogie::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_prover::{
    FactId, ProofCert, ProofError, ProofStep, Refutation, RefutationEnd, try_prove_unsat,
    verify_proof,
};
use bayleaf_vc::{PrunedDecls, VcPlan};

fn mk_plan(
    dsa_vars: Vec<(&str, BoogieSort)>,
    bool_defs: Vec<(&str, BoogieExpr)>,
    goal_formula: BoogieExpr,
) -> VcPlan {
    VcPlan {
        dsa_vars: dsa_vars
            .into_iter()
            .map(|(n, s)| (n.to_owned(), s))
            .collect(),
        bool_defs: bool_defs
            .into_iter()
            .map(|(n, e)| (n.to_owned(), e))
            .collect(),
        assertions: Vec::new(),
        parts: None,
        goal_formula,
        wp_goal: None,
        arithmetic_solver: None,
        resource_limit: None,
        time_limit: None,
        revealed: None,
        track_ids: Vec::new(),
        visible_fn_dep_ids: Vec::new(),
    }
}

fn empty_pruned(decls: &[BoogieDecl]) -> PrunedDecls<'_> {
    PrunedDecls {
        decls: decls.iter().collect(),
        indices: (0..decls.len()).collect(),
    }
}

fn konst(name: &str, sort: BoogieSort, unique: bool) -> BoogieDecl {
    BoogieDecl::Const {
        name: name.to_owned(),
        sort,
        unique,
        uses: Vec::new(),
    }
}

fn assert_proves(decls: &[BoogieDecl], plan: &VcPlan, pruned: &PrunedDecls<'_>, msg: &str) {
    let cert = try_prove_unsat(decls, plan, pruned).expect(msg);
    assert_eq!(verify_proof(decls, plan, pruned, &cert), Ok(()));
}

#[test]
fn proves_multi_flag_bool_def_chains() {
    let decls = Vec::new();
    let plan = mk_plan(
        vec![("x", BoogieSort::Int)],
        vec![
            (
                "step_0",
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), BoogieExpr::var("x")),
            ),
            (
                "bayleaf_fail_0",
                BoogieExpr::and(
                    BoogieExpr::var("step_0"),
                    BoogieExpr::not(BoogieExpr::bin(
                        BBinOp::Le,
                        BoogieExpr::int(0),
                        BoogieExpr::bin(BBinOp::Add, BoogieExpr::var("x"), BoogieExpr::int(1)),
                    )),
                ),
            ),
            (
                "bayleaf_fail_1",
                BoogieExpr::and(
                    BoogieExpr::var("step_0"),
                    BoogieExpr::not(BoogieExpr::bin(
                        BBinOp::Gt,
                        BoogieExpr::bin(BBinOp::Add, BoogieExpr::var("x"), BoogieExpr::int(1)),
                        BoogieExpr::int(0),
                    )),
                ),
            ),
        ],
        BoogieExpr::or(
            BoogieExpr::var("bayleaf_fail_0"),
            BoogieExpr::var("bayleaf_fail_1"),
        ),
    );
    let pruned = empty_pruned(&decls);
    assert_proves(&decls, &plan, &pruned, "should prove multi-flag VC");
}

#[test]
fn proves_euf_congruence_transitivity_and_unique_distinct() {
    let decls = vec![
        BoogieDecl::Sort("T".to_owned()),
        konst("a", BoogieSort::Named("T".to_owned()), false),
        konst("b", BoogieSort::Named("T".to_owned()), false),
        konst("c", BoogieSort::Named("T".to_owned()), false),
        BoogieDecl::Function {
            name: "f".to_owned(),
            params: vec![("x".to_owned(), BoogieSort::Named("T".to_owned()))],
            ret: BoogieSort::Named("T".to_owned()),
            body: None,
            uses: Vec::new(),
        },
    ];
    let pruned = empty_pruned(&decls);
    let goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::eq(BoogieExpr::var("a"), BoogieExpr::var("b")),
            BoogieExpr::eq(BoogieExpr::var("b"), BoogieExpr::var("c")),
        ),
        BoogieExpr::not(BoogieExpr::eq(
            BoogieExpr::app("f", vec![BoogieExpr::var("a")]),
            BoogieExpr::app("f", vec![BoogieExpr::var("c")]),
        )),
    );
    let plan = mk_plan(Vec::new(), Vec::new(), goal);
    assert_proves(&decls, &plan, &pruned, "should prove EUF congruence");

    let udecls = vec![
        BoogieDecl::Sort("Tag".to_owned()),
        konst("t1", BoogieSort::Named("Tag".to_owned()), true),
        konst("t2", BoogieSort::Named("Tag".to_owned()), true),
    ];
    let upruned = empty_pruned(&udecls);
    let uplan = mk_plan(
        Vec::new(),
        Vec::new(),
        BoogieExpr::eq(BoogieExpr::var("t1"), BoogieExpr::var("t2")),
    );
    assert_proves(&udecls, &uplan, &upruned, "should prove unique distinct");
}

#[test]
#[allow(clippy::too_many_lines)]
fn proves_arrays_and_define_fun_and_ground_axiom_inst() {
    let decls = vec![
        BoogieDecl::Function {
            name: "Box_Int".to_owned(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            ret: BoogieSort::Box,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "Unbox_Int".to_owned(),
            params: vec![("b".to_owned(), BoogieSort::Box)],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), BoogieSort::Int)],
                vec![vec![BoogieExpr::app("Box_Int", vec![BoogieExpr::var("x")])]],
                None,
                BoogieExpr::eq(
                    BoogieExpr::app(
                        "Unbox_Int",
                        vec![BoogieExpr::app("Box_Int", vec![BoogieExpr::var("x")])],
                    ),
                    BoogieExpr::var("x"),
                ),
            ),
            uses: vec!["Box_Int".to_owned()],
        },
        BoogieDecl::Function {
            name: "read".to_owned(),
            params: vec![
                ("a".to_owned(), BoogieSort::Set),
                ("i".to_owned(), BoogieSort::Box),
            ],
            ret: BoogieSort::Bool,
            body: Some(BoogieExpr::Select(
                Box::new(BoogieExpr::var("a")),
                Box::new(BoogieExpr::var("i")),
            )),
            uses: Vec::new(),
        },
    ];
    let pruned = empty_pruned(&decls);

    // SelectStoreSame + DefineFun
    let arr_same = mk_plan(
        vec![
            ("a", BoogieSort::Set),
            ("i", BoogieSort::Box),
            ("v", BoogieSort::Bool),
        ],
        Vec::new(),
        BoogieExpr::not(BoogieExpr::eq(
            BoogieExpr::app(
                "read",
                vec![
                    BoogieExpr::Store(
                        Box::new(BoogieExpr::var("a")),
                        Box::new(BoogieExpr::var("i")),
                        Box::new(BoogieExpr::var("v")),
                    ),
                    BoogieExpr::var("i"),
                ],
            ),
            BoogieExpr::var("v"),
        )),
    );
    assert_proves(&decls, &arr_same, &pruned, "should prove SelectStoreSame");

    // SelectStoreDiff
    let arr_diff = mk_plan(
        vec![
            ("a", BoogieSort::Set),
            ("i", BoogieSort::Box),
            ("j", BoogieSort::Box),
            ("v", BoogieSort::Bool),
        ],
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::neq(BoogieExpr::var("i"), BoogieExpr::var("j")),
            BoogieExpr::not(BoogieExpr::eq(
                BoogieExpr::Select(
                    Box::new(BoogieExpr::Store(
                        Box::new(BoogieExpr::var("a")),
                        Box::new(BoogieExpr::var("i")),
                        Box::new(BoogieExpr::var("v")),
                    )),
                    Box::new(BoogieExpr::var("j")),
                ),
                BoogieExpr::Select(
                    Box::new(BoogieExpr::var("a")),
                    Box::new(BoogieExpr::var("j")),
                ),
            )),
        ),
    );
    assert_proves(&decls, &arr_diff, &pruned, "should prove SelectStoreDiff");

    // SelectConstArray
    let const_arr = mk_plan(
        vec![("i", BoogieSort::Box)],
        Vec::new(),
        BoogieExpr::Select(
            Box::new(BoogieExpr::ConstArray(
                BoogieSort::Box,
                BoogieSort::Bool,
                Box::new(BoogieExpr::BoolLit(false)),
            )),
            Box::new(BoogieExpr::var("i")),
        ),
    );
    assert_proves(&decls, &const_arr, &pruned, "should prove SelectConstArray");

    // Ground AxiomInst (Unbox_Int(Box_Int(x)) == x)
    let ax_plan = mk_plan(
        vec![("x", BoogieSort::Int)],
        Vec::new(),
        BoogieExpr::not(BoogieExpr::eq(
            BoogieExpr::app(
                "Unbox_Int",
                vec![BoogieExpr::app("Box_Int", vec![BoogieExpr::var("x")])],
            ),
            BoogieExpr::var("x"),
        )),
    );
    assert_proves(&decls, &ax_plan, &pruned, "should prove AxiomInst");
}

#[test]
fn proves_lia_difference_logic_cycle_and_strict_int_bounds() {
    let decls = Vec::new();
    let pruned = empty_pruned(&decls);
    let cycle_goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::var("x"),
                BoogieExpr::bin(BBinOp::Sub, BoogieExpr::var("y"), BoogieExpr::int(1)),
            ),
            BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::var("y"),
                BoogieExpr::bin(BBinOp::Sub, BoogieExpr::var("z"), BoogieExpr::int(1)),
            ),
        ),
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::var("z"), BoogieExpr::var("x")),
    );
    let plan = mk_plan(
        vec![
            ("x", BoogieSort::Int),
            ("y", BoogieSort::Int),
            ("z", BoogieSort::Int),
        ],
        Vec::new(),
        cycle_goal,
    );
    assert_proves(&decls, &plan, &pruned, "should prove LIA cycle");
}

#[test]
fn soundness_negative_tests_return_none() {
    let decls = vec![
        konst("c1", BoogieSort::Int, false),
        konst("c2", BoogieSort::Int, false),
    ];
    let pruned = empty_pruned(&decls);

    // SAT: Real 0.0 < x && x < 1.0
    let real_sat = mk_plan(
        vec![("x", BoogieSort::Real)],
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::RealLit("0.0".to_owned()),
                BoogieExpr::var("x"),
            ),
            BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::var("x"),
                BoogieExpr::RealLit("1.0".to_owned()),
            ),
        ),
    );
    assert!(try_prove_unsat(&decls, &real_sat, &pruned).is_none());

    // SAT: x >= 0 && !(x > 0) (x = 0)
    let int_sat = mk_plan(
        vec![("x", BoogieSort::Int)],
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Ge, BoogieExpr::var("x"), BoogieExpr::int(0)),
            BoogieExpr::not(BoogieExpr::bin(
                BBinOp::Gt,
                BoogieExpr::var("x"),
                BoogieExpr::int(0),
            )),
        ),
    );
    assert!(try_prove_unsat(&decls, &int_sat, &pruned).is_none());

    // SAT: non-unique constants can be equal
    let non_uniq = mk_plan(
        Vec::new(),
        Vec::new(),
        BoogieExpr::eq(BoogieExpr::var("c1"), BoogieExpr::var("c2")),
    );
    assert!(try_prove_unsat(&decls, &non_uniq, &pruned).is_none());
}

#[test]
#[allow(clippy::too_many_lines)]
fn checker_rejects_every_forged_proof_variant() {
    let decls = vec![
        konst("c1", BoogieSort::Int, false),
        konst("c2", BoogieSort::Int, false),
        BoogieDecl::Axiom {
            expr: BoogieExpr::BoolLit(false),
            uses: Vec::new(),
        },
    ];
    let pruned_no_ax = PrunedDecls {
        decls: vec![&decls[0], &decls[1]],
        indices: vec![0, 1],
    };
    let plan = mk_plan(
        vec![("x", BoogieSort::Int), ("r", BoogieSort::Real)],
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), BoogieExpr::var("r")),
            BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("r"), BoogieExpr::int(1)),
        ),
    );

    let check_plan = |plan: &VcPlan, steps: Vec<ProofStep>, end: RefutationEnd| {
        verify_proof(
            &decls,
            plan,
            &pruned_no_ax,
            &ProofCert {
                root: Refutation { steps, end },
            },
        )
    };
    let check = |steps: Vec<ProofStep>, end: RefutationEnd| check_plan(&plan, steps, end);

    // Out-of-bounds FactId
    assert!(matches!(
        check(vec![], RefutationEnd::FalseFact(FactId(99))),
        Err(ProofError::FactOutOfBounds(99))
    ));
    // Invalid BoolDef index
    assert!(matches!(
        check(
            vec![ProofStep::BoolDef { def_idx: 5 }],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::InvalidBoolDefIndex(5))
    ));
    // Unpruned AxiomInst
    assert!(matches!(
        check(
            vec![ProofStep::AxiomInst {
                decl_idx: 2,
                subst: Vec::new(),
            }],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::DeclNotInPruned(2))
    ));
    // Non-unique UniqueDistinct
    assert!(matches!(
        check(
            vec![ProofStep::UniqueDistinct {
                left_decl: 0,
                right_decl: 1,
            }],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::NonUniqueConst(0, 1))
    ));
    // Real strict `<` rejected in FarkasLia
    assert!(matches!(
        check(
            vec![
                ProofStep::Goal,
                ProofStep::AndElimLeft(FactId(0)),
                ProofStep::AndElimRight(FactId(0)),
            ],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), 1), (FactId(2), 1)],
            }
        ),
        Err(ProofError::SortMismatch(_))
    ));
    // Zero/negative Farkas multiplier
    assert!(matches!(
        check(
            vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), 0)],
            }
        ),
        Err(ProofError::InvalidFarkasMultiplier(0))
    ));
    assert!(matches!(
        check(
            vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), -1)],
            }
        ),
        Err(ProofError::InvalidFarkasMultiplier(-1))
    ));
    // Non-canceling Farkas variable / non-positive residual
    let int_plan = mk_plan(
        vec![("x", BoogieSort::Int)],
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::var("x"), BoogieExpr::int(5)),
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(3), BoogieExpr::var("x")),
        ),
    );
    assert!(matches!(
        check_plan(
            &int_plan,
            vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), 1)],
            }
        ),
        Err(ProofError::InvalidFarkasResidual)
    ));
    assert!(matches!(
        check_plan(
            &int_plan,
            vec![
                ProofStep::Goal,
                ProofStep::AndElimLeft(FactId(0)),
                ProofStep::AndElimRight(FactId(0)),
            ],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), 1), (FactId(2), 1)],
            }
        ),
        Err(ProofError::InvalidFarkasResidual)
    ));
    // Farkas i128 overflow
    assert!(matches!(
        check_plan(
            &int_plan,
            vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
            RefutationEnd::FarkasLia {
                terms: vec![(FactId(1), i128::MAX)],
            }
        ),
        Err(ProofError::ArithmeticOverflow)
    ));
    // Bogus Trans / Sym / Congruence / SelectStoreDiff / NotEqRefl
    assert!(matches!(
        check(
            vec![
                ProofStep::Refl(BoogieExpr::var("x")),
                ProofStep::Refl(BoogieExpr::var("r")),
                ProofStep::Trans {
                    left: FactId(0),
                    right: FactId(1),
                },
            ],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::RuleMismatch("Trans"))
    ));
    assert!(matches!(
        check(
            vec![ProofStep::Goal, ProofStep::Sym(FactId(0))],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::RuleMismatch("Sym"))
    ));
    assert!(matches!(
        check(
            vec![
                ProofStep::Goal,
                ProofStep::Congruence {
                    func: "f".to_owned(),
                    eqs: vec![FactId(0)],
                },
            ],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::RuleMismatch("Congruence"))
    ));
    assert!(matches!(
        check(
            vec![
                ProofStep::Goal,
                ProofStep::SelectStoreDiff {
                    arr: BoogieExpr::var("a"),
                    val: BoogieExpr::BoolLit(true),
                    neq: FactId(0),
                },
            ],
            RefutationEnd::FalseFact(FactId(0))
        ),
        Err(ProofError::RuleMismatch("SelectStoreDiff"))
    ));
    assert!(matches!(
        check(vec![ProofStep::Goal], RefutationEnd::NotEqRefl(FactId(0))),
        Err(ProofError::RuleMismatch("NotEqRefl"))
    ));
}

#[test]
fn bool_eval_true_does_not_loop_and_false_proves() {
    let decls = Vec::new();
    let pruned = empty_pruned(&decls);

    // SAT: ground true facts must not self-feed `Eq(Eq(..., true), true)` and overflow the stack.
    let sat_true = mk_plan(
        Vec::new(),
        Vec::new(),
        BoogieExpr::and(
            BoogieExpr::not(BoogieExpr::BoolLit(false)),
            BoogieExpr::eq(
                BoogieExpr::bin(BBinOp::Add, BoogieExpr::int(1), BoogieExpr::int(1)),
                BoogieExpr::int(2),
            ),
        ),
    );
    assert!(try_prove_unsat(&decls, &sat_true, &pruned).is_none());

    // UNSAT: ground false fact proves and passes the independent checker.
    let unsat_false = mk_plan(
        Vec::new(),
        Vec::new(),
        BoogieExpr::eq(
            BoogieExpr::bin(BBinOp::Add, BoogieExpr::int(1), BoogieExpr::int(1)),
            BoogieExpr::int(3),
        ),
    );
    assert_proves(&decls, &unsat_false, &pruned, "should prove 1+1==3 false");
}

/// `a == b && f(g(a)) != f(g(b))` has a proof only if `g` is compared before `f`.
fn nested_congruence() -> (Vec<BoogieDecl>, VcPlan) {
    let sort = || BoogieSort::Named("T".to_owned());
    let func = |name: &str| BoogieDecl::Function {
        name: name.to_owned(),
        params: vec![("x".to_owned(), sort())],
        ret: sort(),
        body: None,
        uses: Vec::new(),
    };
    let decls = vec![
        BoogieDecl::Sort("T".to_owned()),
        konst("a", sort(), false),
        konst("b", sort(), false),
        func("f"),
        func("g"),
    ];
    let nested =
        |v: &str| BoogieExpr::app("f", vec![BoogieExpr::app("g", vec![BoogieExpr::var(v)])]);
    let goal = BoogieExpr::and(
        BoogieExpr::eq(BoogieExpr::var("a"), BoogieExpr::var("b")),
        BoogieExpr::not(BoogieExpr::eq(nested("a"), nested("b"))),
    );
    (decls, mk_plan(Vec::new(), Vec::new(), goal))
}

#[test]
fn proof_search_does_not_depend_on_hash_order() {
    let (decls, plan) = nested_congruence();
    let pruned = empty_pruned(&decls);
    // Each search makes new hash maps, and each map has its own order.
    for _ in 0..32 {
        assert_proves(&decls, &plan, &pruned, "should always prove nested calls");
    }
}

#[test]
fn a_resource_limit_leaves_the_vc_to_z3() {
    let (decls, mut plan) = nested_congruence();
    plan.resource_limit = Some(1);
    assert_eq!(try_prove_unsat(&decls, &plan, &empty_pruned(&decls)), None);
}

#[test]
fn simplex_farkas_proves_multi_var_system_with_equalities() {
    let decls = vec![
        konst("x", BoogieSort::Int, false),
        konst("y", BoogieSort::Int, false),
        konst("z", BoogieSort::Int, false),
    ];
    let x = BoogieExpr::var("x");
    let y = BoogieExpr::var("y");
    let z = BoogieExpr::var("z");
    // x == y + z, y >= 3, z >= 4, x <= 6  ==>  UNSAT (3 + 4 = 7 > 6)
    let goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::eq(
                x.clone(),
                BoogieExpr::bin(BBinOp::Add, y.clone(), z.clone()),
            ),
            BoogieExpr::bin(BBinOp::Ge, y, BoogieExpr::int(3)),
        ),
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Ge, z, BoogieExpr::int(4)),
            BoogieExpr::bin(BBinOp::Le, x, BoogieExpr::int(6)),
        ),
    );
    let plan = mk_plan(Vec::new(), Vec::new(), goal);
    assert_proves(&decls, &plan, &empty_pruned(&decls), "simplex eq+ineq");

    // Feasible counterpart: x <= 7  ==>  must NOT prove
    let x2 = BoogieExpr::var("x");
    let y2 = BoogieExpr::var("y");
    let z2 = BoogieExpr::var("z");
    let sat_goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::eq(
                x2.clone(),
                BoogieExpr::bin(BBinOp::Add, y2.clone(), z2.clone()),
            ),
            BoogieExpr::bin(BBinOp::Ge, y2, BoogieExpr::int(3)),
        ),
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Ge, z2, BoogieExpr::int(4)),
            BoogieExpr::bin(BBinOp::Le, x2, BoogieExpr::int(7)),
        ),
    );
    let sat_plan = mk_plan(Vec::new(), Vec::new(), sat_goal);
    assert!(try_prove_unsat(&decls, &sat_plan, &empty_pruned(&decls)).is_none());
}

#[test]
fn ite_true_and_ite_false_prove_and_checker_rejects_bad_ite_false() {
    let decls = vec![
        konst("c", BoogieSort::Bool, false),
        konst("x", BoogieSort::Int, false),
    ];
    let c = BoogieExpr::var("c");
    let x = BoogieExpr::var("x");
    let ite = BoogieExpr::Ite(
        Box::new(c.clone()),
        Box::new(BoogieExpr::int(1)),
        Box::new(BoogieExpr::int(2)),
    );
    // Goal: (x == ite(c, 1, 2)) && (x < 1) -> UNSAT via BoolSplit(c) + IteTrue/IteFalse + Farkas!
    let goal = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Eq, x.clone(), ite),
        BoogieExpr::bin(BBinOp::Lt, x, BoogieExpr::int(1)),
    );
    let plan = mk_plan(
        vec![("c", BoogieSort::Bool), ("x", BoogieSort::Int)],
        vec![],
        goal,
    );
    let pruned = empty_pruned(&decls);
    assert_proves(&decls, &plan, &pruned, "ite bool split proof");

    // Checker must reject IteFalse applied to a positive (non-negated) fact.
    let bad_plan = mk_plan(vec![("c", BoogieSort::Bool)], vec![], c);
    let bad_cert = ProofCert {
        root: Refutation {
            steps: vec![
                ProofStep::Goal,
                ProofStep::IteFalse {
                    not_cond: FactId(0),
                    then_br: BoogieExpr::int(1),
                    else_br: BoogieExpr::int(2),
                },
            ],
            end: RefutationEnd::FalseFact(FactId(1)),
        },
    };
    assert!(verify_proof(&decls, &bad_plan, &empty_pruned(&decls), &bad_cert).is_err());
}

#[test]
fn prove_assertions_slices_and_reports_partial_mask() {
    let decls = vec![
        konst("x", BoogieSort::Int, false),
        konst("y", BoogieSort::Int, false),
    ];
    let x = BoogieExpr::var("x");
    let y = BoogieExpr::var("y");
    let bool_defs = vec![
        ("bb_in_0", BoogieExpr::BoolLit(true)),
        (
            "step_0",
            BoogieExpr::and(
                BoogieExpr::var("bb_in_0"),
                BoogieExpr::bin(BBinOp::Ge, x.clone(), BoogieExpr::int(0)),
            ),
        ),
        (
            "bayleaf_fail_0",
            BoogieExpr::and(
                BoogieExpr::var("step_0"),
                BoogieExpr::not(BoogieExpr::bin(BBinOp::Ge, x, BoogieExpr::int(0))),
            ),
        ),
        (
            "bayleaf_fail_1",
            BoogieExpr::and(
                BoogieExpr::var("step_0"),
                BoogieExpr::not(BoogieExpr::bin(BBinOp::Ge, y, BoogieExpr::int(0))),
            ),
        ),
    ];
    let mut plan = mk_plan(
        vec![("x", BoogieSort::Int), ("y", BoogieSort::Int)],
        bool_defs,
        BoogieExpr::or(
            BoogieExpr::var("bayleaf_fail_0"),
            BoogieExpr::var("bayleaf_fail_1"),
        ),
    );
    let meta = |id: usize| bayleaf_boogie::AssertMeta {
        id,
        span: bayleaf_core::Span::dummy(),
        related: None,
        related_message: None,
        error_message: None,
        nested: Vec::new(),
        message: format!("a{id}"),
        kind: "assertion violation",
        is_split_here: false,
        is_path_split: false,
        is_focus: false,
        is_forced: false,
        track_id: None,
    };
    plan.assertions = vec![
        (meta(0), "bayleaf_fail_0".to_owned()),
        (meta(1), "bayleaf_fail_1".to_owned()),
    ];
    let mask = bayleaf_prover::prove_assertions(&decls, &plan, &empty_pruned(&decls));
    assert_eq!(mask, vec![true, false]);
}

#[test]
fn ground_bitvec_eval_proves_and_rejects_correctly() {
    let decls: Vec<BoogieDecl> = Vec::new();
    let bad = BoogieExpr::bin(
        BBinOp::BvULt,
        BoogieExpr::bin(
            BBinOp::BvAdd,
            BoogieExpr::BvLit("3".to_owned(), 8),
            BoogieExpr::BvLit("4".to_owned(), 8),
        ),
        BoogieExpr::BvLit("5".to_owned(), 8),
    );
    let plan = mk_plan(Vec::new(), Vec::new(), bad);
    assert_proves(&decls, &plan, &empty_pruned(&decls), "ground bv 3+4 < 5");

    let good = BoogieExpr::bin(
        BBinOp::BvULt,
        BoogieExpr::BvLit("3".to_owned(), 8),
        BoogieExpr::BvLit("5".to_owned(), 8),
    );
    let sat_plan = mk_plan(Vec::new(), Vec::new(), good);
    assert!(try_prove_unsat(&decls, &sat_plan, &empty_pruned(&decls)).is_none());
}

#[test]
fn checker_rejects_negative_inequality_multiplier_in_farkas() {
    let decls = vec![konst("x", BoogieSort::Int, false)];
    let goal = BoogieExpr::bin(BBinOp::Le, BoogieExpr::var("x"), BoogieExpr::int(0));
    let plan = mk_plan(Vec::new(), Vec::new(), goal);
    let bad_cert = ProofCert {
        root: Refutation {
            steps: vec![ProofStep::Goal],
            end: RefutationEnd::FarkasLia {
                terms: vec![(FactId(0), -1)],
            },
        },
    };
    let err = verify_proof(&decls, &plan, &empty_pruned(&decls), &bad_cert);
    assert_eq!(err, Err(ProofError::InvalidFarkasMultiplier(-1)));
}

fn assert_meta(id: usize) -> bayleaf_boogie::AssertMeta {
    bayleaf_boogie::AssertMeta {
        id,
        span: bayleaf_core::Span::dummy(),
        related: None,
        related_message: None,
        error_message: None,
        nested: Vec::new(),
        message: format!("a{id}"),
        kind: "assertion violation",
        is_split_here: false,
        is_path_split: false,
        is_focus: false,
        is_forced: false,
        track_id: None,
    }
}

#[test]
fn prove_assertions_handles_over_16_assertion_chains_and_reuses_slice_index() {
    let count = 40_usize;
    let mut decls = Vec::new();
    let mut dsa_vars = Vec::new();
    let mut bool_defs = vec![("bb_in_0".to_owned(), BoogieExpr::BoolLit(true))];
    let mut assertions = Vec::new();
    let mut or_goal = BoogieExpr::BoolLit(false);

    for i in 0..count {
        let vname = format!("x_{i}");
        decls.push(konst(&vname, BoogieSort::Int, false));
        dsa_vars.push((vname.clone(), BoogieSort::Int));
        let v = BoogieExpr::var(&vname);
        let prev = if i == 0 {
            "bb_in_0".to_owned()
        } else {
            format!("step_{}", i - 1)
        };
        let step_name = format!("step_{i}");
        let cond = if i % 4 == 0 {
            // Unprovable assertion branch: only assumes x_i >= 0, checks x_i >= 1.
            BoogieExpr::bin(BBinOp::Ge, v.clone(), BoogieExpr::int(0))
        } else {
            BoogieExpr::bin(BBinOp::Ge, v.clone(), BoogieExpr::int(1))
        };
        bool_defs.push((
            step_name.clone(),
            BoogieExpr::and(BoogieExpr::var(&prev), cond),
        ));
        let fail_name = format!("bayleaf_fail_{i}");
        bool_defs.push((
            fail_name.clone(),
            BoogieExpr::and(
                BoogieExpr::var(&step_name),
                BoogieExpr::not(BoogieExpr::bin(BBinOp::Ge, v, BoogieExpr::int(1))),
            ),
        ));
        or_goal = BoogieExpr::or(or_goal, BoogieExpr::var(&fail_name));
        assertions.push((assert_meta(i), fail_name));
    }

    let plan = VcPlan {
        dsa_vars,
        bool_defs,
        assertions,
        parts: None,
        goal_formula: or_goal,
        wp_goal: None,
        arithmetic_solver: None,
        resource_limit: None,
        time_limit: None,
        revealed: None,
        track_ids: Vec::new(),
        visible_fn_dep_ids: Vec::new(),
    };

    // SliceIndex must produce identical slices to slice_plan_for_flag.
    let mut slicer = bayleaf_prover::slice::SliceIndex::build(&plan);
    for (_, flag) in &plan.assertions[..8] {
        let a = slicer.slice_for_flag(flag);
        let b = bayleaf_prover::slice::slice_plan_for_flag(&plan, flag);
        assert_eq!(a.bool_defs, b.bool_defs);
        assert_eq!(a.dsa_vars, b.dsa_vars);
        assert_eq!(a.goal_formula, b.goal_formula);
    }

    let (mask, steps) =
        bayleaf_prover::prove_assertions_with_steps(&decls, &plan, &empty_pruned(&decls));
    assert!(steps > 0);
    assert_eq!(mask.len(), count);
    // The first 4 assertions: i=0 miss, i=1..3 proved; verify >16 assertions are actually reached!
    assert!(!mask[0], "i=0 is unprovable");
    assert!(mask[1], "i=1 should prove");
    assert!(!mask[20], "i=20 is unprovable");
    assert!(mask[21], "i=21 (>16) should prove");
    assert!(
        mask.iter().filter(|&&b| b).count() >= 16,
        "should prove at least 16 assertions across sliced chains"
    );
}

#[test]
fn prove_assertions_bails_out_early_on_unprovable_large_vc() {
    let count = 64_usize;
    let mut decls = Vec::new();
    let mut dsa_vars = Vec::new();
    let mut bool_defs = Vec::new();
    let mut assertions = Vec::new();
    let mut or_goal = BoogieExpr::BoolLit(false);

    for i in 0..count {
        let vname = format!("u_{i}");
        decls.push(konst(&vname, BoogieSort::Int, false));
        dsa_vars.push((vname.clone(), BoogieSort::Int));
        let fail_name = format!("bayleaf_fail_{i}");
        bool_defs.push((
            fail_name.clone(),
            BoogieExpr::bin(BBinOp::Ge, BoogieExpr::var(&vname), BoogieExpr::int(0)),
        ));
        or_goal = BoogieExpr::or(or_goal, BoogieExpr::var(&fail_name));
        assertions.push((assert_meta(i), fail_name));
    }
    let plan = VcPlan {
        dsa_vars,
        bool_defs,
        assertions,
        parts: None,
        goal_formula: or_goal,
        wp_goal: None,
        arithmetic_solver: None,
        resource_limit: None,
        time_limit: None,
        revealed: None,
        track_ids: Vec::new(),
        visible_fn_dep_ids: Vec::new(),
    };
    let (mask, steps) =
        bayleaf_prover::prove_assertions_with_steps(&decls, &plan, &empty_pruned(&decls));
    assert_eq!(steps, 0);
    assert!(mask.iter().all(|&b| !b));
}

#[test]
#[allow(clippy::too_many_lines)]
fn proves_ground_screenproof_datatype_invariant() {
    let decls = vec![
        BoogieDecl::Function {
            name: "State".to_owned(),
            params: vec![
                ("count".to_owned(), BoogieSort::Int),
                ("max".to_owned(), BoogieSort::Int),
            ],
            ret: BoogieSort::Datatype,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "State_count".to_owned(),
            params: vec![("s".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "State_max".to_owned(),
            params: vec![("s".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        konst("sp_init", BoogieSort::Datatype, false),
        konst("sp_init#canCall", BoogieSort::Bool, false),
        BoogieDecl::Function {
            name: "sp_invariant".to_owned(),
            params: vec![("s".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "sp_invariant#canCall".to_owned(),
            params: vec![("s".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        // Datatype constructor/selector axiom:
        // forall c, m :: {State(c, m)} State_count(State(c, m)) == c && State_max(State(c, m)) == m
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("c".to_owned(), BoogieSort::Int),
                    ("m".to_owned(), BoogieSort::Int),
                ],
                vec![vec![BoogieExpr::app(
                    "State",
                    vec![BoogieExpr::var("c"), BoogieExpr::var("m")],
                )]],
                None,
                BoogieExpr::and(
                    BoogieExpr::eq(
                        BoogieExpr::app(
                            "State_count",
                            vec![BoogieExpr::app(
                                "State",
                                vec![BoogieExpr::var("c"), BoogieExpr::var("m")],
                            )],
                        ),
                        BoogieExpr::var("c"),
                    ),
                    BoogieExpr::eq(
                        BoogieExpr::app(
                            "State_max",
                            vec![BoogieExpr::app(
                                "State",
                                vec![BoogieExpr::var("c"), BoogieExpr::var("m")],
                            )],
                        ),
                        BoogieExpr::var("m"),
                    ),
                ),
            ),
            uses: Vec::new(),
        },
        // Ground 0-arg function definition axiom (gated ground Implies):
        // (true && sp_init#canCall) ==> (sp_init == State(0, 10))
        BoogieDecl::Definition {
            name: "sp_init".to_owned(),
            expr: BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::BoolLit(true),
                    BoogieExpr::var("sp_init#canCall"),
                ),
                BoogieExpr::eq(
                    BoogieExpr::var("sp_init"),
                    BoogieExpr::app("State", vec![BoogieExpr::int(0), BoogieExpr::int(10)]),
                ),
            ),
            uses: Vec::new(),
            track_id: None,
        },
        // sp_invariant definition axiom:
        // forall s :: {sp_invariant(s)} (true && sp_invariant#canCall(s)) ==> (sp_invariant(s) == (State_count(s) >= 0 && State_count(s) <= State_max(s)))
        BoogieDecl::Definition {
            name: "sp_invariant".to_owned(),
            expr: BoogieExpr::forall(
                vec![("s".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(
                    "sp_invariant",
                    vec![BoogieExpr::var("s")],
                )]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(
                        BoogieExpr::BoolLit(true),
                        BoogieExpr::app("sp_invariant#canCall", vec![BoogieExpr::var("s")]),
                    ),
                    BoogieExpr::eq(
                        BoogieExpr::app("sp_invariant", vec![BoogieExpr::var("s")]),
                        BoogieExpr::and(
                            BoogieExpr::bin(
                                BBinOp::Ge,
                                BoogieExpr::app("State_count", vec![BoogieExpr::var("s")]),
                                BoogieExpr::int(0),
                            ),
                            BoogieExpr::bin(
                                BBinOp::Le,
                                BoogieExpr::app("State_count", vec![BoogieExpr::var("s")]),
                                BoogieExpr::app("State_max", vec![BoogieExpr::var("s")]),
                            ),
                        ),
                    ),
                ),
            ),
            uses: Vec::new(),
            track_id: None,
        },
    ];
    let goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::var("sp_init#canCall"),
            BoogieExpr::app("sp_invariant#canCall", vec![BoogieExpr::var("sp_init")]),
        ),
        BoogieExpr::not(BoogieExpr::app(
            "sp_invariant",
            vec![BoogieExpr::var("sp_init")],
        )),
    );
    let plan = mk_plan(Vec::new(), Vec::new(), goal);
    assert_proves(
        &decls,
        &plan,
        &empty_pruned(&decls),
        "should prove sp_invariant(sp_init())",
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn proves_three_arm_datatype_update_with_two_pattern_exhaustiveness() {
    let decls = vec![
        konst("s", BoogieSort::Datatype, false),
        konst("m", BoogieSort::Datatype, false),
        BoogieDecl::Function {
            name: "$Is_Msg".to_owned(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "Msg_Inc?".to_owned(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "Msg_Dec?".to_owned(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "Msg_Reset?".to_owned(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "next_count".to_owned(),
            params: vec![
                ("c".to_owned(), BoogieSort::Int),
                ("mx".to_owned(), BoogieSort::Int),
                ("d".to_owned(), BoogieSort::Datatype),
            ],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        // 2-pattern trigger exhaustiveness axiom mirroring bayleaf-boogie decls.rs:
        // forall d :: {Msg_Inc?(d), $Is_Msg(d)} {Msg_Dec?(d), $Is_Msg(d)} $Is_Msg(d) ==> (false || Msg_Inc?(d) || Msg_Dec?(d) || Msg_Reset?(d))
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![
                    vec![
                        BoogieExpr::app("Msg_Inc?", vec![BoogieExpr::var("d")]),
                        BoogieExpr::app("$Is_Msg", vec![BoogieExpr::var("d")]),
                    ],
                    vec![
                        BoogieExpr::app("Msg_Dec?", vec![BoogieExpr::var("d")]),
                        BoogieExpr::app("$Is_Msg", vec![BoogieExpr::var("d")]),
                    ],
                ],
                None,
                BoogieExpr::implies(
                    BoogieExpr::app("$Is_Msg", vec![BoogieExpr::var("d")]),
                    BoogieExpr::or(
                        BoogieExpr::or(
                            BoogieExpr::or(
                                BoogieExpr::BoolLit(false),
                                BoogieExpr::app("Msg_Inc?", vec![BoogieExpr::var("d")]),
                            ),
                            BoogieExpr::app("Msg_Dec?", vec![BoogieExpr::var("d")]),
                        ),
                        BoogieExpr::app("Msg_Reset?", vec![BoogieExpr::var("d")]),
                    ),
                ),
            ),
            uses: Vec::new(),
        },
        // Disjointness axioms emitted by decls.rs for each constructor discriminator.
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(
                    "Msg_Inc?",
                    vec![BoogieExpr::var("d")],
                )]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::app("Msg_Inc?", vec![BoogieExpr::var("d")]),
                    BoogieExpr::and(
                        BoogieExpr::not(BoogieExpr::app("Msg_Dec?", vec![BoogieExpr::var("d")])),
                        BoogieExpr::not(BoogieExpr::app("Msg_Reset?", vec![BoogieExpr::var("d")])),
                    ),
                ),
            ),
            uses: Vec::new(),
        },
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(
                    "Msg_Dec?",
                    vec![BoogieExpr::var("d")],
                )]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::app("Msg_Dec?", vec![BoogieExpr::var("d")]),
                    BoogieExpr::and(
                        BoogieExpr::not(BoogieExpr::app("Msg_Inc?", vec![BoogieExpr::var("d")])),
                        BoogieExpr::not(BoogieExpr::app("Msg_Reset?", vec![BoogieExpr::var("d")])),
                    ),
                ),
            ),
            uses: Vec::new(),
        },
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(
                    "Msg_Reset?",
                    vec![BoogieExpr::var("d")],
                )]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::app("Msg_Reset?", vec![BoogieExpr::var("d")]),
                    BoogieExpr::and(
                        BoogieExpr::not(BoogieExpr::app("Msg_Inc?", vec![BoogieExpr::var("d")])),
                        BoogieExpr::not(BoogieExpr::app("Msg_Dec?", vec![BoogieExpr::var("d")])),
                    ),
                ),
            ),
            uses: Vec::new(),
        },
    ];
    let c = BoogieExpr::var("c");
    let mx = BoogieExpr::var("mx");
    let m = BoogieExpr::var("m");
    let inc_q = BoogieExpr::app("Msg_Inc?", vec![m.clone()]);
    let dec_q = BoogieExpr::app("Msg_Dec?", vec![m.clone()]);
    let upd = BoogieExpr::Ite(
        Box::new(inc_q),
        Box::new(BoogieExpr::Ite(
            Box::new(BoogieExpr::bin(BBinOp::Lt, c.clone(), mx.clone())),
            Box::new(BoogieExpr::bin(BBinOp::Add, c.clone(), BoogieExpr::int(1))),
            Box::new(c.clone()),
        )),
        Box::new(BoogieExpr::Ite(
            Box::new(dec_q),
            Box::new(BoogieExpr::Ite(
                Box::new(BoogieExpr::bin(BBinOp::Gt, c.clone(), BoogieExpr::int(0))),
                Box::new(BoogieExpr::bin(BBinOp::Sub, c.clone(), BoogieExpr::int(1))),
                Box::new(c.clone()),
            )),
            Box::new(BoogieExpr::int(0)),
        )),
    );
    let nc = BoogieExpr::var("nc");
    let goal = BoogieExpr::and(
        BoogieExpr::and(
            BoogieExpr::and(
                BoogieExpr::app("$Is_Msg", vec![m]),
                BoogieExpr::bin(BBinOp::Ge, c.clone(), BoogieExpr::int(0)),
            ),
            BoogieExpr::bin(BBinOp::Le, c, mx.clone()),
        ),
        BoogieExpr::and(
            BoogieExpr::eq(nc.clone(), upd),
            BoogieExpr::not(BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Ge, nc.clone(), BoogieExpr::int(0)),
                BoogieExpr::bin(BBinOp::Le, nc, mx),
            )),
        ),
    );
    let plan = mk_plan(
        vec![
            ("c", BoogieSort::Int),
            ("mx", BoogieSort::Int),
            ("nc", BoogieSort::Int),
        ],
        Vec::new(),
        goal,
    );
    assert_proves(
        &decls,
        &plan,
        &empty_pruned(&decls),
        "should prove 3-arm datatype + LIA update preservation",
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn proves_alternate_trigger_group_and_multi_arg_predicate_and_scaled_farkas() {
    let decls = vec![
        BoogieDecl::Function {
            name: "f".to_owned(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Function {
            name: "g".to_owned(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        },
        // First trigger group is a non-App expression (ignored previously), second trigger group is g(x)!
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), BoogieSort::Int)],
                vec![
                    vec![BoogieExpr::bin(
                        BBinOp::Add,
                        BoogieExpr::var("x"),
                        BoogieExpr::int(0),
                    )],
                    vec![BoogieExpr::app("g", vec![BoogieExpr::var("x")])],
                ],
                None,
                BoogieExpr::eq(
                    BoogieExpr::app("g", vec![BoogieExpr::var("x")]),
                    BoogieExpr::var("x"),
                ),
            ),
            uses: Vec::new(),
        },
        // 8-argument function mirroring boxesOverlap in screenproof geometry-rules.dfy.
        BoogieDecl::Function {
            name: "boxesOverlap".to_owned(),
            params: (0..8).map(|i| (format!("p{i}"), BoogieSort::Int)).collect(),
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        },
        BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                (0..8).map(|i| (format!("p{i}"), BoogieSort::Int)).collect(),
                vec![vec![BoogieExpr::app(
                    "boxesOverlap",
                    (0..8).map(|i| BoogieExpr::var(format!("p{i}"))).collect(),
                )]],
                None,
                BoogieExpr::eq(
                    BoogieExpr::app(
                        "boxesOverlap",
                        (0..8).map(|i| BoogieExpr::var(format!("p{i}"))).collect(),
                    ),
                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("p0"), BoogieExpr::var("p6")),
                ),
            ),
            uses: Vec::new(),
        },
    ];
    let pruned = empty_pruned(&decls);

    // Alternate trigger group test.
    let alt_plan = mk_plan(
        vec![("a", BoogieSort::Int)],
        Vec::new(),
        BoogieExpr::not(BoogieExpr::eq(
            BoogieExpr::app("g", vec![BoogieExpr::var("a")]),
            BoogieExpr::var("a"),
        )),
    );
    assert_proves(&decls, &alt_plan, &pruned, "alternate trigger group");

    // 8-arg boxesOverlap test.
    let args: Vec<BoogieExpr> = (0..8).map(|i| BoogieExpr::var(format!("a{i}"))).collect();
    let overlap_plan = mk_plan(
        (0..8)
            .map(|i| (format!("a{i}"), BoogieSort::Int))
            .collect::<Vec<_>>()
            .iter()
            .map(|(n, s)| (n.as_str(), s.clone()))
            .collect(),
        Vec::new(),
        BoogieExpr::not(BoogieExpr::eq(
            BoogieExpr::app("boxesOverlap", args),
            BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("a0"), BoogieExpr::var("a6")),
        )),
    );
    assert_proves(&decls, &overlap_plan, &pruned, "8-arg predicate axiom");

    // Scaled linear pair cancellation: 2*x + 5 <= 0 && -3*x + 1 <= 0  ==>  UNSAT (3*5 + 2*1 = 17 > 0).
    let x = BoogieExpr::var("x");
    let scaled_goal = BoogieExpr::and(
        BoogieExpr::bin(
            BBinOp::Le,
            BoogieExpr::bin(
                BBinOp::Add,
                BoogieExpr::bin(BBinOp::Mul, BoogieExpr::int(2), x.clone()),
                BoogieExpr::int(5),
            ),
            BoogieExpr::int(0),
        ),
        BoogieExpr::bin(
            BBinOp::Le,
            BoogieExpr::bin(
                BBinOp::Add,
                BoogieExpr::bin(BBinOp::Mul, BoogieExpr::int(-3), x),
                BoogieExpr::int(1),
            ),
            BoogieExpr::int(0),
        ),
    );
    let scaled_plan = mk_plan(vec![("x", BoogieSort::Int)], Vec::new(), scaled_goal);
    assert_proves(
        &decls,
        &scaled_plan,
        &pruned,
        "scaled linear pair cancellation",
    );
}

#[test]
fn checker_rejects_forged_new_proof_steps() {
    let decls: Vec<BoogieDecl> = Vec::new();
    let pruned = empty_pruned(&decls);
    let a = BoogieExpr::var("a");
    let b = BoogieExpr::var("b");

    // NotAndUnitLeft on non-negated fact
    let p1 = mk_plan(
        vec![("a", BoogieSort::Bool), ("b", BoogieSort::Bool)],
        Vec::new(),
        BoogieExpr::and(a.clone(), b.clone()),
    );
    let bad1 = ProofCert {
        root: Refutation {
            steps: vec![
                ProofStep::Goal,
                ProofStep::NotAndUnitLeft {
                    neg_and: FactId(0),
                    rhs: FactId(0),
                },
            ],
            end: RefutationEnd::FalseFact(FactId(1)),
        },
    };
    assert!(matches!(
        verify_proof(&decls, &p1, &pruned, &bad1),
        Err(ProofError::RuleMismatch("NotAndUnitLeft"))
    ));

    // NotEquivElim with mismatched lhs
    let p2 = mk_plan(
        vec![("a", BoogieSort::Bool), ("b", BoogieSort::Bool)],
        Vec::new(),
        BoogieExpr::and(BoogieExpr::not(BoogieExpr::eq(a, b.clone())), b),
    );
    let bad2 = ProofCert {
        root: Refutation {
            steps: vec![
                ProofStep::Goal,
                ProofStep::AndElimLeft(FactId(0)),
                ProofStep::AndElimRight(FactId(0)),
                ProofStep::NotEquivElim {
                    neq: FactId(1),
                    lhs: FactId(2),
                },
            ],
            end: RefutationEnd::FalseFact(FactId(3)),
        },
    };
    assert!(matches!(
        verify_proof(&decls, &p2, &pruned, &bad2),
        Err(ProofError::RuleMismatch("NotEquivElim"))
    ));
}
