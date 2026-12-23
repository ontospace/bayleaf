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
        goal_formula,
        resource_limit: None,
        time_limit: None,
    }
}

fn empty_pruned(decls: &[BoogieDecl]) -> PrunedDecls<'_> {
    PrunedDecls {
        decls: decls.iter().collect(),
        indices: (0..decls.len()).collect(),
    }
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
    let cert = try_prove_unsat(&decls, &plan, &pruned).expect("should prove multi-flag VC");
    assert_eq!(verify_proof(&decls, &plan, &pruned, &cert), Ok(()));
}

#[test]
fn proves_euf_congruence_transitivity_and_unique_distinct() {
    let decls = vec![
        BoogieDecl::Sort("T".to_owned()),
        BoogieDecl::Const {
            name: "a".to_owned(),
            sort: BoogieSort::Named("T".to_owned()),
            unique: false,
            uses: Vec::new(),
        },
        BoogieDecl::Const {
            name: "b".to_owned(),
            sort: BoogieSort::Named("T".to_owned()),
            unique: false,
            uses: Vec::new(),
        },
        BoogieDecl::Const {
            name: "c".to_owned(),
            sort: BoogieSort::Named("T".to_owned()),
            unique: false,
            uses: Vec::new(),
        },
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
    let cert = try_prove_unsat(&decls, &plan, &pruned).expect("should prove EUF congruence");
    assert_eq!(verify_proof(&decls, &plan, &pruned, &cert), Ok(()));

    let udecls = vec![
        BoogieDecl::Sort("Tag".to_owned()),
        BoogieDecl::Const {
            name: "t1".to_owned(),
            sort: BoogieSort::Named("Tag".to_owned()),
            unique: true,
            uses: Vec::new(),
        },
        BoogieDecl::Const {
            name: "t2".to_owned(),
            sort: BoogieSort::Named("Tag".to_owned()),
            unique: true,
            uses: Vec::new(),
        },
    ];
    let upruned = empty_pruned(&udecls);
    let uplan = mk_plan(
        Vec::new(),
        Vec::new(),
        BoogieExpr::eq(BoogieExpr::var("t1"), BoogieExpr::var("t2")),
    );
    let ucert = try_prove_unsat(&udecls, &uplan, &upruned).expect("should prove unique distinct");
    assert_eq!(verify_proof(&udecls, &uplan, &upruned, &ucert), Ok(()));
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
    let cert = try_prove_unsat(&decls, &arr_same, &pruned).expect("should prove SelectStoreSame");
    assert_eq!(verify_proof(&decls, &arr_same, &pruned, &cert), Ok(()));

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
    let cert = try_prove_unsat(&decls, &arr_diff, &pruned).expect("should prove SelectStoreDiff");
    assert_eq!(verify_proof(&decls, &arr_diff, &pruned, &cert), Ok(()));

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
    let cert = try_prove_unsat(&decls, &const_arr, &pruned).expect("should prove SelectConstArray");
    assert_eq!(verify_proof(&decls, &const_arr, &pruned, &cert), Ok(()));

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
    let cert = try_prove_unsat(&decls, &ax_plan, &pruned).expect("should prove AxiomInst");
    assert_eq!(verify_proof(&decls, &ax_plan, &pruned, &cert), Ok(()));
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
    let cert = try_prove_unsat(&decls, &plan, &pruned).expect("should prove LIA cycle");
    assert_eq!(verify_proof(&decls, &plan, &pruned, &cert), Ok(()));
}

#[test]
fn soundness_negative_tests_return_none() {
    let decls = vec![
        BoogieDecl::Const {
            name: "c1".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: Vec::new(),
        },
        BoogieDecl::Const {
            name: "c2".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: Vec::new(),
        },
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
        BoogieDecl::Const {
            name: "c1".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: Vec::new(),
        },
        BoogieDecl::Const {
            name: "c2".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: Vec::new(),
        },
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

    let check = |steps: Vec<ProofStep>, end: RefutationEnd| {
        verify_proof(
            &decls,
            &plan,
            &pruned_no_ax,
            &ProofCert {
                root: Refutation { steps, end },
            },
        )
    };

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
        verify_proof(
            &decls,
            &int_plan,
            &pruned_no_ax,
            &ProofCert {
                root: Refutation {
                    steps: vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
                    end: RefutationEnd::FarkasLia {
                        terms: vec![(FactId(1), 1)],
                    },
                },
            }
        ),
        Err(ProofError::InvalidFarkasResidual)
    ));
    assert!(matches!(
        verify_proof(
            &decls,
            &int_plan,
            &pruned_no_ax,
            &ProofCert {
                root: Refutation {
                    steps: vec![
                        ProofStep::Goal,
                        ProofStep::AndElimLeft(FactId(0)),
                        ProofStep::AndElimRight(FactId(0)),
                    ],
                    end: RefutationEnd::FarkasLia {
                        terms: vec![(FactId(1), 1), (FactId(2), 1)],
                    },
                },
            }
        ),
        Err(ProofError::InvalidFarkasResidual)
    ));
    // Farkas i128 overflow
    assert!(matches!(
        verify_proof(
            &decls,
            &int_plan,
            &pruned_no_ax,
            &ProofCert {
                root: Refutation {
                    steps: vec![ProofStep::Goal, ProofStep::AndElimLeft(FactId(0))],
                    end: RefutationEnd::FarkasLia {
                        terms: vec![(FactId(1), i128::MAX)],
                    },
                },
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
    let cert = try_prove_unsat(&decls, &unsat_false, &pruned).expect("should prove 1+1==3 false");
    assert_eq!(verify_proof(&decls, &unsat_false, &pruned, &cert), Ok(()));
}
