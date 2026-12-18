use std::collections::HashSet;
use std::fs;
use std::path::Path;

use crate::ast::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};

const EMBEDDED_PRELUDE: &str = include_str!("../assets/DafnyPrelude.bpl");

/// Preprocess `DafnyPrelude.bpl` directives (`#if UNICODE_CHAR`, etc.) for `--bprint`.
#[must_use]
pub fn preprocess_prelude(unicode_char: bool, custom_prelude: Option<&Path>) -> String {
    let raw = custom_prelude
        .and_then(|p| fs::read_to_string(p).ok())
        .unwrap_or_else(|| EMBEDDED_PRELUDE.to_owned());

    let mut defines = HashSet::new();
    if unicode_char {
        defines.insert("UNICODE_CHAR");
    }

    let mut out = String::with_capacity(raw.len());
    let mut stack: Vec<bool> = Vec::new();
    for line in raw.lines() {
        let trimmed = line.trim();
        if let Some(cond) = trimmed.strip_prefix("#if ") {
            let parent_active = stack.last().copied().unwrap_or(true);
            stack.push(parent_active && defines.contains(cond.trim()));
        } else if trimmed == "#else" {
            let parent_active = if stack.len() >= 2 {
                stack[stack.len() - 2]
            } else {
                true
            };
            if let Some(last) = stack.last_mut() {
                *last = parent_active && !*last;
            }
        } else if trimmed == "#endif" {
            let _ = stack.pop();
        } else if stack.iter().all(|b| *b) {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

/// Build strongly-sorted Boogie core theory declarations matching Dafny 4.11.0 `DafnyPrelude.bpl`.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn build_core_theory(unicode_char: bool) -> Vec<BoogieDecl> {
    let mut d = Vec::new();

    for sort in [
        "Box",
        "Ty",
        "LayerType",
        "char",
        "Seq",
        "Map",
        "IMap",
        "DatatypeType",
        "HandleType",
        "ref",
        "Field",
    ] {
        d.push(BoogieDecl::Sort(sort.to_owned()));
    }

    // Fuel / LayerType + Lit wrappers
    d.push(BoogieDecl::Const {
        name: "$LZ".to_owned(),
        sort: BoogieSort::LayerType,
        unique: true,
        uses: vec!["LayerType".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$LS".to_owned(),
        params: vec![("ly".to_owned(), BoogieSort::LayerType)],
        ret: BoogieSort::LayerType,
        body: None,
        uses: vec!["LayerType".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "AsFuelBottom".to_owned(),
        params: vec![("ly".to_owned(), BoogieSort::LayerType)],
        ret: BoogieSort::LayerType,
        body: None,
        uses: vec!["LayerType".to_owned()],
    });

    for (lit_fn, sort) in [
        ("LitInt", BoogieSort::Int),
        ("LitBool", BoogieSort::Bool),
        ("LitChar", BoogieSort::Char),
        ("LitReal", BoogieSort::Real),
        ("LitSeq", BoogieSort::Seq),
        ("LitSet", BoogieSort::Set),
        ("LitMultiSet", BoogieSort::MultiSet),
        ("LitMap", BoogieSort::Map),
        ("LitDt", BoogieSort::Datatype),
        ("LitBox", BoogieSort::Box),
    ] {
        d.push(BoogieDecl::Function {
            name: lit_fn.to_owned(),
            params: vec![("x".to_owned(), sort.clone())],
            ret: sort.clone(),
            body: None,
            uses: vec![lit_fn.to_owned()],
        });
        let x = BoogieExpr::var("x");
        let app = BoogieExpr::app(lit_fn, vec![x.clone()]);
        d.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), sort)],
                vec![vec![app.clone()]],
                None,
                BoogieExpr::eq(app, x),
            ),
            uses: vec![lit_fn.to_owned()],
        });
    }

    for (fname, bop) in [
        ("Mul", BBinOp::Mul),
        ("Div", BBinOp::Div),
        ("Mod", BBinOp::Mod),
    ] {
        d.push(BoogieDecl::Function {
            name: fname.to_owned(),
            params: vec![
                ("x".to_owned(), BoogieSort::Int),
                ("y".to_owned(), BoogieSort::Int),
            ],
            ret: BoogieSort::Int,
            body: None,
            uses: vec![fname.to_owned()],
        });
        let x = BoogieExpr::var("x");
        let y = BoogieExpr::var("y");
        let app = BoogieExpr::app(fname, vec![x.clone(), y.clone()]);
        d.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("x".to_owned(), BoogieSort::Int),
                    ("y".to_owned(), BoogieSort::Int),
                ],
                vec![vec![app.clone()]],
                None,
                BoogieExpr::eq(app, BoogieExpr::bin(bop, x, y)),
            ),
            uses: vec![fname.to_owned()],
        });
    }

    // Character bounds
    let n = BoogieExpr::var("n");
    let char_pred = if unicode_char {
        let low = BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), n.clone()),
            BoogieExpr::bin(BBinOp::Lt, n.clone(), BoogieExpr::int(55296)),
        );
        let high = BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(57344), n.clone()),
            BoogieExpr::bin(BBinOp::Lt, n, BoogieExpr::int(1_114_112)),
        );
        BoogieExpr::or(low, high)
    } else {
        BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), n.clone()),
            BoogieExpr::bin(BBinOp::Lt, n, BoogieExpr::int(65536)),
        )
    };
    d.push(BoogieDecl::Function {
        name: "char#IsChar".to_owned(),
        params: vec![("n".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Bool,
        body: Some(char_pred),
        uses: vec!["char".to_owned(), "char#IsChar".to_owned()],
    });

    // Character conversion and arithmetic matching DafnyPrelude.bpl
    d.push(BoogieDecl::Function {
        name: "char#FromInt".to_owned(),
        params: vec![("n".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Char,
        body: None,
        uses: vec!["char".to_owned(), "char#FromInt".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "char#ToInt".to_owned(),
        params: vec![("ch".to_owned(), BoogieSort::Char)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["char".to_owned(), "char#ToInt".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "char#Plus".to_owned(),
        params: vec![
            ("a".to_owned(), BoogieSort::Char),
            ("b".to_owned(), BoogieSort::Char),
        ],
        ret: BoogieSort::Char,
        body: None,
        uses: vec!["char".to_owned(), "char#Plus".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "char#Minus".to_owned(),
        params: vec![
            ("a".to_owned(), BoogieSort::Char),
            ("b".to_owned(), BoogieSort::Char),
        ],
        ret: BoogieSort::Char,
        body: None,
        uses: vec!["char".to_owned(), "char#Minus".to_owned()],
    });

    let cn = BoogieExpr::var("n");
    let cfrom = BoogieExpr::app("char#FromInt", vec![cn.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("n".to_owned(), BoogieSort::Int)],
            vec![vec![cfrom.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::app("char#IsChar", vec![cn.clone()]),
                BoogieExpr::eq(BoogieExpr::app("char#ToInt", vec![cfrom]), cn),
            ),
        ),
        uses: vec![
            "char".to_owned(),
            "char#FromInt".to_owned(),
            "char#ToInt".to_owned(),
            "char#IsChar".to_owned(),
        ],
    });

    let cch = BoogieExpr::var("ch");
    let cto = BoogieExpr::app("char#ToInt", vec![cch.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("ch".to_owned(), BoogieSort::Char)],
            vec![vec![cto.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::eq(BoogieExpr::app("char#FromInt", vec![cto.clone()]), cch),
                BoogieExpr::app("char#IsChar", vec![cto]),
            ),
        ),
        uses: vec![
            "char".to_owned(),
            "char#ToInt".to_owned(),
            "char#FromInt".to_owned(),
            "char#IsChar".to_owned(),
        ],
    });

    let ca = BoogieExpr::var("a");
    let cb = BoogieExpr::var("b");
    let cplus = BoogieExpr::app("char#Plus", vec![ca.clone(), cb.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Char),
                ("b".to_owned(), BoogieSort::Char),
            ],
            vec![vec![cplus.clone()]],
            None,
            BoogieExpr::eq(
                cplus,
                BoogieExpr::app(
                    "char#FromInt",
                    vec![BoogieExpr::bin(
                        BBinOp::Add,
                        BoogieExpr::app("char#ToInt", vec![ca.clone()]),
                        BoogieExpr::app("char#ToInt", vec![cb.clone()]),
                    )],
                ),
            ),
        ),
        uses: vec![
            "char".to_owned(),
            "char#Plus".to_owned(),
            "char#FromInt".to_owned(),
            "char#ToInt".to_owned(),
        ],
    });

    let cminus = BoogieExpr::app("char#Minus", vec![ca.clone(), cb.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Char),
                ("b".to_owned(), BoogieSort::Char),
            ],
            vec![vec![cminus.clone()]],
            None,
            BoogieExpr::eq(
                cminus,
                BoogieExpr::app(
                    "char#FromInt",
                    vec![BoogieExpr::bin(
                        BBinOp::Sub,
                        BoogieExpr::app("char#ToInt", vec![ca]),
                        BoogieExpr::app("char#ToInt", vec![cb]),
                    )],
                ),
            ),
        ),
        uses: vec![
            "char".to_owned(),
            "char#Minus".to_owned(),
            "char#FromInt".to_owned(),
            "char#ToInt".to_owned(),
        ],
    });

    // Real floor & int-to-real conversion
    d.push(BoogieDecl::Function {
        name: "Real#FromInt".to_owned(),
        params: vec![("x".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Real,
        body: None,
        uses: vec!["Real#FromInt".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "Real#Floor".to_owned(),
        params: vec![("r".to_owned(), BoogieSort::Real)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["Real#Floor".to_owned()],
    });

    // Boxing / Unboxing per strongly-sorted domain
    add_boxing_theory(&mut d);
    // Datatype rank
    add_dt_rank_theory(&mut d);
    add_ordinal_theory(&mut d);
    // Sequence axioms
    add_seq_theory(&mut d);
    // Set axioms
    add_set_theory(&mut d);
    // MultiSet axioms
    add_multiset_theory(&mut d);
    // Map axioms
    add_map_theory(&mut d);
    // Heap, reference, and array axioms
    add_heap_and_array_theory(&mut d);
    // Higher-order Apply#N declarations (pruned when unused)
    for arity in 0..=6 {
        let name = format!("Apply#{arity}");
        let mut params = vec![("h".to_owned(), BoogieSort::Handle)];
        for i in 0..arity {
            params.push((format!("a{i}"), BoogieSort::Box));
        }
        d.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Box,
            body: None,
            uses: vec![name],
        });
    }

    d
}

fn add_boxing_theory(d: &mut Vec<BoogieDecl>) {
    for (tag, sort) in [
        ("Int", BoogieSort::Int),
        ("Bool", BoogieSort::Bool),
        ("Char", BoogieSort::Char),
        ("Real", BoogieSort::Real),
        ("Seq", BoogieSort::Seq),
        ("Set", BoogieSort::Set),
        ("MultiSet", BoogieSort::MultiSet),
        ("Map", BoogieSort::Map),
        ("Dt", BoogieSort::Datatype),
        ("Handle", BoogieSort::Handle),
        ("Ref", BoogieSort::Ref),
    ] {
        let box_fn = format!("Box_{tag}");
        let unbox_fn = format!("Unbox_{tag}");
        let uses = vec![box_fn.clone(), unbox_fn.clone()];
        d.push(BoogieDecl::Function {
            name: box_fn.clone(),
            params: vec![("x".to_owned(), sort.clone())],
            ret: BoogieSort::Box,
            body: None,
            uses: uses.clone(),
        });
        d.push(BoogieDecl::Function {
            name: unbox_fn.clone(),
            params: vec![("b".to_owned(), BoogieSort::Box)],
            ret: sort.clone(),
            body: None,
            uses: uses.clone(),
        });
        let x = BoogieExpr::var("x");
        let bx = BoogieExpr::app(&box_fn, vec![x.clone()]);
        d.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), sort)],
                vec![vec![bx.clone()]],
                Some(3),
                BoogieExpr::eq(BoogieExpr::app(&unbox_fn, vec![bx]), x),
            ),
            uses: uses.clone(),
        });
        let b = BoogieExpr::var("b");
        let ub = BoogieExpr::app(&unbox_fn, vec![b.clone()]);
        d.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("b".to_owned(), BoogieSort::Box)],
                vec![vec![ub.clone()]],
                None,
                BoogieExpr::eq(BoogieExpr::app(&box_fn, vec![ub]), b),
            ),
            uses,
        });
    }
}

fn add_dt_rank_theory(d: &mut Vec<BoogieDecl>) {
    d.push(BoogieDecl::Function {
        name: "DtRank".to_owned(),
        params: vec![("d".to_owned(), BoogieSort::Datatype)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["DtRank".to_owned()],
    });
    let dv = BoogieExpr::var("d");
    let rank = BoogieExpr::app("DtRank", vec![dv.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("d".to_owned(), BoogieSort::Datatype)],
            vec![vec![rank.clone()]],
            None,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), rank.clone()),
        ),
        uses: vec!["DtRank".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "BoxRank".to_owned(),
        params: vec![("b".to_owned(), BoogieSort::Box)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["BoxRank".to_owned()],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("d".to_owned(), BoogieSort::Datatype)],
            vec![vec![rank.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("BoxRank", vec![BoogieExpr::app("Box_Dt", vec![dv])]),
                rank,
            ),
        ),
        uses: vec!["BoxRank".to_owned(), "DtRank".to_owned()],
    });
}

fn add_ordinal_theory(d: &mut Vec<BoogieDecl>) {
    for (name, params, ret) in [
        (
            "ORD#IsLimit",
            vec![("o".to_owned(), BoogieSort::Int)],
            BoogieSort::Bool,
        ),
        (
            "ORD#IsNat",
            vec![("o".to_owned(), BoogieSort::Int)],
            BoogieSort::Bool,
        ),
        (
            "ORD#Offset",
            vec![("o".to_owned(), BoogieSort::Int)],
            BoogieSort::Int,
        ),
    ] {
        d.push(BoogieDecl::Function {
            name: name.to_owned(),
            params,
            ret,
            body: None,
            uses: vec!["ORD".to_owned(), name.to_owned()],
        });
    }
    let ov = BoogieExpr::var("o");
    let ord_off = BoogieExpr::app("ORD#Offset", vec![ov.clone()]);
    let ord_nat = BoogieExpr::app("ORD#IsNat", vec![ov.clone()]);
    let ord_lim = BoogieExpr::app("ORD#IsLimit", vec![ov.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![vec![ord_off.clone()]],
            None,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ord_off.clone()),
        ),
        uses: vec!["ORD".to_owned()],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![vec![ord_lim.clone()], vec![ord_off.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                ord_lim,
                BoogieExpr::eq(ord_off.clone(), BoogieExpr::int(0)),
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![vec![ord_nat.clone()]],
            None,
            BoogieExpr::implies(
                ord_nat,
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ov.clone()),
                    BoogieExpr::eq(ord_off, ov),
                ),
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
    let on = BoogieExpr::var("n");
    let lit_n = BoogieExpr::app("LitInt", vec![on.clone()]);
    let ord_off_lit = BoogieExpr::app("ORD#Offset", vec![lit_n.clone()]);
    let ord_lim_lit = BoogieExpr::app("ORD#IsLimit", vec![lit_n.clone()]);
    let ord_nat_lit = BoogieExpr::app("ORD#IsNat", vec![lit_n.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("n".to_owned(), BoogieSort::Int)],
            vec![
                vec![ord_off_lit.clone()],
                vec![ord_lim_lit],
                vec![ord_nat_lit.clone()],
            ],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), on),
                BoogieExpr::and(ord_nat_lit, BoogieExpr::eq(ord_off_lit, lit_n)),
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
    add_ordinal_step_axioms(d);
}

fn add_ordinal_step_axioms(d: &mut Vec<BoogieDecl>) {
    let o_pred = BoogieExpr::var("o");
    let o_minus_1 = BoogieExpr::bin(BBinOp::Sub, o_pred.clone(), BoogieExpr::int(1));
    let ord_off_pred = BoogieExpr::app("ORD#Offset", vec![o_pred]);
    let ord_off_m1 = BoogieExpr::app("ORD#Offset", vec![o_minus_1.clone()]);
    let ord_lim_m1 = BoogieExpr::app("ORD#IsLimit", vec![o_minus_1]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![vec![ord_off_m1.clone()], vec![ord_lim_m1]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), ord_off_pred.clone()),
                BoogieExpr::eq(
                    ord_off_m1,
                    BoogieExpr::bin(BBinOp::Sub, ord_off_pred, BoogieExpr::int(1)),
                ),
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
    let o_succ = BoogieExpr::var("o");
    let o_plus_1 = BoogieExpr::bin(BBinOp::Add, o_succ.clone(), BoogieExpr::int(1));
    let ord_nat_s = BoogieExpr::app("ORD#IsNat", vec![o_succ.clone()]);
    let ord_nat_p1 = BoogieExpr::app("ORD#IsNat", vec![o_plus_1.clone()]);
    let ord_next_off = BoogieExpr::app("ORD#Offset", vec![o_plus_1.clone()]);
    let ord_next_lim = BoogieExpr::app("ORD#IsLimit", vec![o_plus_1.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![
                vec![ord_nat_p1.clone()],
                vec![ord_next_off.clone()],
                vec![ord_next_lim],
            ],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    ord_nat_s,
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), o_succ),
                ),
                BoogieExpr::and(ord_nat_p1, BoogieExpr::eq(ord_next_off, o_plus_1)),
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
    let o_nat_m1 = BoogieExpr::var("o");
    let om1_expr = BoogieExpr::bin(BBinOp::Sub, o_nat_m1.clone(), BoogieExpr::int(1));
    let ord_nat_om1 = BoogieExpr::app("ORD#IsNat", vec![om1_expr]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Int)],
            vec![vec![ord_nat_om1.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::app("ORD#IsNat", vec![o_nat_m1.clone()]),
                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), o_nat_m1),
                ),
                ord_nat_om1,
            ),
        ),
        uses: vec!["ORD".to_owned()],
    });
}

#[allow(clippy::too_many_lines)]
fn add_seq_theory(decls: &mut Vec<BoogieDecl>) {
    let seq_sorts = [
        ("Seq#Length", vec![("s", BoogieSort::Seq)], BoogieSort::Int),
        ("Seq#Empty", vec![], BoogieSort::Seq),
        (
            "Seq#Singleton",
            vec![("v", BoogieSort::Box)],
            BoogieSort::Seq,
        ),
        (
            "Seq#Build",
            vec![("s", BoogieSort::Seq), ("v", BoogieSort::Box)],
            BoogieSort::Seq,
        ),
        (
            "Seq#Build_inv0",
            vec![("s", BoogieSort::Seq)],
            BoogieSort::Seq,
        ),
        (
            "Seq#Build_inv1",
            vec![("s", BoogieSort::Seq)],
            BoogieSort::Box,
        ),
        (
            "Seq#Append",
            vec![("s0", BoogieSort::Seq), ("s1", BoogieSort::Seq)],
            BoogieSort::Seq,
        ),
        (
            "Seq#Index",
            vec![("s", BoogieSort::Seq), ("i", BoogieSort::Int)],
            BoogieSort::Box,
        ),
        (
            "Seq#Update",
            vec![
                ("s", BoogieSort::Seq),
                ("i", BoogieSort::Int),
                ("v", BoogieSort::Box),
            ],
            BoogieSort::Seq,
        ),
        (
            "Seq#Contains",
            vec![("s", BoogieSort::Seq), ("x", BoogieSort::Box)],
            BoogieSort::Bool,
        ),
        (
            "Seq#Equal",
            vec![("s0", BoogieSort::Seq), ("s1", BoogieSort::Seq)],
            BoogieSort::Bool,
        ),
        (
            "Seq#SameUntil",
            vec![
                ("s0", BoogieSort::Seq),
                ("s1", BoogieSort::Seq),
                ("n", BoogieSort::Int),
            ],
            BoogieSort::Bool,
        ),
        (
            "Seq#Take",
            vec![("s", BoogieSort::Seq), ("n", BoogieSort::Int)],
            BoogieSort::Seq,
        ),
        (
            "Seq#Drop",
            vec![("s", BoogieSort::Seq), ("n", BoogieSort::Int)],
            BoogieSort::Seq,
        ),
    ];

    for (name, params, ret) in seq_sorts {
        let uses = if name == "Seq#Contains" {
            vec![name.to_owned()]
        } else {
            vec!["Seq".to_owned(), name.to_owned()]
        };
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses,
        });
    }

    let vs = BoogieExpr::var("s");
    let s0 = BoogieExpr::var("s0");
    let s1 = BoogieExpr::var("s1");
    let vv = BoogieExpr::var("v");
    let vx = BoogieExpr::var("x");
    let vi = BoogieExpr::var("i");
    let vj = BoogieExpr::var("j");
    let vn = BoogieExpr::var("n");
    let seq_use = vec!["Seq".to_owned()];

    let len = |e: BoogieExpr| BoogieExpr::app("Seq#Length", vec![e]);
    let idx = |se: BoogieExpr, ie: BoogieExpr| BoogieExpr::app("Seq#Index", vec![se, ie]);
    let empty = BoogieExpr::app("Seq#Empty", Vec::new());

    // 0 <= Seq#Length(s)
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![len(vs.clone())]],
            None,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), len(vs.clone())),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Length(Seq#Empty()) == 0
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(len(empty.clone()), BoogieExpr::int(0)),
        uses: seq_use.clone(),
    });
    // Seq#Length(s) == 0 ==> s == Seq#Empty()
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![len(vs.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::eq(len(vs.clone()), BoogieExpr::int(0)),
                BoogieExpr::eq(vs.clone(), empty.clone()),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Singleton
    let sing = BoogieExpr::app("Seq#Singleton", vec![vv.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("v".to_owned(), BoogieSort::Box)],
            vec![vec![sing.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::eq(len(sing.clone()), BoogieExpr::int(1)),
                BoogieExpr::eq(idx(sing, BoogieExpr::int(0)), vv.clone()),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Build
    let build = BoogieExpr::app("Seq#Build", vec![vs.clone(), vv.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![build.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::eq(
                    BoogieExpr::app("Seq#Build_inv0", vec![build.clone()]),
                    vs.clone(),
                ),
                BoogieExpr::and(
                    BoogieExpr::eq(
                        BoogieExpr::app("Seq#Build_inv1", vec![build.clone()]),
                        vv.clone(),
                    ),
                    BoogieExpr::eq(
                        len(build.clone()),
                        BoogieExpr::bin(BBinOp::Add, BoogieExpr::int(1), len(vs.clone())),
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![idx(build.clone(), vi.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::implies(
                    BoogieExpr::eq(vi.clone(), len(vs.clone())),
                    BoogieExpr::eq(idx(build.clone(), vi.clone()), vv.clone()),
                ),
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Neq, vi.clone(), len(vs.clone())),
                    BoogieExpr::eq(idx(build.clone(), vi.clone()), idx(vs.clone(), vi.clone())),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Append
    let app_s = BoogieExpr::app("Seq#Append", vec![s0.clone(), s1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
            ],
            vec![vec![len(app_s.clone())]],
            None,
            BoogieExpr::eq(
                len(app_s.clone()),
                BoogieExpr::bin(BBinOp::Add, len(s0.clone()), len(s1.clone())),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![idx(app_s.clone(), vn.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Lt, vn.clone(), len(s0.clone())),
                    BoogieExpr::eq(idx(app_s.clone(), vn.clone()), idx(s0.clone(), vn.clone())),
                ),
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Le, len(s0.clone()), vn.clone()),
                    BoogieExpr::eq(
                        idx(app_s, vn.clone()),
                        idx(
                            s1.clone(),
                            BoogieExpr::bin(BBinOp::Sub, vn.clone(), len(s0.clone())),
                        ),
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Update
    let upd = BoogieExpr::app("Seq#Update", vec![vs.clone(), vi.clone(), vv.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![len(upd.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi.clone(), len(vs.clone())),
                ),
                BoogieExpr::eq(len(upd.clone()), len(vs.clone())),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![idx(upd.clone(), vn.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vn.clone(), len(vs.clone())),
                ),
                BoogieExpr::and(
                    BoogieExpr::implies(
                        BoogieExpr::eq(vi.clone(), vn.clone()),
                        BoogieExpr::eq(idx(upd.clone(), vn.clone()), vv.clone()),
                    ),
                    BoogieExpr::implies(
                        BoogieExpr::bin(BBinOp::Neq, vi.clone(), vn.clone()),
                        BoogieExpr::eq(idx(upd, vn.clone()), idx(vs.clone(), vn.clone())),
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Take
    let take = BoogieExpr::app("Seq#Take", vec![vs.clone(), vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![len(take.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::bin(BBinOp::Le, vn.clone(), len(vs.clone())),
                ),
                BoogieExpr::eq(len(take.clone()), vn.clone()),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("j".to_owned(), BoogieSort::Int),
            ],
            vec![
                vec![idx(take.clone(), vj.clone())],
                vec![idx(vs.clone(), vj.clone()), take.clone()],
            ],
            Some(11),
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vj.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Lt, vj.clone(), vn.clone()),
                        BoogieExpr::bin(BBinOp::Lt, vj.clone(), len(vs.clone())),
                    ),
                ),
                BoogieExpr::eq(idx(take.clone(), vj.clone()), idx(vs.clone(), vj.clone())),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Drop
    let drop_s = BoogieExpr::app("Seq#Drop", vec![vs.clone(), vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![len(drop_s.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::bin(BBinOp::Le, vn.clone(), len(vs.clone())),
                ),
                BoogieExpr::eq(
                    len(drop_s.clone()),
                    BoogieExpr::bin(BBinOp::Sub, len(vs.clone()), vn.clone()),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("j".to_owned(), BoogieSort::Int),
            ],
            vec![vec![idx(drop_s.clone(), vj.clone())]],
            Some(11),
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vj.clone()),
                        BoogieExpr::bin(
                            BBinOp::Lt,
                            vj.clone(),
                            BoogieExpr::bin(BBinOp::Sub, len(vs.clone()), vn.clone()),
                        ),
                    ),
                ),
                BoogieExpr::eq(
                    idx(drop_s.clone(), vj.clone()),
                    idx(
                        vs.clone(),
                        BoogieExpr::bin(BBinOp::Add, vj.clone(), vn.clone()),
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("j".to_owned(), BoogieSort::Int),
            ],
            vec![vec![idx(vs.clone(), vj.clone()), drop_s.clone()]],
            Some(11),
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, vn.clone(), vj.clone()),
                        BoogieExpr::bin(BBinOp::Lt, vj.clone(), len(vs.clone())),
                    ),
                ),
                BoogieExpr::eq(
                    idx(
                        drop_s.clone(),
                        BoogieExpr::bin(BBinOp::Sub, vj.clone(), vn.clone()),
                    ),
                    idx(vs.clone(), vj.clone()),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Contains
    let seq_contains_use = vec!["Seq#Contains".to_owned()];
    let contains = BoogieExpr::app("Seq#Contains", vec![vs.clone(), vx.clone()]);
    let bi = BoogieExpr::var("i");
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![contains.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                contains,
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("i".to_owned(), BoogieSort::Int)],
                    triggers: vec![vec![idx(vs.clone(), bi.clone())]],
                    weight: None,
                    body: Box::new(BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), bi.clone()),
                        BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Lt, bi.clone(), len(vs.clone())),
                            BoogieExpr::eq(idx(vs.clone(), bi), vx.clone()),
                        ),
                    )),
                },
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("x".to_owned(), BoogieSort::Box)],
            vec![vec![BoogieExpr::app(
                "Seq#Contains",
                vec![empty, vx.clone()],
            )]],
            None,
            BoogieExpr::not(BoogieExpr::app(
                "Seq#Contains",
                vec![BoogieExpr::app("Seq#Empty", Vec::new()), vx.clone()],
            )),
        ),
        uses: seq_contains_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("v".to_owned(), BoogieSort::Box),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![BoogieExpr::app(
                "Seq#Contains",
                vec![build.clone(), vx.clone()],
            )]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::app("Seq#Contains", vec![build, vx.clone()]),
                BoogieExpr::or(
                    BoogieExpr::eq(vv.clone(), vx.clone()),
                    BoogieExpr::app("Seq#Contains", vec![vs.clone(), vx.clone()]),
                ),
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    let cs0 = BoogieExpr::var("s0");
    let cs1 = BoogieExpr::var("s1");
    let c_app = BoogieExpr::app("Seq#Append", vec![cs0.clone(), cs1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![BoogieExpr::app(
                "Seq#Contains",
                vec![c_app.clone(), vx.clone()],
            )]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::app("Seq#Contains", vec![c_app, vx.clone()]),
                BoogieExpr::or(
                    BoogieExpr::app("Seq#Contains", vec![cs0, vx.clone()]),
                    BoogieExpr::app("Seq#Contains", vec![cs1, vx.clone()]),
                ),
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    let cn = BoogieExpr::var("n");
    let ci = BoogieExpr::var("i");
    let c_take = BoogieExpr::app("Seq#Take", vec![vs.clone(), cn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![BoogieExpr::app(
                "Seq#Contains",
                vec![c_take.clone(), vx.clone()],
            )]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::app("Seq#Contains", vec![c_take, vx.clone()]),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("i".to_owned(), BoogieSort::Int)],
                    triggers: vec![vec![idx(vs.clone(), ci.clone())]],
                    weight: None,
                    body: Box::new(BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ci.clone()),
                        BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Lt, ci.clone(), cn.clone()),
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Lt, ci.clone(), len(vs.clone())),
                                BoogieExpr::eq(idx(vs.clone(), ci.clone()), vx.clone()),
                            ),
                        ),
                    )),
                },
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    let c_take_f = BoogieExpr::app("Seq#Take", vec![vs.clone(), cn.clone()]);
    let take_contains = BoogieExpr::app("Seq#Contains", vec![c_take_f, vx.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![take_contains.clone()]],
            None,
            BoogieExpr::implies(
                take_contains,
                BoogieExpr::app("Seq#Contains", vec![vs.clone(), vx.clone()]),
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    let c_drop = BoogieExpr::app("Seq#Drop", vec![vs.clone(), cn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![BoogieExpr::app(
                "Seq#Contains",
                vec![c_drop.clone(), vx.clone()],
            )]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::app("Seq#Contains", vec![c_drop, vx.clone()]),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("i".to_owned(), BoogieSort::Int)],
                    triggers: vec![vec![idx(vs.clone(), ci.clone())]],
                    weight: None,
                    body: Box::new(BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), cn.clone()),
                        BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Le, cn.clone(), ci.clone()),
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Lt, ci.clone(), len(vs.clone())),
                                BoogieExpr::eq(idx(vs.clone(), ci), vx.clone()),
                            ),
                        ),
                    )),
                },
            ),
        ),
        uses: seq_contains_use.clone(),
    });
    let c_drop_f = BoogieExpr::app("Seq#Drop", vec![vs.clone(), cn]);
    let drop_contains = BoogieExpr::app("Seq#Contains", vec![c_drop_f, vx.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![drop_contains.clone()]],
            None,
            BoogieExpr::implies(
                drop_contains,
                BoogieExpr::app("Seq#Contains", vec![vs.clone(), vx]),
            ),
        ),
        uses: seq_contains_use,
    });
    // Boundary simplifications for Seq#Take and Seq#Drop
    let drop_zero = BoogieExpr::app("Seq#Drop", vec![vs.clone(), BoogieExpr::int(0)]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![drop_zero.clone()]],
            None,
            BoogieExpr::eq(drop_zero, vs.clone()),
        ),
        uses: seq_use.clone(),
    });
    let take_zero = BoogieExpr::app("Seq#Take", vec![vs.clone(), BoogieExpr::int(0)]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![take_zero.clone()]],
            None,
            BoogieExpr::eq(take_zero, BoogieExpr::app("Seq#Empty", Vec::new())),
        ),
        uses: seq_use.clone(),
    });
    let take_all = BoogieExpr::app("Seq#Take", vec![vs.clone(), len(vs.clone())]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![take_all.clone()]],
            None,
            BoogieExpr::eq(take_all, vs.clone()),
        ),
        uses: seq_use.clone(),
    });
    let drop_all = BoogieExpr::app("Seq#Drop", vec![vs.clone(), len(vs.clone())]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![drop_all.clone()]],
            None,
            BoogieExpr::eq(drop_all, BoogieExpr::app("Seq#Empty", Vec::new())),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Take/Seq#Drop on Seq#Append at length boundary, Seq#Drop on Seq#Build, Seq#Update, and nested Seq#Drop (DafnyPrelude.bpl parity)
    let app_st = BoogieExpr::app("Seq#Append", vec![s0.clone(), s1.clone()]);
    let take_app = BoogieExpr::app("Seq#Take", vec![app_st.clone(), vn.clone()]);
    let drop_app = BoogieExpr::app("Seq#Drop", vec![app_st, vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![take_app.clone()], vec![drop_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::eq(vn.clone(), len(s0.clone())),
                BoogieExpr::and(
                    BoogieExpr::eq(take_app, s0.clone()),
                    BoogieExpr::eq(drop_app, s1.clone()),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    let build_sv = BoogieExpr::app("Seq#Build", vec![vs.clone(), vv.clone()]);
    let drop_build = BoogieExpr::app("Seq#Drop", vec![build_sv, vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![drop_build.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::bin(BBinOp::Le, vn.clone(), len(vs.clone())),
                ),
                BoogieExpr::eq(
                    drop_build,
                    BoogieExpr::app("Seq#Build", vec![drop_s.clone(), vv.clone()]),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    let upd_siv = BoogieExpr::app("Seq#Update", vec![vs.clone(), vi.clone(), vv.clone()]);
    let take_upd = BoogieExpr::app("Seq#Take", vec![upd_siv.clone(), vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![take_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Lt, vi.clone(), vn.clone()),
                        BoogieExpr::bin(BBinOp::Le, vn.clone(), len(vs.clone())),
                    ),
                ),
                BoogieExpr::eq(
                    take_upd.clone(),
                    BoogieExpr::app("Seq#Update", vec![take.clone(), vi.clone(), vv.clone()]),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![take_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, vn.clone(), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi.clone(), len(vs.clone())),
                ),
                BoogieExpr::eq(take_upd, take),
            ),
        ),
        uses: seq_use.clone(),
    });
    let drop_upd = BoogieExpr::app("Seq#Drop", vec![upd_siv, vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![drop_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, vn.clone(), vi.clone()),
                        BoogieExpr::bin(BBinOp::Lt, vi.clone(), len(vs.clone())),
                    ),
                ),
                BoogieExpr::eq(
                    drop_upd.clone(),
                    BoogieExpr::app(
                        "Seq#Update",
                        vec![
                            drop_s.clone(),
                            BoogieExpr::bin(BBinOp::Sub, vi.clone(), vn.clone()),
                            vv,
                        ],
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![drop_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Lt, vi, vn.clone()),
                        BoogieExpr::bin(BBinOp::Le, vn.clone(), len(vs.clone())),
                    ),
                ),
                BoogieExpr::eq(drop_upd, drop_s),
            ),
        ),
        uses: seq_use.clone(),
    });
    let vm_drop = BoogieExpr::var("m");
    let drop_drop = BoogieExpr::app(
        "Seq#Drop",
        vec![
            BoogieExpr::app("Seq#Drop", vec![vs.clone(), vm_drop.clone()]),
            vn.clone(),
        ],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("m".to_owned(), BoogieSort::Int),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![drop_drop.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vm_drop.clone()),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                        BoogieExpr::bin(
                            BBinOp::Le,
                            BoogieExpr::bin(BBinOp::Add, vm_drop.clone(), vn.clone()),
                            len(vs.clone()),
                        ),
                    ),
                ),
                BoogieExpr::eq(
                    drop_drop,
                    BoogieExpr::app(
                        "Seq#Drop",
                        vec![vs, BoogieExpr::bin(BBinOp::Add, vm_drop, vn.clone())],
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    // Seq#Equal + extensionality
    let seq_eq = BoogieExpr::app("Seq#Equal", vec![s0.clone(), s1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
            ],
            vec![vec![seq_eq.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                seq_eq.clone(),
                BoogieExpr::and(
                    BoogieExpr::eq(len(s0.clone()), len(s1.clone())),
                    BoogieExpr::forall(
                        vec![("j".to_owned(), BoogieSort::Int)],
                        vec![
                            vec![idx(s0.clone(), vj.clone())],
                            vec![idx(s1.clone(), vj.clone())],
                        ],
                        None,
                        BoogieExpr::implies(
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vj.clone()),
                                BoogieExpr::bin(BBinOp::Lt, vj.clone(), len(s0.clone())),
                            ),
                            BoogieExpr::eq(
                                idx(s0.clone(), vj.clone()),
                                idx(s1.clone(), vj.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        uses: seq_use.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
            ],
            vec![vec![seq_eq.clone()]],
            None,
            BoogieExpr::implies(seq_eq, BoogieExpr::eq(s0.clone(), s1.clone())),
        ),
        uses: seq_use.clone(),
    });
    // Seq#SameUntil
    let same = BoogieExpr::app("Seq#SameUntil", vec![s0.clone(), s1.clone(), vn.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![same.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                same,
                BoogieExpr::forall(
                    vec![("j".to_owned(), BoogieSort::Int)],
                    vec![
                        vec![idx(s0.clone(), vj.clone())],
                        vec![idx(s1.clone(), vj.clone())],
                    ],
                    None,
                    BoogieExpr::implies(
                        BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vj.clone()),
                            BoogieExpr::bin(BBinOp::Lt, vj.clone(), vn),
                        ),
                        BoogieExpr::eq(idx(s0, vj.clone()), idx(s1, vj)),
                    ),
                ),
            ),
        ),
        uses: seq_use,
    });

    // Seq#Rank (for termination proofs through seq<Datatype>)
    let rank_use = vec!["Seq#Rank".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "Seq#Rank".to_owned(),
        params: vec![("s".to_owned(), BoogieSort::Seq)],
        ret: BoogieSort::Int,
        body: None,
        uses: rank_use.clone(),
    });
    let vi = BoogieExpr::var("i");
    let vs = BoogieExpr::var("s");
    let dt_elem = BoogieExpr::app("Unbox_Dt", vec![idx(vs.clone(), vi.clone())]);
    let dt_rank_elem = BoogieExpr::app("DtRank", vec![dt_elem]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![dt_rank_elem.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi.clone(), len(vs.clone())),
                ),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    dt_rank_elem,
                    BoogieExpr::app("Seq#Rank", vec![vs.clone()]),
                ),
            ),
        ),
        uses: rank_use.clone(),
    });
    let drop_s = BoogieExpr::app("Seq#Drop", vec![vs.clone(), vi.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![BoogieExpr::app("Seq#Rank", vec![drop_s.clone()])]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Le, vi.clone(), len(vs.clone())),
                ),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::app("Seq#Rank", vec![drop_s]),
                    BoogieExpr::app("Seq#Rank", vec![vs.clone()]),
                ),
            ),
        ),
        uses: rank_use.clone(),
    });
    let take_s = BoogieExpr::app("Seq#Take", vec![vs.clone(), vi.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![BoogieExpr::app("Seq#Rank", vec![take_s.clone()])]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi, len(vs.clone())),
                ),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::app("Seq#Rank", vec![take_s]),
                    BoogieExpr::app("Seq#Rank", vec![vs]),
                ),
            ),
        ),
        uses: rank_use,
    });
}

#[allow(clippy::too_many_lines)]
fn add_set_theory(decls: &mut Vec<BoogieDecl>) {
    let uses = vec!["Set".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "Set#Empty".to_owned(),
        params: Vec::new(),
        ret: BoogieSort::Set,
        body: Some(BoogieExpr::ConstArray(
            BoogieSort::Box,
            Box::new(BoogieExpr::BoolLit(false)),
        )),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Function {
        name: "Set#IsMember".to_owned(),
        params: vec![
            ("s".to_owned(), BoogieSort::Set),
            ("x".to_owned(), BoogieSort::Box),
        ],
        ret: BoogieSort::Bool,
        body: Some(BoogieExpr::Select(
            Box::new(BoogieExpr::var("s")),
            Box::new(BoogieExpr::var("x")),
        )),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Function {
        name: "Set#UnionOne".to_owned(),
        params: vec![
            ("s".to_owned(), BoogieSort::Set),
            ("x".to_owned(), BoogieSort::Box),
        ],
        ret: BoogieSort::Set,
        body: None,
        uses: uses.clone(),
    });

    for (name, params, ret) in [
        (
            "Set#Union",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Set,
        ),
        (
            "Set#Intersection",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Set,
        ),
        (
            "Set#Difference",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Set,
        ),
        (
            "Set#Subset",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Bool,
        ),
        (
            "Set#Equal",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Bool,
        ),
        (
            "Set#Disjoint",
            vec![("a", BoogieSort::Set), ("b", BoogieSort::Set)],
            BoogieSort::Bool,
        ),
        ("Set#Card", vec![("s", BoogieSort::Set)], BoogieSort::Int),
    ] {
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses: uses.clone(),
        });
    }

    let va = BoogieExpr::var("a");
    let vb = BoogieExpr::var("b");
    let vs = BoogieExpr::var("s");
    let vo = BoogieExpr::var("o");
    let vx = BoogieExpr::var("x");
    let mem = |se: BoogieExpr, oe: BoogieExpr| BoogieExpr::Select(Box::new(se), Box::new(oe));
    let card = |se: BoogieExpr| BoogieExpr::app("Set#Card", vec![se]);

    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![card(vs.clone())]],
            None,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), card(vs)),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            card(BoogieExpr::app("Set#Empty", Vec::new())),
            BoogieExpr::int(0),
        ),
        uses: uses.clone(),
    });
    let vy = BoogieExpr::var("y");
    let uone = BoogieExpr::app("Set#UnionOne", vec![va.clone(), vx.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("x".to_owned(), BoogieSort::Box),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mem(uone.clone(), vo.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                mem(uone.clone(), vo.clone()),
                BoogieExpr::or(
                    BoogieExpr::eq(vo.clone(), vx.clone()),
                    mem(va.clone(), vo.clone()),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![uone.clone()]],
            None,
            mem(uone.clone(), vx.clone()),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("x".to_owned(), BoogieSort::Box),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![uone.clone(), mem(va.clone(), vy.clone())]],
            None,
            BoogieExpr::implies(mem(va.clone(), vy.clone()), mem(uone.clone(), vy.clone())),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![card(uone.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::implies(
                    mem(va.clone(), vx.clone()),
                    BoogieExpr::eq(card(uone.clone()), card(va.clone())),
                ),
                BoogieExpr::implies(
                    BoogieExpr::not(mem(va.clone(), vx)),
                    BoogieExpr::eq(
                        card(uone),
                        BoogieExpr::bin(BBinOp::Add, card(va.clone()), BoogieExpr::int(1)),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    let union = BoogieExpr::app("Set#Union", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mem(union.clone(), vo.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                mem(union.clone(), vo.clone()),
                BoogieExpr::or(mem(va.clone(), vo.clone()), mem(vb.clone(), vo.clone())),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![union.clone(), mem(va.clone(), vy.clone())]],
            None,
            BoogieExpr::implies(mem(va.clone(), vy.clone()), mem(union.clone(), vy.clone())),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![union.clone(), mem(vb.clone(), vy.clone())]],
            None,
            BoogieExpr::implies(mem(vb.clone(), vy.clone()), mem(union.clone(), vy.clone())),
        ),
        uses: uses.clone(),
    });
    let inter = BoogieExpr::app("Set#Intersection", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mem(inter.clone(), vo.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                mem(inter.clone(), vo.clone()),
                BoogieExpr::and(mem(va.clone(), vo.clone()), mem(vb.clone(), vo.clone())),
            ),
        ),
        uses: uses.clone(),
    });
    let diff = BoogieExpr::app("Set#Difference", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mem(diff.clone(), vo.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                mem(diff.clone(), vo.clone()),
                BoogieExpr::and(
                    mem(va.clone(), vo.clone()),
                    BoogieExpr::not(mem(vb.clone(), vo.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![diff.clone(), mem(vb.clone(), vy.clone())]],
            None,
            BoogieExpr::implies(
                mem(vb.clone(), vy.clone()),
                BoogieExpr::not(mem(diff.clone(), vy.clone())),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![diff.clone(), mem(va.clone(), vy.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    mem(va.clone(), vy.clone()),
                    BoogieExpr::not(mem(vb.clone(), vy.clone())),
                ),
                mem(diff.clone(), vy),
            ),
        ),
        uses: uses.clone(),
    });
    let sub = BoogieExpr::app("Set#Subset", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![sub.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                sub,
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    vec![
                        vec![mem(va.clone(), vo.clone())],
                        vec![mem(vb.clone(), vo.clone())],
                    ],
                    None,
                    BoogieExpr::implies(mem(va.clone(), vo.clone()), mem(vb.clone(), vo.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let eq = BoogieExpr::app("Set#Equal", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![eq.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                eq.clone(),
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    vec![
                        vec![mem(va.clone(), vo.clone())],
                        vec![mem(vb.clone(), vo.clone())],
                    ],
                    None,
                    BoogieExpr::bin(
                        BBinOp::Equiv,
                        mem(va.clone(), vo.clone()),
                        mem(vb.clone(), vo.clone()),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![eq.clone()]],
            None,
            BoogieExpr::implies(eq, BoogieExpr::eq(va.clone(), vb.clone())),
        ),
        uses: uses.clone(),
    });
    let disj = BoogieExpr::app("Set#Disjoint", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![disj.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                disj,
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    vec![
                        vec![mem(va.clone(), vo.clone())],
                        vec![mem(vb.clone(), vo.clone())],
                    ],
                    None,
                    BoogieExpr::or(
                        BoogieExpr::not(mem(va.clone(), vo.clone())),
                        BoogieExpr::not(mem(vb.clone(), vo)),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![card(union.clone())], vec![card(inter.clone())]],
            None,
            BoogieExpr::eq(
                BoogieExpr::bin(BBinOp::Add, card(union), card(inter)),
                BoogieExpr::bin(BBinOp::Add, card(va.clone()), card(vb.clone())),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![card(diff.clone())]],
            None,
            BoogieExpr::eq(
                card(diff),
                BoogieExpr::bin(
                    BBinOp::Sub,
                    card(va.clone()),
                    card(BoogieExpr::app("Set#Intersection", vec![va, vb])),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let vs2 = BoogieExpr::var("s");
    let vx2 = BoogieExpr::var("x");
    let s_empty = BoogieExpr::app("Set#Empty", Vec::new());
    let s_eq_empty = BoogieExpr::app("Set#Equal", vec![vs2.clone(), s_empty.clone()]);
    let empty_eq_s = BoogieExpr::app("Set#Equal", vec![s_empty.clone(), vs2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![card(vs2.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::eq(card(vs2.clone()), BoogieExpr::int(0)),
                BoogieExpr::eq(vs2.clone(), s_empty),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![card(vs2.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), card(vs2.clone())),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("x".to_owned(), BoogieSort::Box)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(mem(vs2.clone(), vx2.clone())),
                },
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![s_eq_empty.clone()], vec![empty_eq_s.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::or(BoogieExpr::not(s_eq_empty), BoogieExpr::not(empty_eq_s)),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("x".to_owned(), BoogieSort::Box)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(mem(vs2, vx2)),
                },
            ),
        ),
        uses,
    });
}

#[allow(clippy::too_many_lines)]
fn add_multiset_theory(decls: &mut Vec<BoogieDecl>) {
    let uses = vec!["MultiSet".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "MultiSet#Empty".to_owned(),
        params: Vec::new(),
        ret: BoogieSort::MultiSet,
        body: Some(BoogieExpr::ConstArray(
            BoogieSort::Box,
            Box::new(BoogieExpr::int(0)),
        )),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Function {
        name: "MultiSet#Multiplicity".to_owned(),
        params: vec![
            ("m".to_owned(), BoogieSort::MultiSet),
            ("x".to_owned(), BoogieSort::Box),
        ],
        ret: BoogieSort::Int,
        body: Some(BoogieExpr::Select(
            Box::new(BoogieExpr::var("m")),
            Box::new(BoogieExpr::var("x")),
        )),
        uses: uses.clone(),
    });
    for (name, params, ret) in [
        (
            "MultiSet#UnionOne",
            vec![("m", BoogieSort::MultiSet), ("x", BoogieSort::Box)],
            BoogieSort::MultiSet,
        ),
        (
            "MultiSet#Union",
            vec![("a", BoogieSort::MultiSet), ("b", BoogieSort::MultiSet)],
            BoogieSort::MultiSet,
        ),
        (
            "MultiSet#Intersection",
            vec![("a", BoogieSort::MultiSet), ("b", BoogieSort::MultiSet)],
            BoogieSort::MultiSet,
        ),
        (
            "MultiSet#Difference",
            vec![("a", BoogieSort::MultiSet), ("b", BoogieSort::MultiSet)],
            BoogieSort::MultiSet,
        ),
        (
            "MultiSet#Subset",
            vec![("a", BoogieSort::MultiSet), ("b", BoogieSort::MultiSet)],
            BoogieSort::Bool,
        ),
        (
            "MultiSet#Equal",
            vec![("a", BoogieSort::MultiSet), ("b", BoogieSort::MultiSet)],
            BoogieSort::Bool,
        ),
        (
            "MultiSet#Card",
            vec![("m", BoogieSort::MultiSet)],
            BoogieSort::Int,
        ),
        (
            "MultiSet#FromSeq",
            vec![("s", BoogieSort::Seq)],
            BoogieSort::MultiSet,
        ),
        (
            "MultiSet#FromSet",
            vec![("s", BoogieSort::Set)],
            BoogieSort::MultiSet,
        ),
    ] {
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses: uses.clone(),
        });
    }

    let va = BoogieExpr::var("a");
    let vb = BoogieExpr::var("b");
    let vm = BoogieExpr::var("m");
    let vs = BoogieExpr::var("s");
    let vx = BoogieExpr::var("x");
    let vo = BoogieExpr::var("o");
    let mult = |me: BoogieExpr, oe: BoogieExpr| BoogieExpr::Select(Box::new(me), Box::new(oe));

    let uone = BoogieExpr::app("MultiSet#UnionOne", vec![vm.clone(), vx.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![uone.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), mult(vm.clone(), vx.clone())),
                BoogieExpr::eq(
                    mult(uone.clone(), vx.clone()),
                    BoogieExpr::bin(
                        BBinOp::Add,
                        mult(vm.clone(), vx.clone()),
                        BoogieExpr::int(1),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![
                vec![mult(uone.clone(), vo.clone())],
                vec![uone.clone(), mult(vm.clone(), vo.clone())],
            ],
            None,
            BoogieExpr::eq(
                mult(uone, vo.clone()),
                BoogieExpr::Ite(
                    Box::new(BoogieExpr::eq(vo.clone(), vx.clone())),
                    Box::new(BoogieExpr::bin(
                        BBinOp::Add,
                        mult(vm.clone(), vo.clone()),
                        BoogieExpr::int(1),
                    )),
                    Box::new(mult(vm, vo.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let union = BoogieExpr::app("MultiSet#Union", vec![va.clone(), vb.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![
                vec![mult(union.clone(), vo.clone())],
                vec![union.clone(), mult(va.clone(), vo.clone())],
                vec![union.clone(), mult(vb.clone(), vo.clone())],
            ],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), mult(va.clone(), vo.clone())),
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), mult(vb.clone(), vo.clone())),
                    BoogieExpr::eq(
                        mult(union, vo.clone()),
                        BoogieExpr::bin(
                            BBinOp::Add,
                            mult(va.clone(), vo.clone()),
                            mult(vb.clone(), vo),
                        ),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let from_seq = BoogieExpr::app("MultiSet#FromSeq", vec![vs.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app(
                "MultiSet#FromSeq",
                vec![BoogieExpr::app("Seq#Empty", Vec::new())],
            ),
            BoogieExpr::app("MultiSet#Empty", Vec::new()),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![BoogieExpr::app(
                "MultiSet#Card",
                vec![from_seq.clone()],
            )]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("MultiSet#Card", vec![from_seq.clone()]),
                BoogieExpr::app("Seq#Length", vec![vs.clone()]),
            ),
        ),
        uses: uses.clone(),
    });
    let vv = BoogieExpr::var("v");
    let from_seq_build = BoogieExpr::app(
        "MultiSet#FromSeq",
        vec![BoogieExpr::app("Seq#Build", vec![vs.clone(), vv.clone()])],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![from_seq_build.clone()]],
            None,
            BoogieExpr::eq(
                from_seq_build,
                BoogieExpr::app("MultiSet#UnionOne", vec![from_seq.clone(), vv]),
            ),
        ),
        uses: uses.clone(),
    });
    let vs_a = BoogieExpr::var("sa");
    let vs_b = BoogieExpr::var("sb");
    let from_seq_append = BoogieExpr::app(
        "MultiSet#FromSeq",
        vec![BoogieExpr::app(
            "Seq#Append",
            vec![vs_a.clone(), vs_b.clone()],
        )],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("sa".to_owned(), BoogieSort::Seq),
                ("sb".to_owned(), BoogieSort::Seq),
            ],
            vec![vec![from_seq_append.clone()]],
            None,
            BoogieExpr::eq(
                from_seq_append,
                BoogieExpr::app(
                    "MultiSet#Union",
                    vec![
                        BoogieExpr::app("MultiSet#FromSeq", vec![vs_a]),
                        BoogieExpr::app("MultiSet#FromSeq", vec![vs_b]),
                    ],
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let upd_idx = BoogieExpr::var("i");
    let upd_val = BoogieExpr::var("v");
    let upd_elem = BoogieExpr::var("o");
    let from_seq_upd = BoogieExpr::app(
        "MultiSet#FromSeq",
        vec![BoogieExpr::app(
            "Seq#Update",
            vec![vs.clone(), upd_idx.clone(), upd_val.clone()],
        )],
    );
    let from_seq_upd_o = mult(from_seq_upd, upd_elem.clone());
    let old_elem = BoogieExpr::app("Seq#Index", vec![vs.clone(), upd_idx.clone()]);
    let inc_new = BoogieExpr::Ite(
        Box::new(BoogieExpr::eq(upd_elem.clone(), upd_val)),
        Box::new(BoogieExpr::int(1)),
        Box::new(BoogieExpr::int(0)),
    );
    let dec_old = BoogieExpr::Ite(
        Box::new(BoogieExpr::eq(upd_elem.clone(), old_elem)),
        Box::new(BoogieExpr::int(1)),
        Box::new(BoogieExpr::int(0)),
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("i".to_owned(), BoogieSort::Int),
                ("v".to_owned(), BoogieSort::Box),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![from_seq_upd_o.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), upd_idx.clone()),
                    BoogieExpr::bin(
                        BBinOp::Lt,
                        upd_idx,
                        BoogieExpr::app("Seq#Length", vec![vs.clone()]),
                    ),
                ),
                BoogieExpr::eq(
                    from_seq_upd_o,
                    BoogieExpr::bin(
                        BBinOp::Sub,
                        BoogieExpr::bin(BBinOp::Add, mult(from_seq.clone(), upd_elem), inc_new),
                        dec_old,
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Seq),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mult(from_seq.clone(), vx.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(
                    BBinOp::Le,
                    BoogieExpr::int(0),
                    mult(from_seq.clone(), vx.clone()),
                ),
                BoogieExpr::bin(
                    BBinOp::Equiv,
                    BoogieExpr::app("Seq#Contains", vec![vs, vx.clone()]),
                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), mult(from_seq, vx)),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let msub = BoogieExpr::app("MultiSet#Subset", vec![va.clone(), vb.clone()]);
    let vo_sub = BoogieExpr::var("o");
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![msub.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                msub,
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    vec![
                        vec![mult(va.clone(), vo_sub.clone())],
                        vec![mult(vb.clone(), vo_sub.clone())],
                    ],
                    None,
                    BoogieExpr::bin(
                        BBinOp::Le,
                        mult(va.clone(), vo_sub.clone()),
                        mult(vb.clone(), vo_sub),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let eq = BoogieExpr::app("MultiSet#Equal", vec![va.clone(), vb.clone()]);
    let vo_eq = BoogieExpr::var("o");
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![eq.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                eq.clone(),
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    Vec::new(),
                    None,
                    BoogieExpr::eq(mult(va.clone(), vo_eq.clone()), mult(vb.clone(), vo_eq)),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![eq.clone()]],
            None,
            BoogieExpr::implies(eq, BoogieExpr::eq(va, vb)),
        ),
        uses: uses.clone(),
    });
    let vm2 = BoogieExpr::var("m");
    let vs2 = BoogieExpr::var("s");
    let vx2 = BoogieExpr::var("x");
    let vo2 = BoogieExpr::var("o");
    let mcard = |me: BoogieExpr| BoogieExpr::app("MultiSet#Card", vec![me]);
    let mempty = BoogieExpr::app("MultiSet#Empty", Vec::new());
    let set_ms = BoogieExpr::app("MultiSet#FromSet", vec![vs2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(mcard(mempty.clone()), BoogieExpr::int(0)),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::MultiSet)],
            vec![vec![mcard(vm2.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), mcard(vm2.clone())),
                BoogieExpr::and(
                    BoogieExpr::bin(
                        BBinOp::Equiv,
                        BoogieExpr::eq(mcard(vm2.clone()), BoogieExpr::int(0)),
                        BoogieExpr::eq(vm2.clone(), mempty.clone()),
                    ),
                    BoogieExpr::implies(
                        BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), mcard(vm2.clone())),
                        BoogieExpr::Quant {
                            is_forall: false,
                            vars: vec![("x".to_owned(), BoogieSort::Box)],
                            triggers: Vec::new(),
                            weight: None,
                            body: Box::new(BoogieExpr::bin(
                                BBinOp::Lt,
                                BoogieExpr::int(0),
                                mult(vm2.clone(), vx2.clone()),
                            )),
                        },
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let meq_empty = BoogieExpr::app("MultiSet#Equal", vec![vm2.clone(), mempty.clone()]);
    let empty_eq_m = BoogieExpr::app("MultiSet#Equal", vec![mempty, vm2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::MultiSet)],
            vec![vec![meq_empty.clone()], vec![empty_eq_m.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::or(BoogieExpr::not(meq_empty), BoogieExpr::not(empty_eq_m)),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("x".to_owned(), BoogieSort::Box)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(BoogieExpr::bin(
                        BBinOp::Lt,
                        BoogieExpr::int(0),
                        mult(vm2, vx2),
                    )),
                },
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("s".to_owned(), BoogieSort::Set),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mult(set_ms.clone(), vo2.clone())]],
            None,
            BoogieExpr::eq(
                mult(set_ms.clone(), vo2.clone()),
                BoogieExpr::Ite(
                    Box::new(BoogieExpr::Select(Box::new(vs2.clone()), Box::new(vo2))),
                    Box::new(BoogieExpr::int(1)),
                    Box::new(BoogieExpr::int(0)),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![mcard(set_ms.clone())]],
            None,
            BoogieExpr::eq(mcard(set_ms), BoogieExpr::app("Set#Card", vec![vs2])),
        ),
        uses: uses.clone(),
    });
    let vm3 = BoogieExpr::var("m");
    let vx3 = BoogieExpr::var("x");
    let va2 = BoogieExpr::var("a");
    let vb2 = BoogieExpr::var("b");
    let uone2 = BoogieExpr::app("MultiSet#UnionOne", vec![vm3.clone(), vx3]);
    let u2 = BoogieExpr::app("MultiSet#Union", vec![va2.clone(), vb2.clone()]);
    let diff2 = BoogieExpr::app("MultiSet#Difference", vec![va2.clone(), vb2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![uone2.clone()]],
            None,
            BoogieExpr::eq(
                mcard(uone2),
                BoogieExpr::bin(BBinOp::Add, mcard(vm3), BoogieExpr::int(1)),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![u2.clone()]],
            None,
            BoogieExpr::eq(
                mcard(u2),
                BoogieExpr::bin(BBinOp::Add, mcard(va2.clone()), mcard(vb2.clone())),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![diff2.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, mcard(diff2.clone()), mcard(va2.clone())),
                BoogieExpr::implies(
                    BoogieExpr::app("MultiSet#Subset", vec![vb2.clone(), va2.clone()]),
                    BoogieExpr::eq(
                        mcard(diff2),
                        BoogieExpr::bin(BBinOp::Sub, mcard(va2), mcard(vb2)),
                    ),
                ),
            ),
        ),
        uses,
    });
}

#[allow(clippy::too_many_lines)]
fn add_map_theory(decls: &mut Vec<BoogieDecl>) {
    let uses = vec!["Map".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "Map#Domain".to_owned(),
        params: vec![("m".to_owned(), BoogieSort::Map)],
        ret: BoogieSort::Set,
        body: None,
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Function {
        name: "Map#Elements".to_owned(),
        params: vec![("m".to_owned(), BoogieSort::Map)],
        ret: BoogieSort::Named("(Array Box Box)".to_owned()),
        body: None,
        uses: uses.clone(),
    });
    for (name, params, ret) in [
        ("Map#Empty", vec![], BoogieSort::Map),
        (
            "Map#Build",
            vec![
                ("m", BoogieSort::Map),
                ("k", BoogieSort::Box),
                ("v", BoogieSort::Box),
            ],
            BoogieSort::Map,
        ),
        (
            "Map#Merge",
            vec![("m", BoogieSort::Map), ("n", BoogieSort::Map)],
            BoogieSort::Map,
        ),
        (
            "Map#Subtract",
            vec![("m", BoogieSort::Map), ("s", BoogieSort::Set)],
            BoogieSort::Map,
        ),
        (
            "Map#Equal",
            vec![("m0", BoogieSort::Map), ("m1", BoogieSort::Map)],
            BoogieSort::Bool,
        ),
        ("Map#Card", vec![("m", BoogieSort::Map)], BoogieSort::Int),
        ("Map#Values", vec![("m", BoogieSort::Map)], BoogieSort::Set),
        ("Map#Items", vec![("m", BoogieSort::Map)], BoogieSort::Set),
    ] {
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses: uses.clone(),
        });
    }

    let vm = BoogieExpr::var("m");
    let m0 = BoogieExpr::var("m0");
    let m1 = BoogieExpr::var("m1");
    let vs = BoogieExpr::var("s");
    let vk = BoogieExpr::var("k");
    let kp = BoogieExpr::var("kp");
    let vv = BoogieExpr::var("v");

    let dom = |me: BoogieExpr| BoogieExpr::app("Map#Domain", vec![me]);
    let elts = |me: BoogieExpr| BoogieExpr::app("Map#Elements", vec![me]);
    let in_dom =
        |me: BoogieExpr, ke: BoogieExpr| BoogieExpr::Select(Box::new(dom(me)), Box::new(ke));
    let get = |me: BoogieExpr, ke: BoogieExpr| BoogieExpr::Select(Box::new(elts(me)), Box::new(ke));
    let card = |me: BoogieExpr| BoogieExpr::app("Map#Card", vec![me]);

    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![
                vec![card(vm.clone())],
                vec![BoogieExpr::app("Set#Card", vec![dom(vm.clone())])],
            ],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("Set#Card", vec![dom(vm.clone())]),
                card(vm.clone()),
            ),
        ),
        uses: uses.clone(),
    });
    let items_card = BoogieExpr::app(
        "Set#Card",
        vec![BoogieExpr::app("Map#Items", vec![vm.clone()])],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![
                vec![BoogieExpr::app("Map#Items", vec![vm.clone()])],
                vec![items_card.clone()],
            ],
            None,
            BoogieExpr::eq(items_card, card(vm.clone())),
        ),
        uses: uses.clone(),
    });
    let values_card = BoogieExpr::app(
        "Set#Card",
        vec![BoogieExpr::app("Map#Values", vec![vm.clone()])],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![vec![values_card.clone()], vec![card(vm.clone())]],
            None,
            BoogieExpr::bin(BBinOp::Le, values_card, card(vm.clone())),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Function {
        name: "$IsMap".to_owned(),
        params: vec![("m".to_owned(), BoogieSort::Map)],
        ret: BoogieSort::Bool,
        body: None,
        uses: vec!["Map".to_owned(), "$IsMap".to_owned()],
    });
    let empty = BoogieExpr::app("Map#Empty", Vec::new());
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::app("$IsMap", vec![empty.clone()]),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(dom(empty), BoogieExpr::app("Set#Empty", Vec::new())),
        uses: uses.clone(),
    });
    let build = BoogieExpr::app("Map#Build", vec![vm.clone(), vk.clone(), vv.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![build.clone()]],
            None,
            BoogieExpr::app("$IsMap", vec![build.clone()]),
        ),
        uses: uses.clone(),
    });
    let merge_closure = BoogieExpr::app("Map#Merge", vec![m0.clone(), m1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m0".to_owned(), BoogieSort::Map),
                ("m1".to_owned(), BoogieSort::Map),
            ],
            vec![vec![merge_closure.clone()]],
            None,
            BoogieExpr::app("$IsMap", vec![merge_closure]),
        ),
        uses: uses.clone(),
    });
    let sub_closure = BoogieExpr::app("Map#Subtract", vec![vm.clone(), vs.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("s".to_owned(), BoogieSort::Set),
            ],
            vec![vec![sub_closure.clone()]],
            None,
            BoogieExpr::app("$IsMap", vec![sub_closure]),
        ),
        uses: uses.clone(),
    });
    let lit_map = BoogieExpr::app("LitMap", vec![vm.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![vec![lit_map.clone()]],
            None,
            BoogieExpr::app("$IsMap", vec![lit_map]),
        ),
        uses: uses.clone(),
    });
    let unbox_map = BoogieExpr::app("Unbox_Map", vec![BoogieExpr::var("b")]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("b".to_owned(), BoogieSort::Box)],
            vec![vec![unbox_map.clone()]],
            None,
            BoogieExpr::app("$IsMap", vec![unbox_map]),
        ),
        uses: vec!["Unbox_Map".to_owned()],
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![dom(build.clone())]],
            None,
            BoogieExpr::eq(
                dom(build.clone()),
                BoogieExpr::app("Set#UnionOne", vec![dom(vm.clone()), vk.clone()]),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
                ("kp".to_owned(), BoogieSort::Box),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![get(build.clone(), kp.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::implies(
                    BoogieExpr::eq(kp.clone(), vk.clone()),
                    BoogieExpr::eq(get(build.clone(), kp.clone()), vv.clone()),
                ),
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Neq, kp.clone(), vk.clone()),
                    BoogieExpr::eq(get(build, kp.clone()), get(vm.clone(), kp)),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    let merge = BoogieExpr::app("Map#Merge", vec![m0.clone(), m1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m0".to_owned(), BoogieSort::Map),
                ("m1".to_owned(), BoogieSort::Map),
            ],
            vec![vec![dom(merge.clone())]],
            None,
            BoogieExpr::eq(
                dom(merge.clone()),
                BoogieExpr::app("Set#Union", vec![dom(m0.clone()), dom(m1.clone())]),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m0".to_owned(), BoogieSort::Map),
                ("m1".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
            ],
            vec![vec![get(merge.clone(), vk.clone())]],
            None,
            BoogieExpr::implies(
                in_dom(merge.clone(), vk.clone()),
                BoogieExpr::and(
                    BoogieExpr::implies(
                        in_dom(m1.clone(), vk.clone()),
                        BoogieExpr::eq(get(merge.clone(), vk.clone()), get(m1.clone(), vk.clone())),
                    ),
                    BoogieExpr::implies(
                        BoogieExpr::not(in_dom(m1.clone(), vk.clone())),
                        BoogieExpr::eq(get(merge, vk.clone()), get(m0.clone(), vk.clone())),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    let sub = BoogieExpr::app("Map#Subtract", vec![vm.clone(), vs.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("s".to_owned(), BoogieSort::Set),
            ],
            vec![vec![dom(sub.clone())]],
            None,
            BoogieExpr::eq(
                dom(sub.clone()),
                BoogieExpr::app("Set#Difference", vec![dom(vm.clone()), vs]),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("s".to_owned(), BoogieSort::Set),
                ("k".to_owned(), BoogieSort::Box),
            ],
            vec![vec![get(sub.clone(), vk.clone())]],
            None,
            BoogieExpr::implies(
                in_dom(sub.clone(), vk.clone()),
                BoogieExpr::eq(get(sub, vk.clone()), get(vm.clone(), vk.clone())),
            ),
        ),
        uses: uses.clone(),
    });

    let meq = BoogieExpr::app("Map#Equal", vec![m0.clone(), m1.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m0".to_owned(), BoogieSort::Map),
                ("m1".to_owned(), BoogieSort::Map),
            ],
            vec![vec![meq.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                meq.clone(),
                BoogieExpr::and(
                    BoogieExpr::eq(dom(m0.clone()), dom(m1.clone())),
                    BoogieExpr::forall(
                        vec![("k".to_owned(), BoogieSort::Box)],
                        vec![vec![in_dom(m0.clone(), vk.clone())]],
                        None,
                        BoogieExpr::implies(
                            in_dom(m0.clone(), vk.clone()),
                            BoogieExpr::eq(
                                get(m0.clone(), vk.clone()),
                                get(m1.clone(), vk.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m0".to_owned(), BoogieSort::Map),
                ("m1".to_owned(), BoogieSort::Map),
            ],
            vec![vec![meq.clone()]],
            None,
            BoogieExpr::implies(meq, BoogieExpr::eq(m0, m1)),
        ),
        uses: uses.clone(),
    });
    let vm2 = BoogieExpr::var("m");
    let vk2 = BoogieExpr::var("k");
    let vv2 = BoogieExpr::var("v");
    let map_empty = BoogieExpr::app("Map#Empty", Vec::new());
    let map_build = BoogieExpr::app("Map#Build", vec![vm2.clone(), vk2.clone(), vv2.clone()]);
    let map_eq_empty = BoogieExpr::app("Map#Equal", vec![vm2.clone(), map_empty.clone()]);
    let empty_eq_map = BoogieExpr::app("Map#Equal", vec![map_empty.clone(), vm2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![vec![dom(vm2.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::eq(dom(vm2.clone()), BoogieExpr::app("Set#Empty", Vec::new())),
                BoogieExpr::eq(vm2.clone(), map_empty),
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![vec![map_eq_empty.clone()], vec![empty_eq_map.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::or(BoogieExpr::not(map_eq_empty), BoogieExpr::not(empty_eq_map)),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("k".to_owned(), BoogieSort::Box)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(in_dom(vm2.clone(), vk2.clone())),
                },
            ),
        ),
        uses: uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![map_build.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    in_dom(vm2.clone(), vk2.clone()),
                    BoogieExpr::eq(get(vm2.clone(), vk2), vv2),
                ),
                BoogieExpr::eq(map_build, vm2),
            ),
        ),
        uses: uses.clone(),
    });
    // Map#Values membership
    let vals = BoogieExpr::app("Map#Values", vec![vm.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![BoogieExpr::Select(
                Box::new(vals.clone()),
                Box::new(vv.clone()),
            )]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::Select(Box::new(vals), Box::new(vv.clone())),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("k".to_owned(), BoogieSort::Box)],
                    triggers: vec![
                        vec![in_dom(vm.clone(), vk.clone())],
                        vec![get(vm.clone(), vk.clone())],
                    ],
                    weight: None,
                    body: Box::new(BoogieExpr::and(
                        in_dom(vm.clone(), vk.clone()),
                        BoogieExpr::eq(vv, get(vm, vk)),
                    )),
                },
            ),
        ),
        uses,
    });
}

#[allow(clippy::too_many_lines, clippy::many_single_char_names)]
fn add_heap_and_array_theory(d: &mut Vec<BoogieDecl>) {
    let uses = vec!["Heap".to_owned()];
    d.push(BoogieDecl::Const {
        name: "null".to_owned(),
        sort: BoogieSort::Ref,
        unique: true,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Const {
        name: "alloc".to_owned(),
        sort: BoogieSort::Field,
        unique: true,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "FDim".to_owned(),
        params: vec![("f".to_owned(), BoogieSort::Field)],
        ret: BoogieSort::Int,
        body: None,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("FDim", vec![BoogieExpr::var("alloc")]),
            BoogieExpr::int(0),
        ),
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "dtype".to_owned(),
        params: vec![("r".to_owned(), BoogieSort::Ref)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["dtype".to_owned()],
    });

    let vh = BoogieExpr::var("H");
    let vr = BoogieExpr::var("r");
    let vf = BoogieExpr::var("f");
    let vv = BoogieExpr::var("v");
    let obj_map = BoogieExpr::Select(Box::new(vh.clone()), Box::new(vr.clone()));
    d.push(BoogieDecl::Function {
        name: "read".to_owned(),
        params: vec![
            ("H".to_owned(), BoogieSort::Heap),
            ("r".to_owned(), BoogieSort::Ref),
            ("f".to_owned(), BoogieSort::Field),
        ],
        ret: BoogieSort::Box,
        body: Some(BoogieExpr::Select(
            Box::new(obj_map.clone()),
            Box::new(vf.clone()),
        )),
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "update".to_owned(),
        params: vec![
            ("H".to_owned(), BoogieSort::Heap),
            ("r".to_owned(), BoogieSort::Ref),
            ("f".to_owned(), BoogieSort::Field),
            ("v".to_owned(), BoogieSort::Box),
        ],
        ret: BoogieSort::Heap,
        body: Some(BoogieExpr::Store(
            Box::new(vh),
            Box::new(vr),
            Box::new(BoogieExpr::Store(
                Box::new(obj_map),
                Box::new(vf),
                Box::new(vv),
            )),
        )),
        uses: uses.clone(),
    });

    d.push(BoogieDecl::Function {
        name: "$IsGoodHeap".to_owned(),
        params: vec![("h".to_owned(), BoogieSort::Heap)],
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "$HeapSucc".to_owned(),
        params: vec![
            ("h0".to_owned(), BoogieSort::Heap),
            ("h1".to_owned(), BoogieSort::Heap),
        ],
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "$IsHeapAnchor".to_owned(),
        params: vec![("h".to_owned(), BoogieSort::Heap)],
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });

    let h = BoogieExpr::var("h");
    let good_h = BoogieExpr::app("$IsGoodHeap", vec![h.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("h".to_owned(), BoogieSort::Heap)],
            vec![vec![good_h.clone()]],
            None,
            BoogieExpr::implies(
                good_h,
                BoogieExpr::app("$HeapSucc", vec![h.clone(), h.clone()]),
            ),
        ),
        uses: uses.clone(),
    });

    let ha = BoogieExpr::var("a");
    let hb = BoogieExpr::var("b");
    let hc = BoogieExpr::var("c");
    let sab = BoogieExpr::app("$HeapSucc", vec![ha.clone(), hb.clone()]);
    let sbc = BoogieExpr::app("$HeapSucc", vec![hb, hc.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Heap),
                ("b".to_owned(), BoogieSort::Heap),
                ("c".to_owned(), BoogieSort::Heap),
            ],
            vec![vec![sab.clone(), sbc.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(sab, sbc),
                BoogieExpr::app("$HeapSucc", vec![ha, hc]),
            ),
        ),
        uses: uses.clone(),
    });

    let r = BoogieExpr::var("r");
    let f = BoogieExpr::var("f");
    let x = BoogieExpr::var("x");
    let upd = BoogieExpr::app("update", vec![h.clone(), r, f, x.clone()]);
    let good_upd = BoogieExpr::app("$IsGoodHeap", vec![upd.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("r".to_owned(), BoogieSort::Ref),
                ("f".to_owned(), BoogieSort::Field),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![good_upd.clone()]],
            None,
            BoogieExpr::implies(good_upd, BoogieExpr::app("$HeapSucc", vec![h.clone(), upd])),
        ),
        uses: uses.clone(),
    });

    let hk = BoogieExpr::var("k");
    let vo = BoogieExpr::var("o");
    let alloc_c = BoogieExpr::var("alloc");
    let read_alloc_k_sel = BoogieExpr::Select(
        Box::new(BoogieExpr::Select(
            Box::new(hk.clone()),
            Box::new(vo.clone()),
        )),
        Box::new(alloc_c.clone()),
    );
    let succ_hk = BoogieExpr::app("$HeapSucc", vec![h.clone(), hk.clone()]);
    let is_alloc_h = BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![h.clone(), vo.clone(), alloc_c.clone()],
        )],
    );
    let is_alloc_k = BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app("read", vec![hk, vo, alloc_c])],
    );
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("k".to_owned(), BoogieSort::Heap),
                ("o".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![succ_hk.clone(), read_alloc_k_sel]],
            None,
            BoogieExpr::implies(succ_hk, BoogieExpr::implies(is_alloc_h, is_alloc_k)),
        ),
        uses: uses.clone(),
    });

    d.push(BoogieDecl::Function {
        name: "IndexField".to_owned(),
        params: vec![("i".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Field,
        body: None,
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Function {
        name: "IndexField_Inverse".to_owned(),
        params: vec![("f".to_owned(), BoogieSort::Field)],
        ret: BoogieSort::Int,
        body: None,
        uses: uses.clone(),
    });
    let vi = BoogieExpr::var("i");
    let idx_f = BoogieExpr::app("IndexField", vec![vi.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("i".to_owned(), BoogieSort::Int)],
            vec![vec![idx_f.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("FDim", vec![idx_f.clone()]),
                BoogieExpr::int(1),
            ),
        ),
        uses: uses.clone(),
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("i".to_owned(), BoogieSort::Int)],
            vec![vec![idx_f.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("IndexField_Inverse", vec![idx_f]),
                vi.clone(),
            ),
        ),
        uses: uses.clone(),
    });

    d.push(BoogieDecl::Function {
        name: "MultiIndexField".to_owned(),
        params: vec![
            ("f".to_owned(), BoogieSort::Field),
            ("i".to_owned(), BoogieSort::Int),
        ],
        ret: BoogieSort::Field,
        body: None,
        uses: vec!["MultiIndexField".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "MultiIndexField_Inverse0".to_owned(),
        params: vec![("f".to_owned(), BoogieSort::Field)],
        ret: BoogieSort::Field,
        body: None,
        uses: vec![
            "MultiIndexField".to_owned(),
            "MultiIndexField_Inverse0".to_owned(),
        ],
    });
    d.push(BoogieDecl::Function {
        name: "MultiIndexField_Inverse1".to_owned(),
        params: vec![("f".to_owned(), BoogieSort::Field)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec![
            "MultiIndexField".to_owned(),
            "MultiIndexField_Inverse1".to_owned(),
        ],
    });
    let vf = BoogieExpr::var("f");
    let midx_f = BoogieExpr::app("MultiIndexField", vec![vf.clone(), vi.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("f".to_owned(), BoogieSort::Field),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![midx_f.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("FDim", vec![midx_f.clone()]),
                BoogieExpr::bin(
                    BBinOp::Add,
                    BoogieExpr::app("FDim", vec![vf.clone()]),
                    BoogieExpr::int(1),
                ),
            ),
        ),
        uses: vec!["MultiIndexField".to_owned()],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("f".to_owned(), BoogieSort::Field),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![midx_f.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("MultiIndexField_Inverse0", vec![midx_f.clone()]),
                vf,
            ),
        ),
        uses: vec![
            "MultiIndexField".to_owned(),
            "MultiIndexField_Inverse0".to_owned(),
        ],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("f".to_owned(), BoogieSort::Field),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![midx_f.clone()]],
            None,
            BoogieExpr::eq(
                BoogieExpr::app("MultiIndexField_Inverse1", vec![midx_f]),
                vi.clone(),
            ),
        ),
        uses: vec![
            "MultiIndexField".to_owned(),
            "MultiIndexField_Inverse1".to_owned(),
        ],
    });

    for len_name in [
        "_System.array.Length",
        "_System.array2.Length0",
        "_System.array2.Length1",
        "_System.array3.Length0",
        "_System.array3.Length1",
        "_System.array3.Length2",
    ] {
        d.push(BoogieDecl::Function {
            name: len_name.to_owned(),
            params: vec![("a".to_owned(), BoogieSort::Ref)],
            ret: BoogieSort::Int,
            body: None,
            uses: uses.clone(),
        });
        let va = BoogieExpr::var("a");
        let lapp = BoogieExpr::app(len_name, vec![va]);
        d.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("a".to_owned(), BoogieSort::Ref)],
                vec![vec![lapp.clone()]],
                None,
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), lapp),
            ),
            uses: uses.clone(),
        });
    }

    d.push(BoogieDecl::Function {
        name: "Seq#FromArray".to_owned(),
        params: vec![
            ("h".to_owned(), BoogieSort::Heap),
            ("a".to_owned(), BoogieSort::Ref),
        ],
        ret: BoogieSort::Seq,
        body: None,
        uses: uses.clone(),
    });
    let va = BoogieExpr::var("a");
    let from_arr = BoogieExpr::app("Seq#FromArray", vec![h.clone(), va.clone()]);
    let arr_len = BoogieExpr::app("_System.array.Length", vec![va.clone()]);
    let seq_len_arr = BoogieExpr::app("Seq#Length", vec![from_arr.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("a".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![seq_len_arr.clone()]],
            None,
            BoogieExpr::eq(seq_len_arr, arr_len.clone()),
        ),
        uses: uses.clone(),
    });
    let seq_idx_arr = BoogieExpr::app("Seq#Index", vec![from_arr.clone(), vi.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("a".to_owned(), BoogieSort::Ref),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![seq_idx_arr.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::app("$IsGoodHeap", vec![h.clone()]),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                        BoogieExpr::bin(BBinOp::Lt, vi.clone(), arr_len.clone()),
                    ),
                ),
                BoogieExpr::eq(
                    seq_idx_arr,
                    BoogieExpr::app(
                        "read",
                        vec![
                            h.clone(),
                            va.clone(),
                            BoogieExpr::app("IndexField", vec![vi.clone()]),
                        ],
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let upd_arr = BoogieExpr::app(
        "update",
        vec![
            h,
            va.clone(),
            BoogieExpr::app("IndexField", vec![vi.clone()]),
            x,
        ],
    );
    let from_upd = BoogieExpr::app("Seq#FromArray", vec![upd_arr, va.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("i".to_owned(), BoogieSort::Int),
                ("x".to_owned(), BoogieSort::Box),
                ("a".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![from_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi.clone(), arr_len),
                ),
                BoogieExpr::eq(
                    from_upd,
                    BoogieExpr::app("Seq#Update", vec![from_arr, vi, BoogieExpr::var("x")]),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    let h0 = BoogieExpr::var("h0");
    let h1 = BoogieExpr::var("h1");
    let fa0 = BoogieExpr::app("Seq#FromArray", vec![h0.clone(), va.clone()]);
    let fa1 = BoogieExpr::app("Seq#FromArray", vec![h1.clone(), va.clone()]);
    let succ_01 = BoogieExpr::app("$HeapSucc", vec![h0.clone(), h1.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h0".to_owned(), BoogieSort::Heap),
                ("h1".to_owned(), BoogieSort::Heap),
                ("a".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![fa1.clone(), succ_01.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::and(
                        BoogieExpr::app("$IsGoodHeap", vec![h0.clone()]),
                        BoogieExpr::app("$IsGoodHeap", vec![h1.clone()]),
                    ),
                    BoogieExpr::and(
                        succ_01,
                        BoogieExpr::eq(
                            BoogieExpr::Select(Box::new(h0), Box::new(va.clone())),
                            BoogieExpr::Select(Box::new(h1), Box::new(va)),
                        ),
                    ),
                ),
                BoogieExpr::eq(fa0, fa1),
            ),
        ),
        uses,
    });
}
