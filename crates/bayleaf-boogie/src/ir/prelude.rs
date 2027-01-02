use std::collections::HashSet;
use std::fs;
use std::path::Path;

use crate::ir::ast::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};

const EMBEDDED_PRELUDE: &str = include_str!("../../assets/DafnyPrelude.bpl");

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

/// Build strongly-sorted Boogie core theory declarations matching pinned upstream Dafny nightly `DafnyPrelude.bpl`.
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
        ("LitFp32", BoogieSort::Fp32),
        ("LitFp64", BoogieSort::Fp64),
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
    // IEEE-754 fp32 / fp64 builtins (mapped directly to SMT-LIB2 FloatingPoint theory)
    add_fp_theory(&mut d);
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
        let mut params = vec![
            ("heap".to_owned(), BoogieSort::Heap),
            ("h".to_owned(), BoogieSort::Handle),
        ];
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

fn add_fp_theory(d: &mut Vec<BoogieDecl>) {
    for (prefix, sort) in [("fp32", BoogieSort::Fp32), ("fp64", BoogieSort::Fp64)] {
        for pred in [
            "is_nan",
            "is_infinite",
            "is_zero",
            "is_normal",
            "is_subnormal",
            "is_positive",
            "is_negative",
            "is_finite",
        ] {
            let name = format!("{prefix}_{pred}");
            d.push(BoogieDecl::Function {
                name: name.clone(),
                params: vec![("x".to_owned(), sort.clone())],
                ret: BoogieSort::Bool,
                body: None,
                uses: vec![name],
            });
        }
        for cmp in ["equal", "lt", "le", "gt", "ge"] {
            let name = format!("{prefix}_{cmp}");
            d.push(BoogieDecl::Function {
                name: name.clone(),
                params: vec![
                    ("x".to_owned(), sort.clone()),
                    ("y".to_owned(), sort.clone()),
                ],
                ret: BoogieSort::Bool,
                body: None,
                uses: vec![name],
            });
        }
        for bin in ["add", "sub", "mul", "div", "min", "max"] {
            let name = format!("{prefix}_{bin}");
            d.push(BoogieDecl::Function {
                name: name.clone(),
                params: vec![
                    ("x".to_owned(), sort.clone()),
                    ("y".to_owned(), sort.clone()),
                ],
                ret: sort.clone(),
                body: None,
                uses: vec![name],
            });
        }
        for un in [
            "neg", "abs", "sqrt", "floor", "ceiling", "round", "truncate",
        ] {
            let name = format!("{prefix}_{un}");
            d.push(BoogieDecl::Function {
                name: name.clone(),
                params: vec![("x".to_owned(), sort.clone())],
                ret: sort.clone(),
                body: None,
                uses: vec![name],
            });
        }
        for (name, params, ret) in [
            (
                format!("{prefix}_to_real"),
                vec![("x".to_owned(), sort.clone())],
                BoogieSort::Real,
            ),
            (
                format!("real_to_{prefix}_RNE"),
                vec![("r".to_owned(), BoogieSort::Real)],
                sort.clone(),
            ),
            (
                format!("{prefix}_to_int"),
                vec![("x".to_owned(), sort)],
                BoogieSort::Int,
            ),
        ] {
            d.push(BoogieDecl::Function {
                name: name.clone(),
                params,
                ret,
                body: None,
                uses: vec![name],
            });
        }
    }
    d.push(BoogieDecl::Function {
        name: "fp32_to_fp64".to_owned(),
        params: vec![("x".to_owned(), BoogieSort::Fp32)],
        ret: BoogieSort::Fp64,
        body: None,
        uses: vec!["fp32_to_fp64".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "fp64_to_fp32_RNE".to_owned(),
        params: vec![("x".to_owned(), BoogieSort::Fp64)],
        ret: BoogieSort::Fp32,
        body: None,
        uses: vec!["fp64_to_fp32_RNE".to_owned()],
    });
}

const BOX_SORT: &str = "BoxSort";

pub(crate) fn box_sort_guard(b: BoogieExpr, tag: &str) -> BoogieExpr {
    BoogieExpr::eq(
        BoogieExpr::app("Box#Sort", vec![b]),
        BoogieExpr::var(format!("Box#Sort.{tag}")),
    )
}

fn add_boxing_theory(d: &mut Vec<BoogieDecl>) {
    d.push(BoogieDecl::Sort(BOX_SORT.to_owned()));
    d.push(BoogieDecl::Function {
        name: "Box#Sort".to_owned(),
        params: vec![("b".to_owned(), BoogieSort::Box)],
        ret: BoogieSort::Named(BOX_SORT.to_owned()),
        body: None,
        uses: Vec::new(),
    });
    for (tag, sort) in [
        ("Int", BoogieSort::Int),
        ("Bool", BoogieSort::Bool),
        ("Char", BoogieSort::Char),
        ("Real", BoogieSort::Real),
        ("Fp32", BoogieSort::Fp32),
        ("Fp64", BoogieSort::Fp64),
        ("Seq", BoogieSort::Seq),
        ("Set", BoogieSort::Set),
        ("MultiSet", BoogieSort::MultiSet),
        ("Map", BoogieSort::Map),
        ("Dt", BoogieSort::Datatype),
        ("Handle", BoogieSort::Handle),
        ("Ref", BoogieSort::Ref),
    ] {
        add_box_pair(d, tag, sort, Some(3));
    }
}

/// Each representation sort embeds into the shared box sort. An arbitrary box
/// can only be reboxed at its own sort. Without the guard the Boolean inverse
/// would imply there are at most two boxes, including all boxed integers.
pub(crate) fn add_box_pair(
    d: &mut Vec<BoogieDecl>,
    tag: &str,
    sort: BoogieSort,
    weight: Option<i32>,
) {
    let box_fn = format!("Box_{tag}");
    let unbox_fn = format!("Unbox_{tag}");
    let mut uses = vec![box_fn.clone(), unbox_fn.clone()];
    if let BoogieSort::Named(name) = &sort {
        uses.push(name.clone());
    }
    d.push(BoogieDecl::Const {
        name: format!("Box#Sort.{tag}"),
        sort: BoogieSort::Named(BOX_SORT.to_owned()),
        unique: true,
        uses: uses.clone(),
    });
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
            weight,
            BoogieExpr::and(
                BoogieExpr::eq(BoogieExpr::app(&unbox_fn, vec![bx.clone()]), x),
                box_sort_guard(bx, tag),
            ),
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
            BoogieExpr::implies(
                box_sort_guard(b.clone(), tag),
                BoogieExpr::eq(BoogieExpr::app(&box_fn, vec![ub]), b),
            ),
        ),
        uses,
    });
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
    let box_rank = BoogieExpr::app("BoxRank", vec![BoogieExpr::app("Box_Dt", vec![dv])]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("d".to_owned(), BoogieSort::Datatype)],
            vec![vec![box_rank.clone()]],
            None,
            BoogieExpr::eq(box_rank, rank),
        ),
        uses: vec!["BoxRank".to_owned()],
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
    d.push(BoogieDecl::Function {
        name: "ORD#FromNat".to_owned(),
        params: vec![("n".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["ORD".to_owned(), "ORD#FromNat".to_owned()],
    });
    let fn_n = BoogieExpr::var("n");
    let ord_from_nat = BoogieExpr::app("ORD#FromNat", vec![fn_n.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("n".to_owned(), BoogieSort::Int)],
            vec![vec![ord_from_nat.clone()]],
            None,
            BoogieExpr::and(
                BoogieExpr::eq(ord_from_nat.clone(), fn_n.clone()),
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), fn_n.clone()),
                    BoogieExpr::and(
                        BoogieExpr::app("ORD#IsNat", vec![ord_from_nat.clone()]),
                        BoogieExpr::eq(BoogieExpr::app("ORD#Offset", vec![ord_from_nat]), fn_n),
                    ),
                ),
            ),
        ),
        uses: vec!["ORD".to_owned(), "ORD#FromNat".to_owned()],
    });
}

fn bvar(name: &str) -> BoogieExpr {
    BoogieExpr::var(name)
}

fn bapp(name: &str, args: Vec<BoogieExpr>) -> BoogieExpr {
    BoogieExpr::app(name, args)
}

fn ble(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::bin(BBinOp::Le, l, r)
}

fn blt(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::bin(BBinOp::Lt, l, r)
}

fn badd(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::bin(BBinOp::Add, l, r)
}

fn bsub(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::bin(BBinOp::Sub, l, r)
}

fn bneq(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::neq(l, r)
}

fn beqv(l: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::bin(BBinOp::Equiv, l, r)
}

fn band3(a: BoogieExpr, b: BoogieExpr, c: BoogieExpr) -> BoogieExpr {
    BoogieExpr::and(a, BoogieExpr::and(b, c))
}

fn seq_len(s: BoogieExpr) -> BoogieExpr {
    bapp("Seq#Length", vec![s])
}

fn seq_idx(s: BoogieExpr, i: BoogieExpr) -> BoogieExpr {
    bapp("Seq#Index", vec![s, i])
}

fn in_bounds(i: &BoogieExpr, hi: BoogieExpr) -> BoogieExpr {
    BoogieExpr::and(ble(BoogieExpr::int(0), i.clone()), blt(i.clone(), hi))
}

fn push_forall(
    decls: &mut Vec<BoogieDecl>,
    vars: &[(&str, BoogieSort)],
    triggers: Vec<Vec<BoogieExpr>>,
    weight: Option<i32>,
    body: BoogieExpr,
    uses: &[&str],
) {
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vars.iter()
                .map(|(n, s)| ((*n).to_owned(), s.clone()))
                .collect(),
            triggers,
            weight,
            body,
        ),
        uses: uses.iter().map(|u| (*u).to_owned()).collect(),
    });
}

fn add_seq_theory(decls: &mut Vec<BoogieDecl>) {
    add_seq_decls(decls);
    add_seq_len_and_build_axioms(decls);
    add_seq_append_and_update_axioms(decls);
    add_seq_take_axioms(decls);
    add_seq_drop_axioms(decls);
    add_seq_take_drop_boundary_axioms(decls);
    add_seq_update_slice_axioms(decls);
    add_seq_contains_core_axioms(decls);
    add_seq_contains_slice_axioms(decls);
    add_seq_equal_axioms(decls);
    add_seq_rank_axioms(decls);
}

fn add_seq_decls(decls: &mut Vec<BoogieDecl>) {
    let seq_sorts = [
        ("Seq#Length", vec![("s", BoogieSort::Seq)], BoogieSort::Int),
        ("Seq#Empty", vec![], BoogieSort::Seq),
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
        ("Seq#Rank", vec![("s", BoogieSort::Seq)], BoogieSort::Int),
    ];

    for (name, params, ret) in seq_sorts {
        let uses = match name {
            "Seq#Contains" | "Seq#Rank" => vec![name.to_owned()],
            _ => vec!["Seq".to_owned(), name.to_owned()],
        };
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses,
        });
    }
}

fn add_seq_len_and_build_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vv, vi) = (bvar("s"), bvar("v"), bvar("i"));
    let empty = bapp("Seq#Empty", Vec::new());

    push_forall(
        decls,
        &[("s", BoogieSort::Seq)],
        vec![vec![seq_len(vs.clone())]],
        None,
        ble(BoogieExpr::int(0), seq_len(vs.clone())),
        &["Seq"],
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(seq_len(empty.clone()), BoogieExpr::int(0)),
        uses: vec!["Seq".to_owned()],
    });
    push_forall(
        decls,
        &[("s", BoogieSort::Seq)],
        vec![vec![seq_len(vs.clone())]],
        None,
        BoogieExpr::implies(
            BoogieExpr::eq(seq_len(vs.clone()), BoogieExpr::int(0)),
            BoogieExpr::eq(vs.clone(), empty),
        ),
        &["Seq"],
    );

    let build = bapp("Seq#Build", vec![vs.clone(), vv.clone()]);
    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("v", BoogieSort::Box)],
        vec![vec![build.clone()]],
        None,
        band3(
            BoogieExpr::eq(bapp("Seq#Build_inv0", vec![build.clone()]), vs.clone()),
            BoogieExpr::eq(bapp("Seq#Build_inv1", vec![build.clone()]), vv.clone()),
            BoogieExpr::eq(
                seq_len(build.clone()),
                badd(BoogieExpr::int(1), seq_len(vs.clone())),
            ),
        ),
        &["Seq"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("i", BoogieSort::Int),
            ("v", BoogieSort::Box),
        ],
        vec![vec![seq_idx(build.clone(), vi.clone())]],
        None,
        BoogieExpr::and(
            BoogieExpr::implies(
                BoogieExpr::eq(vi.clone(), seq_len(vs.clone())),
                BoogieExpr::eq(seq_idx(build.clone(), vi.clone()), vv),
            ),
            BoogieExpr::implies(
                bneq(vi.clone(), seq_len(vs.clone())),
                BoogieExpr::eq(seq_idx(build, vi.clone()), seq_idx(vs, vi)),
            ),
        ),
        &["Seq"],
    );
}

fn add_seq_append_and_update_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, s0, s1) = (bvar("s"), bvar("s0"), bvar("s1"));
    let (vv, vi, vn) = (bvar("v"), bvar("i"), bvar("n"));

    // Seq#Append
    let app_s = bapp("Seq#Append", vec![s0.clone(), s1.clone()]);
    push_forall(
        decls,
        &[("s0", BoogieSort::Seq), ("s1", BoogieSort::Seq)],
        vec![vec![seq_len(app_s.clone())]],
        None,
        BoogieExpr::eq(
            seq_len(app_s.clone()),
            badd(seq_len(s0.clone()), seq_len(s1.clone())),
        ),
        &["Seq#Append"],
    );
    push_forall(
        decls,
        &[
            ("s0", BoogieSort::Seq),
            ("s1", BoogieSort::Seq),
            ("n", BoogieSort::Int),
        ],
        vec![vec![seq_idx(app_s.clone(), vn.clone())]],
        None,
        BoogieExpr::and(
            BoogieExpr::implies(
                blt(vn.clone(), seq_len(s0.clone())),
                BoogieExpr::eq(
                    seq_idx(app_s.clone(), vn.clone()),
                    seq_idx(s0.clone(), vn.clone()),
                ),
            ),
            BoogieExpr::implies(
                ble(seq_len(s0.clone()), vn.clone()),
                BoogieExpr::eq(
                    seq_idx(app_s, vn.clone()),
                    seq_idx(s1, bsub(vn.clone(), seq_len(s0))),
                ),
            ),
        ),
        &["Seq#Append"],
    );

    // Seq#Update
    let upd = bapp("Seq#Update", vec![vs.clone(), vi.clone(), vv.clone()]);
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("i", BoogieSort::Int),
            ("v", BoogieSort::Box),
        ],
        vec![vec![seq_len(upd.clone())]],
        None,
        BoogieExpr::implies(
            in_bounds(&vi, seq_len(vs.clone())),
            BoogieExpr::eq(seq_len(upd.clone()), seq_len(vs.clone())),
        ),
        &["Seq#Update"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("i", BoogieSort::Int),
            ("v", BoogieSort::Box),
            ("n", BoogieSort::Int),
        ],
        vec![vec![seq_idx(upd.clone(), vn.clone())]],
        None,
        BoogieExpr::implies(
            in_bounds(&vn, seq_len(vs.clone())),
            BoogieExpr::and(
                BoogieExpr::implies(
                    BoogieExpr::eq(vi.clone(), vn.clone()),
                    BoogieExpr::eq(seq_idx(upd.clone(), vn.clone()), vv),
                ),
                BoogieExpr::implies(
                    bneq(vi, vn.clone()),
                    BoogieExpr::eq(seq_idx(upd, vn.clone()), seq_idx(vs, vn)),
                ),
            ),
        ),
        &["Seq#Update"],
    );
}

fn add_seq_take_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vn, vj) = (bvar("s"), bvar("n"), bvar("j"));
    let take = bapp("Seq#Take", vec![vs.clone(), vn.clone()]);
    let n_range = BoogieExpr::and(
        ble(BoogieExpr::int(0), vn.clone()),
        ble(vn.clone(), seq_len(vs.clone())),
    );

    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("n", BoogieSort::Int)],
        vec![vec![seq_len(take.clone())]],
        None,
        BoogieExpr::implies(n_range, BoogieExpr::eq(seq_len(take.clone()), vn.clone())),
        &["Seq#Take"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("j", BoogieSort::Int),
        ],
        vec![
            vec![seq_idx(take.clone(), vj.clone())],
            vec![seq_idx(vs.clone(), vj.clone()), take.clone()],
        ],
        Some(11),
        BoogieExpr::implies(
            band3(
                ble(BoogieExpr::int(0), vj.clone()),
                blt(vj.clone(), vn),
                blt(vj.clone(), seq_len(vs.clone())),
            ),
            BoogieExpr::eq(seq_idx(take, vj.clone()), seq_idx(vs, vj)),
        ),
        &["Seq#Take"],
    );
}

fn add_seq_drop_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vn, vj) = (bvar("s"), bvar("n"), bvar("j"));
    let drop_s = bapp("Seq#Drop", vec![vs.clone(), vn.clone()]);
    let n_range = BoogieExpr::and(
        ble(BoogieExpr::int(0), vn.clone()),
        ble(vn.clone(), seq_len(vs.clone())),
    );

    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("n", BoogieSort::Int)],
        vec![vec![seq_len(drop_s.clone())]],
        None,
        BoogieExpr::implies(
            n_range,
            BoogieExpr::eq(
                seq_len(drop_s.clone()),
                bsub(seq_len(vs.clone()), vn.clone()),
            ),
        ),
        &["Seq#Drop"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("j", BoogieSort::Int),
        ],
        vec![vec![seq_idx(drop_s.clone(), vj.clone())]],
        Some(11),
        BoogieExpr::implies(
            band3(
                ble(BoogieExpr::int(0), vn.clone()),
                ble(BoogieExpr::int(0), vj.clone()),
                blt(vj.clone(), bsub(seq_len(vs.clone()), vn.clone())),
            ),
            BoogieExpr::eq(
                seq_idx(drop_s.clone(), vj.clone()),
                seq_idx(vs.clone(), badd(vj.clone(), vn.clone())),
            ),
        ),
        &["Seq#Drop"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("j", BoogieSort::Int),
        ],
        vec![vec![seq_idx(vs.clone(), vj.clone()), drop_s.clone()]],
        Some(11),
        BoogieExpr::implies(
            band3(
                ble(BoogieExpr::int(0), vn.clone()),
                ble(vn.clone(), vj.clone()),
                blt(vj.clone(), seq_len(vs.clone())),
            ),
            BoogieExpr::eq(seq_idx(drop_s, bsub(vj.clone(), vn)), seq_idx(vs, vj)),
        ),
        &["Seq#Drop"],
    );
}

fn add_seq_take_drop_boundary_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, s0, s1) = (bvar("s"), bvar("s0"), bvar("s1"));
    let (vv, vn) = (bvar("v"), bvar("n"));
    let drop_s = bapp("Seq#Drop", vec![vs.clone(), vn.clone()]);
    let empty = bapp("Seq#Empty", Vec::new());

    // Boundary simplifications for Seq#Take and Seq#Drop
    let drop_zero = bapp("Seq#Drop", vec![vs.clone(), BoogieExpr::int(0)]);
    let take_zero = bapp("Seq#Take", vec![vs.clone(), BoogieExpr::int(0)]);
    let take_all = bapp("Seq#Take", vec![vs.clone(), seq_len(vs.clone())]);
    let drop_all = bapp("Seq#Drop", vec![vs.clone(), seq_len(vs.clone())]);
    for (term, rhs, tag) in [
        (drop_zero, vs.clone(), "Seq#Drop"),
        (take_zero, empty.clone(), "Seq#Take"),
        (take_all, vs.clone(), "Seq#Take"),
        (drop_all, empty, "Seq#Drop"),
    ] {
        push_forall(
            decls,
            &[("s", BoogieSort::Seq)],
            vec![vec![term.clone()]],
            None,
            BoogieExpr::eq(term, rhs),
            &[tag],
        );
    }

    let app_st = bapp("Seq#Append", vec![s0.clone(), s1.clone()]);
    let take_app = bapp("Seq#Take", vec![app_st.clone(), vn.clone()]);
    let drop_app = bapp("Seq#Drop", vec![app_st, vn.clone()]);
    decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vec![
                ("s0".to_owned(), BoogieSort::Seq),
                ("s1".to_owned(), BoogieSort::Seq),
                ("n".to_owned(), BoogieSort::Int),
            ],
            vec![vec![take_app.clone()], vec![drop_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::eq(vn.clone(), seq_len(s0.clone())),
                BoogieExpr::and(BoogieExpr::eq(take_app, s0), BoogieExpr::eq(drop_app, s1)),
            ),
        ),
        gate: "Seq#Append".to_owned(),
        uses: vec!["Seq#Take".to_owned(), "Seq#Drop".to_owned()],
    });

    let build_sv = bapp("Seq#Build", vec![vs.clone(), vv.clone()]);
    let drop_build = bapp("Seq#Drop", vec![build_sv, vn.clone()]);
    decls.push(BoogieDecl::GatedAxiom {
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
                    ble(BoogieExpr::int(0), vn.clone()),
                    ble(vn.clone(), seq_len(vs.clone())),
                ),
                BoogieExpr::eq(drop_build, bapp("Seq#Build", vec![drop_s, vv])),
            ),
        ),
        gate: "Seq#Build".to_owned(),
        uses: vec!["Seq#Drop".to_owned()],
    });
    let vm = bvar("m");
    let drop_drop = bapp(
        "Seq#Drop",
        vec![bapp("Seq#Drop", vec![vs.clone(), vm.clone()]), vn.clone()],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("m", BoogieSort::Int),
            ("n", BoogieSort::Int),
        ],
        vec![vec![drop_drop.clone()]],
        Some(11),
        BoogieExpr::implies(
            band3(
                ble(BoogieExpr::int(0), vm.clone()),
                ble(BoogieExpr::int(0), vn.clone()),
                ble(badd(vm.clone(), vn.clone()), seq_len(vs.clone())),
            ),
            BoogieExpr::eq(drop_drop, bapp("Seq#Drop", vec![vs, badd(vm, vn)])),
        ),
        &["Seq#Drop"],
    );
}

fn add_seq_update_slice_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vv, vi, vn) = (bvar("s"), bvar("v"), bvar("i"), bvar("n"));
    let take = bapp("Seq#Take", vec![vs.clone(), vn.clone()]);
    let drop_s = bapp("Seq#Drop", vec![vs.clone(), vn.clone()]);
    let vars = [
        ("s", BoogieSort::Seq),
        ("i", BoogieSort::Int),
        ("v", BoogieSort::Box),
        ("n", BoogieSort::Int),
    ];

    let upd_siv = bapp("Seq#Update", vec![vs.clone(), vi.clone(), vv.clone()]);
    let take_upd = bapp("Seq#Take", vec![upd_siv.clone(), vn.clone()]);
    decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vars.iter()
                .map(|(n, s)| ((*n).to_owned(), s.clone()))
                .collect(),
            vec![vec![take_upd.clone()]],
            None,
            BoogieExpr::implies(
                band3(
                    ble(BoogieExpr::int(0), vi.clone()),
                    blt(vi.clone(), vn.clone()),
                    ble(vn.clone(), seq_len(vs.clone())),
                ),
                BoogieExpr::eq(
                    take_upd.clone(),
                    bapp("Seq#Update", vec![take.clone(), vi.clone(), vv.clone()]),
                ),
            ),
        ),
        gate: "Seq#Update".to_owned(),
        uses: vec!["Seq#Take".to_owned()],
    });
    decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vars.iter()
                .map(|(n, s)| ((*n).to_owned(), s.clone()))
                .collect(),
            vec![vec![take_upd.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    ble(vn.clone(), vi.clone()),
                    blt(vi.clone(), seq_len(vs.clone())),
                ),
                BoogieExpr::eq(take_upd, take),
            ),
        ),
        gate: "Seq#Update".to_owned(),
        uses: vec!["Seq#Take".to_owned()],
    });

    let drop_upd = bapp("Seq#Drop", vec![upd_siv, vn.clone()]);
    decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vars.iter()
                .map(|(n, s)| ((*n).to_owned(), s.clone()))
                .collect(),
            vec![vec![drop_upd.clone()]],
            None,
            BoogieExpr::implies(
                band3(
                    ble(BoogieExpr::int(0), vn.clone()),
                    ble(vn.clone(), vi.clone()),
                    blt(vi.clone(), seq_len(vs.clone())),
                ),
                BoogieExpr::eq(
                    drop_upd.clone(),
                    bapp(
                        "Seq#Update",
                        vec![drop_s.clone(), bsub(vi.clone(), vn.clone()), vv],
                    ),
                ),
            ),
        ),
        gate: "Seq#Update".to_owned(),
        uses: vec!["Seq#Drop".to_owned()],
    });
    decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vars.iter()
                .map(|(n, s)| ((*n).to_owned(), s.clone()))
                .collect(),
            vec![vec![drop_upd.clone()]],
            None,
            BoogieExpr::implies(
                band3(
                    ble(BoogieExpr::int(0), vi.clone()),
                    blt(vi, vn.clone()),
                    ble(vn, seq_len(vs)),
                ),
                BoogieExpr::eq(drop_upd, drop_s),
            ),
        ),
        gate: "Seq#Update".to_owned(),
        uses: vec!["Seq#Drop".to_owned()],
    });
}

fn add_seq_contains_core_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, s0, s1) = (bvar("s"), bvar("s0"), bvar("s1"));
    let (vv, vx, vi) = (bvar("v"), bvar("x"), bvar("i"));
    let empty = bapp("Seq#Empty", Vec::new());
    let contains = |se: BoogieExpr| bapp("Seq#Contains", vec![se, vx.clone()]);

    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("x", BoogieSort::Box)],
        vec![vec![contains(vs.clone())]],
        None,
        beqv(
            contains(vs.clone()),
            BoogieExpr::Quant {
                is_forall: false,
                vars: vec![("i".to_owned(), BoogieSort::Int)],
                triggers: vec![vec![seq_idx(vs.clone(), vi.clone())]],
                weight: None,
                body: Box::new(BoogieExpr::and(
                    in_bounds(&vi, seq_len(vs.clone())),
                    BoogieExpr::eq(seq_idx(vs.clone(), vi), vx.clone()),
                )),
            },
        ),
        &["Seq#Contains"],
    );
    push_forall(
        decls,
        &[("x", BoogieSort::Box)],
        vec![vec![contains(empty.clone())]],
        None,
        BoogieExpr::not(contains(empty)),
        &["Seq#Contains"],
    );
    let build = bapp("Seq#Build", vec![vs.clone(), vv.clone()]);
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("v", BoogieSort::Box),
            ("x", BoogieSort::Box),
        ],
        vec![vec![contains(build.clone())]],
        None,
        beqv(
            contains(build),
            BoogieExpr::or(BoogieExpr::eq(vv, vx.clone()), contains(vs)),
        ),
        &["Seq#Contains"],
    );
    let app_s = bapp("Seq#Append", vec![s0.clone(), s1.clone()]);
    push_forall(
        decls,
        &[
            ("s0", BoogieSort::Seq),
            ("s1", BoogieSort::Seq),
            ("x", BoogieSort::Box),
        ],
        vec![vec![contains(app_s.clone())]],
        None,
        beqv(contains(app_s), BoogieExpr::or(contains(s0), contains(s1))),
        &["Seq#Contains"],
    );
}

fn add_seq_contains_slice_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vx, vi, vn) = (bvar("s"), bvar("x"), bvar("i"), bvar("n"));
    let contains = |se: BoogieExpr| bapp("Seq#Contains", vec![se, vx.clone()]);
    let take = bapp("Seq#Take", vec![vs.clone(), vn.clone()]);
    let take_contains = contains(take.clone());
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("x", BoogieSort::Box),
        ],
        vec![vec![contains(take.clone())]],
        None,
        beqv(
            contains(take),
            BoogieExpr::Quant {
                is_forall: false,
                vars: vec![("i".to_owned(), BoogieSort::Int)],
                triggers: vec![vec![seq_idx(vs.clone(), vi.clone())]],
                weight: None,
                body: Box::new(BoogieExpr::and(
                    band3(
                        ble(BoogieExpr::int(0), vi.clone()),
                        blt(vi.clone(), vn.clone()),
                        blt(vi.clone(), seq_len(vs.clone())),
                    ),
                    BoogieExpr::eq(seq_idx(vs.clone(), vi.clone()), vx.clone()),
                )),
            },
        ),
        &["Seq#Contains"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("x", BoogieSort::Box),
        ],
        vec![vec![take_contains.clone()]],
        None,
        BoogieExpr::implies(take_contains, contains(vs.clone())),
        &["Seq#Contains"],
    );
    let drop_s = bapp("Seq#Drop", vec![vs.clone(), vn.clone()]);
    let drop_contains = contains(drop_s.clone());
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("x", BoogieSort::Box),
        ],
        vec![vec![contains(drop_s.clone())]],
        None,
        beqv(
            contains(drop_s),
            BoogieExpr::Quant {
                is_forall: false,
                vars: vec![("i".to_owned(), BoogieSort::Int)],
                triggers: vec![vec![seq_idx(vs.clone(), vi.clone())]],
                weight: None,
                body: Box::new(BoogieExpr::and(
                    band3(
                        ble(BoogieExpr::int(0), vn.clone()),
                        ble(vn, vi.clone()),
                        blt(vi.clone(), seq_len(vs.clone())),
                    ),
                    BoogieExpr::eq(seq_idx(vs.clone(), vi), vx.clone()),
                )),
            },
        ),
        &["Seq#Contains"],
    );
    push_forall(
        decls,
        &[
            ("s", BoogieSort::Seq),
            ("n", BoogieSort::Int),
            ("x", BoogieSort::Box),
        ],
        vec![vec![drop_contains.clone()]],
        None,
        BoogieExpr::implies(drop_contains, contains(vs)),
        &["Seq#Contains"],
    );
}

fn add_seq_equal_axioms(decls: &mut Vec<BoogieDecl>) {
    let (s0, s1, vj, vn) = (bvar("s0"), bvar("s1"), bvar("j"), bvar("n"));

    let seq_eq = bapp("Seq#Equal", vec![s0.clone(), s1.clone()]);
    push_forall(
        decls,
        &[("s0", BoogieSort::Seq), ("s1", BoogieSort::Seq)],
        vec![vec![seq_eq.clone()]],
        None,
        beqv(
            seq_eq.clone(),
            BoogieExpr::and(
                BoogieExpr::eq(seq_len(s0.clone()), seq_len(s1.clone())),
                BoogieExpr::forall(
                    vec![("j".to_owned(), BoogieSort::Int)],
                    vec![
                        vec![seq_idx(s0.clone(), vj.clone())],
                        vec![seq_idx(s1.clone(), vj.clone())],
                    ],
                    None,
                    BoogieExpr::implies(
                        in_bounds(&vj, seq_len(s0.clone())),
                        BoogieExpr::eq(
                            seq_idx(s0.clone(), vj.clone()),
                            seq_idx(s1.clone(), vj.clone()),
                        ),
                    ),
                ),
            ),
        ),
        &["Seq"],
    );
    push_forall(
        decls,
        &[("s0", BoogieSort::Seq), ("s1", BoogieSort::Seq)],
        vec![vec![seq_eq.clone()]],
        None,
        BoogieExpr::implies(seq_eq, BoogieExpr::eq(s0.clone(), s1.clone())),
        &["Seq"],
    );

    let same = bapp("Seq#SameUntil", vec![s0.clone(), s1.clone(), vn.clone()]);
    push_forall(
        decls,
        &[
            ("s0", BoogieSort::Seq),
            ("s1", BoogieSort::Seq),
            ("n", BoogieSort::Int),
        ],
        vec![vec![same.clone()]],
        None,
        beqv(
            same,
            BoogieExpr::forall(
                vec![("j".to_owned(), BoogieSort::Int)],
                vec![
                    vec![seq_idx(s0.clone(), vj.clone())],
                    vec![seq_idx(s1.clone(), vj.clone())],
                ],
                None,
                BoogieExpr::implies(
                    in_bounds(&vj, vn),
                    BoogieExpr::eq(seq_idx(s0, vj.clone()), seq_idx(s1, vj)),
                ),
            ),
        ),
        &["Seq"],
    );
}

fn add_seq_rank_axioms(decls: &mut Vec<BoogieDecl>) {
    let (vs, vi) = (bvar("s"), bvar("i"));
    let dt_elem = bapp("Unbox_Dt", vec![seq_idx(vs.clone(), vi.clone())]);
    let dt_rank_elem = bapp("DtRank", vec![dt_elem]);
    let seq_rank = |se: BoogieExpr| bapp("Seq#Rank", vec![se]);
    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("i", BoogieSort::Int)],
        vec![vec![dt_rank_elem.clone()]],
        None,
        BoogieExpr::implies(
            in_bounds(&vi, seq_len(vs.clone())),
            blt(dt_rank_elem, seq_rank(vs.clone())),
        ),
        &["Seq#Rank"],
    );
    let drop_s = bapp("Seq#Drop", vec![vs.clone(), vi.clone()]);
    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("i", BoogieSort::Int)],
        vec![vec![seq_rank(drop_s.clone())]],
        None,
        BoogieExpr::implies(
            BoogieExpr::and(
                blt(BoogieExpr::int(0), vi.clone()),
                ble(vi.clone(), seq_len(vs.clone())),
            ),
            blt(seq_rank(drop_s), seq_rank(vs.clone())),
        ),
        &["Seq#Rank"],
    );
    let take_s = bapp("Seq#Take", vec![vs.clone(), vi.clone()]);
    push_forall(
        decls,
        &[("s", BoogieSort::Seq), ("i", BoogieSort::Int)],
        vec![vec![seq_rank(take_s.clone())]],
        None,
        BoogieExpr::implies(
            in_bounds(&vi, seq_len(vs.clone())),
            blt(seq_rank(take_s), seq_rank(vs)),
        ),
        &["Seq#Rank"],
    );
}

#[allow(clippy::too_many_lines)]
fn add_set_theory(decls: &mut Vec<BoogieDecl>) {
    let uses = vec!["Set".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "Set#Empty".to_owned(),
        params: Vec::new(),
        ret: BoogieSort::Set,
        body: None,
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

    let s_empty_init = BoogieExpr::app("Set#Empty", Vec::new());
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("o".to_owned(), BoogieSort::Box)],
            vec![vec![mem(s_empty_init.clone(), vo.clone())]],
            None,
            BoogieExpr::not(mem(s_empty_init, vo.clone())),
        ),
        uses: uses.clone(),
    });

    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![card(vs.clone())]],
            None,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), card(vs)),
        ),
        uses: uses.clone(),
    });
    // The cardinality axiom below already gives |{}| == 0. A ground
    // instance here would fire cardinality triggers even in VCs with no
    // cardinality, e.g. after identifying a difference with the empty set.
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
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::Set),
                ("b".to_owned(), BoogieSort::Set),
            ],
            vec![vec![union.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::app("Set#Disjoint", vec![va.clone(), vb.clone()]),
                BoogieExpr::and(
                    BoogieExpr::eq(
                        BoogieExpr::app("Set#Difference", vec![union.clone(), va.clone()]),
                        vb.clone(),
                    ),
                    BoogieExpr::eq(
                        BoogieExpr::app("Set#Difference", vec![union.clone(), vb.clone()]),
                        va.clone(),
                    ),
                ),
            ),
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
    // Upstream DafnyPrelude.bpl absorption axioms plus idempotency for Set#Union / Set#Intersection.
    for (trigger, rhs) in [
        (
            BoogieExpr::app("Set#Union", vec![union.clone(), vb.clone()]),
            union.clone(),
        ),
        (
            BoogieExpr::app("Set#Union", vec![va.clone(), union.clone()]),
            union.clone(),
        ),
        (
            BoogieExpr::app("Set#Intersection", vec![inter.clone(), vb.clone()]),
            inter.clone(),
        ),
        (
            BoogieExpr::app("Set#Intersection", vec![va.clone(), inter.clone()]),
            inter.clone(),
        ),
    ] {
        decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("a".to_owned(), BoogieSort::Set),
                    ("b".to_owned(), BoogieSort::Set),
                ],
                vec![vec![trigger.clone()]],
                None,
                BoogieExpr::eq(trigger, rhs),
            ),
            uses: uses.clone(),
        });
    }
    for op in ["Set#Union", "Set#Intersection"] {
        let idem = BoogieExpr::app(op, vec![va.clone(), va.clone()]);
        decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("a".to_owned(), BoogieSort::Set)],
                vec![vec![idem.clone()]],
                None,
                BoogieExpr::eq(idem, va.clone()),
            ),
            uses: uses.clone(),
        });
    }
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
                BoogieExpr::not(mem(diff.clone(), vy)),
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
            BoogieExpr::and(
                BoogieExpr::eq(
                    BoogieExpr::bin(
                        BBinOp::Add,
                        BoogieExpr::bin(
                            BBinOp::Add,
                            card(diff.clone()),
                            card(BoogieExpr::app(
                                "Set#Difference",
                                vec![vb.clone(), va.clone()],
                            )),
                        ),
                        card(BoogieExpr::app(
                            "Set#Intersection",
                            vec![va.clone(), vb.clone()],
                        )),
                    ),
                    card(BoogieExpr::app("Set#Union", vec![va.clone(), vb.clone()])),
                ),
                BoogieExpr::eq(
                    card(diff),
                    BoogieExpr::bin(
                        BBinOp::Sub,
                        card(va.clone()),
                        card(BoogieExpr::app("Set#Intersection", vec![va, vb])),
                    ),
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

fn add_multiset_update_axioms(decls: &mut Vec<BoogieDecl>) {
    let name = "MultiSet#UpdateMultiplicity";
    let params = [
        ("m", BoogieSort::MultiSet),
        ("x", BoogieSort::Box),
        ("n", BoogieSort::Int),
    ];
    decls.push(BoogieDecl::Function {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(n, s)| ((*n).to_owned(), s.clone()))
            .collect(),
        ret: BoogieSort::MultiSet,
        body: None,
        uses: vec![name.to_owned()],
    });
    let (m, x, n, y) = (bvar("m"), bvar("x"), bvar("n"), bvar("y"));
    let update = bapp(name, vec![m.clone(), x.clone(), n.clone()]);
    let mult = |m: BoogieExpr, x: BoogieExpr| BoogieExpr::Select(Box::new(m), Box::new(x));
    let nonnegative = BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), n.clone());
    let selected = mult(update.clone(), y.clone());
    let same = BoogieExpr::eq(x.clone(), y.clone());
    let other = BoogieExpr::neq(x.clone(), y.clone());
    let mut elements = params.to_vec();
    elements.push(("y", BoogieSort::Box));
    push_forall(
        decls,
        &elements,
        vec![vec![selected.clone()]],
        None,
        BoogieExpr::implies(
            nonnegative.clone(),
            BoogieExpr::and(
                BoogieExpr::implies(same, BoogieExpr::eq(selected.clone(), n.clone())),
                BoogieExpr::implies(other, BoogieExpr::eq(selected, mult(m.clone(), y))),
            ),
        ),
        &[name],
    );
    let card = |m: BoogieExpr| bapp("MultiSet#Card", vec![m]);
    let size = card(update);
    let new_size = BoogieExpr::bin(
        BBinOp::Add,
        BoogieExpr::bin(BBinOp::Sub, card(m.clone()), mult(m, x)),
        n,
    );
    push_forall(
        decls,
        &params,
        vec![vec![size.clone()]],
        None,
        BoogieExpr::implies(nonnegative, BoogieExpr::eq(size, new_size)),
        &[name],
    );
}

#[allow(clippy::too_many_lines)]
fn add_multiset_theory(decls: &mut Vec<BoogieDecl>) {
    let uses = vec!["MultiSet".to_owned()];
    decls.push(BoogieDecl::Function {
        name: "MultiSet#Empty".to_owned(),
        params: Vec::new(),
        ret: BoogieSort::MultiSet,
        body: None,
        uses: uses.clone(),
    });
    let empty_bx = BoogieExpr::var("bx");
    let empty_mult = BoogieExpr::Select(
        Box::new(BoogieExpr::app("MultiSet#Empty", Vec::new())),
        Box::new(empty_bx),
    );
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("bx".to_owned(), BoogieSort::Box)],
            vec![vec![empty_mult.clone()]],
            None,
            BoogieExpr::eq(empty_mult, BoogieExpr::int(0)),
        ),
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
            "MultiSet#Disjoint",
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
        (
            "$IsGoodMultiSet",
            vec![("ms", BoogieSort::MultiSet)],
            BoogieSort::Bool,
        ),
    ] {
        decls.push(BoogieDecl::Function {
            name: name.to_owned(),
            params: params.into_iter().map(|(n, s)| (n.to_owned(), s)).collect(),
            ret,
            body: None,
            uses: if matches!(
                name,
                "MultiSet#FromSeq" | "MultiSet#FromSet" | "$IsGoodMultiSet"
            ) {
                vec![name.to_owned()]
            } else {
                uses.clone()
            },
        });
    }

    add_multiset_update_axioms(decls);

    let good_ms = |e: BoogieExpr| BoogieExpr::app("$IsGoodMultiSet", vec![e]);
    let good_uses = vec!["$IsGoodMultiSet".to_owned()];
    let vms = BoogieExpr::var("ms");
    let vbx = BoogieExpr::var("bx");
    let vms_card = BoogieExpr::app("MultiSet#Card", vec![vms.clone()]);
    let vms_mult = BoogieExpr::Select(Box::new(vms.clone()), Box::new(vbx));
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("ms".to_owned(), BoogieSort::MultiSet)],
            vec![vec![good_ms(vms.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                good_ms(vms),
                BoogieExpr::forall(
                    vec![("bx".to_owned(), BoogieSort::Box)],
                    vec![vec![vms_mult.clone()]],
                    None,
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vms_mult.clone()),
                        BoogieExpr::bin(BBinOp::Le, vms_mult, vms_card),
                    ),
                ),
            ),
        ),
        uses: good_uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: good_ms(BoogieExpr::app("MultiSet#Empty", Vec::new())),
        uses: good_uses.clone(),
    });
    let sequence_arg = BoogieExpr::var("s");
    let from_sequence = BoogieExpr::app("MultiSet#FromSeq", vec![sequence_arg]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Seq)],
            vec![vec![from_sequence.clone()]],
            None,
            good_ms(from_sequence),
        ),
        uses: vec!["$IsGoodMultiSet".to_owned(), "MultiSet#FromSeq".to_owned()],
    });
    let finite_set_arg = BoogieExpr::var("s");
    let from_finite_set = BoogieExpr::app("MultiSet#FromSet", vec![finite_set_arg]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![from_finite_set.clone()]],
            None,
            good_ms(from_finite_set),
        ),
        uses: vec!["$IsGoodMultiSet".to_owned(), "MultiSet#FromSet".to_owned()],
    });
    let ms_arg = BoogieExpr::var("m");
    let elem_arg = BoogieExpr::var("x");
    let uone_good = BoogieExpr::app("MultiSet#UnionOne", vec![ms_arg.clone(), elem_arg]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![uone_good.clone()]],
            None,
            BoogieExpr::implies(good_ms(ms_arg), good_ms(uone_good)),
        ),
        uses: good_uses.clone(),
    });
    for op_name in [
        "MultiSet#Union",
        "MultiSet#Intersection",
        "MultiSet#Difference",
    ] {
        let lhs_ms = BoogieExpr::var("a");
        let rhs_ms = BoogieExpr::var("b");
        let res_good = BoogieExpr::app(op_name, vec![lhs_ms.clone(), rhs_ms.clone()]);
        decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("a".to_owned(), BoogieSort::MultiSet),
                    ("b".to_owned(), BoogieSort::MultiSet),
                ],
                vec![vec![res_good.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(good_ms(lhs_ms), good_ms(rhs_ms)),
                    good_ms(res_good),
                ),
            ),
            uses: good_uses.clone(),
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
            BoogieExpr::eq(
                mult(uone.clone(), vx.clone()),
                BoogieExpr::bin(
                    BBinOp::Add,
                    mult(vm.clone(), vx.clone()),
                    BoogieExpr::int(1),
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
                mult(uone.clone(), vo.clone()),
                BoogieExpr::Ite(
                    Box::new(BoogieExpr::eq(vo.clone(), vx.clone())),
                    Box::new(BoogieExpr::bin(
                        BBinOp::Add,
                        mult(vm.clone(), vo.clone()),
                        BoogieExpr::int(1),
                    )),
                    Box::new(mult(vm.clone(), vo.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    // Upstream DafnyPrelude.bpl:1128-1146: direct MultiSet#UnionOne polarity/frame axioms
    // avoid branching through nested `ite` terms when proving sequence/multiset equalities.
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mult(uone.clone(), vo.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::int(0),
                    mult(uone.clone(), vo.clone()),
                ),
                BoogieExpr::or(
                    BoogieExpr::eq(vo.clone(), vx.clone()),
                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), mult(vm.clone(), vo.clone())),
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
            vec![vec![uone.clone(), mult(vm.clone(), vo.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), mult(vm.clone(), vo.clone())),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::int(0),
                    mult(uone.clone(), vo.clone()),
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
            vec![vec![uone.clone(), mult(vm.clone(), vo.clone())]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Neq, vx.clone(), vo.clone()),
                BoogieExpr::eq(mult(vm, vo.clone()), mult(uone, vo.clone())),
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
            BoogieExpr::eq(
                mult(union, vo.clone()),
                BoogieExpr::bin(
                    BBinOp::Add,
                    mult(va.clone(), vo.clone()),
                    mult(vb.clone(), vo),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let from_seq_uses = vec!["MultiSet#FromSeq".to_owned()];
    let from_seq = BoogieExpr::app("MultiSet#FromSeq", vec![vs.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app(
                "MultiSet#FromSeq",
                vec![BoogieExpr::app("Seq#Empty", Vec::new())],
            ),
            BoogieExpr::app("MultiSet#Empty", Vec::new()),
        ),
        uses: from_seq_uses.clone(),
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
        uses: from_seq_uses.clone(),
    });
    let vv = BoogieExpr::var("v");
    let from_seq_build = BoogieExpr::app(
        "MultiSet#FromSeq",
        vec![BoogieExpr::app("Seq#Build", vec![vs.clone(), vv.clone()])],
    );
    decls.push(BoogieDecl::GatedAxiom {
        gate: "MultiSet#FromSeq".to_owned(),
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
        uses: vec!["Seq#Build".to_owned()],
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
    decls.push(BoogieDecl::GatedAxiom {
        gate: "MultiSet#FromSeq".to_owned(),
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
        uses: vec!["Seq#Append".to_owned()],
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
    decls.push(BoogieDecl::GatedAxiom {
        gate: "MultiSet#FromSeq".to_owned(),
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
        uses: vec!["Seq#Update".to_owned()],
    });
    // Upstream DafnyPrelude.bpl:1271: direct exists witness for MultiSet#FromSeq membership
    // avoids pulling all Seq#Contains axioms into multiset VCs (and do NOT add a
    // `{ MultiSet#FromSeq(s), Seq#Index(s, i) }` trigger, which causes Z3 loops).
    let idx_i = BoogieExpr::var("i");
    let seq_idx = BoogieExpr::app("Seq#Index", vec![vs.clone(), idx_i.clone()]);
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
                    BoogieExpr::Quant {
                        is_forall: false,
                        vars: vec![("i".to_owned(), BoogieSort::Int)],
                        triggers: vec![vec![seq_idx.clone()]],
                        weight: None,
                        body: Box::new(BoogieExpr::and(
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_i.clone()),
                                BoogieExpr::bin(
                                    BBinOp::Lt,
                                    idx_i,
                                    BoogieExpr::app("Seq#Length", vec![vs]),
                                ),
                            ),
                            BoogieExpr::eq(vx, seq_idx),
                        )),
                    },
                    BoogieExpr::bin(
                        BBinOp::Lt,
                        BoogieExpr::int(0),
                        mult(from_seq, BoogieExpr::var("x")),
                    ),
                ),
            ),
        ),
        uses: from_seq_uses,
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
                    vec![
                        vec![mult(va.clone(), vo_eq.clone())],
                        vec![mult(vb.clone(), vo_eq.clone())],
                    ],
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
    let set_to_ms_uses = vec!["MultiSet#FromSet".to_owned()];
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app(
                "MultiSet#FromSet",
                vec![BoogieExpr::app("Set#Empty", Vec::new())],
            ),
            BoogieExpr::app("MultiSet#Empty", Vec::new()),
        ),
        uses: set_to_ms_uses.clone(),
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
        uses: set_to_ms_uses.clone(),
    });
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("s".to_owned(), BoogieSort::Set)],
            vec![vec![mcard(set_ms.clone())]],
            None,
            BoogieExpr::eq(mcard(set_ms), BoogieExpr::app("Set#Card", vec![vs2])),
        ),
        uses: set_to_ms_uses,
    });
    let vm3 = BoogieExpr::var("m");
    let vx3 = BoogieExpr::var("x");
    let va2 = BoogieExpr::var("a");
    let vb2 = BoogieExpr::var("b");
    // As in DafnyPrelude.bpl, instantiate cardinality laws on an observed
    // cardinality. A bag used only for a membership or equality check
    // should not introduce cardinalities and new element witnesses.
    let uone2 = BoogieExpr::app("MultiSet#UnionOne", vec![vm3.clone(), vx3]);
    let u2 = BoogieExpr::app("MultiSet#Union", vec![va2.clone(), vb2.clone()]);
    let diff2 = BoogieExpr::app("MultiSet#Difference", vec![va2.clone(), vb2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::MultiSet),
                ("x".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mcard(uone2.clone())]],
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
            vec![vec![mcard(u2.clone())]],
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
            vec![vec![mcard(diff2.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, mcard(diff2.clone()), mcard(va2.clone())),
                BoogieExpr::implies(
                    BoogieExpr::app("MultiSet#Subset", vec![vb2.clone(), va2.clone()]),
                    BoogieExpr::eq(
                        mcard(diff2),
                        BoogieExpr::bin(BBinOp::Sub, mcard(va2.clone()), mcard(vb2.clone())),
                    ),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    let vd_o = BoogieExpr::var("o");
    let vd_y = BoogieExpr::var("y");
    let diff_ab = BoogieExpr::app("MultiSet#Difference", vec![va2.clone(), vb2.clone()]);
    let inter_ab = BoogieExpr::app("MultiSet#Intersection", vec![va2.clone(), vb2.clone()]);
    let disj_ab = BoogieExpr::app("MultiSet#Disjoint", vec![va2.clone(), vb2.clone()]);
    // MultiSet#Difference multiplicity
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mult(diff_ab.clone(), vd_o.clone())]],
            None,
            BoogieExpr::eq(
                mult(diff_ab.clone(), vd_o.clone()),
                BoogieExpr::Ite(
                    Box::new(BoogieExpr::bin(
                        BBinOp::Gt,
                        mult(va2.clone(), vd_o.clone()),
                        mult(vb2.clone(), vd_o.clone()),
                    )),
                    Box::new(BoogieExpr::bin(
                        BBinOp::Sub,
                        mult(va2.clone(), vd_o.clone()),
                        mult(vb2.clone(), vd_o.clone()),
                    )),
                    Box::new(BoogieExpr::int(0)),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    // MultiSet#Difference zero when a[y] <= b[y]
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
                ("y".to_owned(), BoogieSort::Box),
            ],
            vec![vec![
                diff_ab.clone(),
                mult(vb2.clone(), vd_y.clone()),
                mult(va2.clone(), vd_y.clone()),
            ]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(
                    BBinOp::Le,
                    mult(va2.clone(), vd_y.clone()),
                    mult(vb2.clone(), vd_y.clone()),
                ),
                BoogieExpr::eq(mult(diff_ab.clone(), vd_y), BoogieExpr::int(0)),
            ),
        ),
        uses: uses.clone(),
    });
    // MultiSet#Difference cardinality
    let diff_ba = BoogieExpr::app("MultiSet#Difference", vec![vb2.clone(), va2.clone()]);
    let union_ab = BoogieExpr::app("MultiSet#Union", vec![va2.clone(), vb2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![mcard(diff_ab.clone())]],
            None,
            BoogieExpr::and(
                BoogieExpr::eq(
                    BoogieExpr::bin(
                        BBinOp::Add,
                        BoogieExpr::bin(BBinOp::Add, mcard(diff_ab.clone()), mcard(diff_ba)),
                        BoogieExpr::bin(BBinOp::Mul, BoogieExpr::int(2), mcard(inter_ab.clone())),
                    ),
                    mcard(union_ab),
                ),
                BoogieExpr::eq(
                    mcard(diff_ab),
                    BoogieExpr::bin(BBinOp::Sub, mcard(va2.clone()), mcard(inter_ab.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    // MultiSet#Intersection multiplicity
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
                ("o".to_owned(), BoogieSort::Box),
            ],
            vec![vec![mult(inter_ab.clone(), vd_o.clone())]],
            None,
            BoogieExpr::eq(
                mult(inter_ab.clone(), vd_o.clone()),
                BoogieExpr::Ite(
                    Box::new(BoogieExpr::bin(
                        BBinOp::Lt,
                        mult(va2.clone(), vd_o.clone()),
                        mult(vb2.clone(), vd_o.clone()),
                    )),
                    Box::new(mult(va2.clone(), vd_o.clone())),
                    Box::new(mult(vb2.clone(), vd_o.clone())),
                ),
            ),
        ),
        uses: uses.clone(),
    });
    // MultiSet#Intersection idempotence
    let inter_abb = BoogieExpr::app("MultiSet#Intersection", vec![inter_ab.clone(), vb2.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![inter_abb.clone()]],
            None,
            BoogieExpr::eq(inter_abb, inter_ab.clone()),
        ),
        uses: uses.clone(),
    });
    let inter_left_idem =
        BoogieExpr::app("MultiSet#Intersection", vec![va2.clone(), inter_ab.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![inter_left_idem.clone()]],
            None,
            BoogieExpr::eq(inter_left_idem, inter_ab),
        ),
        uses: uses.clone(),
    });
    // MultiSet#Disjoint
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("a".to_owned(), BoogieSort::MultiSet),
                ("b".to_owned(), BoogieSort::MultiSet),
            ],
            vec![vec![disj_ab.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                disj_ab,
                BoogieExpr::forall(
                    vec![("o".to_owned(), BoogieSort::Box)],
                    vec![
                        vec![mult(va2.clone(), vd_o.clone())],
                        vec![mult(vb2.clone(), vd_o.clone())],
                    ],
                    None,
                    BoogieExpr::or(
                        BoogieExpr::eq(mult(va2, vd_o.clone()), BoogieExpr::int(0)),
                        BoogieExpr::eq(mult(vb2, vd_o), BoogieExpr::int(0)),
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
            vec![vec![items_card.clone()], vec![card(vm.clone())]],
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
    let vu = BoogieExpr::var("u");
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
                    BoogieExpr::forall(
                        vec![("u".to_owned(), BoogieSort::Box)],
                        vec![
                            vec![in_dom(m0.clone(), vu.clone())],
                            vec![in_dom(m1.clone(), vu.clone())],
                        ],
                        None,
                        BoogieExpr::bin(
                            BBinOp::Equiv,
                            in_dom(m0.clone(), vu.clone()),
                            in_dom(m1.clone(), vu),
                        ),
                    ),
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
    // Matches upstream Dafny (`DafnyPrelude.bpl`): trigger on `Map#Card(m)` rather than bare
    // `Map#Domain(m)` so unrelated map-domain mentions do not trigger array extensionality splits.
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            vec![vec![card(vm2.clone())]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                BoogieExpr::eq(card(vm2.clone()), BoogieExpr::int(0)),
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
    // As in DafnyPrelude.bpl, observing the value set of a nonempty
    // map supplies an element. The membership axiom alone would need
    // a concrete value in the query before it could instantiate.
    let vals = BoogieExpr::app("Map#Values", vec![vm.clone()]);
    decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("m".to_owned(), BoogieSort::Map)],
            // Dafny's $Is(m, TMap(K, V)) also produces $Is(Map#Values(m), TSet(V)).
            // Bayleaf checks element types through Map#Elements. Keep the
            // instantiation when all explicit uses of Values are under a binder.
            vec![
                vec![vals.clone()],
                vec![BoogieExpr::app("$IsMap", vec![vm.clone()])],
            ],
            None,
            BoogieExpr::or(
                BoogieExpr::eq(vm.clone(), BoogieExpr::app("Map#Empty", Vec::new())),
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![("v".to_owned(), BoogieSort::Box)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(BoogieExpr::Select(
                        Box::new(vals.clone()),
                        Box::new(vv.clone()),
                    )),
                },
            ),
        ),
        uses: uses.clone(),
    });
    // Map#Values membership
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
        name: "$IsGhostField".to_owned(),
        params: vec![("f".to_owned(), BoogieSort::Field)],
        ret: BoogieSort::Bool,
        body: None,
        uses: vec!["$IsGhostField".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "dtype".to_owned(),
        params: vec![("r".to_owned(), BoogieSort::Ref)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["dtype".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$MemLoc".to_owned(),
        params: vec![
            ("o".to_owned(), BoogieSort::Ref),
            ("p".to_owned(), BoogieSort::Int),
        ],
        ret: BoogieSort::Datatype,
        body: None,
        uses: vec!["$MemLoc".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$MemLocIndex".to_owned(),
        params: vec![
            ("p".to_owned(), BoogieSort::Int),
            ("i".to_owned(), BoogieSort::Int),
        ],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["$MemLocIndex".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$TypeArg".to_owned(),
        params: vec![
            ("r".to_owned(), BoogieSort::Ref),
            ("i".to_owned(), BoogieSort::Int),
        ],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["$TypeArg".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$UnknownType".to_owned(),
        params: vec![("t".to_owned(), BoogieSort::Int)],
        ret: BoogieSort::Int,
        body: None,
        uses: vec!["$UnknownType".to_owned()],
    });
    d.push(BoogieDecl::Function {
        name: "$IsType".to_owned(),
        params: vec![
            ("b".to_owned(), BoogieSort::Box),
            ("t".to_owned(), BoogieSort::Int),
        ],
        ret: BoogieSort::Bool,
        body: None,
        uses: vec!["$IsType".to_owned()],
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
    // Heap-independent arrow applications use the same well-formed heap.
    d.push(BoogieDecl::Const {
        name: "$OneHeap".to_owned(),
        sort: BoogieSort::Heap,
        unique: false,
        uses: vec!["$OneHeap".to_owned()],
    });
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::app("$IsGoodHeap", vec![BoogieExpr::var("$OneHeap")]),
        uses: vec!["$OneHeap".to_owned()],
    });

    // DafnyPrelude.bpl gives $HeapSucc for well-formed updates. A good
    // heap alone does not imply that it succeeds itself.
    let h = BoogieExpr::var("h");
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
            vec![vec![upd.clone()]],
            None,
            BoogieExpr::implies(good_upd, BoogieExpr::app("$HeapSucc", vec![h.clone(), upd])),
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
                BoogieExpr::neq(ha.clone(), hc.clone()),
                BoogieExpr::implies(
                    BoogieExpr::and(sab, sbc),
                    BoogieExpr::app("$HeapSucc", vec![ha, hc]),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    // First instantiate the heap pair, then the object when its allocation
    // bit is read in the successor heap.
    let hk = BoogieExpr::var("k");
    let vo = BoogieExpr::var("o");
    let alloc_c = BoogieExpr::var("alloc");
    let succ_hk = BoogieExpr::app("$HeapSucc", vec![h.clone(), hk.clone()]);
    let read_alloc_h = BoogieExpr::app("read", vec![h.clone(), vo.clone(), alloc_c.clone()]);
    let read_alloc_k = BoogieExpr::app("read", vec![hk, vo, alloc_c]);
    let preserves_alloc = BoogieExpr::forall(
        vec![("o".to_owned(), BoogieSort::Ref)],
        vec![vec![read_alloc_k.clone()]],
        None,
        BoogieExpr::implies(
            BoogieExpr::app("Unbox_Bool", vec![read_alloc_h]),
            BoogieExpr::app("Unbox_Bool", vec![read_alloc_k]),
        ),
    );
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("k".to_owned(), BoogieSort::Heap),
            ],
            vec![vec![succ_hk.clone()]],
            None,
            BoogieExpr::implies(succ_hk, preserves_alloc),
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
        let len_uses = if len_name == "_System.array.Length" {
            uses.clone()
        } else {
            vec![len_name.to_owned()]
        };
        d.push(BoogieDecl::Function {
            name: len_name.to_owned(),
            params: vec![("a".to_owned(), BoogieSort::Ref)],
            ret: BoogieSort::Int,
            body: None,
            uses: len_uses.clone(),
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
            uses: len_uses,
        });
    }

    let from_arr_uses = vec!["Seq#FromArray".to_owned()];
    d.push(BoogieDecl::Function {
        name: "Seq#FromArray".to_owned(),
        params: vec![
            ("h".to_owned(), BoogieSort::Heap),
            ("a".to_owned(), BoogieSort::Ref),
        ],
        ret: BoogieSort::Seq,
        body: None,
        uses: from_arr_uses.clone(),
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
        uses: from_arr_uses.clone(),
    });
    let seq_idx_arr = BoogieExpr::app("Seq#Index", vec![from_arr.clone(), vi.clone()]);
    let element = |index: BoogieExpr| {
        let field = BoogieExpr::app("IndexField", vec![index]);
        BoogieExpr::app("read", vec![h.clone(), va.clone(), field])
    };
    // Both triggers are necessary: the relation between the array and the sequence is used in both
    // directions.
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("a".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![from_arr.clone()]],
            None,
            BoogieExpr::forall(
                vec![("i".to_owned(), BoogieSort::Int)],
                vec![vec![element(vi.clone())], vec![seq_idx_arr.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                        BoogieExpr::bin(BBinOp::Lt, vi.clone(), seq_len(from_arr.clone())),
                    ),
                    BoogieExpr::eq(seq_idx_arr, element(vi.clone())),
                ),
            ),
        ),
        uses: from_arr_uses.clone(),
    });
    let (n0, n1) = (bvar("n0"), bvar("n1"));
    let take = |n: &BoogieExpr| bapp("Seq#Take", vec![from_arr.clone(), n.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("a".to_owned(), BoogieSort::Ref),
                ("n0".to_owned(), BoogieSort::Int),
                ("n1".to_owned(), BoogieSort::Int),
            ],
            vec![vec![take(&n0), take(&n1)]],
            None,
            BoogieExpr::implies(
                band3(
                    BoogieExpr::eq(badd(n0.clone(), BoogieExpr::int(1)), n1.clone()),
                    ble(BoogieExpr::int(0), n0.clone()),
                    ble(n1.clone(), arr_len.clone()),
                ),
                BoogieExpr::eq(
                    take(&n1),
                    bapp("Seq#Build", vec![take(&n0), element(n0.clone())]),
                ),
            ),
        ),
        uses: from_arr_uses.clone(),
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
        uses: from_arr_uses.clone(),
    });

    // Updating `alloc` never alters array elements (`FDim(alloc) == 0 != 1`)
    // or `_System.array.Length`.
    let h_alloc = BoogieExpr::var("h");
    let v_alloc = BoogieExpr::var("v");
    let upd_alloc = BoogieExpr::app(
        "update",
        vec![
            h_alloc.clone(),
            va.clone(),
            BoogieExpr::var("alloc"),
            v_alloc,
        ],
    );
    let from_upd_alloc = BoogieExpr::app("Seq#FromArray", vec![upd_alloc, va.clone()]);
    d.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("v".to_owned(), BoogieSort::Box),
                ("a".to_owned(), BoogieSort::Ref),
            ],
            vec![vec![from_upd_alloc.clone()]],
            None,
            BoogieExpr::eq(
                from_upd_alloc,
                BoogieExpr::app("Seq#FromArray", vec![h_alloc, va.clone()]),
            ),
        ),
        uses: from_arr_uses.clone(),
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
        uses: from_arr_uses,
    });
}
