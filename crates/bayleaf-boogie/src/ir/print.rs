use std::fmt::Write as _;

use crate::ir::ast::{BBinOp, BUnOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProgram, BoogieSort};

/// Format a [`BoogieProgram`] as Boogie 3.5.5 source text for `--bprint`.
#[must_use]
pub fn format_boogie_program(prog: &BoogieProgram) -> String {
    let mut out = String::new();
    out.push_str(&prog.prelude_text);
    out.push_str("\n// === bayleaf lowered declarations ===\n\n");

    let decls = if prog.prelude_text.is_empty() {
        prog.decls.as_slice()
    } else {
        let skip = prog.core_decl_count.min(prog.decls.len());
        prog.decls.get(skip..).unwrap_or(&[])
    };

    for decl in decls {
        match decl {
            BoogieDecl::Sort(name) => {
                let _ = writeln!(out, "type {name};");
            }
            BoogieDecl::Const {
                name, sort, unique, ..
            } => {
                let u = if *unique { "unique " } else { "" };
                let _ = writeln!(out, "const {u}{name}: {};", fmt_sort(sort));
            }
            BoogieDecl::Function {
                name,
                params,
                ret,
                body,
                ..
            } => {
                let _ = write!(out, "function {name}(");
                for (i, (pname, psort)) in params.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "{pname}: {}", fmt_sort(psort));
                }
                let _ = write!(out, "): {}", fmt_sort(ret));
                if let Some(b) = body {
                    let _ = writeln!(out, " {{ {} }}", fmt_expr(b));
                } else {
                    out.push_str(";\n");
                }
            }
            BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
                let _ = writeln!(out, "axiom {};", fmt_expr(expr));
            }
        }
    }

    for proc_decl in &prog.procs {
        let _ = write!(
            out,
            "\nprocedure {{:verboseName \"{}\"}} {}(",
            escape_boogie_str(&proc_decl.verbose_name),
            proc_decl.name
        );
        for (i, (pname, psort)) in proc_decl.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{pname}: {}", fmt_sort(psort));
        }
        out.push_str(")\n{\n");
        for (lname, lsort) in &proc_decl.locals {
            let _ = writeln!(out, "  var {lname}: {};", fmt_sort(lsort));
        }
        for cmd in &proc_decl.body {
            fmt_cmd(&mut out, cmd, 2);
        }
        out.push_str("}\n");
    }

    out
}

fn escape_boogie_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn fmt_sort(sort: &BoogieSort) -> String {
    match sort {
        BoogieSort::Bool => "bool".to_owned(),
        BoogieSort::Int => "int".to_owned(),
        BoogieSort::Char => "char".to_owned(),
        BoogieSort::Real => "real".to_owned(),
        BoogieSort::BitVec(w) => format!("bv{w}"),
        BoogieSort::Box => "Box".to_owned(),
        BoogieSort::LayerType => "LayerType".to_owned(),
        BoogieSort::Seq => "Seq".to_owned(),
        BoogieSort::Set => "[Box]bool".to_owned(),
        BoogieSort::MultiSet => "[Box]int".to_owned(),
        BoogieSort::Map => "Map".to_owned(),
        BoogieSort::Datatype => "DatatypeType".to_owned(),
        BoogieSort::Handle => "HandleType".to_owned(),
        BoogieSort::Ref => "ref".to_owned(),
        BoogieSort::Field => "Field".to_owned(),
        BoogieSort::Heap => "Heap".to_owned(),
        BoogieSort::Named(s) => s.clone(),
    }
}

fn fmt_expr(expr: &BoogieExpr) -> String {
    match expr {
        BoogieExpr::BoolLit(b) => b.to_string(),
        BoogieExpr::IntLit(s) | BoogieExpr::RealLit(s) | BoogieExpr::Var(s) => s.clone(),
        BoogieExpr::BvLit(s, w) => format!("{s}bv{w}"),
        BoogieExpr::BvZeroExtend(k, inner) => format!("bv_zero_extend({k}, {})", fmt_expr(inner)),
        BoogieExpr::BvExtract(hi, lo, inner) => {
            format!("{}[{}:{lo}]", fmt_expr(inner), u64::from(*hi) + 1)
        }
        BoogieExpr::BvToInt(inner) => format!("bv2int({})", fmt_expr(inner)),
        BoogieExpr::IntToBv(w, inner) => format!("int2bv{w}({})", fmt_expr(inner)),
        BoogieExpr::App(name, args) => {
            let args_s: Vec<String> = args.iter().map(fmt_expr).collect();
            format!("{name}({})", args_s.join(", "))
        }
        BoogieExpr::Unary(op, inner) => match op {
            BUnOp::Not => format!("!({})", fmt_expr(inner)),
            BUnOp::Neg => format!("-({})", fmt_expr(inner)),
            BUnOp::BvNot => format!("bvnot({})", fmt_expr(inner)),
            BUnOp::BvNeg => format!("bvneg({})", fmt_expr(inner)),
        },
        BoogieExpr::Binary(op, l, r) => fmt_binary(*op, l, r),
        BoogieExpr::Ite(c, t, e) => {
            format!(
                "(if {} then {} else {})",
                fmt_expr(c),
                fmt_expr(t),
                fmt_expr(e)
            )
        }
        BoogieExpr::Select(arr, idx) => format!("{}[{}]", fmt_expr(arr), fmt_expr(idx)),
        BoogieExpr::Store(arr, idx, val) => {
            format!("{}[{} := {}]", fmt_expr(arr), fmt_expr(idx), fmt_expr(val))
        }
        BoogieExpr::ConstArray(idx_sort, _, val) => {
            format!("(lambda _: {} :: {})", fmt_sort(idx_sort), fmt_expr(val))
        }
        BoogieExpr::Let(binds, body) => {
            let bs: Vec<String> = binds
                .iter()
                .map(|(n, e)| format!("{n} := {}", fmt_expr(e)))
                .collect();
            format!("(var {}; {})", bs.join(", "), fmt_expr(body))
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            let q = if *is_forall { "forall" } else { "exists" };
            let vs: Vec<String> = vars
                .iter()
                .map(|(n, s)| format!("{n}: {}", fmt_sort(s)))
                .collect();
            let mut extra = String::new();
            if let Some(w) = weight {
                let _ = write!(extra, "{{:weight {w}}} ");
            }
            for tg in triggers {
                let ts: Vec<String> = tg.iter().map(fmt_expr).collect();
                let _ = write!(extra, "{{ {} }} ", ts.join(", "));
            }
            format!("({q} {} :: {extra}{})", vs.join(", "), fmt_expr(body))
        }
    }
}

fn fmt_binary(op: BBinOp, l: &BoogieExpr, r: &BoogieExpr) -> String {
    let (is_bv, sym) = match op {
        BBinOp::Equiv => (false, "<==>"),
        BBinOp::Implies => (false, "==>"),
        BBinOp::And => (false, "&&"),
        BBinOp::Or => (false, "||"),
        BBinOp::Eq => (false, "=="),
        BBinOp::Neq => (false, "!="),
        BBinOp::Lt => (false, "<"),
        BBinOp::Le => (false, "<="),
        BBinOp::Gt => (false, ">"),
        BBinOp::Ge => (false, ">="),
        BBinOp::Add => (false, "+"),
        BBinOp::Sub => (false, "-"),
        BBinOp::Mul => (false, "*"),
        BBinOp::Div => (false, "div"),
        BBinOp::RealDiv => (false, "/"),
        BBinOp::Mod => (false, "mod"),
        BBinOp::BvAdd => (true, "bvadd"),
        BBinOp::BvSub => (true, "bvsub"),
        BBinOp::BvMul => (true, "bvmul"),
        BBinOp::BvUDiv => (true, "bvudiv"),
        BBinOp::BvURem => (true, "bvurem"),
        BBinOp::BvAnd => (true, "bvand"),
        BBinOp::BvOr => (true, "bvor"),
        BBinOp::BvXor => (true, "bvxor"),
        BBinOp::BvShl => (true, "bvshl"),
        BBinOp::BvLShr => (true, "bvlshr"),
        BBinOp::BvULt => (true, "bvult"),
        BBinOp::BvULe => (true, "bvule"),
        BBinOp::BvUGt => (true, "bvugt"),
        BBinOp::BvUGe => (true, "bvuge"),
    };
    if is_bv {
        format!("{sym}({}, {})", fmt_expr(l), fmt_expr(r))
    } else {
        format!("({} {sym} {})", fmt_expr(l), fmt_expr(r))
    }
}

fn fmt_cmd(out: &mut String, cmd: &BoogieCmd, indent: usize) {
    let pad = " ".repeat(indent);
    match cmd {
        BoogieCmd::Assert(meta, expr) => {
            let _ = writeln!(
                out,
                "{pad}assert {{:msg \"{}\"}} {};",
                escape_boogie_str(&meta.message),
                fmt_expr(expr)
            );
        }
        BoogieCmd::Assume(expr) => {
            let _ = writeln!(out, "{pad}assume {};", fmt_expr(expr));
        }
        BoogieCmd::Assign(pairs) => {
            let lhs: Vec<&str> = pairs.iter().map(|(l, _)| l.as_str()).collect();
            let rhs: Vec<String> = pairs.iter().map(|(_, e)| fmt_expr(e)).collect();
            let _ = writeln!(out, "{pad}{} := {};", lhs.join(", "), rhs.join(", "));
        }
        BoogieCmd::Havoc(vars) => {
            if !vars.is_empty() {
                let _ = writeln!(out, "{pad}havoc {};", vars.join(", "));
            }
        }
        BoogieCmd::If {
            cond,
            then_cmds,
            else_cmds,
        } => {
            let cond_s = cond.as_ref().map_or_else(|| "*".to_owned(), fmt_expr);
            let _ = writeln!(out, "{pad}if ({cond_s}) {{");
            for c in then_cmds {
                fmt_cmd(out, c, indent + 2);
            }
            if !else_cmds.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                for c in else_cmds {
                    fmt_cmd(out, c, indent + 2);
                }
            }
            let _ = writeln!(out, "{pad}}}");
        }
        BoogieCmd::Block(cmds) | BoogieCmd::LoopScope { body: cmds, .. } => {
            for c in cmds {
                fmt_cmd(out, c, indent);
            }
        }
        BoogieCmd::Return => {
            let _ = writeln!(out, "{pad}return;");
        }
        BoogieCmd::Break(lbl) => {
            let _ = writeln!(
                out,
                "{pad}break{};",
                lbl.as_deref().map_or_else(String::new, |l| format!(" {l}"))
            );
        }
        BoogieCmd::Continue(lbl) => {
            let _ = writeln!(
                out,
                "{pad}continue{};",
                lbl.as_deref().map_or_else(String::new, |l| format!(" {l}"))
            );
        }
        BoogieCmd::ContinueTarget => {}
        BoogieCmd::Label(lbl, inner) => {
            let _ = writeln!(out, "{pad}{lbl}:");
            fmt_cmd(out, inner, indent);
        }
    }
}
