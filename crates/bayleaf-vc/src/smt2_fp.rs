//! A conservative order abstraction for a proof-only floating-point query.
//!
//! Every concrete SMT floating-point interpretation extends to this one.
//! For non-NaNs take the unsigned exponent and trailing significand as one
//! integer, and negate that integer for a negative value. This is monotone
//! through the subnormal/normal boundary and includes the infinities. Both
//! zeros have rank zero. A NaN may have any rank since both operands must
//! pass the non-NaN guard, even for IEEE equality.
//!
//! Keep the original floating-point sorts and SMT equality, so object
//! equality, rounding conversions and signed-zero identity are unchanged.
//! The other abstract functions can always be interpreted by their native
//! operations. Only UNSAT in this larger class of models is conclusive.

use std::borrow::Cow;
use std::fmt::Write as _;

use bayleaf_boogie::{BoogieDecl, BoogieSort};

#[derive(Default)]
pub struct FloatOrder {
    single: bool,
    double: bool,
}

fn operation(decl: &BoogieDecl) -> Option<(&'static str, &'static str, &str)> {
    let BoogieDecl::Function {
        name,
        body: None,
        params,
        ..
    } = decl
    else {
        return None;
    };
    let (prefix, sort) = match &params.first()?.1 {
        BoogieSort::Fp32 => ("fp32", "(_ FloatingPoint 8 24)"),
        BoogieSort::Fp64 => ("fp64", "(_ FloatingPoint 11 53)"),
        _ => return None,
    };
    Some((prefix, sort, name.strip_prefix(prefix)?.strip_prefix('_')?))
}

impl FloatOrder {
    pub fn needed(decl: &BoogieDecl) -> bool {
        matches!(operation(decl), Some((_, _, "lt" | "le" | "gt" | "ge")))
    }

    pub fn render<'a>(&mut self, decl: &BoogieDecl, native: &'a str) -> Cow<'a, str> {
        let Some((prefix, sort, op)) = operation(decl) else {
            return Cow::Borrowed(native);
        };
        let mut text = String::new();
        let rank = format!("|{prefix} numeric rank|");
        let nan = format!("|{prefix} unordered|");
        let emitted = if prefix == "fp32" {
            &mut self.single
        } else {
            &mut self.double
        };
        if !*emitted {
            let _ = writeln!(text, "(declare-fun {rank} ({sort}) Int)");
            let _ = writeln!(text, "(declare-fun {nan} ({sort}) Bool)");
            *emitted = true;
        }
        let name = format!("|{prefix}_{op}|");
        let cmp = match op {
            "lt" => Some("<"),
            "le" => Some("<="),
            "gt" => Some(">"),
            "ge" => Some(">="),
            "equal" => Some("="),
            _ => None,
        };
        if let Some(cmp) = cmp {
            let _ = writeln!(
                text,
                "(define-fun {name} ((x {sort}) (y {sort})) Bool (and (not ({nan} x)) (not ({nan} y)) ({cmp} ({rank} x) ({rank} y))))"
            );
        } else {
            match op {
                "is_nan" => {
                    let _ = writeln!(text, "(define-fun {name} ((x {sort})) Bool ({nan} x))");
                }
                "is_negative" | "is_positive" | "is_finite" => {
                    let _ = writeln!(text, "(declare-fun {name} ({sort}) Bool)");
                }
                "add" | "sub" | "mul" | "div" => {
                    let _ = writeln!(text, "(declare-fun {name} ({sort} {sort}) {sort})");
                }
                _ => text.push_str(native),
            }
        }
        Cow::Owned(text)
    }
}
