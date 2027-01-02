//! Exact observations of finite integer multisets.
//!
//! The support of a difference, intersection or sum is contained in the
//! union of its operands' supports. Outside that union both counts are zero.
//! Projecting onto these keys avoids introducing arbitrary element witnesses
//! for each nested operation. Symbolic operands keep their quantified theory.

use std::collections::{BTreeMap, HashMap};

use bayleaf_boogie::{BBinOp, BUnOp, BoogieExpr as Expr};

use super::DsaCmd;

type Bag = BTreeMap<String, usize>;

#[derive(Default)]
pub(super) struct Literals(HashMap<String, Bag>);

fn int_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::IntLit(n) if !n.is_empty() && n.bytes().all(|d| d.is_ascii_digit()) => {
            let digits = n.trim_start_matches('0');
            Some(if digits.is_empty() { "0" } else { digits }.to_owned())
        }
        Expr::App(f, args) if f == "LitInt" && args.len() == 1 => int_key(args.first()?),
        Expr::Unary(BUnOp::Neg, x) => {
            let key = int_key(x)?;
            Some(match key.strip_prefix('-') {
                Some(positive) => positive.to_owned(),
                None if key == "0" => key,
                None => format!("-{key}"),
            })
        }
        _ => None,
    }
}

fn boxed_key(expr: &Expr) -> Option<String> {
    let Expr::App(f, args) = expr else {
        return None;
    };
    if f != "Box_Int" || args.len() != 1 {
        return None;
    }
    int_key(args.first()?)
}

fn count(n: usize) -> Expr {
    Expr::IntLit(n.to_string())
}

impl Literals {
    /// An incarnation has a single definition. Never infer a value from
    /// assumptions, tracked facts, a phi at a branch join or a havoc.
    pub(super) fn assign(&mut self, version: &str, value: &Expr) {
        if let Some(bag) = self.read(value) {
            self.0.insert(version.to_owned(), bag);
        }
    }

    fn read(&self, expr: &Expr) -> Option<Bag> {
        if let Expr::Var(version) = expr {
            return self.0.get(version).cloned();
        }
        let Expr::App(f, args) = expr else {
            return None;
        };
        match (f.as_str(), &args[..]) {
            ("MultiSet#Empty", []) => Some(Bag::new()),
            ("LitMultiSet", [inner]) => self.read(inner),
            ("MultiSet#UnionOne", [base, key]) => {
                let mut bag = self.read(base)?;
                let n = bag.entry(boxed_key(key)?).or_default();
                *n = n.checked_add(1)?;
                Some(bag)
            }
            ("MultiSet#Union", [a, b]) => {
                let mut bag = self.read(a)?;
                for (key, add) in self.read(b)? {
                    let n = bag.entry(key).or_default();
                    *n = n.checked_add(add)?;
                }
                Some(bag)
            }
            ("MultiSet#Intersection" | "MultiSet#Difference", [a, b]) => {
                let mut bag = self.read(a)?;
                let right = self.read(b)?;
                bag.retain(|key, n| {
                    let m = right.get(key).copied().unwrap_or(0);
                    *n = if f == "MultiSet#Difference" {
                        n.saturating_sub(m)
                    } else {
                        (*n).min(m)
                    };
                    *n > 0
                });
                Some(bag)
            }
            _ => None,
        }
    }

    fn project(&self, expr: &Expr) -> Option<Expr> {
        if let Expr::Select(base, key) = expr {
            let bag = self.read(base)?;
            return Some(count(bag.get(&boxed_key(key)?).copied().unwrap_or(0)));
        }
        let Expr::App(f, args) = expr else {
            return None;
        };
        match (f.as_str(), &args[..]) {
            ("MultiSet#Equal" | "MultiSet#Subset" | "MultiSet#Disjoint", [a, b]) => {
                let mut left = self.read(a)?;
                let right = self.read(b)?;
                for key in right.keys() {
                    left.entry(key.clone()).or_default();
                }
                let mut checks = left
                    .into_iter()
                    .map(|(key, n)| {
                        let m = right.get(&key).copied().unwrap_or(0);
                        match f.as_str() {
                            "MultiSet#Equal" => Expr::eq(count(n), count(m)),
                            "MultiSet#Subset" => Expr::bin(BBinOp::Le, count(n), count(m)),
                            _ => Expr::or(
                                Expr::eq(count(n), Expr::int(0)),
                                Expr::eq(count(m), Expr::int(0)),
                            ),
                        }
                    })
                    .collect::<Vec<_>>();
                Some(and_all(&mut checks))
            }
            _ => None,
        }
    }

    fn lower(&self, expr: &mut Expr) {
        match expr {
            Expr::App(_, args) => {
                for arg in args {
                    self.lower(arg);
                }
            }
            Expr::Select(a, b) | Expr::Binary(_, a, b) => {
                self.lower(a);
                self.lower(b);
            }
            Expr::Unary(_, a) => self.lower(a),
            Expr::Ite(c, t, e) => {
                self.lower(c);
                self.lower(t);
                self.lower(e);
            }
            // Keep binders and triggers intact. Their names can shadow a version.
            _ => return,
        }
        if let Some(projected) = self.project(expr) {
            *expr = projected;
        }
    }

    pub(super) fn lower_commands(&self, cmds: &mut [DsaCmd]) {
        for cmd in cmds {
            match cmd {
                DsaCmd::Assume(e) | DsaCmd::TrackedAssume(_, e) | DsaCmd::Assert(_, e) => {
                    self.lower(e);
                }
                DsaCmd::Goal(e, parts) => {
                    self.lower(e);
                    self.lower_commands(parts);
                }
                DsaCmd::Holds(_) | DsaCmd::Reveal(_) => {}
            }
        }
    }
}

fn and_all(checks: &mut [Expr]) -> Expr {
    match checks {
        [] => Expr::BoolLit(true),
        [e] => std::mem::replace(e, Expr::BoolLit(true)),
        _ => {
            let (a, b) = checks.split_at_mut(checks.len() / 2);
            Expr::and(and_all(a), and_all(b))
        }
    }
}
