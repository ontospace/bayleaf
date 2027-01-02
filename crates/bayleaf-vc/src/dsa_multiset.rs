//! Exact observations of finite multisets.
//!
//! The support of a difference, intersection or sum is contained in the
//! union of its operands' supports. Outside that union both counts are zero.
//! Projecting onto these keys avoids introducing arbitrary element witnesses
//! for each nested integer operation. For explicit displays equality can
//! also be projected with symbolic keys. Other bags retain their axioms.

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
        if let Some(projected) = self.project(expr).or_else(|| display_equality(expr)) {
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

/// Read the boxed keys, with repetitions, only for a complete display.
fn display(mut expr: &Expr) -> Option<Vec<&Expr>> {
    let mut keys = Vec::new();
    while let Expr::App(f, args) = expr {
        match (f.as_str(), args.as_slice()) {
            ("MultiSet#Empty", []) => return Some(keys),
            ("LitMultiSet", [value]) => expr = value,
            ("MultiSet#UnionOne", [rest, key]) => {
                keys.push(key);
                expr = rest;
            }
            _ => return None,
        }
    }
    None
}

/// Use the same boxed equality as the multiset select axiom. Different
/// symbols can denote the same key, so the solver must decide every alias.
fn multiplicity(key: &Expr, values: &[Expr]) -> Expr {
    match values {
        [] => Expr::int(0),
        [value] if value == key => Expr::int(1),
        [value] => Expr::Ite(
            Box::new(Expr::eq(key.clone(), value.clone())),
            Box::new(Expr::int(1)),
            Box::new(Expr::int(0)),
        ),
        _ => {
            let (a, b) = values.split_at(values.len() / 2);
            Expr::bin(BBinOp::Add, multiplicity(key, a), multiplicity(key, b))
        }
    }
}

/// Equal cardinalities and equal multiplicities on the left support
/// exhaust the right display, so no other key can distinguish the bags.
fn display_equality(expr: &Expr) -> Option<Expr> {
    let Expr::App(name, args) = expr else {
        return None;
    };
    if name != "MultiSet#Equal" {
        return None;
    }
    let [a, b] = args.as_slice() else {
        return None;
    };
    let (a, b) = (display(a)?, display(b)?);
    if a.is_empty() || a.len() != b.len() {
        return Some(Expr::eq(count(a.len()), count(b.len())));
    }
    // Bound the number of comparison terms by the display nodes, as
    // for finite-domain instantiation. Each display has an empty bag
    // and, per entry, a union and a key (plus at least one argument
    // for a non-nullary application). Keep the full multiset theory if
    // projecting every multiplicity would exceed this linear budget.
    let nodes = a.iter().chain(&b).fold(2, |n, key| {
        n + 2 + usize::from(matches!(key, Expr::App(_, args) if !args.is_empty()))
    });
    if a.len().checked_mul(a.len() + b.len())? > nodes {
        return None;
    }
    // Share the original terms once. This let has simultaneous bindings
    // and a body closed over just these variables, even for nested bags.
    let (bindings, vars): (Vec<_>, Vec<_>) = a
        .iter()
        .chain(&b)
        .enumerate()
        .map(|(i, value)| {
            let name = format!("bayleaf_bag_key_{i}");
            let var = Expr::var(&name);
            ((name, (*value).clone()), var)
        })
        .unzip();
    let (left, right) = vars.split_at(a.len());
    let mut checks = left
        .iter()
        .map(|key| Expr::eq(multiplicity(key, left), multiplicity(key, right)))
        .collect::<Vec<_>>();
    Some(Expr::Let(bindings, Box::new(and_all(&mut checks))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn symbolic(prefix: &str, n: usize) -> Expr {
        (0..n).fold(Expr::app("MultiSet#Empty", vec![]), |bag, i| {
            let key = Expr::app("Box_Int", vec![Expr::var(format!("{prefix}_{i}"))]);
            Expr::app("MultiSet#UnionOne", vec![bag, key])
        })
    }

    #[test]
    fn large_displays_keep_the_entire_equality() {
        let equality = |n| Expr::app("MultiSet#Equal", vec![symbolic("x", n), symbolic("y", n)]);
        let mut small = equality(3);
        Literals::default().lower(&mut small);
        assert!(matches!(small, Expr::Let(..)));
        let original = equality(128);
        let mut large = original.clone();
        Literals::default().lower(&mut large);
        assert_eq!(large, original);
    }
}
