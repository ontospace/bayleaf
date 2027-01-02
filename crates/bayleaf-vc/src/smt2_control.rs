//! Labelled backward weakest preconditions for diagnostics.
//!
//! Each negative control-flow edge denotes the failure of a single Dafny assertion. The
//! normal IEEE path remains responsible for proving the whole condition.
use crate::smt2::{
    DIAGNOSTIC_LABEL, DeclSmtCache, QueryMode, has_wide_numeral, insert_theories, query_prefix,
    write_smt_expr,
};
use crate::{PrunedDecls, VcPlan};
use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr as E, BoogieSort};
use bayleaf_core::DafnyOptions;
use std::collections::HashMap;
use std::fmt::Write as _;

/// A failure edge and the index of its corresponding source check.
pub struct Label {
    pub block: i64,
    pub destination: i64,
    pub check: usize,
}

pub struct Query {
    pub script: String,
    pub labels: Vec<Label>,
}

enum Action<'a> {
    Assume(&'a E),
    Check { start: usize, terms: Vec<&'a E> },
}

/// Recover a linear chain of path facts from the typed forward VC. Joins,
/// tracking literals and non-conjunctive splits use the complete solver.
fn actions(plan: &VcPlan) -> Option<Vec<Action<'_>>> {
    let ((mut_reach, E::BoolLit(true)), rest) = plan.bool_defs.split_first()? else {
        return None;
    };
    let mut reach = mut_reach;
    let mut actions = Vec::new();
    let flags: HashMap<_, _> = plan
        .assertions
        .iter()
        .enumerate()
        .map(|(i, (_, name))| (name, i))
        .collect();
    let mut count = 0;
    let parts: HashMap<_, _> = plan
        .parts
        .iter()
        .flat_map(|p| &p.plan().bool_defs)
        .map(|(name, e)| (name, e))
        .collect();
    for (name, def) in rest {
        let E::Binary(BBinOp::And, before, condition) = def else {
            return None;
        };
        if !matches!(&**before, E::Var(r) if r == reach) {
            return None;
        }
        let Some(&idx) = flags.get(name) else {
            actions.push(Action::Assume(condition));
            reach = name;
            continue;
        };
        if idx != count {
            return None;
        }
        count += 1;
        let E::Unary(BUnOp::Not, term) = &**condition else {
            return None;
        };
        let range = plan
            .parts
            .as_ref()
            .map_or(idx..idx + 1, |p| p.ranges[idx].clone());
        let mut terms = vec![&**term];
        if range.len() != 1 {
            terms.clear();
            let mut pending = vec![&**term];
            while let Some(next) = pending.pop() {
                if let E::Binary(BBinOp::And, a, b) = next {
                    pending.push(b);
                    pending.push(a);
                } else {
                    terms.push(next);
                }
            }
            if terms.len() != range.len() {
                return None;
            }
            for ((_, flag), &expected) in plan
                .parts
                .as_ref()?
                .checks
                .get(range.clone())?
                .iter()
                .zip(&terms)
            {
                let E::Binary(BBinOp::And, _, neg) = parts.get(flag)? else {
                    return None;
                };
                if !matches!(&**neg, E::Unary(BUnOp::Not, e) if &**e == expected) {
                    return None;
                }
            }
        }
        actions.push(Action::Check {
            start: range.start,
            terms,
        });
    }
    if count != plan.assertions.len() || !matches!(actions.last(), Some(Action::Check { .. })) {
        return None;
    }
    Some(actions)
}

struct Builder {
    next: i64,
    labels: Vec<Label>,
    definitions: Vec<String>,
}

fn printed(term: &E) -> String {
    let mut text = String::new();
    write_smt_expr(&mut text, term);
    text
}

fn link(source: i64, target: i64) -> String {
    format!("(= ({DIAGNOSTIC_LABEL} 0 {source}) {target})")
}

/// Emit the block once, without repeatedly copying the whole continuation.
fn block_body(fragments: &mut Vec<String>) -> String {
    let unclosed = fragments.len().saturating_sub(1);
    let mut body = String::new();
    for head in fragments.drain(..).rev() {
        body.push_str(&head);
    }
    body.extend(std::iter::repeat_n(')', unclosed));
    body
}

impl Builder {
    fn fresh(&mut self) -> i64 {
        self.next += 1;
        self.next
    }

    fn define(&mut self, rhs: String) -> String {
        self.definitions.push(rhs);
        format!("|$bayleaf control {}|", self.definitions.len())
    }

    /// Dafny checks the right operands of && under their short-circuit
    /// guards, then checks the individual conjuncts without subsumption.
    /// Both arms reach the same continuation. No guard is assumed globally.
    fn branch(&mut self, guard: &str, successors: &[(i64, String)]) -> [(i64, String); 2] {
        let yes = self.fresh();
        let no = self.fresh();
        let mut branch = |source, pre: String| {
            let result = if let [(dst, name)] = successors {
                format!("(=> (and {pre} {}) {name})", link(source, *dst))
            } else {
                format!("(=> {pre} {})", join(source, successors))
            };
            self.define(result)
        };
        let otherwise = branch(no, format!("(not {guard})"));
        let then = branch(yes, guard.to_owned());
        [(yes, then), (no, otherwise)]
    }

    fn build(mut self, actions: Vec<Action<'_>>, mut script: String) -> Query {
        // Boogie allocates the last assertion before the block that contains it.
        let mut first = Some(self.fresh());
        let mut block = self.fresh();
        let mut wp = Vec::new();
        for action in actions.into_iter().rev() {
            match action {
                Action::Assume(fact) => wp.push(format!("(=> {} ", printed(fact))),
                Action::Check { start, terms } => {
                    for (i, term) in terms.iter().enumerate().rev() {
                        let label = first.take().unwrap_or_else(|| self.fresh());
                        self.labels.push(Label {
                            block,
                            destination: -label,
                            check: start + i,
                        });
                        let check = format!(
                            "(=> (= ({DIAGNOSTIC_LABEL} 0 {block}) (- 0 {label})) {})",
                            printed(term)
                        );
                        wp.push(if wp.is_empty() {
                            check
                        } else {
                            format!("(and {check} ")
                        });
                    }
                    if terms.len() > 1 {
                        let mut successors = vec![(block, self.define(block_body(&mut wp)))];
                        let mut guards = Vec::new();
                        for term in terms.iter().take(terms.len() - 1) {
                            let next = printed(term);
                            let prefix = if let Some(previous) = guards.last() {
                                self.define(format!("(and {previous} {next})"))
                            } else {
                                next
                            };
                            guards.push(prefix);
                        }
                        for guard in guards.iter().rev() {
                            successors = self.branch(guard, &successors).into();
                        }
                        block = self.fresh();
                        wp.push(join(block, &successors));
                    }
                }
            }
        }
        let body = self.define(format!("(=> true {})", block_body(&mut wp)));
        let init = self.fresh();
        let goal = self.define(format!("(=> (and true {}) {body})", link(init, block)));
        let _ = writeln!(script, "(declare-fun {DIAGNOSTIC_LABEL} (Int Int) Int)");
        let _ = write!(script, "(assert (not (=> {} ", link(0, init));
        for (i, def) in self.definitions.iter().enumerate() {
            let _ = writeln!(script, "(let ((|$bayleaf control {}| {def}))", i + 1);
        }
        script.push_str(&goal);
        script.extend(std::iter::repeat_n(')', self.definitions.len() + 3));
        script.push_str("\n(check-sat)\n");
        Query {
            script,
            labels: self.labels,
        }
    }
}

fn join(source: i64, successors: &[(i64, String)]) -> String {
    let mut result = String::from("(and");
    for (target, name) in successors {
        let _ = write!(result, " (=> {} {name})", link(source, *target));
    }
    result.push(')');
    result
}

pub(super) fn emit(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> Option<Query> {
    if !plan.track_ids.is_empty()
        || plan.resource_limit.is_some()
        || !pruned.decls.iter().any(|decl| {
            matches!(decl,BoogieDecl::Function{name, ret:BoogieSort::Fp32|BoogieSort::Fp64, ..}
          if matches!(name.as_str(),"real_to_fp32_RNE"|"real_to_fp64_RNE"))
        })
    {
        return None;
    }
    let (prefix, start) = query_prefix(plan, pruned, cache, opts, QueryMode::Incremental);
    // Honor the final setting after module and embedding overrides. Keep
    // solver 2 away from the known float-to-integer crash and wide numbers.
    if prefix
        .lines()
        .rev()
        .find(|line| line.starts_with("(set-option :smt.arith.solver "))
        != Some("(set-option :smt.arith.solver 2)")
    {
        return None;
    }
    let builder = Builder {
        next: 0,
        labels: Vec::new(),
        definitions: Vec::new(),
    };
    let mut query = builder.build(actions(plan)?, prefix);
    insert_theories(&mut query.script, start);
    if has_wide_numeral(&query.script) || query.script.contains("(to_int ") {
        return None;
    }
    Some(query)
}
