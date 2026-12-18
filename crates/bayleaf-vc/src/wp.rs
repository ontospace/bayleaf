use bayleaf_boogie::{AssertMeta, BoogieExpr, BoogieSort};

use crate::dsa::{DsaCmd, DsaResult};

#[derive(Debug, Clone)]
pub struct VcPlan {
    pub bool_defs: Vec<(String, BoogieExpr)>,
    pub dsa_vars: Vec<(String, BoogieSort)>,
    pub assertions: Vec<(AssertMeta, String)>,
    pub goal_formula: BoogieExpr,
    pub resource_limit: Option<u64>,
    pub time_limit: Option<u64>,
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn generate_vc_plans(dsa: &DsaResult, isolate_assertions: bool) -> Vec<VcPlan> {
    let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::new();
    let mut block_exit_reach: Vec<Option<String>> = vec![None; dsa.blocks.len()];
    let mut assertions: Vec<(AssertMeta, String)> = Vec::new();
    let mut step_counter = 0_usize;

    for &bb_id in &dsa.topo_order {
        let blk = &dsa.blocks[bb_id];
        let mut cur_reach = if bb_id == 0 {
            let r = format!("bb_in_{bb_id}");
            bool_defs.push((r.clone(), BoogieExpr::BoolLit(true)));
            r
        } else {
            let mut incoming_terms = Vec::new();
            for edge in &blk.incoming {
                let Some(pred_out) = &block_exit_reach[edge.pred] else {
                    continue;
                };
                let mut term = BoogieExpr::var(pred_out);
                if let Some(g) = &edge.guard {
                    term = BoogieExpr::and(term, g.clone());
                }
                for eq in &edge.phi_eqs {
                    term = BoogieExpr::and(term, eq.clone());
                }
                incoming_terms.push(term);
            }
            if incoming_terms.is_empty() {
                continue;
            }
            let combined = incoming_terms
                .into_iter()
                .reduce(BoogieExpr::or)
                .unwrap_or(BoogieExpr::BoolLit(false));
            let r = format!("bb_in_{bb_id}");
            bool_defs.push((r.clone(), combined));
            r
        };

        for cmd in &blk.cmds {
            match cmd {
                DsaCmd::Assume(e) => {
                    let next_r = format!("step_{step_counter}");
                    step_counter += 1;
                    bool_defs.push((
                        next_r.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), e.clone()),
                    ));
                    cur_reach = next_r;
                }
                DsaCmd::Assert(meta, e) => {
                    let fail_flag = format!("bayleaf_fail_{}", meta.id);
                    bool_defs.push((
                        fail_flag.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), BoogieExpr::not(e.clone())),
                    ));
                    assertions.push((meta.clone(), fail_flag));
                    let next_r = format!("step_{step_counter}");
                    step_counter += 1;
                    bool_defs.push((
                        next_r.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), e.clone()),
                    ));
                    cur_reach = next_r;
                }
            }
        }
        block_exit_reach[bb_id] = Some(cur_reach);
    }

    if assertions.is_empty() {
        return Vec::new();
    }

    if assertions.iter().any(|(m, _)| m.is_focus) {
        assertions.retain(|(m, _)| m.is_focus);
    }

    if isolate_assertions {
        assertions
            .into_iter()
            .map(|(meta, flag)| {
                let goal = BoogieExpr::var(&flag);
                VcPlan {
                    bool_defs: bool_defs.clone(),
                    dsa_vars: dsa.vars.clone(),
                    assertions: vec![(meta, flag)],
                    goal_formula: goal,
                    resource_limit: None,
                    time_limit: None,
                }
            })
            .collect()
    } else {
        let mut groups: Vec<Vec<(AssertMeta, String)>> = Vec::new();
        for item in assertions {
            if item.0.is_split_here && !groups.is_empty() {
                groups.push(vec![item]);
            } else if let Some(last) = groups.last_mut() {
                last.push(item);
            } else {
                groups.push(vec![item]);
            }
        }
        groups
            .into_iter()
            .map(|group| {
                let goal = group
                    .iter()
                    .map(|(_, flag)| BoogieExpr::var(flag))
                    .reduce(BoogieExpr::or)
                    .unwrap_or(BoogieExpr::BoolLit(false));
                VcPlan {
                    bool_defs: bool_defs.clone(),
                    dsa_vars: dsa.vars.clone(),
                    assertions: group,
                    goal_formula: goal,
                    resource_limit: None,
                    time_limit: None,
                }
            })
            .collect()
    }
}
