//! The parts of a procedure with `{:focus}` assertions, as Boogie's `FocusAttributeHandler`.

use std::collections::HashSet;

use crate::dsa::{DsaBlock, DsaCmd, DsaResult};

/// The paths of one part of a procedure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FocusPart {
    /// The blocks of the paths.
    pub blocks: HashSet<usize>,
    /// The blocks in which an assertion is an assumption: another part has its proof.
    pub assumed: HashSet<usize>,
}

/// Splits a procedure with `{:focus}` assertions into parts, or returns `None` if none has it.
///
/// For each block with a `{:focus}` assertion, one part has the paths through the block, with only
/// the assertions from there on, and another part has the paths that can go past it.
#[must_use]
pub fn focus_parts(dsa: &DsaResult) -> Option<Vec<FocusPart>> {
    let has_focus = |id: &&usize| {
        let is_focus = |cmd: &DsaCmd| match cmd {
            DsaCmd::Assert(meta, _) => meta.is_focus,
            DsaCmd::Goal(_, parts) => parts
                .iter()
                .any(|p| matches!(p, DsaCmd::Assert(meta, _) if meta.is_focus)),
            _ => false,
        };
        dsa.blocks[**id].cmds.iter().any(is_focus)
    };
    let focused: Vec<usize> = dsa.topo_order.iter().filter(has_focus).copied().collect();
    if focused.is_empty() {
        return None;
    }
    let all = FocusPart {
        blocks: dsa.topo_order.iter().copied().collect(),
        assumed: HashSet::new(),
    };
    let mut parts = vec![all];
    for block in focused {
        let mut next = Vec::with_capacity(2 * parts.len());
        for part in parts {
            if !part.blocks.contains(&block) || part.assumed.contains(&block) {
                next.push(part);
                continue;
            }
            let dominated = dominated_by(dsa, block, &part.blocks);
            let ancestors = reachable(block, |id| {
                dsa.blocks[id].incoming.iter().map(|e| e.pred).collect()
            });
            let descendants = reachable(block, |id| dsa.blocks[id].outgoing.clone());
            next.push(FocusPart {
                blocks: part.blocks.difference(&dominated).copied().collect(),
                assumed: part.assumed.clone(),
            });
            let on_path = |id: &&usize| ancestors.contains(*id) || descendants.contains(*id);
            next.push(FocusPart {
                blocks: part.blocks.iter().filter(on_path).copied().collect(),
                assumed: (part.assumed.union(&ancestors).copied())
                    .filter(|&id| id != block)
                    .collect(),
            });
        }
        parts = next;
    }
    Some(parts)
}

/// The first blocks of a part up to its first branch. Boogie makes one block of them.
#[must_use]
pub fn first_blocks(dsa: &DsaResult, part: &FocusPart) -> HashSet<usize> {
    let mut first = HashSet::new();
    let mut current = dsa.topo_order.first().copied();
    while let Some(id) = current.filter(|&id| first.insert(id)) {
        let mut next = (dsa.blocks[id].outgoing.iter()).filter(|next| part.blocks.contains(next));
        current = match (next.next(), next.next()) {
            (Some(&next), None) => Some(next),
            _ => None,
        };
        current = current.filter(|&next| {
            let before = dsa.blocks[next].incoming.iter();
            before
                .filter(|edge| part.blocks.contains(&edge.pred))
                .count()
                == 1
        });
    }
    first
}

fn reachable(start: usize, next: impl Fn(usize) -> Vec<usize>) -> HashSet<usize> {
    let mut seen = HashSet::from([start]);
    let mut work = vec![start];
    while let Some(id) = work.pop() {
        work.extend(next(id).into_iter().filter(|&id| seen.insert(id)));
    }
    seen
}

/// The blocks of `blocks` that only a path through `block` reaches.
fn dominated_by(dsa: &DsaResult, block: usize, blocks: &HashSet<usize>) -> HashSet<usize> {
    let mut dominated = HashSet::from([block]);
    for id in dsa.topo_order.iter().filter(|id| blocks.contains(id)) {
        let DsaBlock { incoming, .. } = &dsa.blocks[*id];
        let mut before = (incoming.iter())
            .map(|edge| edge.pred)
            .filter(|pred| blocks.contains(pred))
            .peekable();
        if before.peek().is_some() && before.all(|pred| dominated.contains(&pred)) {
            dominated.insert(*id);
        }
    }
    dominated
}
