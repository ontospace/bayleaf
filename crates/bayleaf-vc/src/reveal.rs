//! Which definitions are visible in a verification condition, as Boogie's `RevealedAnalysis`.

use std::collections::{BTreeSet, HashMap};

use bayleaf_boogie::RevealCmd;

use crate::dsa::{DsaCmd, DsaResult};
use crate::focus::FocusPart;

/// The visible definitions: all except `exceptions`, or only `exceptions`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevealedState {
    hides_others: bool,
    exceptions: BTreeSet<String>,
}

impl RevealedState {
    const fn all(hides_others: bool) -> Self {
        Self {
            hides_others,
            exceptions: BTreeSet::new(),
        }
    }

    #[must_use]
    pub const fn all_revealed() -> Self {
        Self::all(false)
    }

    #[must_use]
    pub const fn all_hidden() -> Self {
        Self::all(true)
    }

    #[must_use]
    pub fn hides(&self, name: &str) -> bool {
        self.hides_others != self.exceptions.contains(name)
    }

    /// Whether every definition is visible.
    #[must_use]
    pub fn hides_nothing(&self) -> bool {
        !self.hides_others && self.exceptions.is_empty()
    }

    /// Names explicitly hidden when this state hides a finite set of definitions.
    #[must_use]
    pub fn hidden_names(&self) -> Option<&BTreeSet<String>> {
        (!self.hides_others).then_some(&self.exceptions)
    }

    /// The definitions that are visible in one of the two states.
    ///
    /// As in Boogie, a state that hides only some definitions wins over a state that shows only
    /// some, although the other state can show a definition that it hides.
    #[must_use]
    pub fn merge(&self, other: &Self) -> Self {
        match (self.hides_others, other.hides_others) {
            (false, true) => self.clone(),
            (true, false) => other.clone(),
            (false, false) => Self {
                hides_others: false,
                exceptions: (self.exceptions.intersection(&other.exceptions))
                    .cloned()
                    .collect(),
            },
            (true, true) => Self {
                hides_others: true,
                exceptions: self.exceptions.union(&other.exceptions).cloned().collect(),
            },
        }
    }

    fn set(&mut self, name: &str, hide: bool) {
        if hide == self.hides_others {
            self.exceptions.remove(name);
        } else {
            self.exceptions.insert(name.to_owned());
        }
    }
}

/// The branch that Boogie's analysis follows to its end before it comes to the other one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirstBranch {
    /// The branch of the condition: the order of a procedure that is not split.
    Then,
    /// The other branch: the order of a part of a split procedure.
    Else,
}

#[derive(Debug, Default)]
struct Node<'a> {
    cmd: Option<&'a RevealCmd>,
    assertion: Option<usize>,
    next: Vec<usize>,
    previous: Vec<usize>,
}

/// The commands of a procedure that matter here, as a graph.
#[derive(Debug, Default)]
struct Graph<'a> {
    nodes: Vec<Node<'a>>,
}

impl<'a> Graph<'a> {
    fn add(&mut self, previous: Option<usize>, node: Node<'a>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(node);
        if let Some(previous) = previous {
            self.connect(previous, id);
        }
        id
    }

    fn connect(&mut self, from: usize, to: usize) {
        self.nodes[from].next.push(to);
        self.nodes[to].previous.push(from);
    }

    /// Adds the commands of one block after `start`, and gives the last node.
    fn add_block(&mut self, start: usize, cmds: &'a [DsaCmd]) -> usize {
        // For each branch that is open: the node before it, and the end of its first part.
        let mut forks: Vec<(usize, Option<usize>)> = Vec::new();
        let mut current = Some(start);
        for cmd in cmds {
            let node = match cmd {
                DsaCmd::Assume(_) | DsaCmd::TrackedAssume(..) => continue,
                DsaCmd::Assert(meta, _) | DsaCmd::Holds(meta) => Node {
                    assertion: Some(meta.id),
                    ..Node::default()
                },
                DsaCmd::Goal(_, parts) => {
                    for part in parts {
                        if let DsaCmd::Assert(meta, _) | DsaCmd::Holds(meta) = part {
                            current = Some(self.add(
                                current,
                                Node {
                                    assertion: Some(meta.id),
                                    ..Node::default()
                                },
                            ));
                        }
                    }
                    continue;
                }
                DsaCmd::Reveal(RevealCmd::Fork) => {
                    let fork = self.add(current, Node::default());
                    forks.push((fork, None));
                    current = Some(self.add(Some(fork), Node::default()));
                    continue;
                }
                DsaCmd::Reveal(RevealCmd::Else) => {
                    if let Some((fork, first_end)) = forks.last_mut() {
                        *first_end = current;
                        let fork = *fork;
                        current = Some(self.add(Some(fork), Node::default()));
                    }
                    continue;
                }
                DsaCmd::Reveal(RevealCmd::Join) => {
                    if let Some((_, first_end)) = forks.pop() {
                        current = match (first_end, current) {
                            (Some(first), Some(second)) => {
                                let join = self.add(Some(first), Node::default());
                                self.connect(second, join);
                                Some(join)
                            }
                            (end, None) | (None, end) => end,
                        };
                    }
                    continue;
                }
                DsaCmd::Reveal(RevealCmd::Stop) => {
                    current = None;
                    continue;
                }
                DsaCmd::Reveal(reveal) => Node {
                    cmd: Some(reveal),
                    ..Node::default()
                },
            };
            current = Some(self.add(current, node));
        }
        current.unwrap_or_else(|| self.add(None, Node::default()))
    }

    /// The state after each node that is reachable.
    ///
    /// This follows Boogie's work list step by step: Boogie compares only the innermost scope of
    /// two states, so that the result depends on the order of the steps.
    fn run(&self, first: FirstBranch) -> Vec<Option<Vec<RevealedState>>> {
        let mut entries: Vec<Option<RevealedState>> = vec![None; self.nodes.len()];
        let mut exits: Vec<Option<Vec<RevealedState>>> = vec![None; self.nodes.len()];
        let mut work = vec![0];
        while let Some(id) = work.pop() {
            let node = &self.nodes[id];
            let mut scopes = (node.previous.iter())
                .filter_map(|&previous| exits[previous].clone())
                .reduce(|a, b| a.iter().zip(&b).map(|(x, y)| x.merge(y)).collect())
                .unwrap_or_else(|| vec![RevealedState::all_revealed()]);
            if entries[id].is_some() && entries[id].as_ref() == scopes.last() {
                continue;
            }
            entries[id] = scopes.last().cloned();
            if let Some(cmd) = node.cmd {
                update(cmd, &mut scopes);
            }
            if (exits[id].as_ref()).is_some_and(|old| old.last() == scopes.last()) {
                continue;
            }
            exits[id] = Some(scopes);
            match first {
                FirstBranch::Then => work.extend(node.next.iter().rev()),
                FirstBranch::Else => work.extend(&node.next),
            }
        }
        exits
    }
}

fn update(cmd: &RevealCmd, scopes: &mut Vec<RevealedState>) {
    if *cmd == RevealCmd::Pop {
        scopes.pop();
        return;
    }
    let Some(top) = scopes.last_mut() else {
        return;
    };
    match cmd {
        RevealCmd::Push => {
            let copy = top.clone();
            scopes.push(copy);
        }
        RevealCmd::HideAll => *top = RevealedState::all_hidden(),
        RevealCmd::RevealAll => *top = RevealedState::all_revealed(),
        RevealCmd::Hide(name) => top.set(name, true),
        RevealCmd::Reveal(name) => top.set(name, false),
        RevealCmd::Pop | RevealCmd::Fork | RevealCmd::Else | RevealCmd::Join | RevealCmd::Stop => {}
    }
}

/// The definitions that are visible at each assertion of `dsa` or of one part of it, by the id of
/// the assertion. `None` if no command changes what is visible.
#[must_use]
pub fn revealed_at_assertions(
    dsa: &DsaResult,
    part: Option<&FocusPart>,
    first: FirstBranch,
) -> Option<HashMap<usize, RevealedState>> {
    let is_reveal = |cmd: &DsaCmd| matches!(cmd, DsaCmd::Reveal(_));
    if !dsa.blocks.iter().any(|b| b.cmds.iter().any(is_reveal)) {
        return None;
    }
    let mut graph = Graph::default();
    // The nodes of the first blocks have the same index as the blocks.
    for _ in &dsa.blocks {
        graph.add(None, Node::default());
    }
    for block in &dsa.blocks {
        let end = graph.add_block(block.id, &block.cmds);
        for &next in &block.outgoing {
            if part.is_none_or(|p| p.blocks.contains(&block.id) && p.blocks.contains(&next)) {
                graph.connect(end, next);
            }
        }
    }
    let exits = graph.run(first);
    let revealed = graph.nodes.iter().zip(exits).filter_map(|(node, exit)| {
        let state = exit?.pop()?;
        Some((node.assertion?, state))
    });
    Some(revealed.collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn only(names: &[&str]) -> RevealedState {
        let mut state = RevealedState::all_hidden();
        for name in names {
            state.set(name, false);
        }
        state
    }

    fn all_but(names: &[&str]) -> RevealedState {
        let mut state = RevealedState::all_revealed();
        for name in names {
            state.set(name, true);
        }
        state
    }

    #[test]
    fn a_merge_shows_what_one_branch_shows() {
        assert_eq!(only(&["P"]).merge(&only(&["Q"])), only(&["P", "Q"]));
        assert_eq!(
            all_but(&["P", "Q"]).merge(&all_but(&["Q"])),
            all_but(&["Q"])
        );
        // Boogie ignores that the second branch shows `P`.
        assert!(all_but(&["P"]).merge(&only(&["P"])).hides("P"));
        assert!(only(&["P"]).merge(&all_but(&["P"])).hides("P"));
    }

    #[test]
    fn a_later_command_replaces_an_earlier_one() {
        let mut scopes = vec![RevealedState::all_revealed()];
        for cmd in [
            RevealCmd::Hide("P".to_owned()),
            RevealCmd::Push,
            RevealCmd::HideAll,
            RevealCmd::Reveal("P".to_owned()),
        ] {
            update(&cmd, &mut scopes);
        }
        assert_eq!(scopes, vec![all_but(&["P"]), only(&["P"])]);
        update(&RevealCmd::Pop, &mut scopes);
        update(&RevealCmd::Reveal("P".to_owned()), &mut scopes);
        assert!(scopes[0].hides_nothing());
    }
}
