use bayleaf_boogie::{AssertMeta, BoogieCmd, BoogieExpr};

#[derive(Debug, Clone)]
pub enum FlatCmd {
    Assume(BoogieExpr),
    Assert(AssertMeta, BoogieExpr),
    Assign(Vec<(String, BoogieExpr)>),
    Havoc(Vec<String>),
}

#[derive(Debug, Clone)]
pub enum Terminator {
    Jump(usize),
    Branch {
        cond: Option<BoogieExpr>,
        then_bb: usize,
        else_bb: usize,
    },
    Exit,
}

#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub id: usize,
    pub cmds: Vec<FlatCmd>,
    pub term: Terminator,
}

struct ScopeTarget {
    label: Option<String>,
    break_bb: usize,
    continue_bb: Option<usize>,
    broke: bool,
    continued: bool,
}

#[must_use]
pub fn build_cfg(body: &[BoogieCmd]) -> Vec<BasicBlock> {
    let mut builder = CfgBuilder {
        blocks: vec![BasicBlock {
            id: 0,
            cmds: Vec::new(),
            term: Terminator::Exit,
        }],
        scopes: Vec::new(),
    };
    let tail = builder.lower_seq(body, Some(0));
    if let Some(t) = tail {
        builder.blocks[t].term = Terminator::Exit;
    }
    builder.blocks
}

struct CfgBuilder {
    blocks: Vec<BasicBlock>,
    scopes: Vec<ScopeTarget>,
}

impl CfgBuilder {
    fn new_block(&mut self) -> usize {
        let id = self.blocks.len();
        self.blocks.push(BasicBlock {
            id,
            cmds: Vec::new(),
            term: Terminator::Exit,
        });
        id
    }

    fn lower_seq(&mut self, cmds: &[BoogieCmd], mut cur: Option<usize>) -> Option<usize> {
        for cmd in cmds {
            if matches!(cmd, BoogieCmd::ContinueTarget) {
                cur = self.lower_continue_target(cur);
                continue;
            }
            let Some(bb) = cur else {
                // Keep scanning in case a nested/trailing ContinueTarget is reachable via `continue`.
                if Self::contains_continue_target(cmd) {
                    cur = self.lower_unreachable_until_continue_target(cmd);
                }
                continue;
            };
            cur = self.lower_cmd(cmd, bb);
        }
        cur
    }

    fn contains_continue_target(cmd: &BoogieCmd) -> bool {
        match cmd {
            BoogieCmd::ContinueTarget => true,
            BoogieCmd::Block(cs) => cs.iter().any(Self::contains_continue_target),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                then_cmds.iter().any(Self::contains_continue_target)
                    || else_cmds.iter().any(Self::contains_continue_target)
            }
            BoogieCmd::Label(_, inner) => Self::contains_continue_target(inner),
            _ => false,
        }
    }

    fn lower_unreachable_until_continue_target(&mut self, cmd: &BoogieCmd) -> Option<usize> {
        match cmd {
            BoogieCmd::ContinueTarget => self.lower_continue_target(None),
            BoogieCmd::Block(cs) => self.lower_seq(cs, None),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                let t = self.lower_seq(then_cmds, None);
                let e = self.lower_seq(else_cmds, None);
                self.join_branches(t, e)
            }
            BoogieCmd::Label(lbl, inner) => {
                let exit_bb = self.new_block();
                self.scopes.push(ScopeTarget {
                    label: Some(lbl.clone()),
                    break_bb: exit_bb,
                    continue_bb: None,
                    broke: false,
                    continued: false,
                });
                let tail = self.lower_unreachable_until_continue_target(inner);
                if let Some(t) = tail {
                    self.blocks[t].term = Terminator::Jump(exit_bb);
                }
                let broke = self.scopes.pop().is_some_and(|s| s.broke);
                (tail.is_some() || broke).then_some(exit_bb)
            }
            _ => None,
        }
    }

    fn lower_continue_target(&mut self, cur: Option<usize>) -> Option<usize> {
        let Some(entry) = self
            .scopes
            .iter_mut()
            .rev()
            .find(|s| s.continue_bb.is_some())
        else {
            return cur;
        };
        let Some(cont_bb) = entry.continue_bb else {
            return cur;
        };
        let was_continued = entry.continued;
        if let Some(bb) = cur {
            self.blocks[bb].term = Terminator::Jump(cont_bb);
            Some(cont_bb)
        } else if was_continued {
            Some(cont_bb)
        } else {
            None
        }
    }

    fn join_branches(&mut self, then_end: Option<usize>, else_end: Option<usize>) -> Option<usize> {
        match (then_end, else_end) {
            (None, None) => None,
            (Some(t), None) => Some(t),
            (None, Some(e)) => Some(e),
            (Some(t), Some(e)) => {
                let join = self.new_block();
                self.blocks[t].term = Terminator::Jump(join);
                self.blocks[e].term = Terminator::Jump(join);
                Some(join)
            }
        }
    }

    fn lower_loop_scope(
        &mut self,
        label: Option<&String>,
        body: &[BoogieCmd],
        cur: usize,
    ) -> Option<usize> {
        let break_bb = self.new_block();
        let continue_bb = self.new_block();
        self.scopes.push(ScopeTarget {
            label: label.cloned(),
            break_bb,
            continue_bb: Some(continue_bb),
            broke: false,
            continued: false,
        });
        let tail = self.lower_seq(body, Some(cur));
        if let Some(t) = tail {
            self.blocks[t].term = Terminator::Jump(break_bb);
        }
        let broke = self.scopes.pop().is_some_and(|s| s.broke);
        (tail.is_some() || broke).then_some(break_bb)
    }

    fn lower_label_scope(&mut self, lbl: &str, inner: &BoogieCmd, cur: usize) -> Option<usize> {
        let exit_bb = self.new_block();
        self.scopes.push(ScopeTarget {
            label: Some(lbl.to_owned()),
            break_bb: exit_bb,
            continue_bb: None,
            broke: false,
            continued: false,
        });
        let tail = self.lower_cmd(inner, cur);
        if let Some(t) = tail {
            self.blocks[t].term = Terminator::Jump(exit_bb);
        }
        let broke = self.scopes.pop().is_some_and(|s| s.broke);
        (tail.is_some() || broke).then_some(exit_bb)
    }

    fn lower_cmd(&mut self, cmd: &BoogieCmd, cur: usize) -> Option<usize> {
        match cmd {
            BoogieCmd::Assert(meta, e) => {
                self.blocks[cur]
                    .cmds
                    .push(FlatCmd::Assert(meta.clone(), e.clone()));
                Some(cur)
            }
            BoogieCmd::Assume(e) => {
                self.blocks[cur].cmds.push(FlatCmd::Assume(e.clone()));
                if matches!(e, BoogieExpr::BoolLit(false)) {
                    self.blocks[cur].term = Terminator::Exit;
                    None
                } else {
                    Some(cur)
                }
            }
            BoogieCmd::Assign(pairs) => {
                if !pairs.is_empty() {
                    self.blocks[cur].cmds.push(FlatCmd::Assign(pairs.clone()));
                }
                Some(cur)
            }
            BoogieCmd::Havoc(vars) => {
                if !vars.is_empty() {
                    self.blocks[cur].cmds.push(FlatCmd::Havoc(vars.clone()));
                }
                Some(cur)
            }
            BoogieCmd::Block(inner) => self.lower_seq(inner, Some(cur)),
            BoogieCmd::LoopScope { label, body } => {
                self.lower_loop_scope(label.as_ref(), body, cur)
            }
            BoogieCmd::Label(lbl, inner) => self.lower_label_scope(lbl, inner, cur),
            BoogieCmd::Break(lbl) => {
                let target = self.scopes.iter_mut().rev().find(|s| {
                    lbl.as_ref()
                        .is_none_or(|want| s.label.as_deref() == Some(want.as_str()))
                });
                if let Some(scope) = target {
                    scope.broke = true;
                    let bb = scope.break_bb;
                    self.blocks[cur].term = Terminator::Jump(bb);
                } else {
                    self.blocks[cur].term = Terminator::Exit;
                }
                None
            }
            BoogieCmd::Continue(lbl) => {
                let target = self.scopes.iter_mut().rev().find(|s| {
                    s.continue_bb.is_some()
                        && lbl
                            .as_ref()
                            .is_none_or(|want| s.label.as_deref() == Some(want.as_str()))
                });
                if let Some(scope) = target
                    && let Some(cont_bb) = scope.continue_bb
                {
                    scope.continued = true;
                    self.blocks[cur].term = Terminator::Jump(cont_bb);
                } else {
                    self.blocks[cur].term = Terminator::Exit;
                }
                None
            }
            BoogieCmd::ContinueTarget => self.lower_continue_target(Some(cur)),
            BoogieCmd::Return => {
                self.blocks[cur].term = Terminator::Exit;
                None
            }
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds,
            } => {
                let then_start = self.new_block();
                let else_start = self.new_block();
                self.blocks[cur].term = Terminator::Branch {
                    cond: cond.clone(),
                    then_bb: then_start,
                    else_bb: else_start,
                };
                let then_end = self.lower_seq(then_cmds, Some(then_start));
                let else_end = self.lower_seq(else_cmds, Some(else_start));
                self.join_branches(then_end, else_end)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use bayleaf_core::Span;

    use super::*;

    fn dummy_meta(id: usize) -> AssertMeta {
        AssertMeta {
            id,
            span: Span::dummy(),
            related: None,
            related_message: None,
            message: format!("a{id}"),
            kind: "assertion",
            is_split_here: false,
            is_focus: false,
        }
    }

    #[test]
    fn continue_reaches_continue_target_and_break_label_reaches_post_block() {
        let cmds = vec![
            BoogieCmd::LoopScope {
                label: None,
                body: vec![BoogieCmd::If {
                    cond: None,
                    then_cmds: vec![
                        BoogieCmd::Continue(None),
                        BoogieCmd::ContinueTarget,
                        BoogieCmd::Assert(dummy_meta(0), BoogieExpr::BoolLit(false)),
                        BoogieCmd::Assume(BoogieExpr::BoolLit(false)),
                    ],
                    else_cmds: Vec::new(),
                }],
            },
            BoogieCmd::Label(
                "L".to_owned(),
                Box::new(BoogieCmd::Block(vec![BoogieCmd::Break(Some(
                    "L".to_owned(),
                ))])),
            ),
            BoogieCmd::Assert(dummy_meta(1), BoogieExpr::BoolLit(false)),
        ];
        let cfg = build_cfg(&cmds);
        assert!(cfg.iter().any(|bb| {
            bb.cmds
                .iter()
                .any(|c| matches!(c, FlatCmd::Assert(m, _) if m.id == 0))
        }));
        assert!(cfg.iter().any(|bb| {
            bb.cmds
                .iter()
                .any(|c| matches!(c, FlatCmd::Assert(m, _) if m.id == 1))
        }));
    }
}
