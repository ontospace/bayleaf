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

#[must_use]
pub fn build_cfg(body: &[BoogieCmd]) -> Vec<BasicBlock> {
    let mut builder = CfgBuilder {
        blocks: vec![BasicBlock {
            id: 0,
            cmds: Vec::new(),
            term: Terminator::Exit,
        }],
        loop_breaks: Vec::new(),
    };
    let tail = builder.lower_seq(body, Some(0));
    if let Some(t) = tail {
        builder.blocks[t].term = Terminator::Exit;
    }
    builder.blocks
}

struct CfgBuilder {
    blocks: Vec<BasicBlock>,
    loop_breaks: Vec<(Option<String>, usize, bool)>,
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
            let bb = cur?;
            cur = self.lower_cmd(cmd, bb);
        }
        cur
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
                let break_bb = self.new_block();
                self.loop_breaks.push((label.clone(), break_bb, false));
                let tail = self.lower_seq(body, Some(cur));
                if let Some(t) = tail {
                    self.blocks[t].term = Terminator::Jump(break_bb);
                }
                let (_, _, broke) = self.loop_breaks.pop().unwrap_or((None, break_bb, false));
                if tail.is_some() || broke {
                    Some(break_bb)
                } else {
                    None
                }
            }
            BoogieCmd::Label(_, inner) => self.lower_cmd(inner, cur),
            BoogieCmd::Break(lbl) => {
                let target = self.loop_breaks.iter_mut().rev().find(|(l, _, _)| {
                    lbl.as_ref()
                        .is_none_or(|want| l.as_deref() == Some(want.as_str()))
                });
                if let Some((_, break_bb, broke)) = target {
                    *broke = true;
                    let bb = *break_bb;
                    self.blocks[cur].term = Terminator::Jump(bb);
                } else {
                    self.blocks[cur].term = Terminator::Exit;
                }
                None
            }
            BoogieCmd::Return | BoogieCmd::Continue(_) => {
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
        }
    }
}
