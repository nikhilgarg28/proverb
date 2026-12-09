//! Writing what the checker's fill pass found (`check::fill_program`,
//! `elab.hole`) into a body: each `hole i` and `now i x` whose id has an
//! entry becomes its term. The fill pass resolves them at the logical
//! arguments and indices of calls, the arguments of jumps, loops and
//! returns, `let` and `absurd`; those are the sites written here.

use super::{LArg, RVal, Stmt, Tm};

fn largs(args: &mut [LArg], fs: &[(u32, Tm)]) {
    for a in args {
        if let LArg::Term { t } = a {
            *t = t.fill(fs);
        }
    }
}

impl Stmt {
    /// The body with the fills `fs` written in.
    pub fn fill(&mut self, fs: &[(u32, Tm)]) {
        let mut s = self;
        loop {
            s = match s {
                Stmt::Assign { r, rest, .. } => {
                    if let RVal::Call { f, largs: ls, .. } = r {
                        f.indices.iter_mut().for_each(|t| *t = t.fill(fs));
                        largs(ls, fs);
                    }
                    rest
                }
                Stmt::LetE {
                    ty, value, rest, ..
                } => {
                    *ty = ty.fill(fs);
                    *value = value.fill(fs);
                    rest
                }
                Stmt::HoldCall {
                    f, largs: ls, rest, ..
                } => {
                    f.indices.iter_mut().for_each(|t| *t = t.fill(fs));
                    largs(ls, fs);
                    rest
                }
                Stmt::Join { body, rest, .. } => {
                    body.fill(fs);
                    rest
                }
                Stmt::Loop {
                    inits, body, rest, ..
                } => {
                    largs(inits, fs);
                    body.fill(fs);
                    rest
                }
                Stmt::Case { arms, .. } => {
                    for (_, (_, a)) in arms {
                        a.fill(fs);
                    }
                    return;
                }
                Stmt::CasePlace { arms, .. } => {
                    for (_, a) in arms {
                        a.fill(fs);
                    }
                    return;
                }
                Stmt::Jump { args, .. }
                | Stmt::Continue { args, .. }
                | Stmt::Break { args, .. }
                | Stmt::Ret { gives: args, .. }
                | Stmt::RetPlaces { gives: args, .. } => {
                    largs(args, fs);
                    return;
                }
                Stmt::Absurd { t } => {
                    *t = t.fill(fs);
                    return;
                }
                Stmt::Abort { .. } => return,
                Stmt::Var { rest, .. }
                | Stmt::Take { rest, .. }
                | Stmt::Put { rest, .. }
                | Stmt::Unpack { rest, .. }
                | Stmt::Destruct { rest, .. }
                | Stmt::Pack { rest, .. }
                | Stmt::Select { rest, .. }
                | Stmt::EndE { rest, .. }
                | Stmt::Clear { rest, .. }
                | Stmt::Hold { rest, .. }
                | Stmt::Release { rest, .. }
                | Stmt::Enter { rest, .. } => rest,
            };
        }
    }
}
