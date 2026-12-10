//! Writing what the checking pass filled in (`check::check_program_with`,
//! `elab.hole`) into a body: each `hole i` and `now i x` whose id has an
//! entry becomes its term. The fill pass resolves them at the logical
//! arguments and indices of calls, the proofs of element and range places
//! and of places apart, the arguments of jumps, loops and returns, `let`
//! and `absurd`; every term of a statement is written here, so a site the
//! pass resolves later needs no change.

use super::{Arg, LArg, LogicalTy, Operand, Place, RVal, Stmt, Tm};

fn terms(ts: &mut [Tm], fs: &[(u32, Tm)]) {
    ts.iter_mut().for_each(|t| *t = t.fill(fs));
}

impl Place {
    fn fill(&mut self, fs: &[(u32, Tm)]) {
        match self {
            Place::Loc { .. } | Place::Stat { .. } => {}
            Place::Field { p, .. } | Place::Payload { p, .. } | Place::AnyPayload { p } => {
                p.fill(fs)
            }
            Place::Elem { p, index, proof } => {
                p.fill(fs);
                index.fill(fs);
                *proof = proof.fill(fs);
            }
            Place::Range { p, lo, hi, proof } => {
                p.fill(fs);
                lo.fill(fs);
                hi.fill(fs);
                *proof = proof.fill(fs);
            }
        }
    }
}

impl Operand {
    fn fill(&mut self, fs: &[(u32, Tm)]) {
        match self {
            Operand::Copy { p } | Operand::Move { p } => p.fill(fs),
            Operand::Const { .. } => {}
            Operand::FnAddr { indices, .. } => terms(indices, fs),
        }
    }
}

fn args(args: &mut [Arg], fs: &[(u32, Tm)]) {
    for a in args {
        match a {
            Arg::Val { o } => o.fill(fs),
            Arg::Shr { p } | Arg::Mut { p } => p.fill(fs),
            Arg::Shrs { ps } | Arg::Muts { ps } => ps.iter_mut().for_each(|p| p.fill(fs)),
        }
    }
}

impl RVal {
    fn fill(&mut self, fs: &[(u32, Tm)]) {
        match self {
            RVal::Use { o } | RVal::Repeated { o, .. } => o.fill(fs),
            RVal::Call {
                f,
                args: a,
                largs: ls,
                apart,
                ..
            } => {
                terms(&mut f.indices, fs);
                args(a, fs);
                largs(ls, fs);
                terms(apart, fs);
            }
            RVal::CallPtr { o, args: a } => {
                o.fill(fs);
                args(a, fs);
            }
            RVal::Struct {
                fields, logical, ..
            } => {
                fields.iter_mut().for_each(|(_, o)| o.fill(fs));
                logical.iter_mut().for_each(|(_, t)| *t = t.fill(fs));
            }
            RVal::Variant {
                fields, logical, ..
            } => {
                fields.iter_mut().for_each(|o| o.fill(fs));
                terms(logical, fs);
            }
            RVal::Tuple { elems } | RVal::Array { elems, .. } => {
                elems.iter_mut().for_each(|o| o.fill(fs))
            }
            RVal::Len { p } => p.fill(fs),
            RVal::AnyMk { logical, o, .. } => {
                terms(logical, fs);
                o.fill(fs)
            }
        }
    }
}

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
                Stmt::Assign { p, r, rest } => {
                    p.fill(fs);
                    r.fill(fs);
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
                    f,
                    args: a,
                    largs: ls,
                    apart,
                    rest,
                    ..
                } => {
                    terms(&mut f.indices, fs);
                    args(a, fs);
                    largs(ls, fs);
                    terms(apart, fs);
                    rest
                }
                Stmt::Hold { p, apart, rest, .. } => {
                    p.fill(fs);
                    terms(apart, fs);
                    rest
                }
                Stmt::Pack { p, proofs, rest } => {
                    p.fill(fs);
                    terms(proofs, fs);
                    rest
                }
                Stmt::Select { p, proof, rest, .. } => {
                    p.fill(fs);
                    *proof = proof.fill(fs);
                    rest
                }
                Stmt::Take { p, rest, .. }
                | Stmt::Put { p, rest, .. }
                | Stmt::Unpack { p, rest }
                | Stmt::Destruct { p, rest }
                | Stmt::Clear { p, rest } => {
                    p.fill(fs);
                    rest
                }
                Stmt::Enter { f, rest, .. } => {
                    terms(&mut f.indices, fs);
                    rest
                }
                Stmt::AnyHold { logical, rest, .. } => {
                    terms(logical, fs);
                    rest
                }
                Stmt::OpenAny { p, body, .. } => {
                    p.fill(fs);
                    body
                }
                Stmt::Join {
                    params, body, rest, ..
                } => {
                    params_fill(params, fs);
                    body.fill(fs);
                    rest
                }
                Stmt::Loop {
                    params,
                    exit_params,
                    inits,
                    body,
                    rest,
                    ..
                } => {
                    params_fill(params, fs);
                    params_fill(exit_params, fs);
                    largs(inits, fs);
                    body.fill(fs);
                    rest
                }
                Stmt::Case { o, arms, .. } => {
                    o.fill(fs);
                    for (_, (_, a)) in arms {
                        a.fill(fs);
                    }
                    return;
                }
                Stmt::CasePlace { p, arms, .. } => {
                    p.fill(fs);
                    for (_, a) in arms {
                        a.fill(fs);
                    }
                    return;
                }
                Stmt::Jump { args, .. }
                | Stmt::Continue { args, .. }
                | Stmt::Break { args, .. } => {
                    largs(args, fs);
                    return;
                }
                Stmt::Ret { o, gives } => {
                    o.fill(fs);
                    largs(gives, fs);
                    return;
                }
                Stmt::RetPlaces { ps, gives } => {
                    ps.iter_mut().for_each(|p| p.fill(fs));
                    largs(gives, fs);
                    return;
                }
                Stmt::Absurd { t } => {
                    *t = t.fill(fs);
                    return;
                }
                Stmt::Abort { .. } => return,
                Stmt::Var { rest, .. } | Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => {
                    rest
                }
            };
        }
    }
}

fn params_fill(ps: &mut [(String, LogicalTy)], fs: &[(u32, Tm)]) {
    for (_, a) in ps {
        *a = a.fill(fs);
    }
}
