//! Writing what the checking pass filled in (`check::check_program_with`,
//! `elab.hole`) into a body: each `hole i` and `now i x` whose id has an
//! entry becomes its term. The fill pass resolves them at the logical
//! arguments and indices of calls, the proofs of element and range places
//! and of places apart, the arguments of jumps, loops and returns, `let`
//! and `absurd`; every term of a statement is written here, so a site the
//! pass resolves later needs no change.

use super::{Arg, LArg, LogicalTy, Operand, Place, RVal, Stmt, Tm};
use proverb_store::terms::Store;

/// What [`Stmt::map`] does to each term and to each parameter's logical
/// type of a body.
pub trait Map {
    fn tm(&mut self, t: Tm) -> Tm;
    fn lty(&mut self, a: &LogicalTy) -> LogicalTy;
}

/// Writing the fills `fs` in, in a store.
struct Fill<'a> {
    st: &'a mut Store,
    fs: &'a [(u32, Tm)],
}

impl Map for Fill<'_> {
    fn tm(&mut self, t: Tm) -> Tm {
        t.fill(self.st, self.fs)
    }
    fn lty(&mut self, a: &LogicalTy) -> LogicalTy {
        a.fill(self.st, self.fs)
    }
}

fn terms(ts: &mut [Tm], m: &mut dyn Map) {
    ts.iter_mut().for_each(|t| *t = m.tm(*t));
}

impl Place {
    fn map(&mut self, m: &mut dyn Map) {
        match self {
            Place::Loc { .. } | Place::Stat { .. } => {}
            Place::Field { p, .. } | Place::Payload { p, .. } | Place::AnyPayload { p } => p.map(m),
            Place::Elem { p, index, proof } => {
                p.map(m);
                index.map(m);
                *proof = m.tm(*proof);
            }
            Place::Range { p, lo, hi, proof } => {
                p.map(m);
                lo.map(m);
                hi.map(m);
                *proof = m.tm(*proof);
            }
        }
    }
}

impl Operand {
    fn map(&mut self, m: &mut dyn Map) {
        match self {
            Operand::Copy { p } | Operand::Move { p } => p.map(m),
            Operand::Const { .. } => {}
            Operand::FnAddr { indices, .. } => terms(indices, m),
        }
    }
}

fn args(args: &mut [Arg], m: &mut dyn Map) {
    for a in args {
        match a {
            Arg::Val { o } => o.map(m),
            Arg::Shr { p } | Arg::Mut { p } => p.map(m),
            Arg::Shrs { ps } | Arg::Muts { ps } => ps.iter_mut().for_each(|p| p.map(m)),
        }
    }
}

impl RVal {
    fn map(&mut self, m: &mut dyn Map) {
        match self {
            RVal::Use { o } | RVal::Repeated { o, .. } => o.map(m),
            RVal::Call {
                f,
                args: a,
                largs: ls,
                apart,
                ..
            } => {
                terms(&mut f.indices, m);
                args(a, m);
                largs(ls, m);
                terms(apart, m);
            }
            RVal::CallPtr { o, args: a } => {
                o.map(m);
                args(a, m);
            }
            RVal::Struct {
                fields, logical, ..
            } => {
                fields.iter_mut().for_each(|(_, o)| o.map(m));
                logical.iter_mut().for_each(|(_, t)| *t = m.tm(*t));
            }
            RVal::Variant {
                fields, logical, ..
            } => {
                fields.iter_mut().for_each(|o| o.map(m));
                terms(logical, m);
            }
            RVal::Tuple { elems } | RVal::Array { elems, .. } => {
                elems.iter_mut().for_each(|o| o.map(m))
            }
            RVal::Len { p } => p.map(m),
            RVal::AnyMk { logical, o, .. } => {
                terms(logical, m);
                o.map(m)
            }
        }
    }
}

fn largs(args: &mut [LArg], m: &mut dyn Map) {
    for a in args {
        if let LArg::Term { t } = a {
            *t = m.tm(*t);
        }
    }
}

impl Stmt {
    /// The body with the fills `fs` written in.
    pub fn fill(&mut self, st: &mut Store, fs: &[(u32, Tm)]) {
        self.map(&mut Fill { st, fs });
    }

    /// The body with each of its terms, and each logical type of its
    /// parameters, replaced as `m` says.
    pub fn map(&mut self, m: &mut dyn Map) {
        let mut s = self;
        loop {
            s = match s {
                Stmt::Assign { p, r, rest } => {
                    p.map(m);
                    r.map(m);
                    rest
                }
                Stmt::LetE {
                    ty, value, rest, ..
                } => {
                    *ty = m.lty(ty);
                    *value = m.tm(*value);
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
                    terms(&mut f.indices, m);
                    args(a, m);
                    largs(ls, m);
                    terms(apart, m);
                    rest
                }
                Stmt::Hold { p, apart, rest, .. } => {
                    p.map(m);
                    terms(apart, m);
                    rest
                }
                Stmt::Pack { p, proofs, rest } => {
                    p.map(m);
                    terms(proofs, m);
                    rest
                }
                Stmt::Select { p, proof, rest, .. } => {
                    p.map(m);
                    *proof = m.tm(*proof);
                    rest
                }
                Stmt::Take { p, rest, .. }
                | Stmt::Put { p, rest, .. }
                | Stmt::Unpack { p, rest }
                | Stmt::Destruct { p, rest }
                | Stmt::Clear { p, rest } => {
                    p.map(m);
                    rest
                }
                Stmt::Enter { f, rest, .. } => {
                    terms(&mut f.indices, m);
                    rest
                }
                Stmt::AnyHold { logical, rest, .. } => {
                    terms(logical, m);
                    rest
                }
                Stmt::OpenAny { p, body, .. } => {
                    p.map(m);
                    body
                }
                Stmt::Join {
                    params, body, rest, ..
                } => {
                    params_map(params, m);
                    body.map(m);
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
                    params_map(params, m);
                    params_map(exit_params, m);
                    largs(inits, m);
                    body.map(m);
                    rest
                }
                Stmt::Case { o, arms, .. } => {
                    o.map(m);
                    for (_, (_, a)) in arms {
                        a.map(m);
                    }
                    return;
                }
                Stmt::CasePlace { p, arms, .. } => {
                    p.map(m);
                    for (_, a) in arms {
                        a.map(m);
                    }
                    return;
                }
                Stmt::Jump { args, .. }
                | Stmt::Continue { args, .. }
                | Stmt::Break { args, .. } => {
                    largs(args, m);
                    return;
                }
                Stmt::Ret { o, gives } => {
                    o.map(m);
                    largs(gives, m);
                    return;
                }
                Stmt::RetPlaces { ps, gives } => {
                    ps.iter_mut().for_each(|p| p.map(m));
                    largs(gives, m);
                    return;
                }
                Stmt::Absurd { t } => {
                    *t = m.tm(*t);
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

fn params_map(ps: &mut [(String, LogicalTy)], m: &mut dyn Map) {
    for (_, a) in ps {
        *a = m.lty(a);
    }
}
