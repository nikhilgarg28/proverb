//! Whether a body names a variable anywhere: in a term, as a place, or as
//! a permission it passes on (RFC 0050 U2). The checking pass writes the
//! proofs it finds into the body (`fill`), so a body read after it shows
//! every use, written or found. A binder of the same name inside a term
//! counts as a use: a warning is then left out, never given wrongly.

use super::{Arg, LArg, LogicalTy, Operand, Place, RVal, Stmt, Tm};

type Is<'a> = &'a dyn Fn(&str) -> bool;

fn terms(ts: &[Tm], p: Is<'_>) -> bool {
    ts.iter().any(|t| t.any_var(p))
}

impl Place {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            Place::Loc { x } | Place::Stat { x } => p(x),
            Place::Field { p: q, .. }
            | Place::Payload { p: q, .. }
            | Place::AnyPayload { p: q } => q.mentions(p),
            Place::Elem { p: q, index, proof } => {
                q.mentions(p) || index.mentions(p) || proof.any_var(p)
            }
            Place::Range {
                p: q,
                lo,
                hi,
                proof,
            } => q.mentions(p) || lo.mentions(p) || hi.mentions(p) || proof.any_var(p),
        }
    }
}

impl Operand {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            Operand::Copy { p: q } | Operand::Move { p: q } => q.mentions(p),
            Operand::Const { .. } => false,
            Operand::FnAddr { indices, .. } => terms(indices, p),
        }
    }
}

fn args(args: &[Arg], p: Is<'_>) -> bool {
    args.iter().any(|a| match a {
        Arg::Val { o } => o.mentions(p),
        Arg::Shr { p: q } | Arg::Mut { p: q } => q.mentions(p),
        Arg::Shrs { ps } | Arg::Muts { ps } => ps.iter().any(|q| q.mentions(p)),
    })
}

fn largs(args: &[LArg], p: Is<'_>) -> bool {
    args.iter().any(|a| match a {
        LArg::Term { t } => t.any_var(p),
        LArg::Perm { k, .. } => p(k),
        LArg::Place { p: q, .. } => q.mentions(p),
    })
}

fn params(ps: &[(String, LogicalTy)], p: Is<'_>) -> bool {
    ps.iter().any(|(_, a)| a.any_var(p))
}

impl RVal {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            RVal::Use { o } | RVal::Repeated { o, .. } => o.mentions(p),
            RVal::Call {
                f,
                args: a,
                largs: ls,
                apart,
                ..
            } => terms(&f.indices, p) || args(a, p) || largs(ls, p) || terms(apart, p),
            RVal::CallPtr { o, args: a } => o.mentions(p) || args(a, p),
            RVal::Struct {
                fields, logical, ..
            } => {
                fields.iter().any(|(_, o)| o.mentions(p))
                    || logical.iter().any(|(_, t)| t.any_var(p))
            }
            RVal::Variant {
                fields, logical, ..
            } => fields.iter().any(|o| o.mentions(p)) || terms(logical, p),
            RVal::Tuple { elems } | RVal::Array { elems, .. } => {
                elems.iter().any(|o| o.mentions(p))
            }
            RVal::Len { p: q } => q.mentions(p),
            RVal::AnyMk { logical, o, .. } => terms(logical, p) || o.mentions(p),
        }
    }
}

impl Stmt {
    /// Whether the body names a variable `p` holds of anywhere.
    pub fn mentions(&self, p: Is<'_>) -> bool {
        let mut s = self;
        loop {
            s = match s {
                Stmt::Assign { p: q, r, rest } => {
                    if q.mentions(p) || r.mentions(p) {
                        return true;
                    }
                    rest
                }
                Stmt::LetE {
                    ty, value, rest, ..
                } => {
                    if ty.any_var(p) || value.any_var(p) {
                        return true;
                    }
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
                    if terms(&f.indices, p) || args(a, p) || largs(ls, p) || terms(apart, p) {
                        return true;
                    }
                    rest
                }
                Stmt::Hold {
                    p: q, apart, rest, ..
                } => {
                    if q.mentions(p) || terms(apart, p) {
                        return true;
                    }
                    rest
                }
                Stmt::Pack { p: q, proofs, rest } => {
                    if q.mentions(p) || terms(proofs, p) {
                        return true;
                    }
                    rest
                }
                Stmt::Select {
                    p: q, proof, rest, ..
                } => {
                    if q.mentions(p) || proof.any_var(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Take { k, p: q, rest } | Stmt::Put { p: q, k, rest } => {
                    if p(k) || q.mentions(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Unpack { p: q, rest }
                | Stmt::Destruct { p: q, rest }
                | Stmt::Clear { p: q, rest } => {
                    if q.mentions(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Enter { f, key, rest, .. } => {
                    if terms(&f.indices, p) || p(key) {
                        return true;
                    }
                    rest
                }
                Stmt::OpenAny { p: q, body, .. } => {
                    if q.mentions(p) {
                        return true;
                    }
                    body
                }
                Stmt::AnyHold {
                    logical, k, rest, ..
                } => {
                    if p(k) || terms(logical, p) {
                        return true;
                    }
                    rest
                }
                Stmt::Join {
                    params: ps,
                    body,
                    rest,
                    ..
                } => {
                    if params(ps, p) || body.mentions(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Loop {
                    params: ps,
                    exit_params,
                    inits,
                    body,
                    rest,
                    ..
                } => {
                    if params(ps, p)
                        || params(exit_params, p)
                        || largs(inits, p)
                        || body.mentions(p)
                    {
                        return true;
                    }
                    rest
                }
                Stmt::Case { o, arms, .. } => {
                    return o.mentions(p) || arms.iter().any(|(_, (_, a))| a.mentions(p));
                }
                Stmt::CasePlace { p: q, arms, .. } => {
                    return q.mentions(p) || arms.iter().any(|(_, a)| a.mentions(p));
                }
                Stmt::Jump { args, .. }
                | Stmt::Continue { args, .. }
                | Stmt::Break { args, .. } => return largs(args, p),
                Stmt::Ret { o, gives } => return o.mentions(p) || largs(gives, p),
                Stmt::RetPlaces { ps, gives } => {
                    return ps.iter().any(|q| q.mentions(p)) || largs(gives, p);
                }
                Stmt::Absurd { t } => return t.any_var(p),
                Stmt::Abort { k } => return p(k),
                Stmt::Var { rest, .. } | Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => {
                    rest
                }
            };
        }
    }
}
