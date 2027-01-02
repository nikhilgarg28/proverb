//! Whether a body names a variable anywhere: in a term, as a place, or as
//! a permission it passes on (RFC 0050 U2). The checking pass writes the
//! proofs it finds into the body (`fill`), so a body read after it shows
//! every use, written or found. A binder of the same name inside a term
//! counts as a use: a warning is then left out, never given wrongly.

use super::{Arg, LArg, Listed, LogicalTy, Operand, Place, RVal, Stmt, Tm};
use proverb_store::terms::Store;

/// The test for a variable's name, and the store the body's terms are in.
#[derive(Clone, Copy)]
struct Is<'a> {
    st: &'a Store,
    p: &'a dyn Fn(&str) -> bool,
}

impl Is<'_> {
    fn var(self, x: &str) -> bool {
        (self.p)(x)
    }
    fn tm(self, t: &Tm) -> bool {
        t.any_var(self.st, self.p)
    }
    fn lt(self, a: &LogicalTy) -> bool {
        a.any_var(self.st, self.p)
    }
}

fn terms(ts: &[Tm], p: Is<'_>) -> bool {
    ts.iter().any(|t| p.tm(t))
}

impl Place {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            Place::Loc { x } | Place::Stat { x } => p.var(x),
            Place::Field { p: q, .. }
            | Place::Payload { p: q, .. }
            | Place::AnyPayload { p: q } => q.mentions(p),
            Place::ElemAt { p: q, index, proof } => q.mentions(p) || p.tm(index) || p.tm(proof),
            Place::Elem { p: q, index, proof } => q.mentions(p) || index.mentions(p) || p.tm(proof),
            Place::Fixed { p: q, proof, .. } => q.mentions(p) || p.tm(proof),
            Place::Range {
                p: q,
                lo,
                hi,
                proof,
            } => q.mentions(p) || lo.mentions(p) || hi.mentions(p) || p.tm(proof),
        }
    }
}

impl Operand {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            Operand::Copy { p: q } | Operand::Move { p: q } | Operand::StaticAddr { p: q } => {
                q.mentions(p)
            }
            Operand::Const { .. } | Operand::Param { .. } | Operand::OffsetOf { .. } => false,
            Operand::FnAddr { indices, .. } => terms(indices, p),
        }
    }
}

fn args(args: &[Arg], p: Is<'_>) -> bool {
    args.iter().any(|a| match a {
        Arg::Val { o } => o.mentions(p),
        Arg::Shr { p: q } | Arg::Mut { p: q } | Arg::Mem { p: q, .. } => q.mentions(p),
        Arg::MemAt { p: q, at, .. } => {
            q.mentions(p) || at.sum.registers().any(|o| o.mentions(p)) || p.tm(&at.proof)
        }
        Arg::Part { p: q, proof, .. } => q.mentions(p) || proof.iter().any(|t| p.tm(t)),
        Arg::Addr { sum } => sum.registers().any(|o| o.mentions(p)),
        Arg::Group { ps, proofs, .. } => {
            ps.iter().any(|q| q.mentions(p)) || proofs.iter().any(|ts| terms(ts, p))
        }
        Arg::Shrs { ps } | Arg::Muts { ps, .. } => ps.iter().any(|q| q.mentions(p)),
    })
}

fn largs(args: &[LArg], p: Is<'_>) -> bool {
    args.iter().any(|a| match a {
        LArg::Term { t } => p.tm(t),
    })
}

fn params(ps: &[(String, LogicalTy)], p: Is<'_>) -> bool {
    ps.iter().any(|(_, a)| p.lt(a))
}

fn listed(ls: &[Listed], p: Is<'_>) -> bool {
    ls.iter().filter_map(|l| l.value.as_ref()).any(|t| p.tm(t))
}

impl RVal {
    fn mentions(&self, p: Is<'_>) -> bool {
        match self {
            RVal::Term { value } => p.tm(value),
            RVal::Use { o } | RVal::Repeated { o, .. } => o.mentions(p),
            RVal::Call {
                f,
                args: a,
                largs: ls,
                apart,
                ..
            } => terms(&f.indices, p) || args(a, p) || largs(ls, p) || terms(apart, p),
            RVal::CallPtr { o, args: a } => o.mentions(p) || args(a, p),
            RVal::Transport { o, proofs, .. } => o.mentions(p) || terms(proofs, p),
            RVal::Struct {
                fields, logical, ..
            } => fields.iter().any(|(_, o)| o.mentions(p)) || logical.iter().any(|(_, t)| p.tm(t)),
            RVal::Variant {
                fields, logical, ..
            } => fields.iter().any(|o| o.mentions(p)) || terms(logical, p),
            RVal::Tuple { elems, logical, .. } => {
                elems.iter().any(|o| o.mentions(p)) || terms(logical, p)
            }
            RVal::Array { elems, .. } => elems.iter().any(|o| o.mentions(p)),
            RVal::Len { p: q } | RVal::AddrOf { p: q } => q.mentions(p),
            RVal::Addr { q } => p.var(q),
            RVal::Ptr { p: r, q, h, .. } => r.mentions(p) || p.tm(q) || p.tm(h),
            RVal::Replace { p: q, o } => q.mentions(p) || o.mentions(p),
            RVal::AnyMk { logical, o, .. } => terms(logical, p) || o.mentions(p),
        }
    }
}

impl Stmt {
    /// Whether the body names a variable `p` holds of anywhere.
    pub fn mentions(&self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        self.mentions_in(Is { st, p })
    }

    fn mentions_in(&self, p: Is<'_>) -> bool {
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
                    if p.lt(ty) || p.tm(value) {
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
                Stmt::Address { p: q, rest, .. } => {
                    if q.mentions(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Select {
                    p: q, proof, rest, ..
                } => {
                    if q.mentions(p) || p.tm(proof) {
                        return true;
                    }
                    rest
                }
                Stmt::SelectVal { o, proof, rest, .. } => {
                    if o.mentions(p) || p.tm(proof) {
                        return true;
                    }
                    rest
                }
                Stmt::Asm {
                    inputs, new, rest, ..
                } => {
                    if inputs.iter().chain(new).any(|x| p.var(x)) {
                        return true;
                    }
                    rest
                }
                Stmt::EndAsm { gone, rest } => {
                    if gone.iter().any(|x| p.var(x)) {
                        return true;
                    }
                    rest
                }
                Stmt::Bind { x, p: q, rest } => {
                    if p.var(x) || q.mentions(p) {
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
                Stmt::Enter {
                    f,
                    args: a,
                    binds,
                    rest,
                    ..
                } => {
                    if terms(&f.indices, p) || args(a, p) || binds.iter().any(|y| p.var(y)) {
                        return true;
                    }
                    rest
                }
                Stmt::Join {
                    listed: ls,
                    params: ps,
                    body,
                    rest,
                    ..
                } => {
                    if listed(ls, p) || params(ps, p) || body.mentions_in(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Labels { points, rest } => {
                    if points.iter().any(|(l, body)| {
                        l.gone.iter().any(|x| p.var(x))
                            || listed(&l.listed, p)
                            || params(&l.params, p)
                            || body.mentions_in(p)
                    }) {
                        return true;
                    }
                    rest
                }
                Stmt::Branch { r, taken, rest, .. } => {
                    if r.mentions(p) || taken.mentions_in(p) {
                        return true;
                    }
                    rest
                }
                Stmt::Goto { r, taken } => {
                    if r.mentions(p) {
                        return true;
                    }
                    taken
                }
                Stmt::Loop {
                    listed: ls,
                    params: ps,
                    exit_listed,
                    exit_params,
                    inits,
                    body,
                    rest,
                    ..
                } => {
                    if listed(ls, p)
                        || listed(exit_listed, p)
                        || params(ps, p)
                        || params(exit_params, p)
                        || largs(inits, p)
                        || body.mentions_in(p)
                    {
                        return true;
                    }
                    rest
                }
                Stmt::Case { o, arms, .. } => {
                    return o.mentions(p) || arms.iter().any(|(_, (_, a))| a.mentions_in(p));
                }
                Stmt::CasePlace { p: q, arms, .. } => {
                    return q.mentions(p) || arms.iter().any(|(_, a)| a.mentions_in(p));
                }
                Stmt::Jump { args, .. }
                | Stmt::Continue { args, .. }
                | Stmt::Break { args, .. } => return largs(args, p),
                Stmt::Ret { o, gives } => return o.mentions(p) || largs(gives, p),
                Stmt::RetPlaces { ps, gives } => {
                    return ps.iter().any(|q| q.mentions(p)) || largs(gives, p);
                }
                Stmt::OpenAny { p: q, body, .. } => return q.mentions(p) || body.mentions_in(p),
                Stmt::Absurd { t } => return p.tm(t),
                Stmt::Var { rest, .. } | Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => {
                    rest
                }
            };
        }
    }
}
