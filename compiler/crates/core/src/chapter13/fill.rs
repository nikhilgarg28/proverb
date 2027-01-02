//! Writing what the checking pass filled in (`check::check_program_with`,
//! `elab.hole`) into a body: each `hole i` and `now i x` whose id has an
//! entry becomes its term. The fill pass resolves them at the logical
//! arguments and indices of calls, the proofs of element and range places
//! and of places apart, the arguments of jumps, loops and returns, `let`
//! and `absurd`; every term of a statement is written here, so a site the
//! pass resolves later needs no change.

use super::snaps::SnapDecl;
use super::terms::{Terms, View, fill_by};
use super::{
    AddrSum, Arg, Callee, Ev, LArg, Listed, LogicalTy, Operand, Place, RVal, Stmt, Target, Tm, Ty,
};
use crate::layered::LayeredVec;
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

/// What [`Stmt::map`] does to each term and to each parameter's logical
/// type of a body.
pub trait Map {
    fn tm(&mut self, t: Tm) -> Tm;
    fn lty(&mut self, a: &LogicalTy) -> LogicalTy;
    /// Each runtime type of a body: left as it is unless a map says.
    fn ty(&mut self, _: &mut Ty) {}
    /// Each piece of evidence of a body, whose types are left as a body's
    /// are and whose indices are terms.
    fn ev(&mut self, e: &mut Ev) {
        match e {
            Ev::Impl {
                types,
                indices,
                reqs,
                ..
            } => {
                types.iter_mut().for_each(|t| self.ty(t));
                indices.iter_mut().for_each(|t| *t = self.tm(*t));
                reqs.iter_mut().for_each(|e| self.ev(e));
            }
            Ev::Bound { recv, .. } => self.ty(recv),
        }
    }
}

/// Writing the fills `fs` in, in a store.
pub(super) struct Fill<'a> {
    pub st: &'a mut Store,
    pub snaps: &'a LayeredVec<SnapDecl>,
    /// The first of each, by its number.
    of: FxMap<u32, Tm>,
}

impl<'a> Fill<'a> {
    pub fn new(st: &'a mut Store, snaps: &'a LayeredVec<SnapDecl>, fs: &[(u32, Tm)]) -> Self {
        let mut of = FxMap::default();
        for (i, t) in fs {
            of.entry(*i).or_insert(*t);
        }
        Fill { st, snaps, of }
    }

    fn term(&mut self, t: Tm) -> Tm {
        if self.of.is_empty() {
            return t;
        }
        fill_by(self.st, t, self.snaps, &|i| self.of.get(&i).copied())
    }
}

impl super::ids::Ids for Fill<'_> {
    fn tm(&mut self, t: Tm) -> Tm {
        self.term(t)
    }
    fn shape(&mut self, s: super::Shape) -> super::Shape {
        s
    }
}

impl Map for Fill<'_> {
    fn tm(&mut self, t: Tm) -> Tm {
        self.term(t)
    }
    fn lty(&mut self, a: &LogicalTy) -> LogicalTy {
        a.fill_by(self.st, self.snaps, &|i| self.of.get(&i).copied())
    }
}

fn terms(ts: &mut [Tm], m: &mut dyn Map) {
    ts.iter_mut().for_each(|t| *t = m.tm(*t));
}

fn types(ts: &mut [Ty], m: &mut dyn Map) {
    ts.iter_mut().for_each(|t| m.ty(t));
}

fn evs(es: &mut [Ev], m: &mut dyn Map) {
    es.iter_mut().for_each(|e| m.ev(e));
}

impl Target {
    fn map(&mut self, m: &mut dyn Map) {
        if let Callee::Member { args, indices, .. } = &mut self.callee {
            types(args, m);
            terms(indices, m);
        }
        types(&mut self.types, m);
        terms(&mut self.indices, m);
        evs(&mut self.evidence, m);
    }
}

impl Place {
    fn map(&mut self, m: &mut dyn Map) {
        match self {
            Place::Loc { .. } | Place::Stat { .. } => {}
            Place::Field { p, .. } | Place::Payload { p, .. } | Place::AnyPayload { p } => p.map(m),
            Place::ElemAt { p, index, proof } => {
                p.map(m);
                *index = m.tm(*index);
                *proof = m.tm(*proof);
            }
            Place::Elem { p, index, proof } => {
                p.map(m);
                index.map(m);
                *proof = m.tm(*proof);
            }
            Place::Fixed { p, proof, .. } => {
                p.map(m);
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
            Operand::Copy { p } | Operand::Move { p } | Operand::StaticAddr { p } => p.map(m),
            Operand::Const { .. } | Operand::Param { .. } => {}
            Operand::OffsetOf { record, .. } => m.ty(record),
            Operand::FnAddr {
                g: _,
                types: ts,
                indices,
                evidence,
            } => {
                types(ts, m);
                terms(indices, m);
                evs(evidence, m)
            }
        }
    }
}

impl AddrSum {
    fn map(&mut self, m: &mut dyn Map) {
        self.base.map(m);
        self.index.iter_mut().for_each(|(o, _)| o.map(m));
    }
}

fn args(args: &mut [Arg], m: &mut dyn Map) {
    for a in args {
        match a {
            Arg::Val { o } => o.map(m),
            Arg::Shr { p } | Arg::Mut { p } | Arg::Mem { p, .. } => p.map(m),
            Arg::MemAt { p, at, .. } => {
                p.map(m);
                at.sum.map(m);
                at.proof = m.tm(at.proof);
            }
            Arg::Part { ty, p, proof } => {
                types(std::slice::from_mut(ty), m);
                p.map(m);
                proof.iter_mut().for_each(|t| *t = m.tm(*t));
            }
            Arg::Addr { sum } => sum.map(m),
            Arg::Group { ps, proofs, .. } => {
                ps.iter_mut().for_each(|p| p.map(m));
                proofs.iter_mut().for_each(|ts| terms(ts, m));
            }
            Arg::Shrs { ps } | Arg::Muts { ps, .. } => ps.iter_mut().for_each(|p| p.map(m)),
        }
    }
}

impl RVal {
    fn map(&mut self, m: &mut dyn Map) {
        match self {
            RVal::Term { value } => *value = m.tm(*value),
            RVal::Use { o } | RVal::Repeated { o, .. } => o.map(m),
            RVal::Call {
                f,
                args: a,
                largs: ls,
                apart,
                ..
            } => {
                f.map(m);
                args(a, m);
                largs(ls, m);
                terms(apart, m);
            }
            RVal::CallPtr { o, args: a } => {
                o.map(m);
                args(a, m);
            }
            RVal::Transport { o, ty, proofs } => {
                o.map(m);
                m.ty(ty);
                terms(proofs, m);
            }
            RVal::Struct {
                ty,
                fields,
                logical,
            } => {
                m.ty(ty);
                fields.iter_mut().for_each(|(_, o)| o.map(m));
                logical.iter_mut().for_each(|(_, t)| *t = m.tm(*t));
            }
            RVal::Variant {
                ty,
                fields,
                logical,
                ..
            } => {
                m.ty(ty);
                fields.iter_mut().for_each(|o| o.map(m));
                terms(logical, m);
            }
            RVal::Tuple { elems, ty, logical } => {
                elems.iter_mut().for_each(|o| o.map(m));
                if let Some(t) = ty {
                    m.ty(t);
                }
                terms(logical, m);
            }
            RVal::Array { elem, elems } => {
                m.ty(elem);
                elems.iter_mut().for_each(|o| o.map(m))
            }
            RVal::Len { p } | RVal::AddrOf { p } => p.map(m),
            RVal::Addr { .. } => {}
            RVal::Ptr { ty, p, q, h } => {
                m.ty(ty);
                p.map(m);
                *q = m.tm(*q);
                *h = m.tm(*h);
            }
            RVal::Replace { p, o } => {
                p.map(m);
                o.map(m)
            }
            RVal::AnyMk {
                ty,
                witnesses,
                logical,
                evidence,
                o,
            } => {
                m.ty(ty);
                types(witnesses, m);
                terms(logical, m);
                evs(evidence, m);
                o.map(m)
            }
        }
    }
}

fn largs(args: &mut [LArg], m: &mut dyn Map) {
    for a in args {
        let LArg::Term { t } = a;
        *t = m.tm(*t);
    }
}

impl Stmt {
    /// The body with the fills `fs` written in.
    pub fn fill(&mut self, st: &mut Store, snaps: &LayeredVec<SnapDecl>, fs: &[(u32, Tm)]) {
        self.map(&mut Fill::new(st, snaps, fs));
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
                    f.map(m);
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
                Stmt::SelectVal { o, proof, rest, .. } => {
                    o.map(m);
                    *proof = m.tm(*proof);
                    rest
                }
                Stmt::Asm { rest, .. } | Stmt::EndAsm { rest, .. } => rest,
                Stmt::Address { p, rest, .. }
                | Stmt::Unpack { p, rest }
                | Stmt::Destruct { p, rest }
                | Stmt::Clear { p, rest }
                | Stmt::Bind { p, rest, .. } => {
                    p.map(m);
                    rest
                }
                Stmt::Enter {
                    f, args: a, rest, ..
                } => {
                    f.map(m);
                    args(a, m);
                    rest
                }
                Stmt::OpenAny { p, ty, body, .. } => {
                    p.map(m);
                    m.ty(ty);
                    body
                }
                Stmt::Join {
                    listed,
                    params,
                    body,
                    rest,
                    ..
                } => {
                    listed_map(listed, m);
                    params_map(params, m);
                    body.map(m);
                    rest
                }
                Stmt::Labels { points, rest } => {
                    for (l, body) in points {
                        listed_map(&mut l.listed, m);
                        params_map(&mut l.params, m);
                        body.map(m);
                    }
                    rest
                }
                Stmt::Branch { r, taken, rest, .. } => {
                    r.map(m);
                    taken.map(m);
                    rest
                }
                Stmt::Goto { r, taken } => {
                    r.map(m);
                    taken
                }
                Stmt::Loop {
                    listed,
                    params,
                    exit_listed,
                    exit_params,
                    inits,
                    body,
                    rest,
                    ..
                } => {
                    listed_map(listed, m);
                    listed_map(exit_listed, m);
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
                Stmt::Var { ty, rest, .. } => {
                    m.ty(ty);
                    rest
                }
                Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => rest,
            };
        }
    }
}

fn params_map(ps: &mut [(String, LogicalTy)], m: &mut dyn Map) {
    for (_, a) in ps {
        *a = m.lty(a);
    }
}

fn listed_map(ls: &mut [Listed], m: &mut dyn Map) {
    for t in ls.iter_mut().filter_map(|l| l.value.as_mut()) {
        *t = m.tm(*t);
    }
}

/// The name of the `n`th parameter found for the placeholder `x`
/// (`elab.join.common`).
pub fn found_name(x: &str, n: usize) -> String {
    format!("{x}.{n}")
}

/// Which of the parameters found for the placeholder `x` is named `y`.
pub fn found_index(x: &str, y: &str) -> Option<usize> {
    y.strip_prefix(x)?.strip_prefix('.')?.parse().ok()
}

/// The `n`th parameter found for the placeholder `x`, of type `t`: a value
/// where `t` is a shape's type, and otherwise a fact.
pub fn found_param(st: &Store, x: &str, n: usize, t: Tm) -> (String, LogicalTy) {
    let a = match st.tm_view(t) {
        View::ShapeTy { s } => LogicalTy::Snap { s },
        _ => LogicalTy::Ty { r#type: t },
    };
    (found_name(x, n), a)
}

impl Stmt {
    /// The statements written directly in this one: its continuation, a
    /// join point's or loop's body, and the arms of a `case`.
    fn parts_mut(&mut self) -> Vec<&mut Stmt> {
        match self {
            Stmt::Var { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::LetE { rest, .. }
            | Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::Select { rest, .. }
            | Stmt::Address { rest, .. }
            | Stmt::SelectVal { rest, .. }
            | Stmt::Asm { rest, .. }
            | Stmt::EndAsm { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Bind { rest, .. }
            | Stmt::Hold { rest, .. }
            | Stmt::HoldCall { rest, .. }
            | Stmt::Release { rest, .. }
            | Stmt::Enter { rest, .. } => vec![&mut **rest],
            Stmt::OpenAny { body, .. } => vec![&mut **body],
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                vec![&mut **body, &mut **rest]
            }
            Stmt::Labels { points, rest } => {
                let bodies = points.iter_mut().map(|(_, body)| body);
                bodies.chain([&mut **rest]).collect()
            }
            Stmt::Branch { taken, rest, .. } => vec![&mut **taken, &mut **rest],
            Stmt::Goto { taken, .. } => vec![&mut **taken],
            Stmt::Case { arms, .. } => arms.iter_mut().map(|(_, (_, a))| a).collect(),
            Stmt::CasePlace { arms, .. } => arms.iter_mut().map(|(_, a)| a).collect(),
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => vec![],
        }
    }

    /// Each statement of the body, this one first (`f` sees a statement
    /// before the statements in it).
    pub fn each_mut(&mut self, f: &mut dyn FnMut(&mut Stmt)) {
        let mut todo = vec![self];
        while let Some(s) = todo.pop() {
            f(s);
            todo.extend(s.parts_mut());
        }
    }

    /// What filling found that arrivals share, written in
    /// (`elab.join.common`): a join point's or loop exit's parameter whose
    /// type is a spliced hole becomes one parameter for each fact, `x.n`,
    /// a jump's argument that is one becomes the proofs, and the join
    /// point's listed variables are defined as the values found for it,
    /// by the parameter's hole.
    pub fn splice(&mut self, st: &Store, sp: &[(u32, Vec<Tm>)], defs: &[(u32, Vec<(String, Tm)>)]) {
        if sp.is_empty() && defs.is_empty() {
            return;
        }
        let spliced = |t: Tm| match st.tm_view(t) {
            View::Hole { id } => sp.iter().find(|e| e.0 == id).map(|e| &e.1),
            _ => None,
        };
        let params = |ps: &mut Vec<(String, LogicalTy)>| {
            *ps = std::mem::take(ps)
                .into_iter()
                .flat_map(|(x, a)| match &a {
                    LogicalTy::Ty { r#type } if let Some(facts) = spliced(*r#type) => facts
                        .iter()
                        .enumerate()
                        .map(|(n, p)| found_param(st, &x, n, *p))
                        .collect(),
                    _ => vec![(x, a)],
                })
                .collect();
        };
        let args = |args: &mut Vec<LArg>| {
            *args = std::mem::take(args)
                .into_iter()
                .flat_map(|a| match &a {
                    LArg::Term { t } if let Some(proofs) = spliced(*t) => {
                        proofs.iter().map(|t| LArg::Term { t: *t }).collect()
                    }
                    _ => vec![a],
                })
                .collect();
        };
        let define = |ls: &mut Vec<Listed>, ps: &[(String, LogicalTy)]| {
            let found = ps.iter().find_map(|(_, a)| match a {
                LogicalTy::Ty { r#type } => match st.tm_view(*r#type) {
                    View::Hole { id } => defs.iter().find(|e| e.0 == id),
                    _ => None,
                },
                _ => None,
            });
            for (v, t) in found.map(|e| &e.1[..]).unwrap_or(&[]) {
                if let Some(l) = ls.iter_mut().find(|l| l.var == *v) {
                    l.value = Some(*t);
                }
            }
        };
        self.each_mut(&mut |s| match s {
            Stmt::Join {
                listed, params: ps, ..
            } => {
                define(listed, ps);
                params(ps)
            }
            Stmt::Loop {
                exit_listed,
                exit_params,
                ..
            } => {
                define(exit_listed, exit_params);
                params(exit_params)
            }
            Stmt::Jump { args: a, .. } | Stmt::Break { args: a, .. } => args(a),
            _ => {}
        });
    }
}
