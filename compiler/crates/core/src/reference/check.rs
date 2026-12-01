//! The core checker: `D; J; G; L |- s` of chapter 13.
//!
//! Each function mirrors the one of the same name in
//! `lean/Proverb/Check.lean`, which is the reference. The two are compared
//! by `cargo xtask diff-core`. State is passed and returned by value, as
//! there, so that the correspondence can be read off.

use super::logic::{Binds, app, lookup, provable};
use crate::syntax::*;

/// The content of a local or of one field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FC {
    Whole(Term),
    /// a place of permission type holding a permission of this type
    Held(Ty),
    Moved,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Content {
    Flat(FC),
    Opened(Vec<(String, FC)>),
}

impl Content {
    /// Preserve opened shape so the enclosing linear obligation remains visible.
    fn norm(&self) -> Content {
        self.clone()
    }

    fn shape_eq(&self, other: &Content) -> bool {
        match (self.norm(), other.norm()) {
            (Content::Flat(x), Content::Flat(y)) => x.shape_eq(&y),
            (Content::Opened(xs), Content::Opened(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(&ys)
                        .all(|((f, x), (g, y))| f == g && x.shape_eq(y))
            }
            _ => false,
        }
    }
}

impl FC {
    fn shape_eq(&self, other: &FC) -> bool {
        match (self, other) {
            (FC::Whole(_), FC::Whole(_)) => true,
            (FC::Held(a), FC::Held(b)) => a == b,
            (FC::Moved, FC::Moved) => true,
            _ => false,
        }
    }
}

/// The symbolic state.
#[derive(Debug, Clone, Default)]
pub struct Sym {
    pub g: Vec<(String, Ty, Content)>,
    pub l: Vec<(String, Ty)>,
    states: Binds,
    pub facts: Vec<Term>,
    /// locals lent for a lifetime: the key, and whether exclusively
    pub lent: Vec<(String, Term, bool)>,
    holds: Vec<Hold>,
    consumed: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Hold {
    name: String,
    mode: Mode,
    keeps: Vec<(Place, Mode)>,
    permissions: Vec<(String, Mode)>,
    path: Option<Place>,
    finals: Vec<Term>,
    entered: bool,
    token: Option<(String, String)>,
}

impl Sym {
    fn shape_eq(&self, other: &Sym) -> bool {
        self.g.len() == other.g.len()
            && self.g.iter().all(|(x, t, c)| {
                other
                    .g
                    .iter()
                    .find(|(y, _, _)| x == y)
                    .is_some_and(|(_, u, d)| t == u && c.shape_eq(d))
            })
            && self.l.iter().all(|e| other.l.contains(e))
            && other.l.iter().all(|e| self.l.contains(e))
            && self.lent == other.lent
            && self.holds == other.holds
            && self.consumed == other.consumed
    }

    fn local(&self, x: &str) -> Chk<(Ty, Content)> {
        self.g
            .iter()
            .find(|(y, _, _)| y == x)
            .map(|(_, t, c)| (t.clone(), c.clone()))
            .ok_or_else(|| format!("unknown local {x}"))
    }

    fn has_local(&self, x: &str) -> bool {
        self.g.iter().any(|(y, _, _)| y == x)
    }

    fn set_local(mut self, x: &str, c: Content) -> Sym {
        for (y, _, old) in &mut self.g {
            if y == x {
                *old = c.clone();
            }
        }
        self
    }

    fn perm(&self, k: &str) -> Chk<Ty> {
        lookup(&self.l, k)
            .cloned()
            .ok_or_else(|| format!("no permission {k} in scope"))
    }

    fn state_term(&self, k: &str) -> Term {
        lookup(&self.states, k)
            .cloned()
            .unwrap_or_else(|| Term::Var(format!("#{k}")))
    }
    fn set_state_term(mut self, k: &str, v: Term) -> Sym {
        self.states.retain(|(n, _)| n != k);
        self.states.insert(0, (k.into(), v));
        self
    }
    fn perm_term(&self, k: &str) -> Term {
        self.state_term(&format!("token:{k}"))
    }
    fn set_perm_term(self, k: &str, v: Term) -> Sym {
        self.set_state_term(&format!("token:{k}"), v)
    }
    fn remove_perm(mut self, k: &str) -> Sym {
        self.states.retain(|(n, _)| *n != format!("token:{k}"));
        self.l.retain(|(n, _)| n != k);
        self
    }

    fn add_perm(mut self, k: &str, t: Ty) -> Chk<Sym> {
        if lookup(&self.l, k).is_some() {
            return Err(format!("permission name {k} is already in use"));
        }
        self.l.push((k.to_string(), t));
        Ok(self)
    }

    fn lent_of(&self, x: &str) -> Option<(Term, bool)> {
        self.lent
            .iter()
            .find(|(y, _, _)| y == x)
            .map(|(_, k, m)| (k.clone(), *m))
    }

    fn with_fact(mut self, t: Term) -> Sym {
        self.facts.push(t);
        self
    }
}

/// State that is not part of the symbolic store.
#[derive(Debug, Clone, Default)]
pub struct Aux {
    fresh: u64,
    breaks: Vec<(String, Sym)>,
    conts: Vec<(String, Sym)>,
}

impl Aux {
    fn fresh(mut self) -> (Term, Aux) {
        let t = Term::Var(format!("${}", self.fresh));
        self.fresh += 1;
        (t, self)
    }
}

struct Env<'a> {
    prog: &'a Program,
    f: &'a FnDecl,
    borrowed: Vec<String>,
    param_terms: Binds,
}

impl Env<'_> {
    fn mode_of(&self, s: &Sym, x: &str) -> Option<Mode> {
        self.param_mode(x)
            .or_else(|| s.holds.iter().find(|h| h.name == x).map(|h| h.mode))
    }
    fn param_mode(&self, x: &str) -> Option<Mode> {
        self.f.params.iter().find(|p| p.name == x).map(|p| p.mode)
    }
}

pub type Chk<T> = Result<T, String>;

fn is_copy(prog: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::Int(_)
        | Ty::SInt(_)
        | Ty::Bool
        | Ty::Unit
        | Ty::Ptr(_)
        | Ty::FnPtr(..)
        | Ty::ExternFn(..) => true,
        Ty::Named(n) | Ty::Indexed(n, _) => match (prog.struct_(n), prog.enum_(n)) {
            (Some(d), _) => d.copy,
            (_, Some(d)) => d.copy,
            _ => false,
        },
        Ty::Perm(..) => false,
        Ty::Ref(_, exclusive, _) => !exclusive,
        Ty::Array(t, _) => is_copy(prog, t),
        Ty::Slice(_) => false,
    }
}

fn is_plain(prog: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::Int(_)
        | Ty::SInt(_)
        | Ty::Bool
        | Ty::Unit
        | Ty::Ptr(_)
        | Ty::FnPtr(..)
        | Ty::ExternFn(..) => true,
        Ty::Named(n) | Ty::Indexed(n, _) => match (prog.struct_(n), prog.enum_(n)) {
            (Some(d), _) => d.plain,
            (_, Some(d)) => d.plain,
            _ => false,
        },
        Ty::Perm(..) => false,
        Ty::Ref(..) => true,
        Ty::Array(t, _) => is_plain(prog, t),
        Ty::Slice(_) => false,
    }
}

fn perm_linear(prog: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::Perm(k, _) => lookup(&prog.perms, k).copied().unwrap_or(true),
        _ => false,
    }
}

fn fields_of(prog: &Program, ty: &Ty) -> Chk<Vec<(String, Ty)>> {
    match ty {
        Ty::Named(n) | Ty::Indexed(n, _) => prog
            .struct_(n)
            .map(|d| d.fields.clone())
            .ok_or_else(|| format!("{n} is not a struct")),
        _ => Err("not a struct type".to_string()),
    }
}

fn place_ty(prog: &Program, s: &Sym, p: &Place) -> Chk<Ty> {
    match p {
        Place::Stat(x) => Ok(static_of(prog, x)?.ty.clone()),
        Place::Elem(r, _) => elem_ty(&root_of(prog, s, r)?.0),
        Place::Range(r, _, _) => Ok(Ty::Slice(Box::new(elem_ty(&root_of(prog, s, r)?.0)?))),
        Place::Loc(x) => Ok(s.local(x)?.0),
        Place::Field(x, f) => {
            let (t, _) = s.local(x)?;
            let fs = fields_of(prog, &t)?;
            lookup(&fs, f)
                .cloned()
                .ok_or_else(|| format!("no field {f} in {x}"))
        }
    }
}

/// The content of a place, for reading.
fn read_fc(prog: &Program, s: &Sym, p: &Place) -> Chk<FC> {
    match p {
        Place::Stat(x) => Ok(FC::Whole(static_of(prog, x)?.init.clone())),
        Place::Elem(..) | Place::Range(..) => Ok(FC::Whole(part_term(prog, s, p)?.0)),
        Place::Loc(x) => match s.local(x)?.1.norm() {
            Content::Flat(fc) => Ok(fc),
            Content::Opened(_) => Err(format!("{x} is open")),
        },
        Place::Field(x, f) => match s.local(x)?.1 {
            Content::Flat(FC::Whole(t)) => Ok(FC::Whole(t.proj(f))),
            Content::Flat(FC::Moved) => Ok(FC::Moved),
            Content::Flat(FC::Held(_)) => Err(format!("{x} is not a struct")),
            Content::Opened(fs) => lookup(&fs, f)
                .cloned()
                .ok_or_else(|| format!("no field {f} in {x}")),
        },
    }
}

/// The content of a place that is about to be changed.
fn own_fc(prog: &Program, s: &Sym, p: &Place) -> Chk<FC> {
    if matches!(p, Place::Elem(..) | Place::Range(..) | Place::Stat(_)) {
        return Err("element, range or static is never moved or assigned".into());
    }
    if let Place::Field(x, f) = p
        && let Content::Flat(FC::Whole(_)) = s.local(x)?.1
    {
        return Err(format!("{x} is whole: unpack it before changing {x}.{f}"));
    }
    read_fc(prog, s, p)
}

fn set_fc(prog: &Program, s: Sym, p: &Place, c: FC) -> Chk<Sym> {
    match p {
        Place::Elem(..) | Place::Range(..) | Place::Stat(_) => {
            Err("place is never assigned".into())
        }
        Place::Loc(x) => Ok(s.set_local(x, Content::Flat(c))),
        Place::Field(x, f) => {
            let (t, cur) = s.local(x)?;
            let fs = match cur {
                Content::Opened(fs) => fs,
                Content::Flat(FC::Moved) => fields_of(prog, &t)?
                    .into_iter()
                    .map(|(g, _)| (g, FC::Moved))
                    .collect(),
                _ => return Err(format!("{x} is whole: unpack it before changing {x}.{f}")),
            };
            if lookup(&fs, f).is_none() {
                return Err(format!("no field {f} in {x}"));
            }
            let fs = fs
                .into_iter()
                .map(|(g, d)| if g == *f { (g, c.clone()) } else { (g, d) })
                .collect();
            Ok(s.set_local(x, Content::Opened(fs)))
        }
    }
}

/// A place that is lent may be read if lent shared, and nothing else.
fn lent_check(s: &Sym, x: &str, reading: bool) -> Chk<()> {
    match s.lent_of(x) {
        Some((_, exclusive)) if !(reading && !exclusive) => Err(format!(
            "{x} is lent for a lifetime and cannot be used this way until it ends"
        )),
        _ => Ok(()),
    }
}

include!("parts.rs");
include!("holds.rs");

fn eval_op(env: &Env, s: Sym, o: &Operand) -> Chk<(Term, Ty, Sym)> {
    match o {
        Operand::Integer(w, sign, value) => {
            let n = value
                .parse::<i128>()
                .map_err(|_| "invalid integer literal")?;
            if !matches!(w, 8 | 16 | 32 | 64) || value != &n.to_string() {
                return Err("invalid resolved integer literal".into());
            }
            let (low, high) = if *sign {
                (-(1i128 << (*w - 1)), 1i128 << (*w - 1))
            } else {
                (0, 1i128 << *w)
            };
            if n < low || n >= high {
                return Err("integer literal is outside its resolved type".into());
            }
            let t = if n < 0 {
                app(Term::Const("neg".into()), Term::Nat((-n) as u64))
            } else {
                Term::Nat(n as u64)
            };
            Ok((t, if *sign { Ty::SInt(*w) } else { Ty::Int(*w) }, s))
        }
        Operand::FnAddr(f) => {
            let d = env
                .prog
                .fn_(f)
                .ok_or_else(|| format!("unknown function {f}"))?;
            if !d.needs.is_empty()
                || !d.needs_p.is_empty()
                || !d.gives.is_empty()
                || !d.gives_p.is_empty()
                || !d.lparams.is_empty()
                || !d.lresults.is_empty()
                || d.ret_mode != Mode::Val
                || env.prog.is_enter(f)
                || env.prog.is_exit(f)
            {
                return Err("function address requires a function without a contract".into());
            }
            let ty = if d.linkage == Linkage::Internal {
                Ty::FnPtr(
                    d.params.iter().map(|p| (p.mode, p.ty.clone())).collect(),
                    Box::new(d.ret.clone()),
                )
            } else {
                Ty::ExternFn(
                    d.params.iter().map(|p| p.ty.clone()).collect(),
                    Box::new(d.ret.clone()),
                )
            };
            Ok((app(Term::Const("fn".into()), Term::Const(f.clone())), ty, s))
        }
        Operand::Nat(n) => {
            if *n > u64::from(u32::MAX) {
                return Err("runtime integer literal is outside u32".to_string());
            }
            Ok((Term::Nat(*n), Ty::Int(32), s))
        }
        Operand::Bool(b) => Ok((Term::Bool(*b), Ty::Bool, s)),
        Operand::Unit => Ok((Term::Const("()".to_string()), Ty::Unit, s)),
        Operand::Copy(p) => {
            let ty = place_ty(env.prog, &s, p)?;
            if !is_copy(env.prog, &ty) {
                return Err("copy of a place whose type is not Copy".to_string());
            }
            hold_check(&s, p, true)?;
            match read_fc(env.prog, &s, p)? {
                FC::Whole(t) => Ok((t, ty, s)),
                _ => Err(format!("copy of a place that is not whole: {p:?}")),
            }
        }
        Operand::Move(p) => {
            let ty = place_ty(env.prog, &s, p)?;
            if ty.is_perm() {
                return Err("a permission place is not moved; use take".to_string());
            }
            if env.mode_of(&s, p.root()) == Some(Mode::Shr) {
                return Err(format!("move out of a place held by &: {p:?}"));
            }
            hold_check(&s, p, false)?;
            match own_fc(env.prog, &s, p)? {
                FC::Whole(t) => {
                    let s = set_fc(env.prog, s, p, FC::Moved)?;
                    Ok((t, ty, s))
                }
                _ => Err(format!("use of a place that is not whole: {p:?}")),
            }
        }
    }
}

/// Pass the permission arguments of a call or step. The callee's logical
/// parameters are found by matching the needed types against the types held.
fn pass_perms(
    env: &Env,
    lps: &[String],
    m: &Binds,
    allow: Option<&str>,
    params: &[Param],
    largs: &[LArg],
    mut s: Sym,
) -> Chk<(Sym, Binds)> {
    if params.len() != largs.len() {
        return Err("wrong number of permission arguments".to_string());
    }
    let mut b = Binds::new();
    for (pp, la) in params.iter().zip(largs) {
        let want = pp.ty.subst_idx(m);
        let (k, mode) = match la {
            LArg::Own(k) => (k, Mode::Val),
            LArg::Shr(k) => (k, Mode::Shr),
            LArg::Mut(k) => (k, Mode::Mut),
        };
        if mode != pp.mode {
            return Err(format!("permission {k} is passed in the wrong mode"));
        }
        if mode == Mode::Mut
            && env
                .f
                .needs
                .iter()
                .any(|p| p.name == *k && p.mode == Mode::Shr)
        {
            return Err(format!("permission {k} is borrowed by &"));
        }
        permission_access(&s, k, mode)?;
        let have = s.perm(k)?;
        let bound = match (&want, &have) {
            (Ty::Perm(kw, iw), Ty::Perm(kh, ih)) if kw == kh => iw.match_t(lps, ih, b.clone()),
            _ => None,
        };
        b = bound
            .ok_or_else(|| format!("permission {k} has type {have:?}, but {want:?} is needed"))?;
        if mode == Mode::Val && env.borrowed.contains(k) {
            return Err(format!(
                "permission {k} is borrowed and cannot be given away"
            ));
        }
        if mode == Mode::Val && pinned(&s, k).is_some() && allow != Some(k.as_str()) {
            return Err(format!(
                "{k} is pinned and is passed by value only to its scope exit"
            ));
        }
        b.insert(0, (pp.name.clone(), s.perm_term(k)));
        if mode == Mode::Val {
            s = s.remove_perm(k);
        }
    }
    Ok((s, b))
}

fn bind_gives(m: &Binds, gives: &[(String, Ty)], binds: &[String], mut s: Sym) -> Chk<Sym> {
    if gives.len() != binds.len() {
        return Err("wrong number of names for the permissions a call gives".to_string());
    }
    for ((_, t), b) in gives.iter().zip(binds) {
        s = s.add_perm(b, t.subst_idx(m))?;
    }
    Ok(s)
}

struct Passed {
    m: Binds,
    muts: Vec<Place>,
    all: Vec<Place>,
    s: Sym,
    a: Aux,
}

/// The runtime arguments of a call.
fn pass_args(
    env: &Env,
    lps: &[String],
    params: &[Param],
    args: &[Arg],
    s: Sym,
    a: Aux,
) -> Chk<Passed> {
    if params.len() != args.len() {
        return Err("wrong number of arguments".to_string());
    }
    let mut st = Passed {
        m: Binds::new(),
        muts: Vec::new(),
        all: Vec::new(),
        s,
        a,
    };
    for (pm, arg) in params.iter().zip(args) {
        match arg {
            Arg::Val(o) => {
                if pm.mode != Mode::Val {
                    return Err(format!("argument for {} must be borrowed", pm.name));
                }
                let (t, ty, s) = eval_op(env, st.s, o)?;
                st.s = s;
                // a lifetime parameter of the callee is bound by the type of a reference passed
                st.m = pm
                    .ty
                    .match_t(lps, &ty, st.m)
                    .ok_or_else(|| format!("argument for {} has the wrong type", pm.name))?;
                st.m.insert(0, (pm.name.clone(), t));
            }
            Arg::Shr(p) => {
                if pm.mode != Mode::Shr {
                    return Err(format!("argument for {} is not taken by &", pm.name));
                }
                st.m = pm
                    .ty
                    .match_t(lps, &place_ty(env.prog, &st.s, p)?, st.m)
                    .ok_or_else(|| format!("argument for {} has the wrong type", pm.name))?;
                hold_check(&st.s, p, true)?;
                match read_fc(env.prog, &st.s, p)? {
                    FC::Whole(t) => {
                        st.m.insert(0, (pm.name.clone(), t));
                        st.all.insert(0, p.clone());
                    }
                    _ => return Err(format!("&{p:?}: the place is not whole")),
                }
            }
            Arg::Mut(p) => {
                if pm.mode != Mode::Mut {
                    return Err(format!("argument for {} is not taken by &mut", pm.name));
                }
                if env.mode_of(&st.s, p.root()) == Some(Mode::Shr) {
                    return Err("&mut of a place held by &".to_string());
                }
                st.m = pm
                    .ty
                    .match_t(lps, &place_ty(env.prog, &st.s, p)?, st.m)
                    .ok_or_else(|| format!("argument for {} has the wrong type", pm.name))?;
                hold_check(&st.s, p, false)?;
                match read_fc(env.prog, &st.s, p)? {
                    FC::Whole(t) => {
                        let (v, a) = st.a.fresh();
                        st.a = a;
                        st.s = update_part(env.prog, st.s, p, v.clone())?;
                        st.m.insert(0, (pm.name.clone(), t));
                        st.m.insert(0, (format!("final {}", pm.name), v));
                        st.muts.insert(0, p.clone());
                        st.all.insert(0, p.clone());
                    }
                    _ => return Err(format!("&mut {p:?}: the place is not whole")),
                }
            }
        }
    }
    Ok(st)
}

fn no_overlap(s: &Sym, muts: &[Place], all: &[Place]) -> bool {
    muts.iter()
        .all(|p| all.iter().filter(|q| overlaps(s, p, q)).count() <= 1)
}

#[derive(Clone, Copy, PartialEq)]
enum CallKind {
    Plain,
    Accessor,
    Enter,
}
fn check_call(
    env: &Env,
    s: Sym,
    a: Aux,
    f: &str,
    args: &[Arg],
    largs: &[LArg],
    binds: &[String],
) -> Chk<(Term, Ty, Sym, Aux)> {
    let (t, ty, s, a, _) = call_kind(env, s, a, f, args, largs, binds, CallKind::Plain)?;
    Ok((t, ty, s, a))
}
#[allow(clippy::too_many_arguments)]
fn call_kind(
    env: &Env,
    s: Sym,
    mut a: Aux,
    f: &str,
    args: &[Arg],
    largs: &[LArg],
    binds: &[String],
    kind: CallKind,
) -> Chk<(Term, Ty, Sym, Aux, Vec<Term>)> {
    let d = env
        .prog
        .fn_(f)
        .ok_or_else(|| format!("unknown function {f}"))?;
    if env.prog.is_enter(f) && kind != CallKind::Enter {
        return Err("Scope::enter is called only by enter".into());
    }
    if (kind == CallKind::Accessor) != (d.ret_mode != Mode::Val) {
        return Err("accessor call must be the head of a hold".into());
    }
    let allow = if env.prog.is_exit(f) {
        let [Arg::Shr(Place::Loc(x))] = args else {
            return Err("scope exit needs its held place".into());
        };
        let Some((k, ex)) = s
            .holds
            .iter()
            .find(|h| h.name == *x)
            .and_then(|h| h.token.clone())
        else {
            return Err("scope exit has no entered hold".into());
        };
        if ex != f {
            return Err("wrong scope exit".into());
        }
        Some(k)
    } else {
        None
    };
    let passed = pass_args(env, &d.lparams, &d.params, args, s, a)?;
    if !no_overlap(&passed.s, &passed.muts, &passed.all) {
        return Err(format!("call of {f}: mutable arguments overlap"));
    }
    let uses: Vec<_> = largs
        .iter()
        .map(|a| match a {
            LArg::Own(k) => (k, Mode::Val),
            LArg::Shr(k) => (k, Mode::Shr),
            LArg::Mut(k) => (k, Mode::Mut),
        })
        .collect();
    if uses
        .iter()
        .any(|(k, m)| *m != Mode::Shr && uses.iter().filter(|(n, _)| n == k).count() > 1)
    {
        return Err("an exclusive permission argument aliases another argument".into());
    }
    let (s2, lb) = pass_perms(
        env,
        &d.lparams,
        &passed.m,
        allow.as_deref(),
        &d.needs,
        largs,
        passed.s,
    )?;
    let mut m = lb;
    m.extend(passed.m);
    a = passed.a;
    if !d.lparams.iter().all(|x| lookup(&m, x).is_some()) {
        return Err("logical parameter not determined by arguments".into());
    }
    let mut lr = Vec::new();
    for x in &d.lresults {
        let (v, next) = a.fresh();
        a = next;
        lr.push((x.clone(), v));
    }
    lr.extend(m);
    m = lr;
    for p in &d.needs_p {
        if !provable(&s2.facts, &p.subst_many(&m)) {
            return Err(format!("call of {f}: cannot prove {:?}", p.subst_many(&m)));
        }
    }
    let (r, next) = a.fresh();
    a = next;
    m.insert(0, ("result".into(), r.clone()));
    let mut s = bind_gives(&m, &d.gives, binds, s2)?;
    let mut finals = Vec::new();
    let mut post = m.clone();
    for (pm, la) in d.needs.iter().zip(largs) {
        if let LArg::Mut(k) = la {
            let (v, next) = a.fresh();
            a = next;
            s = s.set_perm_term(k, v.clone());
            post.insert(0, (format!("final {}", pm.name), v));
        }
    }
    for ((n, _), k) in d.gives.iter().zip(binds) {
        let (v, next) = a.fresh();
        a = next;
        s = s.set_perm_term(k, v.clone());
        post.insert(0, (n.clone(), v));
    }
    for p in &d.gives_p {
        let p = p.subst_many(&post);
        if kind == CallKind::Accessor && p.has_final() {
            finals.push(p);
        } else {
            s.facts.push(p);
        }
    }
    Ok((r, d.ret.subst_keys(&m), s, a, finals))
}

fn check_operands(env: &Env, tys: &[Ty], ops: &[Operand], mut s: Sym) -> Chk<Sym> {
    if tys.len() != ops.len() {
        return Err("wrong number of operands".to_string());
    }
    for (t, o) in tys.iter().zip(ops) {
        let (_, ty, s2) = eval_op(env, s, o)?;
        if ty != *t {
            return Err("operand has the wrong type".to_string());
        }
        s = s2;
    }
    Ok(s)
}

fn eval_r(env: &Env, s: Sym, a: Aux, r: &RVal) -> Chk<(Term, Ty, Sym, Aux)> {
    match r {
        RVal::Array(os) => {
            let mut s = s;
            let mut ts = Vec::new();
            let mut tys = Vec::new();
            for o in os {
                let (t, ty, next) = eval_op(env, s, o)?;
                s = next;
                ts.push(t);
                tys.push(ty);
            }
            let ty = tys.first().cloned().ok_or("empty array needs a type")?;
            if tys.iter().any(|t| *t != ty) {
                return Err("array element types differ".into());
            }
            let t = ts.into_iter().fold(Term::Const("arr".into()), app);
            Ok((t, Ty::Array(Box::new(ty), os.len() as u64), s, a))
        }
        RVal::Len(p) => {
            hold_check(&s, p, true)?;
            let ty = place_ty(env.prog, &s, p)?;
            let FC::Whole(t) = read_fc(env.prog, &s, p)? else {
                return Err("length of non-whole place".into());
            };
            Ok((len_term(&ty, &t)?, Ty::Int(32), s, a))
        }
        RVal::CallPtr(o, args) => {
            let (_, ty, s) = eval_op(env, s, o)?;
            let Ty::FnPtr(ps, ret) = ty else {
                return Err("not a callable internal function pointer".into());
            };
            let params: Vec<_> = ps
                .into_iter()
                .enumerate()
                .map(|(i, (mode, ty))| Param {
                    name: format!("arg{i}"),
                    mode,
                    ty,
                })
                .collect();
            let passed = pass_args(env, &[], &params, args, s, a)?;
            if !no_overlap(&passed.s, &passed.muts, &passed.all) {
                return Err("function pointer arguments overlap".into());
            }
            let (t, a) = passed.a.fresh();
            Ok((t, *ret, passed.s, a))
        }
        RVal::Use(o) => {
            let (t, ty, s) = eval_op(env, s, o)?;
            Ok((t, ty, s, a))
        }
        RVal::Prim(op, x, y) => {
            let (tx, tyx, s1) = eval_op(env, s, x)?;
            let (ty_, tyy, s2) = eval_op(env, s1, y)?;
            if tyx != tyy {
                return Err(format!("{op}: operands differ in type"));
            }
            let res = match (op.as_str(), &tyx) {
                ("add" | "sub" | "mul" | "div", Ty::Int(32)) => Ty::Int(32),
                ("eq", Ty::Int(32) | Ty::Bool) | ("lt" | "ne", Ty::Int(32)) => Ty::Bool,
                _ => return Err(format!("{op}: unsupported primitive or operand type")),
            };
            // a proved operation: the obligation is discharged here
            if op == "div" && !provable(&s2.facts, &Term::mk2("ne", ty_.clone(), Term::Nat(0))) {
                return Err("division: the divisor is not known to be non-zero".to_string());
            }
            Ok((Term::mk2(op, tx, ty_), res, s2, a))
        }
        RVal::Call(f, args, largs, binds) => check_call(env, s, a, f, args, largs, binds),
        RVal::Struct(n, fields) => {
            let d = env
                .prog
                .struct_(n)
                .ok_or_else(|| format!("unknown struct {n}"))?;
            if d.fields.iter().any(|(_, t)| t.is_perm()) || !d.invariants.is_empty() {
                return Err(format!(
                    "{n} holds a permission: initialize its fields one by one, then pack"
                ));
            }
            if !d
                .fields
                .iter()
                .map(|(f, _)| f)
                .eq(fields.iter().map(|(f, _)| f))
            {
                return Err(format!("{n}: fields do not match"));
            }
            let tys: Vec<Ty> = d.fields.iter().map(|(_, t)| t.clone()).collect();
            let ops: Vec<Operand> = fields.iter().map(|(_, o)| o.clone()).collect();
            let s = check_operands(env, &tys, &ops, s)?;
            let (v, a) = a.fresh();
            Ok((v, Ty::Named(n.clone()), s, a))
        }
        RVal::Enum(n, v, args) => {
            let d = env
                .prog
                .enum_(n)
                .ok_or_else(|| format!("unknown enum {n}"))?;
            let tys = lookup(&d.variants, v).ok_or_else(|| format!("{n} has no variant {v}"))?;
            let s = check_operands(env, tys, args, s)?;
            let (t, a) = a.fresh();
            Ok((t, Ty::Named(n.clone()), s, a))
        }
        RVal::Deref(r, alive) => match s.local(r)? {
            (Ty::Ref(k, _, t), Content::Flat(FC::Whole(_))) => {
                if !is_copy(env.prog, &t) {
                    return Err(format!("read through {r}: the referent's type is not Copy"));
                }
                if s.perm(alive)? != Ty::Perm("Alive".to_string(), k) {
                    return Err(format!(
                        "read through {r}: {alive} is not the token of its lifetime"
                    ));
                }
                let (v, a) = a.fresh();
                Ok((v, *t, s, a))
            }
            _ => Err(format!("{r} is not a whole reference")),
        },
    }
}

fn merge_fc(x: &FC, y: &FC, a: Aux) -> (FC, Aux) {
    match (x, y) {
        (FC::Whole(t), FC::Whole(u)) if t != u => {
            let (v, a) = a.fresh();
            (FC::Whole(v), a)
        }
        _ => (x.clone(), a),
    }
}

fn merge_fields(xs: &[(String, FC)], ys: &[(String, FC)], mut a: Aux) -> (Vec<(String, FC)>, Aux) {
    let mut out = Vec::new();
    for (i, (f, x)) in xs.iter().enumerate() {
        match ys.get(i) {
            Some((_, y)) => {
                let (c, a2) = merge_fc(x, y, a);
                a = a2;
                out.push((f.clone(), c));
            }
            None => out.push((f.clone(), x.clone())),
        }
    }
    (out, a)
}

fn merge_g(
    xs: &[(String, Ty, Content)],
    ys: &[(String, Ty, Content)],
    mut a: Aux,
) -> (Vec<(String, Ty, Content)>, Aux) {
    let mut out = Vec::new();
    for (i, (x, t, c)) in xs.iter().enumerate() {
        let Some((_, _, d)) = ys.get(i) else {
            out.push((x.clone(), t.clone(), c.clone()));
            continue;
        };
        let merged = match (c.norm(), d.norm()) {
            (Content::Flat(p), Content::Flat(q)) => {
                let (r, a2) = merge_fc(&p, &q, a);
                a = a2;
                Content::Flat(r)
            }
            (Content::Opened(ps), Content::Opened(qs)) => {
                let (r, a2) = merge_fields(&ps, &qs, a);
                a = a2;
                Content::Opened(r)
            }
            (c0, _) => c0,
        };
        out.push((x.clone(), t.clone(), merged));
    }
    (out, a)
}

/// Join two states that both continue.
fn join_sym(env: &Env, what: &str, mut x: Sym, y: &Sym, a: Aux) -> Chk<(Sym, Aux)> {
    let mut y = y.clone();
    for ((name, ty, c), (other, _, d)) in x.g.iter_mut().zip(&mut y.g) {
        let owned = env.param_mode(name).is_none_or(|m| m == Mode::Val);
        let unheld = x
            .holds
            .iter()
            .chain(&y.holds)
            .all(|h| h.name != *name && h.keeps.iter().all(|(p, _)| p.root() != name));
        let mismatch = matches!(
            (&*c, &*d),
            (Content::Flat(FC::Whole(_)), Content::Flat(FC::Moved))
                | (Content::Flat(FC::Moved), Content::Flat(FC::Whole(_)))
        );
        if name == other && owned && unheld && is_plain(env.prog, ty) && mismatch {
            *c = Content::Flat(FC::Moved);
            *d = Content::Flat(FC::Moved);
        }
    }
    let y = &y;
    if !x.shape_eq(y) {
        return Err(format!(
            "{what}: the branches leave places or permissions in different states"
        ));
    }
    let aligned: Vec<_> =
        x.g.iter()
            .filter_map(|(n, _, _)| y.g.iter().find(|(m, _, _)| n == m).cloned())
            .collect();
    let (g, mut a) = merge_g(&x.g, &aligned, a);
    for (k, v) in &mut x.states {
        if lookup(&y.states, k) != Some(v) {
            let (w, next) = a.fresh();
            a = next;
            *v = w;
        }
    }
    let facts = x
        .facts
        .iter()
        .filter(|f| y.facts.contains(f))
        .cloned()
        .collect();
    Ok((Sym { g, facts, ..x }, a))
}

fn join_opt(
    env: &Env,
    what: &str,
    x: Option<Sym>,
    y: Option<Sym>,
    a: Aux,
) -> Chk<(Option<Sym>, Aux)> {
    match (x, y) {
        (Some(sx), Some(sy)) => {
            let (s, a) = join_sym(env, what, sx, &sy, a)?;
            Ok((Some(s), a))
        }
        (Some(sx), None) => Ok((Some(sx), a)),
        (None, sy) => Ok((sy, a)),
    }
}

fn join_all(env: &Env, what: &str, syms: Vec<Sym>, mut a: Aux) -> Chk<(Option<Sym>, Aux)> {
    let mut iter = syms.into_iter();
    let Some(mut acc) = iter.next() else {
        return Ok((None, a));
    };
    for s in iter {
        let (joined, a2) = join_sym(env, what, acc, &s, a)?;
        acc = joined;
        a = a2;
    }
    Ok((Some(acc), a))
}

/// The locals whose content differs between a loop's entry and a back edge.
fn varying(entry: &Sym, back: &Sym) -> Vec<String> {
    entry
        .g
        .iter()
        .filter(|(x, _, c)| {
            back.g
                .iter()
                .find(|(y, _, _)| x == y)
                .is_none_or(|(_, _, d)| c.norm() != d.norm())
        })
        .map(|(x, _, _)| x.clone())
        .collect()
}

fn freshen_locals(
    xs: &[String],
    g: &[(String, Ty, Content)],
    mut a: Aux,
) -> (Vec<(String, Ty, Content)>, Aux) {
    let mut out = Vec::new();
    for (x, t, c) in g {
        let c2 = if xs.contains(x) {
            match c.norm() {
                Content::Flat(FC::Whole(_)) => {
                    let (v, a2) = a.fresh();
                    a = a2;
                    Content::Flat(FC::Whole(v))
                }
                c0 => c0,
            }
        } else {
            c.clone()
        };
        out.push((x.clone(), t.clone(), c2));
    }
    (out, a)
}

/// A local that may go out of scope: moved-out, of plain type, or open with
/// every field moved-out or of plain type.
fn discardable(prog: &Program, ty: &Ty, c: &Content, consumed: bool) -> bool {
    if !consumed
        && matches!(c, Content::Opened(_))
        && ty
            .decl_name()
            .and_then(|n| prog.struct_(n))
            .is_some_and(|d| d.linear)
    {
        return false;
    }
    if is_plain(prog, ty) {
        return true;
    }
    match c.norm() {
        Content::Flat(FC::Moved) => true,
        Content::Opened(fs) => match ty {
            Ty::Named(n) => match prog.struct_(n) {
                Some(d) => fs.iter().all(|(f, fc)| {
                    *fc == FC::Moved || matches!((fc, lookup(&d.fields, f)), (FC::Whole(_), Some(ft)) if is_plain(prog, ft))
                }),
                None => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// The content term of each whole local, for a proposition written with local names.
fn local_terms(s: &Sym) -> Binds {
    s.l.iter()
        .filter(|(k, _)| {
            !s.holds
                .iter()
                .any(|h| h.permissions.contains(&(k.clone(), Mode::Mut)))
        })
        .map(|(k, _)| (k.clone(), s.perm_term(k)))
        .chain(s.g.iter().filter_map(|(x, _, c)| match c.norm() {
            Content::Flat(FC::Whole(t)) => Some((x.clone(), t)),
            _ => None,
        }))
        .collect()
}

fn check_return(env: &Env, s: Sym, o: &Operand, gives: &[String]) -> Chk<()> {
    if !s.holds.is_empty() {
        return Err("at return, a hold is still in force".into());
    }
    let (t, ty, mut s) = eval_op(env, s, o)?;
    if ty != env.f.ret {
        return Err("the returned value has the wrong type".to_string());
    }
    let mut m = env.param_terms.clone();
    m.insert(0, ("result".to_string(), t));
    if env.f.gives.len() != gives.len() {
        return Err("wrong number of returned permissions".to_string());
    }
    let given: Binds = env
        .f
        .gives
        .iter()
        .zip(gives)
        .map(|((n, _), k)| (n.clone(), s.perm_term(k)))
        .collect();
    for ((_, gt), k) in env.f.gives.iter().zip(gives) {
        permission_access(&s, k, Mode::Val)?;
        let have = s.perm(k)?;
        let want = gt.subst_idx(&m);
        if have != want {
            return Err(format!(
                "returned permission {k} has type {have:?}, not {want:?}"
            ));
        }
        if env.borrowed.contains(k) {
            return Err(format!("permission {k} is borrowed and cannot be returned"));
        }
        s = s.remove_perm(k);
    }
    if !s.lent.is_empty() {
        return Err("at return, a local is still lent".to_string());
    }
    let mut finals: Binds =
        s.g.iter()
            .filter_map(|(x, _, c)| match (env.param_mode(x), c.norm()) {
                (Some(Mode::Mut), Content::Flat(FC::Whole(t))) => Some((format!("final {x}"), t)),
                _ => None,
            })
            .collect();
    finals.extend(m);
    finals.splice(0..0, given);
    for p in &env.f.needs {
        if p.mode == Mode::Mut {
            finals.insert(0, (format!("final {}", p.name), s.perm_term(&p.name)));
        }
    }
    for p in &env.f.gives_p {
        let goal = p.subst_many(&finals);
        if !provable(&s.facts, &goal) {
            return Err(format!("at return, cannot prove {goal:?}"));
        }
    }
    for (x, ty, c) in &s.g {
        match env.param_mode(x) {
            Some(Mode::Shr) | Some(Mode::Mut) => {
                if !matches!(c.norm(), Content::Flat(FC::Whole(_))) {
                    return Err(format!(
                        "at return, the borrowed parameter {x} is not whole"
                    ));
                }
            }
            _ => {
                if !discardable(env.prog, ty, c, s.consumed.contains(x)) {
                    return Err(format!(
                        "at return, {x} still holds a value that cannot be discarded"
                    ));
                }
            }
        }
    }
    for (k, ty) in &s.l {
        if !env.borrowed.contains(k) && perm_linear(env.prog, ty) {
            return Err(format!(
                "at return, the linear permission {k} is still held"
            ));
        }
    }
    for k in &env.borrowed {
        if lookup(&s.l, k).is_none() {
            return Err(format!("at return, the borrowed permission {k} is gone"));
        }
    }
    Ok(())
}

type Heads = Vec<(String, Sym)>;

fn with_head(heads: &Heads, l: &str, s: &Sym) -> Heads {
    let mut h = vec![(l.to_string(), s.clone())];
    h.extend(heads.iter().cloned());
    h
}

/// `D; J; G; L |- s`. The result is the state after `s`, or `None` when no
/// path through `s` reaches its end.
fn check_stmt(env: &Env, heads: &Heads, stmt: &Stmt, s: Sym, a: Aux) -> Chk<(Option<Sym>, Aux)> {
    match stmt {
        Stmt::Hold(..) | Stmt::HoldCall(..) | Stmt::Release(..) | Stmt::Enter(..) => {
            hold_stmt(env, stmt, s, a)
        }
        Stmt::Skip => Ok((Some(s), a)),
        Stmt::Block(stmts) => {
            let (mut s, mut a) = (s, a);
            for st in stmts {
                match check_stmt(env, heads, st, s, a)? {
                    (Some(s1), a1) => {
                        s = s1;
                        a = a1;
                    }
                    (None, a1) => return Ok((None, a1)),
                }
            }
            Ok((Some(s), a))
        }
        Stmt::Var(x, t) => {
            if t.is_unsized() {
                return Err("an unsized local cannot be declared".into());
            }
            if s.has_local(x) {
                return Err(format!("{x} is already declared"));
            }
            let mut s = s;
            s.g.push((x.clone(), t.clone(), Content::Flat(FC::Moved)));
            if t.decl_name()
                .and_then(|n| env.prog.struct_(n))
                .is_some_and(|d| d.linear)
            {
                s.consumed.push(x.clone());
            }
            Ok((Some(s), a))
        }
        Stmt::Assign(p, r) => {
            let ty = place_ty(env.prog, &s, p)?;
            if ty.is_perm() {
                return Err("a permission place is not assigned; use put".to_string());
            }
            if env.mode_of(&s, p.root()) == Some(Mode::Shr) {
                return Err("assignment to a place held by &".to_string());
            }
            hold_check(&s, p, false)?;
            if read_fc(env.prog, &s, p)? != FC::Moved {
                return Err(format!("assignment to {p:?}: the place is not moved-out"));
            }
            let (t, rty, mut s1, a1) = eval_r(env, s, a, r)?;
            // a local declared with type `_` takes the type of its first value
            let infer = ty == Ty::Named("_".to_string()) && matches!(p, Place::Loc(_));
            if infer {
                for (y, t0, _) in &mut s1.g {
                    if y == p.root() {
                        *t0 = rty.clone();
                    }
                }
            } else if rty != ty {
                return Err(format!("assignment to {p:?}: wrong type"));
            }
            // the target is checked again: the right side may have filled it
            if read_fc(env.prog, &s1, p)? != FC::Moved {
                return Err(format!("assignment to {p:?}: the place is not moved-out"));
            }
            let mut s2 = set_fc(env.prog, s1, p, FC::Whole(t))?;
            if let Place::Loc(x) = p {
                s2.consumed.retain(|n| n != x);
            }
            Ok((Some(s2), a1))
        }
        Stmt::Step(g, largs, binds) => {
            let (_, _, s1, a1) = check_call(env, s, a, g, &[], largs, binds)?;
            Ok((Some(s1), a1))
        }
        Stmt::Take(k, p) => {
            hold_check(&s, p, false)?;
            match own_fc(env.prog, &s, p)? {
                FC::Held(ty) => {
                    let value = s.state_term(&place_key(p));
                    let s1 = set_fc(env.prog, s, p, FC::Moved)?;
                    Ok((Some(s1.add_perm(k, ty)?.set_perm_term(k, value)), a))
                }
                _ => Err(format!(
                    "take from {p:?}: the place does not hold a permission"
                )),
            }
        }
        Stmt::Put(p, k) => {
            if pinned(&s, k).is_some() {
                return Err("a pinned scope token is never put in a place".into());
            }
            hold_check(&s, p, false)?;
            let ty = place_ty(env.prog, &s, p)?;
            if !ty.is_perm() {
                return Err(format!("put into {p:?}: not a permission place"));
            }
            permission_access(&s, k, Mode::Val)?;
            let kty = s.perm(k)?;
            if env.borrowed.contains(k) {
                return Err(format!("permission {k} is borrowed and cannot be stored"));
            }
            if read_fc(env.prog, &s, p)? != FC::Moved {
                return Err(format!("put into {p:?}: the place is not moved-out"));
            }
            // a field's declared type mentions its siblings; it is checked at pack
            if matches!(p, Place::Loc(_)) && kty != ty {
                return Err(format!("put into {p:?}: the permission has type {kty:?}"));
            }
            let value = s.perm_term(k);
            let s1 = set_fc(env.prog, s, p, FC::Held(kty))?;
            Ok((
                Some(s1.remove_perm(k).set_state_term(&place_key(p), value)),
                a,
            ))
        }
        Stmt::Unpack(x) | Stmt::Destruct(x) => {
            let destruct = matches!(stmt, Stmt::Destruct(_));
            hold_check(&s, &Place::Loc(x.clone()), false)?;
            if destruct && env.mode_of(&s, x).is_some_and(|m| m != Mode::Val) {
                return Err("cannot destruct a borrowed enclosing value".into());
            }
            if env.mode_of(&s, x) == Some(Mode::Shr) && s.holds.iter().any(|h| h.name == *x) {
                return Err("cannot unpack through a shared hold".into());
            }
            match s.local(x)? {
                (ty, Content::Flat(FC::Whole(t))) => {
                    let decl = fields_of(env.prog, &ty)?;
                    let sibs: Binds = decl.iter().map(|(f, _)| (f.clone(), t.proj(f))).collect();
                    let fs = decl
                        .iter()
                        .map(|(f, ft)| {
                            let c = if ft.is_perm() {
                                FC::Held(ft.subst_idx(&sibs))
                            } else {
                                FC::Whole(t.proj(f))
                            };
                            (f.clone(), c)
                        })
                        .collect();
                    let mut s = s.set_local(x, Content::Opened(fs));
                    s.facts.extend(
                        invariants(env.prog, &ty)
                            .iter()
                            .map(|q| q.subst_many(&sibs)),
                    );
                    for (f, ft) in &decl {
                        if ft.is_perm() {
                            s = s.set_state_term(
                                &place_key(&Place::Field(x.clone(), f.clone())),
                                t.proj(f),
                            );
                        }
                    }
                    if destruct {
                        s.consumed.push(x.clone());
                    }
                    Ok((Some(s), a))
                }
                (ty, Content::Flat(FC::Moved)) if !destruct => {
                    let fs = fields_of(env.prog, &ty)?
                        .into_iter()
                        .map(|(f, _)| (f, FC::Moved))
                        .collect();
                    Ok((Some(s.set_local(x, Content::Opened(fs))), a))
                }
                _ => Err(format!("unpack {x}: the place is not whole")),
            }
        }
        Stmt::Pack(x) => match s.local(x)? {
            (ty, Content::Opened(fs)) => {
                let decl = fields_of(env.prog, &ty)?;
                let sibs: Binds = fs
                    .iter()
                    .filter_map(|(f, fc)| match fc {
                        FC::Whole(t) => Some((f.clone(), t.clone())),
                        _ => None,
                    })
                    .collect();
                for (f, ft) in &decl {
                    match lookup(&fs, f) {
                        Some(FC::Whole(_)) => {
                            if ft.is_perm() {
                                return Err(format!("pack {x}: field {f} holds no permission"));
                            }
                        }
                        Some(FC::Held(hty)) => {
                            let want = ft.subst_idx(&sibs);
                            if *hty != want {
                                return Err(format!(
                                    "pack {x}: field {f} holds {hty:?}, but {want:?} is needed"
                                ));
                            }
                        }
                        _ => return Err(format!("pack {x}: field {f} is moved-out")),
                    }
                }
                let states: Binds = fs
                    .iter()
                    .filter_map(|(f, fc)| {
                        if matches!(fc, FC::Held(_)) {
                            Some((
                                f.clone(),
                                s.state_term(&place_key(&Place::Field(x.clone(), f.clone()))),
                            ))
                        } else {
                            None
                        }
                    })
                    .collect();
                let mut all = sibs.clone();
                all.extend(states);
                for q in invariants(env.prog, &ty) {
                    if !provable(&s.facts, &q.subst_many(&all)) {
                        return Err(format!("pack {x}: a proof field is not restored"));
                    }
                }
                let (v, a1) = a.fresh();
                let known: Vec<Term> = all
                    .iter()
                    .map(|(f, t)| Term::mk2("eq", v.proj(f), t.clone()))
                    .collect();
                let mut s1 = s.set_local(x, Content::Flat(FC::Whole(v)));
                s1.facts.extend(known);
                s1.consumed.retain(|n| n != x);
                Ok((Some(s1), a1))
            }
            _ => Err(format!("pack {x}: the place is not open")),
        },
        Stmt::Ite(o, t, e) => {
            let (c, ty, s0) = eval_op(env, s, o)?;
            if ty != Ty::Bool {
                return Err("the condition is not a bool".to_string());
            }
            let (r1, a1) = check_stmt(env, heads, t, s0.clone().with_fact(c.clone()), a)?;
            let (r2, a2) = check_stmt(env, heads, e, s0.with_fact(c.negated()), a1)?;
            join_opt(env, "if", r1, r2, a2)
        }
        Stmt::CaseE(o, arms) => {
            let (c, ty, s0) = eval_op(env, s, o)?;
            if ty == Ty::Bool {
                if arms.len() != 2
                    || !arms.iter().any(|a| a.variant == "true")
                    || !arms.iter().any(|a| a.variant == "false")
                    || arms.iter().any(|a| !a.binds.is_empty())
                {
                    return Err("bool case needs true and false arms without bindings".into());
                }
                let mut outs = Vec::new();
                let mut a = a;
                for arm in arms {
                    let fact = if arm.variant == "true" {
                        c.clone()
                    } else {
                        c.clone().negated()
                    };
                    let (out, next) =
                        check_stmt(env, heads, &arm.body, s0.clone().with_fact(fact), a)?;
                    a = next;
                    outs.extend(out);
                }
                return join_all(env, "case", outs, a);
            }
            let Some(n) = ty.decl_name() else {
                return Err("case on a value that is not an enum".to_string());
            };
            let d = env
                .prog
                .enum_(n)
                .ok_or_else(|| format!("{n} is not an enum"))?;
            let (outs, a1) = check_arms(env, heads, d, d.variants.len(), arms, &s0, a)?;
            join_all(env, "case", outs, a1)
        }
        Stmt::Loop(l, body) => {
            // First pass: find the locals the body changes.
            let start = Aux {
                conts: Vec::new(),
                ..a.clone()
            };
            let (r1, a1) = check_stmt(
                env,
                &with_head(heads, l, &s),
                body,
                s.clone(),
                start.clone(),
            )?;
            let mut backs1: Vec<Sym> = a1
                .conts
                .iter()
                .filter(|(n, _)| n == l)
                .map(|(_, b)| b.clone())
                .collect();
            backs1.extend(r1);
            let vs: Vec<String> = backs1.iter().flat_map(|b| varying(&s, b)).collect();
            // Second pass: check the body knowing nothing about those locals.
            let (g, mut a0) = freshen_locals(&vs, &s.g, start);
            let mut entry = Sym { g, ..s.clone() };
            for (k, v) in &s.states {
                if backs1.iter().any(|b| lookup(&b.states, k) != Some(v)) {
                    let (w, next) = a0.fresh();
                    a0 = next;
                    entry = entry.set_state_term(k, w);
                }
            }
            let (r2, a2) = check_stmt(env, &with_head(heads, l, &entry), body, entry.clone(), a0)?;
            let mut backs2: Vec<Sym> = a2
                .conts
                .iter()
                .filter(|(n, _)| n == l)
                .map(|(_, b)| b.clone())
                .collect();
            backs2.extend(r2);
            for b in &backs2 {
                if !entry.shape_eq(b) {
                    return Err(format!(
                        "loop {l}: an iteration leaves places or permissions in a different state"
                    ));
                }
                if !varying(&entry, b).iter().all(|x| vs.contains(x)) {
                    return Err(format!(
                        "loop {l}: the state does not settle (limit of this model)"
                    ));
                }
            }
            let outs: Vec<Sym> = a2
                .breaks
                .iter()
                .filter(|(n, _)| n == l)
                .map(|(_, b)| b.clone())
                .collect();
            let mut breaks: Vec<(String, Sym)> =
                a2.breaks.iter().filter(|(n, _)| n != l).cloned().collect();
            breaks.extend(a.breaks.iter().filter(|(n, _)| n == l).cloned());
            // a `continue` of an enclosing loop met in this body goes on to that loop
            let mut conts: Vec<(String, Sym)> =
                a2.conts.iter().filter(|(n, _)| n != l).cloned().collect();
            conts.extend(a.conts);
            let a3 = Aux {
                fresh: a2.fresh,
                breaks,
                conts,
            };
            join_all(env, &format!("loop {l}"), outs, a3)
        }
        Stmt::Brk(l) => {
            if lookup(heads, l).is_none() {
                return Err(format!("break {l}: no such loop"));
            }
            let mut a = a;
            a.breaks.insert(0, (l.clone(), s));
            Ok((None, a))
        }
        Stmt::Cont(l) => {
            if lookup(heads, l).is_none() {
                return Err(format!("continue {l}: no such loop"));
            }
            let mut a = a;
            a.conts.insert(0, (l.clone(), s));
            Ok((None, a))
        }
        Stmt::Ret(o, gives) => {
            check_return(env, s, o, gives)?;
            Ok((None, a))
        }
        Stmt::Abort => Ok((None, a)),
        Stmt::Prove(p) | Stmt::Let(_, p) => {
            let q = p.subst_many(&local_terms(&s));
            if provable(&s.facts, &q) {
                Ok((Some(s.with_fact(q)), a))
            } else {
                Err(format!("cannot prove {q:?}"))
            }
        }
        Stmt::Assert(o) => {
            let (c, ty, s0) = eval_op(env, s, o)?;
            if ty != Ty::Bool {
                return Err("assert of a value that is not a bool".to_string());
            }
            Ok((Some(s0.with_fact(c)), a))
        }
        Stmt::Lend(r, x, alive, exclusive) => {
            let (ty, c) = s.local(x)?;
            if s.lent_of(x).is_some() {
                return Err(format!("{x} is already lent"));
            }
            if env.param_mode(x).is_some_and(|m| m != Mode::Val) {
                return Err("lending a borrowed parameter is outside this model".to_string());
            }
            if s.has_local(r) {
                return Err(format!("{r} is already declared"));
            }
            if !matches!(c, Content::Flat(FC::Whole(_))) {
                return Err(format!("{x} is not whole, so it cannot be lent"));
            }
            // a fresh lifetime: no name in the program can denote it
            let (k, a1) = a.fresh();
            let (rv, a2) = a1.fresh();
            let mut s1 = s.add_perm(alive, Ty::Perm("Alive".to_string(), k.clone()))?;
            s1.g.push((
                r.clone(),
                Ty::Ref(k.clone(), *exclusive, Box::new(ty)),
                Content::Flat(FC::Whole(rv)),
            ));
            s1.lent.insert(0, (x.clone(), k, *exclusive));
            Ok((Some(s1), a2))
        }
        Stmt::Unlend(x, alive) => {
            let (k, exclusive) = s.lent_of(x).ok_or_else(|| format!("{x} is not lent"))?;
            if s.perm(alive)? != Ty::Perm("Alive".to_string(), k) {
                return Err(format!(
                    "{alive} is not the token of the lifetime {x} is lent for"
                ));
            }
            let mut s1 = s.remove_perm(alive);
            s1.lent.retain(|(y, _, _)| y != x);
            if exclusive {
                // the place now holds whatever the reference last held
                let (v, a1) = a.fresh();
                Ok((Some(s1.set_local(x, Content::Flat(FC::Whole(v)))), a1))
            } else {
                Ok((Some(s1), a))
            }
        }
        Stmt::Store(r, o, alive) => match s.local(r)? {
            (Ty::Ref(k, true, t), Content::Flat(FC::Whole(_))) => {
                if !is_plain(env.prog, &t) {
                    return Err(format!(
                        "write through {r}: the old value could not be discarded"
                    ));
                }
                if s.perm(alive)? != Ty::Perm("Alive".to_string(), k) {
                    return Err(format!(
                        "write through {r}: {alive} is not the token of its lifetime"
                    ));
                }
                let (_, ty, s1) = eval_op(env, s, o)?;
                if ty != *t {
                    return Err(format!("write through {r}: wrong type"));
                }
                Ok((Some(s1), a))
            }
            _ => Err(format!("{r} is not a whole exclusive reference")),
        },
        Stmt::End(x) => {
            let (ty, c) = s.local(x)?;
            if env.mode_of(&s, x).is_some_and(|m| m != Mode::Val) {
                return Err(format!(
                    "end {x}: a borrowed parameter does not leave scope"
                ));
            }
            hold_check(&s, &Place::Loc(x.clone()), false)?;
            if !discardable(env.prog, &ty, &c, s.consumed.contains(x)) {
                return Err(format!(
                    "end {x}: it still holds a value that cannot be discarded"
                ));
            }
            let mut s = s;
            s.g.retain(|(y, _, _)| y != x);
            s.consumed.retain(|n| n != x);
            Ok((Some(s), a))
        }
    }
}

/// The arms of a `case`. `left` counts the variants not yet seen.
fn check_arms(
    env: &Env,
    heads: &Heads,
    d: &EnumDecl,
    mut left: usize,
    arms: &[Arm],
    s: &Sym,
    mut a: Aux,
) -> Chk<(Vec<Sym>, Aux)> {
    let mut outs = Vec::new();
    for arm in arms {
        let tys = lookup(&d.variants, &arm.variant)
            .ok_or_else(|| format!("{} has no variant {}", d.name, arm.variant))?;
        if tys.len() != arm.binds.len() {
            return Err(format!("arm {}: wrong number of names", arm.variant));
        }
        let mut s1 = s.clone();
        for (x, t) in arm.binds.iter().zip(tys) {
            let (tv, a1) = a.fresh();
            a = a1;
            s1.g.push((x.clone(), t.clone(), Content::Flat(FC::Whole(tv))));
        }
        let (r, a2) = check_stmt(env, heads, &arm.body, s1, a)?;
        a = a2;
        outs.extend(r);
        left = left.saturating_sub(1);
    }
    if left != 0 {
        return Err(format!("case on {}: a variant has no arm", d.name));
    }
    Ok((outs, a))
}

/// A function definition.
pub fn check_fn(prog: &Program, f: &FnDecl) -> Chk<()> {
    crate::foreign::check_definition(prog, f)?;
    for p in &f.params {
        if p.ty.is_unsized() && p.mode == Mode::Val {
            return Err("unsized value parameter".into());
        }
    }
    if prog.is_enter(&f.name) && prog.is_exit(&f.name) {
        return Err("function is both enter and exit".into());
    }
    let Some(body) = &f.body else { return Ok(()) };
    if f.ret_mode != Mode::Val {
        return Err("accessor bodies are outside the model".into());
    }
    if f.params.iter().any(|p| p.ty.is_perm()) {
        return Err("a permission is not a runtime parameter".to_string());
    }
    let pt: Binds = f
        .params
        .iter()
        .chain(&f.needs)
        .map(|p| (p.name.clone(), Term::Var(format!("#{}", p.name))))
        .collect();
    let g = f
        .params
        .iter()
        .map(|p| {
            (
                p.name.clone(),
                p.ty.clone(),
                Content::Flat(FC::Whole(Term::Var(format!("#{}", p.name)))),
            )
        })
        .collect();
    let l = f
        .needs
        .iter()
        .map(|p| (p.name.clone(), p.ty.subst_idx(&pt)))
        .collect();
    let facts = f.needs_p.iter().map(|p| p.subst_many(&pt)).collect();
    let env = Env {
        prog,
        f,
        borrowed: f
            .needs
            .iter()
            .filter(|p| p.mode != Mode::Val)
            .map(|p| p.name.clone())
            .collect(),
        param_terms: pt,
    };
    match check_stmt(
        &env,
        &Vec::new(),
        body,
        Sym {
            g,
            l,
            states: f
                .needs
                .iter()
                .map(|p| {
                    (
                        format!("token:{}", p.name),
                        Term::Var(format!("#{}", p.name)),
                    )
                })
                .collect(),
            facts,
            lent: Vec::new(),
            holds: Vec::new(),
            consumed: Vec::new(),
        },
        Aux::default(),
    )? {
        (Some(_), _) => Err("control reaches the end of the function without a return".to_string()),
        (None, _) => Ok(()),
    }
}

pub(crate) fn check_statics(prog: &Program) -> Chk<()> {
    for d in &prog.statics {
        if !is_plain(prog, &d.ty) {
            return Err(format!("static {} has a nonplain type", d.name));
        }
    }
    Ok(())
}

/// Every function of a program.
pub fn check_program(prog: &Program) -> Chk<()> {
    check_statics(prog)?;
    for f in &prog.fns {
        check_fn(prog, f).map_err(|e| format!("{}: {e}", f.name))?;
    }
    Ok(())
}

fn place_key(p: &Place) -> String {
    format!(
        "place:{}",
        serde_json::to_string(p).expect("place serializes")
    )
}

fn invariants<'p>(p: &'p Program, ty: &Ty) -> &'p [Term] {
    ty.decl_name()
        .and_then(|n| p.struct_(n))
        .map_or(&[], |d| d.invariants.as_slice())
}

fn permission_access(s: &Sym, k: &str, mode: Mode) -> Chk<()> {
    if s.holds.iter().any(|h| {
        h.permissions
            .iter()
            .any(|(n, m)| n == k && (*m != Mode::Shr || mode != Mode::Shr))
    }) {
        Err(format!("permission {k} is kept by an accessor hold"))
    } else {
        Ok(())
    }
}
