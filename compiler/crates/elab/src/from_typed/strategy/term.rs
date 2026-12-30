//! Terms as a strategy sees them (`logic.strategy.term`), and the rewrites
//! and comparisons that its steps are made of.

use std::borrow::Cow;
use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::snaps::{Eliminator, eliminates};
use proverb_core::chapter13::terms::{
    Terms, TmIds, View, any_var, instantiate, is_tm, map_free, mk, shift, subst,
};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Numeral, Store, Sym};

use super::super::search::{has_type, prop, prop_of};
use super::super::term::{
    At, Tm, abstract_term, aligned, any, args_of, arity, beta_head, bind_var, bool_const, bool_eq,
    head, head_const, konst, lets, occurs, spine, split_last, tm, under,
};
use super::Equation;
use super::fields::{Fields, projected_from, projection};
use super::opening::Constructors;

pub(super) type Context = Vec<(String, c::LogicalTy)>;

/// The local that stands for what an `if` knows in its branches, where a
/// branch is read by itself. No context has it, so nothing is proved of a
/// term that mentions it.
const HELD: &str = "$held";

/// How a term is written.
#[derive(Clone, Copy)]
pub(super) enum Form {
    Local(Sym),
    Bound(u32),
    Number(Numeral),
    /// A constant at its type arguments, which are not written.
    Name(Tm),
    Call(Tm, Tm),
    Same(Tm, Tm),
    If(Tm, Tm, Tm),
    Both(Tm, Tm),
    Forall(Tm, Tm),
    Unlisted,
}

/// A parameter of a lemma or a quantified fact, as the variable that stands
/// for it.
#[derive(Clone, Copy)]
pub(super) struct Binder {
    pub var: Tm,
    pub ty: Tm,
    /// It is a proof.
    pub premise: bool,
}

/// What the parameters of a constant are.
struct Params {
    /// How many are not written: the first ones, that are types or say what
    /// a type implements.
    hidden: usize,
    /// Which are proofs, on which no value depends.
    proofs: Vec<bool>,
    /// For each, those before it that its type names.
    names: Vec<Vec<usize>>,
    /// Which have a type that one before them is: whether that is a
    /// proposition is for each call to say.
    any: Vec<bool>,
    /// Whether the constant is a proposition at them all, where its type
    /// says so.
    makes_prop: Option<bool>,
}

/// The kernel's questions as a run asks them, and the answers that hold
/// wherever they are asked.
pub(super) struct Logic<'a, 'p> {
    pub k: &'a c::kernel::Kernel<'p>,
    pub st: &'a mut Store,
    /// The context of the proof, which the others extend. What holds in any
    /// context is asked in this one, since the kernel keeps what it read of
    /// a context for as long as the next question is in a wider one.
    base: Rc<Context>,
    /// What stands before every context: the variables of the type
    /// parameters of a run-time fn.
    pub outer: Rc<[(String, c::LogicalTy)]>,
    params: FxMap<Tm, Rc<Params>>,
    /// Those of each type `T` asked for, by `T` or by `T.rec`.
    constructors: FxMap<Sym, Option<Rc<Constructors>>>,
    /// [`Self::written`] of the terms asked for.
    written: FxMap<Tm, Tm>,
    settled: FxMap<Tm, Tm>,
    sizes: FxMap<Tm, u64>,
    pub fields: Fields,
}

/// No binder around `t` is mentioned in it.
pub(super) fn closed(st: &Store, t: Tm) -> bool {
    let info = st.info(t.0);
    info.closed() && !info.has_now()
}

/// `t` applied to `args`.
pub(super) fn apps(st: &mut Store, t: Tm, args: &[Tm]) -> Tm {
    mk::apps(st, t, args.iter().copied())
}

/// `t` with each variable of `set` replaced by its value there.
pub(super) fn replaced(st: &mut Store, t: Tm, set: &[(Tm, Tm)]) -> Tm {
    let of = |(x, v): &(Tm, Tm)| match st.tm_view(*x) {
        View::Var { x } => Some((x, *v)),
        _ => None,
    };
    let set: Vec<(Sym, Tm)> = set.iter().filter_map(of).collect();
    subst(st, t, &set)
}

/// `proof` in the scope of those of `defs` that it needs, as [`lets`]. A
/// strategy names all that it learns, and a proof uses little of it, while
/// the kernel checks every definition around a proof.
pub(super) fn within(st: &mut Store, proof: Tm, defs: &[(String, Tm, Tm)]) -> Option<Tm> {
    fn read(st: &Store, t: Id, seen: &mut FxMap<Id, ()>, named: &mut FxMap<Sym, ()>) {
        if !st.info(t).has_var() || seen.insert(t, ()).is_some() {
            return;
        }
        if is_tm(st, t)
            && let View::Var { x } = st.tm_view(t.into())
        {
            named.insert(x, ());
        }
        st.children(t, &mut |part| read(st, part, seen, named));
    }
    let (mut seen, mut named) = (FxMap::default(), FxMap::default());
    read(st, proof.0, &mut seen, &mut named);
    let mut needed = vec![];
    for def in defs.iter().rev() {
        if named.contains_key(&st.sym(&def.0)) {
            read(st, def.1.0, &mut seen, &mut named);
            read(st, def.2.0, &mut seen, &mut named);
            needed.push(def.clone());
        }
    }
    needed.reverse();
    lets(st, proof, &needed)
}

pub(super) fn arguments(st: &Store, t: Tm) -> TmIds {
    mk::spine(st, t).1
}

/// How many arguments [`conditional`] finds an `if` with.
const IF_ARITY: usize = 5;

/// `if c { yes } else { no }` as `logic.if` writes it, by its parts: the
/// condition, and the branches under what the condition is there.
pub(super) fn conditional(st: &Store, t: Tm) -> Option<(Tm, Tm, Tm)> {
    let [_motive, no, yes, c, _same]: [Tm; IF_ARITY] = args_of(st, t, "Bool.rec")?;
    match (st.tm_view(yes), st.tm_view(no)) {
        (View::Lam { body: yes, .. }, View::Lam { body: no, .. }) => Some((c, yes, no)),
        _ => None,
    }
}

impl<'a, 'p> Logic<'a, 'p> {
    pub fn new(k: &'a c::kernel::Kernel<'p>, st: &'a mut Store, base: Rc<Context>) -> Self {
        let outer = k.scope_context(st);
        Self {
            k,
            st,
            base,
            outer,
            params: FxMap::default(),
            constructors: FxMap::default(),
            written: FxMap::default(),
            settled: FxMap::default(),
            sizes: FxMap::default(),
            fields: Fields::default(),
        }
    }

    /// The constructors of the type `T`, where `name` is `T` or case analysis
    /// on it.
    pub fn constructors(&mut self, name: Sym) -> Option<Rc<Constructors>> {
        if let Some(known) = self.constructors.get(&name) {
            return known.clone();
        }
        let ty = self.st.name(name);
        let of = self.k.inductive(eliminates(ty).unwrap_or(ty));
        let hypotheses = Eliminator::read(ty).is_none_or(|(_, by)| by.hypotheses());
        let of = of.map(|of| Rc::new(Constructors::of_inductive(of, hypotheses)));
        self.constructors.insert(name, of.clone());
        of
    }

    /// How many parts `t` has, each counted once.
    pub fn size(&mut self, t: Tm) -> u64 {
        if let Some(n) = self.sizes.get(&t) {
            return *n;
        }
        let mut n = 0;
        any(self.st, t, &mut |_| {
            n += 1;
            false
        });
        self.sizes.insert(t, n);
        n
    }

    /// Whether every variable of `t` is known in `l`.
    pub fn covers(&self, l: &Context, t: Tm) -> bool {
        let known = |x: &str| l.iter().chain(&*self.outer).any(|(y, _)| x == y);
        !any_var(self.st, t, &|x| !known(x))
    }

    /// The type of `t`, and the universe that is in.
    pub fn type_of(&mut self, l: &Context, t: Tm) -> Option<(Tm, u32)> {
        self.k.type_of(self.st, l, &t)
    }

    /// The type an equation of the value `t` is at. That of a field, which
    /// its motive gives, is evaluated.
    pub fn at(&mut self, l: &Context, t: Tm) -> Option<At> {
        let (ty, level) = self.type_of(l, t)?;
        let ty = beta_head(self.st, ty);
        (level != 0).then_some(At { ty, level })
    }

    pub fn has_type(&mut self, l: &Context, t: Tm, ty: Tm) -> bool {
        has_type(self.k, self.st, l, t, &prop(ty))
    }

    /// The type of `f`, which has no variables.
    pub fn declared(&mut self, f: Tm) -> Option<Tm> {
        let (ty, _) = self.k.type_of(self.st, &self.base, &f)?;
        Some(ty)
    }

    /// Whether the type `p` is a proposition.
    pub fn is_prop(&mut self, l: &Context, p: Tm) -> bool {
        self.reads_as_prop(l, p).unwrap_or_else(|| {
            let sort = mk::sort(self.st, 0);
            self.has_type(l, p, sort)
        })
    }

    /// [`Self::is_prop`] of a type over the binders `own` alone.
    pub fn is_prop_under(&mut self, own: &Context, p: Tm) -> bool {
        self.reads_as_prop(own, p).unwrap_or_else(|| {
            let l = self.base.iter().chain(own).cloned().collect();
            let sort = mk::sort(self.st, 0);
            self.has_type(&l, p, sort)
        })
    }

    /// Whether `p` is a proposition, where the way it is written tells.
    fn reads_as_prop(&mut self, l: &Context, p: Tm) -> Option<bool> {
        match self.st.tm_view(p) {
            View::IsBool { .. } => return Some(true),
            View::Sort { .. } => return Some(false),
            View::Pi { body, .. } => return self.reads_as_prop(l, body),
            _ => {}
        }
        let f = head(self.st, p);
        match self.st.tm_view(f) {
            View::Const { name, levels } => {
                // the type of one at several universes is that of each use
                if !self.st.items(levels).is_empty() && self.st.name(name) != "Eq" {
                    return None;
                }
                let params = self.params(f);
                let whole = arity(self.st, p) == params.names.len();
                params.makes_prop.filter(|_| whole)
            }
            View::Var { x } if f == p => {
                let x = self.st.name(x);
                let (_, ty) = l.iter().rev().find(|(y, _)| y == x)?;
                match self.st.tm_view(prop_of(ty)?) {
                    View::Sort { u } => Some(u == 0),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The parameters of the constant `f`.
    fn params(&mut self, f: Tm) -> Rc<Params> {
        if let Some(p) = self.params.get(&f) {
            return p.clone();
        }
        let mut l = vec![];
        let mut vars: Vec<Tm> = vec![];
        let mut params = Params {
            hidden: 0,
            proofs: vec![],
            names: vec![],
            any: vec![],
            makes_prop: None,
        };
        let mut ty = self.declared(f);
        while let Some(View::Pi { domain, body }) = ty.map(|ty| self.st.tm_view(ty)) {
            let witness = head_const(self.st, domain).is_some_and(|h| h.ends_with(".interface"));
            let of_types = matches!(self.st.tm_view(domain), View::Sort { u } if u > 0);
            if params.hidden == l.len() && (witness || of_types) {
                params.hidden += 1;
            }
            params.proofs.push(self.is_prop_under(&l, domain));
            let names = (0..vars.len()).filter(|i| occurs(self.st, vars[*i], domain));
            params.names.push(names.collect());
            let of = head(self.st, domain);
            params
                .any
                .push(matches!(self.st.tm_view(of), View::Var { .. }));
            let x = format!("$param{}", l.len());
            let var = mk::var(self.st, &x);
            ty = Some(instantiate(self.st, body, var));
            l.push((x, prop(domain)));
            vars.push(var);
        }
        if let Some(View::Sort { u }) = ty.map(|ty| self.st.tm_view(ty)) {
            params.makes_prop = Some(u == 0);
        }
        let params = Rc::new(params);
        self.params.insert(f, params.clone());
        params
    }

    pub fn form(&mut self, t: Tm) -> Form {
        match self.st.tm_view(t) {
            View::Var { x } => return Form::Local(x),
            View::Bound { i } => return Form::Bound(i),
            View::Nat { n } => return Form::Number(n),
            View::Const { .. } => return Form::Name(t),
            View::Pi { domain, body } => return Form::Forall(domain, body),
            View::IsBool { t, value } => return Form::Same(t, bool_const(self.st, value)),
            _ => {}
        }
        if let Some((c, yes, no)) = conditional(self.st, t) {
            let held = mk::var(self.st, HELD);
            let [yes, no] = [yes, no].map(|b| instantiate(self.st, b, held));
            return Form::If(c, yes, no);
        }
        let (of, args) = mk::spine(self.st, t);
        if args.is_empty() {
            return Form::Unlisted;
        }
        match self.st.tm_view(of) {
            View::Const { name, .. } => {
                match (self.st.name(name), args.as_slice()) {
                    ("Eq", &[_, a, b]) => return Form::Same(a, b),
                    ("And", &[p, q]) => return Form::Both(p, q),
                    (name, _) if eliminates(name).is_some() || name.starts_with("PSigma") => {
                        return Form::Unlisted;
                    }
                    _ => {}
                }
                if args.len() <= self.params(of).hidden {
                    return Form::Name(t);
                }
            }
            View::Var { .. } | View::Bound { .. } => {}
            _ => return Form::Unlisted,
        }
        // a strategy takes one argument at a time
        split_last(self.st, t).map_or(Form::Unlisted, |(f, a)| Form::Call(f, a))
    }

    /// The term written in this form; none where its parts have no type
    /// that the form needs.
    pub fn build(&mut self, l: &Context, form: Form) -> Option<Tm> {
        Some(match form {
            Form::Local(x) => self.st.tm(View::Var { x }),
            Form::Bound(i) => mk::bound(self.st, i),
            Form::Number(n) => self.st.tm(View::Nat { n }),
            Form::Name(t) => t,
            Form::Call(f, a) => mk::app(self.st, f, a),
            Form::Same(a, b) => {
                let (ty, level) = self.type_of(l, a)?;
                tm!(self.st, ["Eq" @[level] ty a b])
            }
            Form::Both(p, q) => tm!(self.st, ["And" p q]),
            Form::Forall(a, p) => mk::pi(self.st, a, p),
            Form::If(c, yes, no) => {
                let (ty, level) = self.type_of(l, yes)?;
                let st = &mut *self.st;
                let mut branch = |holds, body: Tm| {
                    let fact = mk::is_bool(st, c, holds);
                    let body = shift(st, body, 1);
                    let body = bind_var(st, body, HELD)?;
                    Some(mk::lam(st, fact, body))
                };
                let (no, yes) = (branch(false, no)?, branch(true, yes)?);
                let (known, ty) = (shift(st, c, 1), shift(st, ty, 2));
                let motive = tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] known {0}] ty]]);
                tm!(st, ["Bool.rec" @[level] motive no yes c ["Eq.refl" @[1] ["Bool"] c]])
            }
            Form::Unlisted => return None,
        })
    }

    /// Whether `t` and `u` are written alike. The proofs in them are not
    /// compared: any two of one proposition are the same (`logic.prop`).
    pub fn alike(&mut self, t: Tm, u: Tm) -> bool {
        t == u || self.written(t) == self.written(u)
    }

    /// `t` without what terms written alike may differ in, so that two of
    /// them are one term here: the proofs in it, universe levels, and what
    /// follows from its other parts, as the type an `===` or an `if` is at.
    pub fn written(&mut self, t: Tm) -> Tm {
        let view = self.st.tm_view(t);
        match view {
            View::App { .. } | View::Const { .. } => {}
            View::Lam { .. } | View::Pi { .. } | View::IsBool { .. } => {}
            _ => return t,
        }
        if let Some(u) = self.written.get(&t) {
            return *u;
        }
        let u = match view {
            View::App { .. } => self.written_call(t),
            View::Const { name, .. } => {
                let levels = self.st.list(&[]);
                self.st.tm(View::Const { name, levels })
            }
            View::Lam { domain, body } => {
                let (domain, body) = (self.written(domain), self.written(body));
                mk::lam(self.st, domain, body)
            }
            View::Pi { domain, body } => {
                let (domain, body) = (self.written(domain), self.written(body));
                mk::pi(self.st, domain, body)
            }
            View::IsBool { t, value } => {
                let p = bool_eq(self.st, t, value);
                self.written(p)
            }
            _ => unreachable!("the forms above"),
        };
        self.written.insert(t, u);
        u
    }

    fn written_call(&mut self, t: Tm) -> Tm {
        if let Some((c, yes, no)) = conditional(self.st, t) {
            let [c, yes, no] = [c, yes, no].map(|t| self.written(t));
            return tm!(self.st, ["$if" c yes no]);
        }
        let (f, args) = mk::spine(self.st, t);
        let mut params = None;
        if let View::Const { name, .. } = self.st.tm_view(f) {
            params = Some((self.params(f), self.st.name(name) == "Eq"));
        }
        let f = self.written(f);
        let mut args = args;
        for (i, a) in args.iter_mut().enumerate() {
            let left_out = params.as_ref().is_some_and(|(params, same)| {
                params.proofs.get(i).is_some_and(|proof| *proof) || *same && i == 0
            });
            *a = match left_out {
                true => konst(self.st, "$any"),
                false => self.written(*a),
            };
        }
        mk::apps(self.st, f, args)
    }

    /// Whether the argument `i` of a call of `f` is a proof. Only a
    /// constant's parameters are known.
    pub fn is_proof(&mut self, f: Tm, i: usize) -> bool {
        let params = self.params_of(f);
        params.is_some_and(|params| params.proofs.get(i).is_some_and(|p| *p))
    }

    /// Whether the last argument of the call `t` is a proof.
    pub fn ends_in_proof(&mut self, t: Tm) -> bool {
        let last = arity(self.st, t).checked_sub(1);
        last.is_some_and(|last| self.is_proof(head(self.st, t), last))
    }

    /// Whether an argument of the call `t` is a proof.
    pub fn holds_proof(&mut self, t: Tm) -> bool {
        let given = arity(self.st, t);
        let params = self.params_of(head(self.st, t));
        params.is_some_and(|params| params.proofs.iter().take(given).any(|p| *p))
    }

    /// Whether `t` is `pattern` at values for the variables among `binders`
    /// that are no proofs, which join `set`. A `loose` match takes them from
    /// a term that differs in arguments that `pattern` fixes.
    pub fn matches(
        &mut self,
        pattern: Tm,
        t: Tm,
        binders: &[Binder],
        loose: bool,
        set: &mut Vec<(Tm, Tm)>,
    ) -> bool {
        if binders.iter().any(|b| b.var == pattern && !b.premise) {
            return match set.iter().find(|(x, _)| *x == pattern) {
                Some(&(_, v)) => self.alike(v, t),
                None => {
                    set.push((pattern, t));
                    true
                }
            };
        }
        let Some(((f, g), args)) = aligned(self.st, pattern, t) else {
            return self.alike(pattern, t);
        };
        if !self.matches(f, g, binders, loose, set) {
            return false;
        }
        args.into_iter().enumerate().all(|(i, (a, b))| {
            // two proofs of one proposition are the same
            if self.is_proof(f, i) || self.matches(a, b, binders, loose, set) {
                return true;
            }
            let found = |x: Tm| set.iter().any(|(y, _)| x == *y);
            let missing = |b: &Binder| !b.premise && !found(b.var) && occurs(self.st, b.var, a);
            loose && !binders.iter().any(missing)
        })
    }

    /// The first part of `t`, outermost and then leftmost, that `f` gives
    /// something for. It is asked once for each.
    pub fn first<T>(&mut self, t: Tm, f: &mut dyn FnMut(&mut Self, Tm) -> Option<T>) -> Option<T> {
        self.first_in(t, &mut FxMap::default(), f)
    }

    fn first_in<T>(
        &mut self,
        t: Tm,
        seen: &mut FxMap<Tm, ()>,
        f: &mut dyn FnMut(&mut Self, Tm) -> Option<T>,
    ) -> Option<T> {
        if seen.insert(t, ()).is_some() {
            return None;
        }
        if let Some(found) = f(self, t) {
            return Some(found);
        }
        let parts = self.parts(t);
        parts.into_iter().find_map(|t| self.first_in(t, seen, f))
    }

    /// The parts of `t` that are read, in order.
    fn parts(&mut self, t: Tm) -> Vec<Tm> {
        if let Some((c, yes, no)) = conditional(self.st, t) {
            return vec![c, yes, no];
        }
        if let (of, args) = mk::spine(self.st, t)
            && let View::Const { name, .. } = self.st.tm_view(of)
            && eliminates(self.st.name(name)).is_some()
            && let Some(of) = self.constructors(name)
        {
            // a `match`: what it is on, then its arms
            let arms = of.params + 1;
            let on = arms + of.each.len();
            let mut parts = args.get(on..).unwrap_or_default().to_vec();
            parts.extend(args.get(arms..on).unwrap_or_default());
            return parts;
        }
        if let Some(of) = projected_from(self.st, t) {
            return vec![of];
        }
        match self.st.tm_view(t) {
            // the calls in `g(a, b)` are `g(a, b)` and `g(a)`, and then
            // those of the arguments
            View::App { .. } => split_last(self.st, t).map_or(vec![], |(f, a)| vec![f, a]),
            View::Pi { domain, body } | View::Lam { domain, body } => vec![domain, body],
            View::IsBool { t, .. } | View::Field { t, .. } => vec![t],
            _ => vec![],
        }
    }

    /// `t`, a term in `l`, with each `left` of `e` replaced by its `right`,
    /// or none where there is no `left` in it.
    pub fn rewrite(&mut self, l: &Context, t: Tm, e: &Equation) -> Option<Rewrite> {
        self.replaced(l, t, e, false)
    }

    /// `t` with each `if` on the condition of `known`, which says what it
    /// is, replaced by the branch it takes. Elsewhere the condition stays:
    /// a branch may hold a proof from what it knows.
    pub fn decide(&mut self, l: &Context, t: Tm, known: &Equation) -> Option<Rewrite> {
        self.replaced(l, t, known, true)
    }

    fn replaced(&mut self, l: &Context, t: Tm, e: &Equation, ifs: bool) -> Option<Rewrite> {
        let open = Replacing::new(self, e, ifs)
            .term(&mut Cow::Borrowed(l), t)
            .ok()??;
        let r = Rewrite::of(self.st, open, e)?;
        Some(Rewrite {
            result: self.settle(r.result),
            ..r
        })
    }

    /// `f(args)` with the `left` of `e` that is its argument `i` replaced by
    /// its `right`.
    pub fn rewrite_argument(
        &mut self,
        l: &Context,
        (f, args): (Tm, &[Tm]),
        i: usize,
        e: &Equation,
    ) -> Option<Rewrite> {
        let params = self.params_of(f);
        let open = Replacing::new(self, e, false)
            .arguments(&mut Cow::Borrowed(l), (f, params), None, args, Some(i))
            .ok()??;
        Rewrite::of(self.st, open, e)
    }

    fn params_of(&mut self, f: Tm) -> Option<Rc<Params>> {
        match self.st.tm_view(f) {
            View::Const { .. } => Some(self.params(f)),
            _ => None,
        }
    }

    /// `t`, a term that the program states in `l`, as the steps take it.
    pub fn read(&mut self, l: &Context, t: Tm) -> Tm {
        let t = self.projected(l, t);
        self.settle(t)
    }

    /// `t` with each `if` and `match` on a known constructor taken, each
    /// field of a value written out read, and what a `let` or a parameter
    /// stands for put in its place: how it is written after evaluation.
    pub fn settle(&mut self, t: Tm) -> Tm {
        let view = self.st.tm_view(t);
        match view {
            View::LetE { .. } | View::App { .. } => {}
            View::Lam { .. } | View::Pi { .. } | View::IsBool { .. } => {}
            _ => return t,
        }
        if let Some(u) = self.settled.get(&t) {
            return *u;
        }
        let u = match view {
            View::LetE { value, body, .. } => {
                let t = instantiate(self.st, body, value);
                self.settle(t)
            }
            View::App { .. } => self.settled_call(t),
            View::Lam { domain, body } => {
                let (domain, body) = (self.settle(domain), self.settle(body));
                mk::lam(self.st, domain, body)
            }
            View::Pi { domain, body } => {
                let (domain, body) = (self.settle(domain), self.settle(body));
                mk::pi(self.st, domain, body)
            }
            View::IsBool { t, value } => {
                let t = self.settle(t);
                mk::is_bool(self.st, t, value)
            }
            _ => unreachable!("the forms above"),
        };
        self.settled.insert(t, u);
        u
    }

    fn settled_call(&mut self, t: Tm) -> Tm {
        let t = beta_head(self.st, t);
        if arity(self.st, t) == 0 {
            return self.settle(t);
        }
        // Slice models use the list recursor directly. Read the library's
        // structural map the same way so a lemma about project matches the
        // model of the slice after a borrow, at both element levels.
        const PROJECT: &str = "foundation::logical::project";
        if let Some((PROJECT, levels, args)) = spine(self.st, t)
            && args.len() == 4
            && let Some(body) = self.k.body(self.st, PROJECT)
            && let Some(body) = c::instantiate_levels(self.st, body, &levels)
        {
            let call = apps(self.st, body, &args);
            let expanded = beta_head(self.st, call);
            if head_const(self.st, expanded) == Some("List.rec") {
                return self.settle(expanded);
            }
        }
        if let Some(("Bool.rec", _, args)) = spine(self.st, t)
            && let [_, no, yes, value, rest @ ..] = args.as_slice()
            && let Some(value) = mk::as_const(self.st, *value)
        {
            let arm = if value == "Bool.true" { *yes } else { *no };
            let arm = apps(self.st, arm, rest);
            return self.settle(arm);
        }
        if let Some(arm) = self.iota(t) {
            return self.settle(arm);
        }
        let (f, args) = mk::spine(self.st, t);
        let f = self.settle(f);
        let args: TmIds = args.into_iter().map(|a| self.settle(a)).collect();
        for (part, i) in [("PSigma.fst", 2), ("PSigma.snd", 3)] {
            if mk::as_const(self.st, f) == Some(part)
                && let [_, _, of, rest @ ..] = &args[..]
                && let Some(made) = args_of::<4>(self.st, *of, "PSigma.mk")
            {
                // a field that is a function may be applied at once
                return apps(self.st, made[i], rest);
            }
        }
        // Reducing the arguments can expose the constructor of a nested
        // projection, for example the dictionary of a supertrait.
        let call = mk::apps(self.st, f, args);
        if call != t
            && let Some(arm) = self.iota(call)
        {
            return self.settle(arm);
        }
        call
    }
}

/// A term with `left` of an equation `left = right` replaced by `right`.
#[derive(Clone, Copy)]
pub(super) struct Rewrite {
    pub result: Tm,
    /// The term as a function of what stands for `left`, a `b` (index 1),
    /// and of a proof of `left = b` (index 0).
    motive: Tm,
}

impl Rewrite {
    /// The rewrite by `e` to `open`, a term over [`VALUE`] and [`EQUAL`].
    fn of(st: &mut Store, open: Tm, e: &Equation) -> Option<Self> {
        let sides = [(st.sym(VALUE), e.right), (st.sym(EQUAL), e.proof)];
        Some(Self {
            result: subst(st, open, &sides),
            motive: motive(st, open)?,
        })
    }

    /// The rewrite of a term that has this one in it, `within` under two
    /// binders. Its result is the caller's to state.
    pub fn map(self, within: impl FnOnce(Tm) -> Tm) -> Self {
        Self {
            motive: within(self.motive),
            ..self
        }
    }

    /// A proof of the result from `proof`, one of the term.
    pub fn forward(self, st: &mut Store, e: &Equation, proof: Tm) -> Tm {
        e.along().forward(st, self.motive, proof)
    }

    /// A proof of the term from `proof`, one of the result.
    pub fn back(self, st: &mut Store, e: &Equation, proof: Tm) -> Tm {
        back(st, self.motive, e, proof)
    }
}

/// A proof of `motive` at the left side of `e` from `proof`, one of it at
/// the right side.
fn back(st: &mut Store, motive: Tm, e: &Equation, proof: Tm) -> Tm {
    // along `right = b`, from which `left = b`
    let (value, equal) = (mk::bound(st, 1), mk::bound(st, 0));
    let states = e.at.eq(st, e.left, value);
    let along = e.at.along(e.right, value, equal);
    let same = along.forward(st, states, e.proof);
    let motive = map_free(st, motive, 0, &mut |st, i, depth| match i {
        0 => shift(st, same, depth),
        i => mk::bound(st, i + depth),
    });
    e.along().transport(st, motive, proof)
}

/// The locals that stand for what `left` becomes, and for the proof of
/// `left = value`, while a term is rewritten. No context has them.
const VALUE: &str = "$value";
const EQUAL: &str = "$equal";

/// `t` as a function of [`VALUE`] and [`EQUAL`].
fn motive(st: &mut Store, t: Tm) -> Option<Tm> {
    under(st, t, &[VALUE.to_string(), EQUAL.to_string()])
}

/// A term cannot be rewritten: a value in it has a type that would change.
struct Fixed;

/// The replacement of `left` of an equation by [`VALUE`] in a term.
///
/// A proof in the term may be of a proposition that names `left`, such as
/// that `i` is in range, in `xs[i]`. It is not looked into, since the facts
/// that it comes from do not change. It becomes the proof of what is needed
/// at [`VALUE`], along [`EQUAL`].
struct Replacing<'s, 'a, 'p> {
    logic: &'s mut Logic<'a, 'p>,
    e: &'s Equation,
    /// Only the conditions of `if`s are replaced.
    ifs: bool,
    /// `left` as [`Logic::written`].
    left: Tm,
    value: Tm,
    equal: Tm,
    /// [`Self::mentioned`] of what was asked for, and of its parts.
    mentions: FxMap<Id, bool>,
}

impl<'s, 'a, 'p> Replacing<'s, 'a, 'p> {
    fn new(logic: &'s mut Logic<'a, 'p>, e: &'s Equation, ifs: bool) -> Self {
        Self {
            left: logic.written(e.left),
            value: mk::var(logic.st, VALUE),
            equal: mk::var(logic.st, EQUAL),
            logic,
            e,
            ifs,
            mentions: FxMap::default(),
        }
    }

    fn is_left(&mut self, t: Tm) -> bool {
        self.logic.written(t) == self.left
    }

    /// Whether `t` itself is replaced, or the condition of the `if` it is.
    fn found(&mut self, t: Tm) -> bool {
        match self.ifs {
            false => self.is_left(t),
            true => conditional(self.logic.st, t).is_some_and(|(c, _, _)| self.is_left(c)),
        }
    }

    /// Whether the call `t` starts with one that is replaced itself, as
    /// `g(a, b)` does with `g(a)`.
    fn starts_with_left(&mut self, t: Tm) -> bool {
        let of = match self.ifs {
            false => arity(self.logic.st, self.e.left),
            true => IF_ARITY,
        };
        let (f, args) = mk::spine(self.logic.st, t);
        if of == 0 || args.len() <= of {
            return false;
        }
        let start = apps(self.logic.st, f, &args[..of]);
        self.found(start)
    }

    /// Whether something in `t` would be replaced.
    fn mentioned(&mut self, t: Tm) -> bool {
        self.mentioned_in(t.0)
    }

    /// [`Self::mentioned`] of a term, or of the shape in one.
    fn mentioned_in(&mut self, t: Id) -> bool {
        if let Some(known) = self.mentions.get(&t) {
            return *known;
        }
        let is_term = is_tm(self.logic.st, t);
        let mut mentions = is_term && (self.found(t.into()) || self.starts_with_left(t.into()));
        let mut parts = vec![];
        match is_term.then(|| projection(self.logic.st, t.into())) {
            Some(Some(of)) => parts.extend(of.into_iter().map(|t| t.0)),
            _ => self.logic.st.children(t, &mut |part| parts.push(part)),
        }
        for part in parts {
            mentions = mentions || self.mentioned_in(part);
        }
        self.mentions.insert(t, mentions);
        mentions
    }

    /// `t` with the replacements in it; none where there are none.
    fn term(&mut self, l: &mut Cow<'_, Context>, t: Tm) -> Result<Option<Tm>, Fixed> {
        if !self.mentioned(t) {
            return Ok(None);
        }
        if let Some(new) = self.whole(l, t)? {
            return Ok(Some(new));
        }
        match self.logic.st.tm_view(t) {
            View::App { .. } => self.call(l, t),
            View::Lam { domain, body } => {
                let new = self.binder(l, domain, body)?;
                Ok(new.map(|(domain, body)| mk::lam(self.logic.st, domain, body)))
            }
            View::Pi { domain, body } => {
                let new = self.binder(l, domain, body)?;
                Ok(new.map(|(domain, body)| mk::pi(self.logic.st, domain, body)))
            }
            View::IsBool { t, value } => {
                let new = self.term(l, t)?;
                Ok(new.map(|t| mk::is_bool(self.logic.st, t, value)))
            }
            View::Field { t, f } => {
                let new = self.term(l, t)?;
                Ok(new.map(|t| self.logic.st.tm(View::Field { t, f })))
            }
            View::Model { t, r } => {
                let new = self.term(l, t)?;
                Ok(new.map(|t| mk::model(self.logic.st, t, r)))
            }
            _ => Err(Fixed),
        }
    }

    /// What replaces `t` itself, if anything does.
    fn whole(&mut self, l: &mut Cow<'_, Context>, t: Tm) -> Result<Option<Tm>, Fixed> {
        if !self.found(t) {
            return Ok(None);
        }
        if !self.ifs {
            return Ok(Some(self.value));
        }
        // the branches, given the condition and what it is
        let (rec, args) = mk::spine(self.logic.st, t);
        let [motive, no, yes, ..] = args[..] else {
            unreachable!("an `if` has two branches");
        };
        let f = apps(self.logic.st, rec, &[motive, no, yes]);
        let f = self.term(l, f)?.unwrap_or(f);
        Ok(Some(apps(self.logic.st, f, &[self.value, self.equal])))
    }

    /// The replacements in a call that is not itself replaced.
    fn call(&mut self, l: &mut Cow<'_, Context>, t: Tm) -> Result<Option<Tm>, Fixed> {
        let mut args = vec![];
        let (mut f, mut new) = (t, None);
        let mut read = false;
        while new.is_none()
            && let Some((g, a)) = split_last(self.logic.st, f)
        {
            read = projected_from(self.logic.st, f).is_some();
            if read {
                new = self.projection(l, f)?;
                break;
            }
            // `g(a)` may be replaced in `g(a, b)`
            new = self.whole(l, g)?;
            args.push(a);
            f = g;
        }
        args.reverse();
        let mut params = None;
        if new.is_none() && !read {
            params = self.logic.params_of(f);
            if params.is_none() {
                new = self.term(l, f)?;
            }
        }
        self.arguments(l, (f, params), new, &args, None)
    }

    /// The replacements in the field `t` of a struct: those in the struct.
    /// The pairs are written with their types, which say which struct it is.
    /// A type names the struct again where it depends on a field before it,
    /// so it goes along with the struct and is not looked into.
    fn projection(&mut self, l: &mut Cow<'_, Context>, t: Tm) -> Result<Option<Tm>, Fixed> {
        let mut of = t;
        let mut new = None;
        while new.is_none()
            && let Some(from) = projected_from(self.logic.st, of)
        {
            of = from;
            new = self.whole(l, of)?;
        }
        if new.is_none() {
            new = self.term(l, of)?;
        }
        let Some(new) = new else {
            return Ok(None);
        };
        let st = &mut *self.logic.st;
        let read = abstract_term(st, t, of, 0).ok_or(Fixed)?;
        Ok(Some(instantiate(st, read, new)))
    }

    /// The call of `f` at `args` with the replacements in it, `new` for `f`,
    /// or with argument `only` replaced alone.
    fn arguments(
        &mut self,
        l: &mut Cow<'_, Context>,
        (f, params): (Tm, Option<Rc<Params>>),
        new: Option<Tm>,
        args: &[Tm],
        only: Option<usize>,
    ) -> Result<Option<Tm>, Fixed> {
        let mut any = new.is_some();
        let mut call = new.unwrap_or(f);
        let mut replaced = vec![];
        for (i, &a) in args.iter().enumerate() {
            let known = params.as_ref().filter(|params| i < params.proofs.len());
            let (moves, open) = match known {
                Some(params) => (params.names[i].iter().any(|j| replaced[*j]), params.any[i]),
                // what is called may give a function of any type
                None => (any, true),
            };
            let new = if only == Some(i) {
                Some(self.value)
            } else if moves || open && only.is_none() && self.mentioned(a) {
                self.typed(l, call, a, only.is_none())?
            } else if only.is_some() || open || known.is_some_and(|params| params.proofs[i]) {
                None
            } else {
                self.term(l, a)?
            };
            any |= new.is_some();
            replaced.push(new.is_some());
            call = mk::app(self.logic.st, call, new.unwrap_or(a));
        }
        Ok(any.then_some(call))
    }

    /// Whether `t` names what stands for `left` now.
    fn moved(&self, t: Tm) -> bool {
        let st = &*self.logic.st;
        occurs(st, self.value, t) || occurs(st, self.equal, t)
    }

    /// The argument `a` of `f`, a term with replacements that may need it of
    /// another type now. A value is replaced `inside`.
    fn typed(
        &mut self,
        l: &mut Cow<'_, Context>,
        f: Tm,
        a: Tm,
        inside: bool,
    ) -> Result<Option<Tm>, Fixed> {
        let (at, left, value) = (self.e.at, self.e.left, self.value);
        let states = at.eq(self.logic.st, left, value);
        let known = [(VALUE, prop(at.ty)), (EQUAL, prop(states))];
        l.to_mut().extend(known.map(|(x, ty)| (x.to_string(), ty)));
        let of = self.logic.type_of(l, f);
        let of = of.map(|(ty, _)| beta_head(self.logic.st, ty));
        let needed = match of.map(|ty| self.logic.st.tm_view(ty)) {
            Some(View::Pi { domain, .. }) => Some((domain, self.logic.is_prop(l, domain))),
            _ => None,
        };
        let before = l.len() - 2;
        l.to_mut().truncate(before);
        let (needed, is_prop) = needed.ok_or(Fixed)?;
        let moved = self.moved(needed);
        if is_prop {
            if !moved {
                return Ok(None);
            }
            let body = motive(self.logic.st, needed).ok_or(Fixed)?;
            let along = at.along(left, value, self.equal);
            return Ok(Some(along.forward(self.logic.st, body, a)));
        }
        let new = match inside {
            true => self.term(l, a)?,
            false => None,
        };
        let is_var = matches!(self.logic.st.tm_view(a), View::Var { .. });
        if moved && new.is_none() && (!inside || is_var) {
            return Err(Fixed);
        }
        Ok(new)
    }

    /// The replacements in the parts of a `Lam` or `Pi`.
    fn binder(
        &mut self,
        l: &mut Cow<'_, Context>,
        domain: Tm,
        body: Tm,
    ) -> Result<Option<(Tm, Tm)>, Fixed> {
        let new = self.term(l, domain)?;
        if new.is_none() && !self.mentioned(body) {
            return Ok(None);
        }
        let x = format!("$under{}", l.len());
        let var = mk::var(self.logic.st, &x);
        let open = instantiate(self.logic.st, body, var);
        l.to_mut().push((x.clone(), prop(domain)));
        let inside = self.term(l, open);
        let is_prop = new.is_some() && self.logic.is_prop(l, domain);
        l.to_mut().pop();
        let mut inside = inside?.unwrap_or(open);
        let st = &mut *self.logic.st;
        if let Some(new) = new
            && occurs(st, var, inside)
        {
            // the proofs in the body are from what the binder gave
            if !is_prop {
                return Err(Fixed);
            }
            let e = Equation {
                right: self.value,
                proof: self.equal,
                ..*self.e
            };
            let new = motive(st, new).ok_or(Fixed)?;
            let given = back(st, new, &e, var);
            let x = st.sym(&x);
            inside = subst(st, inside, &[(x, given)]);
        }
        let body = bind_var(st, inside, &x).ok_or(Fixed)?;
        Ok(Some((new.unwrap_or(domain), body)))
    }
}
