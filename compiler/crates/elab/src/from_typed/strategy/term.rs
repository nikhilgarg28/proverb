//! Terms as a strategy sees them (`logic.strategy.term`), and the rewrites
//! and comparisons that its steps are made of.

use std::borrow::Cow;
use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{apps, eq, lam, pi, var};
use proverb_store::terms::Store;
use proverb_syntax::hash::FastMap;

use c::TmTree as Tm;

use super::super::binding;
use super::super::holes::{instantiate, map_free, shift};
use super::super::opening::{self, Constructors};
use super::super::search::{beta_head, forward, has_type, prop, spine, transport};
use super::Equation;

pub(super) type Context = Vec<(String, c::LogicalTy)>;

/// The local that stands for what an `if` knows in its branches, where a
/// branch is read by itself. No context has it, so nothing is proved of a
/// term that mentions it.
const HELD: &str = "$held";

/// How a term is written.
pub(super) enum Form {
    Local(String),
    Bound(u32),
    Number(String),
    /// A constant at its type arguments, which are not written.
    Name(Tm),
    Call(Tm, Tm),
    Same(Tm, Tm),
    If(Tm, Tm, Tm),
    Both(Tm, Tm),
    Forall(Tm, Tm),
    Unlisted,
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
}

/// The kernel's questions as a run asks them.
pub(super) struct Logic<'a, 'p> {
    pub k: &'a c::kernel::Kernel<'p>,
    pub st: &'a mut Store,
    params: FastMap<String, Rc<Params>>,
}

pub(super) fn konst(name: &str) -> Tm {
    c::tree::c(name, &[])
}

pub(super) fn boolean(b: bool) -> Tm {
    konst(if b { "Bool.true" } else { "Bool.false" })
}

/// `t = value`, for a condition `t`.
pub(super) fn is(t: &Tm, value: bool) -> Tm {
    eq(c::tree::bool_ty(), t.clone(), boolean(value))
}

/// No binder around `t` is mentioned in it.
pub(super) fn closed(t: &Tm) -> bool {
    let mut mentions = false;
    let seen = binding::visit(t, 0, &mut |u, depth| {
        mentions |= matches!(u, Tm::Bound { i } if *i >= depth);
        mentions
    });
    seen.is_some() && !mentions
}

/// How many nodes `t` has.
pub(super) fn size(t: &Tm) -> u64 {
    let mut n = 0;
    let _ = binding::visit(t, 0, &mut |_, _| {
        n += 1;
        false
    });
    n
}

/// What is called in `t`, and with how many arguments.
pub(super) fn head(mut t: &Tm) -> (&Tm, usize) {
    let mut n = 0;
    while let Tm::App { f, .. } = t {
        t = f;
        n += 1;
    }
    (t, n)
}

/// `if c { yes } else { no }` as `logic.if` writes it, by its parts: the
/// condition, and the branches under what the condition is there.
pub(super) fn conditional(t: &Tm) -> Option<(&Tm, &Tm, &Tm)> {
    if !matches!(head(t), (Tm::Const { name, .. }, 5) if name == "Bool.rec") {
        return None;
    }
    let (_, _, args) = spine(t)?;
    let &[_, no, yes, c, _] = args.as_slice() else {
        return None;
    };
    match (yes, no) {
        (Tm::Lam { body: yes, .. }, Tm::Lam { body: no, .. }) => Some((c, yes, no)),
        _ => None,
    }
}

impl<'a, 'p> Logic<'a, 'p> {
    pub fn new(k: &'a c::kernel::Kernel<'p>, st: &'a mut Store) -> Self {
        Self {
            k,
            st,
            params: FastMap::default(),
        }
    }

    pub fn constructors(&self, ty: &str) -> Option<Constructors> {
        self.k.inductive(ty).map(Constructors::of_inductive)
    }

    /// The type of `t`, and the universe that is in.
    pub fn type_of(&mut self, l: &Context, t: &Tm) -> Option<(Tm, u32)> {
        let t = c::tree::id(self.st, t);
        let (ty, level) = self.k.type_of(self.st, l, &t)?;
        Some((c::tree::tree(self.st, ty), level))
    }

    pub fn has_type(&mut self, l: &Context, t: &Tm, ty: &Tm) -> bool {
        let ty = prop(self.st, ty);
        has_type(self.k, self.st, l, t, &ty)
    }

    pub fn is_prop(&mut self, l: &Context, p: &Tm) -> bool {
        match p {
            Tm::IsBool { .. } => return true,
            Tm::Sort { .. } => return false,
            _ => {}
        }
        match spine(p) {
            Some(("And" | "Or" | "Eq" | "False" | "True" | "Nat.le", _, _)) => true,
            Some(("Nat" | "Bool" | "Int", _, _)) => false,
            _ => self.has_type(l, p, &Tm::Sort { u: 0 }),
        }
    }

    fn params(&mut self, constant: &Tm) -> Rc<Params> {
        let Tm::Const { name, .. } = constant else {
            unreachable!("the head of a call of a constant")
        };
        if let Some(p) = self.params.get(name) {
            return p.clone();
        }
        let mut l = vec![];
        let mut params = Params {
            hidden: 0,
            proofs: vec![],
            names: vec![],
            any: vec![],
        };
        let mut ty = self.type_of(&l, constant).map(|(ty, _)| ty);
        while let Some(Tm::Pi { domain, body }) = ty {
            let witness = spine(&domain).is_some_and(|(h, _, _)| h.ends_with(".interface"));
            let of_types = matches!(*domain, Tm::Sort { u } if u > 0);
            if params.hidden == l.len() && (witness || of_types) {
                params.hidden += 1;
            }
            params.proofs.push(self.is_prop(&l, &domain));
            let names = (0..l.len()).filter(|i| domain.any_var(&|x| x == l[*i].0));
            params.names.push(names.collect());
            params.any.push(matches!(head(&domain).0, Tm::Var { .. }));
            let x = format!("$param{}", l.len());
            ty = Some(instantiate(&body, &var(&x)));
            l.push((x, prop(self.st, &domain)));
        }
        let params = Rc::new(params);
        self.params.insert(name.clone(), params.clone());
        params
    }

    pub fn form(&mut self, t: &Tm) -> Form {
        let branch = |b: &Tm| instantiate(b, &var(HELD));
        match t {
            Tm::Var { x } => return Form::Local(x.clone()),
            Tm::Bound { i } => return Form::Bound(*i),
            Tm::Nat { n } => return Form::Number(n.clone()),
            Tm::Const { .. } => return Form::Name(t.clone()),
            Tm::Pi { domain, body } => return Form::Forall((**domain).clone(), (**body).clone()),
            Tm::IsBool { t, value } => return Form::Same((**t).clone(), boolean(*value)),
            _ => {}
        }
        if let Some((c, yes, no)) = conditional(t) {
            return Form::If(c.clone(), branch(yes), branch(no));
        }
        let Tm::App { f, a } = t else {
            return Form::Unlisted;
        };
        let Some((name, levels, args)) = spine(t) else {
            let mut head = &**f;
            while let Tm::App { f, .. } = head {
                head = f;
            }
            return match head {
                Tm::Var { .. } | Tm::Bound { .. } => Form::Call((**f).clone(), (**a).clone()),
                _ => Form::Unlisted,
            };
        };
        match (name, args.as_slice()) {
            ("Eq", &[_, a, b]) => return Form::Same(a.clone(), b.clone()),
            ("And", &[p, q]) => return Form::Both(p.clone(), q.clone()),
            _ if name.ends_with(".rec") || name.starts_with("PSigma") => return Form::Unlisted,
            _ => {}
        }
        if args.len() <= self.params(&c::tree::c(name, levels)).hidden {
            return Form::Name(t.clone());
        }
        Form::Call((**f).clone(), (**a).clone())
    }

    /// The term written in this form; none where its parts have no type
    /// that the form needs.
    pub fn build(&mut self, l: &Context, form: Form) -> Option<Tm> {
        Some(match form {
            Form::Local(x) => var(&x),
            Form::Bound(i) => Tm::Bound { i },
            Form::Number(n) => Tm::Nat { n },
            Form::Name(t) => t,
            Form::Call(f, a) => c::tree::app(f, a),
            Form::Same(a, b) => {
                let (ty, level) = self.type_of(l, &a)?;
                apps(c::tree::c("Eq", &[level]), [ty, a, b])
            }
            Form::Both(p, q) => apps(konst("And"), [p, q]),
            Form::Forall(a, p) => pi(a, p),
            Form::If(c, yes, no) => {
                let (ty, level) = self.type_of(l, &yes)?;
                let branch = |holds, body: &Tm| {
                    let fact = Tm::IsBool {
                        t: Box::new(c.clone()),
                        value: holds,
                    };
                    Some(lam(fact, binding::var(shift(body, 1), HELD)?))
                };
                let same = eq(c::tree::bool_ty(), shift(&c, 1), Tm::Bound { i: 0 });
                let motive = lam(c::tree::bool_ty(), pi(same, shift(&ty, 2)));
                let refl = apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), c.clone()]);
                let (no, yes) = (branch(false, &no)?, branch(true, &yes)?);
                apps(c::tree::c("Bool.rec", &[level]), [motive, no, yes, c, refl])
            }
            Form::Unlisted => return None,
        })
    }

    /// Whether `t` and `u` are written alike. The proofs in them are not
    /// compared: any two of one proposition are the same (`logic.prop`).
    pub fn alike(&mut self, t: &Tm, u: &Tm) -> bool {
        let ((f, n), (g, m)) = (head(t), head(u));
        if let (Tm::Const { name, .. }, Tm::Const { name: other, .. }) = (f, g) {
            return n == m && name == other && (t == u || self.arguments_alike(f, n, t, u));
        }
        match (t, u) {
            (Tm::App { f, a }, Tm::App { f: g, a: b }) => self.alike(f, g) && self.alike(a, b),
            (Tm::Lam { domain, body }, Tm::Lam { domain: d, body: b })
            | (Tm::Pi { domain, body }, Tm::Pi { domain: d, body: b }) => {
                self.alike(domain, d) && self.alike(body, b)
            }
            (Tm::IsBool { .. }, _) | (_, Tm::IsBool { .. }) => {
                let (t, u) = (plain(t), plain(u));
                match (&t, &u) {
                    (Tm::IsBool { .. }, _) | (_, Tm::IsBool { .. }) => false,
                    _ => self.alike(&t, &u),
                }
            }
            _ => t == u,
        }
    }

    /// Whether the calls `t` and `u` of the constant `f` have their `n`
    /// arguments alike.
    fn arguments_alike(&mut self, f: &Tm, n: usize, mut t: &Tm, mut u: &Tm) -> bool {
        // the types that `===` and `if` are at follow from their parts
        if let (Some((c, a, b)), Some((d, x, y))) = (conditional(t), conditional(u)) {
            return self.alike(c, d) && self.alike(a, x) && self.alike(b, y);
        }
        let from = usize::from(matches!(f, Tm::Const { name, .. } if name == "Eq"));
        for i in (from..n).rev() {
            let (Tm::App { f: g, a }, Tm::App { f: h, a: b }) = (t, u) else {
                unreachable!("calls with {n} arguments");
            };
            if !self.alike(a, b) && !self.is_proof(f, i) {
                return false;
            }
            (t, u) = (g, h);
        }
        true
    }

    /// Whether the argument `i` of a call of the constant `f` is a proof.
    pub fn is_proof(&mut self, f: &Tm, i: usize) -> bool {
        self.params(f).proofs.get(i).is_some_and(|p| *p)
    }

    /// Whether the last argument of the call `t` is a proof.
    pub fn holds_proof(&mut self, t: &Tm) -> bool {
        match head(t) {
            (f @ Tm::Const { .. }, n @ 1..) => self.is_proof(f, n - 1),
            _ => false,
        }
    }

    /// Whether `t` is `pattern` at values for the variables among `binders`
    /// that are no proofs, which join `set`. A `loose` match takes them from
    /// a term that differs in arguments that `pattern` fixes.
    pub fn matches(
        &mut self,
        pattern: &Tm,
        t: &Tm,
        binders: &[(String, Tm, bool)],
        loose: bool,
        set: &mut Vec<(String, Tm)>,
    ) -> bool {
        let variable = |x: &str| binders.iter().any(|(y, _, proof)| x == y && !proof);
        if let Tm::Var { x } = pattern
            && variable(x)
        {
            return match set.iter().find(|(y, _)| x == y) {
                Some((_, v)) => {
                    let v = v.clone();
                    self.alike(&v, t)
                }
                None => {
                    set.push((x.clone(), t.clone()));
                    true
                }
            };
        }
        match (pattern, t) {
            (Tm::App { f, a }, Tm::App { f: g, a: b }) => {
                if !self.matches(f, g, binders, loose, set) {
                    return false;
                }
                // two proofs of one proposition are the same
                if self.holds_proof(pattern) || self.matches(a, b, binders, loose, set) {
                    return true;
                }
                let found = |x: &str| set.iter().any(|(y, _)| x == y);
                loose && !a.any_var(&|x| variable(x) && !found(x))
            }
            _ => self.alike(pattern, t),
        }
    }

    /// The first part of `t`, outermost and then leftmost, that `f` gives
    /// something for.
    pub fn first<T>(
        &mut self,
        t: &Tm,
        f: &mut dyn FnMut(&mut Self, &Tm) -> Option<T>,
    ) -> Option<T> {
        if let Some(found) = f(self, t) {
            return Some(found);
        }
        if let Some((c, yes, no)) = conditional(t) {
            return self
                .first(c, f)
                .or_else(|| self.first(yes, f))
                .or_else(|| self.first(no, f));
        }
        if let Some((name, _, args)) = spine(t)
            && let Some(ty) = name.strip_suffix(".rec")
            && let Some(of) = self.constructors(ty)
        {
            // a `match`: what it is on, then its arms
            let arms = of.params + 1;
            let on = arms + of.each.len();
            let parts = args.get(on..).into_iter().flatten();
            let parts = parts.chain(args.get(arms..on).into_iter().flatten());
            return parts.copied().find_map(|t| self.first(t, f));
        }
        match t {
            Tm::App { f: g, a } => {
                // the calls in `g(a, b)` are `g(a, b)` and `g(a)`, and then
                // those of the arguments
                self.first(g, f).or_else(|| self.first(a, f))
            }
            Tm::Pi { domain, body } | Tm::Lam { domain, body } => {
                self.first(domain, f).or_else(|| self.first(body, f))
            }
            Tm::IsBool { t, .. } | Tm::Field { t, .. } => self.first(t, f),
            _ => None,
        }
    }

    /// `t`, a term in `l`, with each `left` of `e` replaced by its `right`,
    /// or none where there is no `left` in it.
    pub fn rewrite(&mut self, l: &Context, t: &Tm, e: &Equation) -> Option<Rewrite> {
        self.replaced(l, t, e, false)
    }

    /// `t` with each `if` on the condition of `known`, which says what it
    /// is, replaced by the branch it takes. Elsewhere the condition stays:
    /// a branch may hold a proof from what it knows.
    pub fn decide(&mut self, l: &Context, t: &Tm, known: &Equation) -> Option<Rewrite> {
        self.replaced(l, t, known, true)
    }

    fn replaced(&mut self, l: &Context, t: &Tm, e: &Equation, ifs: bool) -> Option<Rewrite> {
        let mut l = Cow::Borrowed(l);
        let mut replacing = Replacing {
            logic: self,
            e,
            ifs,
        };
        let r = Rewrite::of(replacing.term(&mut l, t).ok()??, e)?;
        Some(Rewrite {
            result: self.settle(&r.result),
            ..r
        })
    }

    /// `f(args)` with the `left` of `e` that is its argument `i` replaced by
    /// its `right`.
    pub fn rewrite_argument(
        &mut self,
        l: &Context,
        (f, args): (&Tm, &[&Tm]),
        i: usize,
        e: &Equation,
    ) -> Option<Rewrite> {
        let mut l = Cow::Borrowed(l);
        let params = matches!(f, Tm::Const { .. }).then(|| self.params(f));
        let mut replacing = Replacing {
            logic: self,
            e,
            ifs: false,
        };
        let open = replacing.arguments(&mut l, (f, params), None, args, Some(i));
        Rewrite::of(open.ok()??, e)
    }

    /// `t` with each `if` and `match` on a known constructor taken, and
    /// what a `let` or a parameter stands for put in its place: how it is
    /// written after evaluation.
    pub fn settle(&mut self, t: &Tm) -> Tm {
        let go = |s: &mut Self, t: &Tm| Box::new(s.settle(t));
        match t {
            Tm::LetE { value, body, .. } => self.settle(&instantiate(body, value)),
            Tm::App { .. } => {
                let t = beta_head(t.clone());
                if matches!(t, Tm::LetE { .. }) {
                    return self.settle(&t);
                }
                if let Some(("Bool.rec", _, args)) = spine(&t)
                    && args.len() > 3
                    && let Tm::Const { name, .. } = args[3]
                {
                    let arm = if name == "Bool.true" {
                        args[2]
                    } else {
                        args[1]
                    };
                    let arm = apps(arm.clone(), args[4..].iter().map(|a| (*a).clone()));
                    return self.settle(&arm);
                }
                let (k, taken) = (self.k, &t);
                let arm = opening::iota(
                    &mut |ty| k.inductive(ty).map(Constructors::of_inductive),
                    taken,
                );
                match (arm, t) {
                    (Some(arm), _) => self.settle(&arm),
                    (None, Tm::App { f, a }) => Tm::App {
                        f: go(self, &f),
                        a: go(self, &a),
                    },
                    (None, t) => self.settle(&t),
                }
            }
            Tm::Lam { domain, body } => Tm::Lam {
                domain: go(self, domain),
                body: go(self, body),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: go(self, domain),
                body: go(self, body),
            },
            Tm::IsBool { t, value } => Tm::IsBool {
                t: go(self, t),
                value: *value,
            },
            _ => t.clone(),
        }
    }
}

/// A term with `left` of an equation `left = right` replaced by `right`.
pub(super) struct Rewrite {
    pub result: Tm,
    /// The term as a function of what stands for `left`, a `b` (index 1),
    /// and of a proof of `left = b` (index 0).
    motive: Tm,
}

impl Rewrite {
    /// The rewrite by `e` to `open`, a term over [`VALUE`] and [`EQUAL`].
    fn of(open: Tm, e: &Equation) -> Option<Self> {
        let sides = [
            (VALUE.to_string(), e.right.clone()),
            (EQUAL.to_string(), e.proof.clone()),
        ];
        Some(Self {
            result: open.subst(&sides),
            motive: motive(open)?,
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
    pub fn forward(self, e: &Equation, proof: Tm) -> Tm {
        forward(&e.ty, &e.left, &e.right, &e.proof, self.motive, proof)
    }

    /// A proof of the term from `proof`, one of the result.
    pub fn back(&self, e: &Equation, proof: Tm) -> Tm {
        back(&self.motive, e, proof)
    }
}

/// A proof of `motive` at the left side of `e` from `proof`, one of it at
/// the right side.
fn back(motive: &Tm, e: &Equation, proof: Tm) -> Tm {
    // along `right = b`, from which `left = b`
    let (b, h) = (Tm::Bound { i: 1 }, Tm::Bound { i: 0 });
    let same = eq(e.ty.clone(), e.left.clone(), Tm::Bound { i: 1 });
    let same = forward(&e.ty, &e.right, &b, &h, same, e.proof.clone());
    let motive = map_free(motive, 0, &|i, depth| match i {
        0 => shift(&same, depth),
        i => Tm::Bound { i: i + depth },
    });
    transport(&e.ty, &e.left, &e.right, &e.proof, motive, proof)
}

/// The locals that stand for what `left` becomes, and for the proof of
/// `left = value`, while a term is rewritten. No context has them.
const VALUE: &str = "$value";
const EQUAL: &str = "$equal";

/// `t` as a function of [`VALUE`] and [`EQUAL`].
fn motive(t: Tm) -> Option<Tm> {
    binding::under(t, &[VALUE.to_string(), EQUAL.to_string()])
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
}

impl Replacing<'_, '_, '_> {
    /// `t` with the replacements in it; none where there are none.
    fn term(&mut self, l: &mut Cow<'_, Context>, t: &Tm) -> Result<Option<Tm>, Fixed> {
        if let Some(new) = self.whole(l, t)? {
            return Ok(Some(new));
        }
        match t {
            Tm::App { .. } => self.call(l, t),
            Tm::Lam { domain, body } => Ok(self
                .binder(l, domain, body)?
                .map(|(domain, body)| lam(domain, body))),
            Tm::Pi { domain, body } => Ok(self
                .binder(l, domain, body)?
                .map(|(domain, body)| pi(domain, body))),
            Tm::IsBool { t, value } => Ok(self.term(l, t)?.map(|t| Tm::IsBool {
                t: Box::new(t),
                value: *value,
            })),
            Tm::Field { t, f } => Ok(self.term(l, t)?.map(|t| Tm::Field {
                t: Box::new(t),
                f: f.clone(),
            })),
            Tm::Model { t, r } => Ok(self.term(l, t)?.map(|t| Tm::Model {
                t: Box::new(t),
                r: r.clone(),
            })),
            _ if self.mentioned(t) => Err(Fixed),
            _ => Ok(None),
        }
    }

    /// What replaces `t` itself, if anything does.
    fn whole(&mut self, l: &mut Cow<'_, Context>, t: &Tm) -> Result<Option<Tm>, Fixed> {
        if !self.ifs {
            return Ok(self.logic.alike(t, &self.e.left).then(|| var(VALUE)));
        }
        let Some((c, _, _)) = conditional(t) else {
            return Ok(None);
        };
        if !self.logic.alike(c, &self.e.left) {
            return Ok(None);
        }
        // the branches, given the condition and what it is
        let mut f = t;
        for _ in 0..2 {
            let Tm::App { f: g, .. } = f else {
                unreachable!("an `if` is given its condition and what it is")
            };
            f = g;
        }
        let f = self.term(l, f)?.unwrap_or_else(|| f.clone());
        Ok(Some(apps(f, [var(VALUE), var(EQUAL)])))
    }

    /// Whether something in `t` would be replaced.
    fn mentioned(&mut self, t: &Tm) -> bool {
        let mut found = false;
        let seen = binding::visit(t, 0, &mut |u, _| {
            found = found
                || match self.ifs {
                    false => self.logic.alike(u, &self.e.left),
                    true => {
                        conditional(u).is_some_and(|(c, _, _)| self.logic.alike(c, &self.e.left))
                    }
                };
            found
        });
        found || seen.is_none()
    }

    /// The replacements in a call that is not itself replaced.
    fn call(&mut self, l: &mut Cow<'_, Context>, t: &Tm) -> Result<Option<Tm>, Fixed> {
        let mut args = vec![];
        let (mut f, mut new) = (t, None);
        while new.is_none()
            && let Tm::App { f: g, a } = f
        {
            // `g(a)` may be replaced in `g(a, b)`
            new = self.whole(l, g)?;
            args.push(&**a);
            f = g;
        }
        args.reverse();
        let params = match (&new, f) {
            (None, Tm::Const { .. }) => Some(self.logic.params(f)),
            (None, _) => {
                new = self.term(l, f)?;
                None
            }
            _ => None,
        };
        self.arguments(l, (f, params), new, &args, None)
    }

    /// The call of `f` at `args` with the replacements in it, `new` for `f`,
    /// or with argument `only` replaced alone.
    fn arguments(
        &mut self,
        l: &mut Cow<'_, Context>,
        (f, params): (&Tm, Option<Rc<Params>>),
        new: Option<Tm>,
        args: &[&Tm],
        only: Option<usize>,
    ) -> Result<Option<Tm>, Fixed> {
        let mut any = new.is_some();
        let mut call = new.unwrap_or_else(|| f.clone());
        let mut replaced = vec![];
        for (i, &a) in args.iter().enumerate() {
            let known = params.as_ref().filter(|params| i < params.proofs.len());
            let (moves, open) = match known {
                Some(params) => (params.names[i].iter().any(|j| replaced[*j]), params.any[i]),
                // what is called may give a function of any type
                None => (any, true),
            };
            let new = if only == Some(i) {
                Some(var(VALUE))
            } else if moves || open && only.is_none() && self.mentioned(a) {
                self.typed(l, &call, a, only.is_none())?
            } else if only.is_some() || open || known.is_some_and(|params| params.proofs[i]) {
                None
            } else {
                self.term(l, a)?
            };
            any |= new.is_some();
            replaced.push(new.is_some());
            call = c::tree::app(call, new.unwrap_or_else(|| a.clone()));
        }
        Ok(any.then_some(call))
    }

    /// The argument `a` of `f`, a term with replacements that may need it of
    /// another type now. A value is replaced `inside`.
    fn typed(
        &mut self,
        l: &mut Cow<'_, Context>,
        f: &Tm,
        a: &Tm,
        inside: bool,
    ) -> Result<Option<Tm>, Fixed> {
        let (e, b, h) = (self.e, var(VALUE), var(EQUAL));
        let states = eq(e.ty.clone(), e.left.clone(), b.clone());
        let st = &mut *self.logic.st;
        let known = [(VALUE, prop(st, &e.ty)), (EQUAL, prop(st, &states))];
        l.to_mut().extend(known.map(|(x, ty)| (x.to_string(), ty)));
        let ty = self.logic.type_of(l, f).map(|(ty, _)| beta_head(ty));
        let needed = match ty {
            Some(Tm::Pi { domain, .. }) => {
                let is_prop = self.logic.is_prop(l, &domain);
                Some((*domain, is_prop))
            }
            _ => None,
        };
        let before = l.len() - 2;
        l.to_mut().truncate(before);
        let (needed, is_prop) = needed.ok_or(Fixed)?;
        let moved = needed.any_var(&|x| x == VALUE || x == EQUAL);
        if is_prop {
            let needed = moved.then(|| motive(needed).ok_or(Fixed)).transpose()?;
            return Ok(needed.map(|p| forward(&e.ty, &e.left, &b, &h, p, a.clone())));
        }
        let new = match inside {
            true => self.term(l, a)?,
            false => None,
        };
        let same = new.is_none() && (!inside || matches!(a, Tm::Var { .. }));
        if moved && same {
            return Err(Fixed);
        }
        Ok(new)
    }

    /// The replacements in the parts of a `Lam` or `Pi`.
    fn binder(
        &mut self,
        l: &mut Cow<'_, Context>,
        domain: &Tm,
        body: &Tm,
    ) -> Result<Option<(Tm, Tm)>, Fixed> {
        let new = self.term(l, domain)?;
        if new.is_none() && !self.mentioned(body) {
            return Ok(None);
        }
        let x = format!("$under{}", l.len());
        let open = instantiate(body, &var(&x));
        l.to_mut().push((x.clone(), prop(self.logic.st, domain)));
        let inside = self.term(l, &open);
        let is_prop = new.is_some() && self.logic.is_prop(l, domain);
        l.to_mut().pop();
        let mut inside = inside?.unwrap_or(open);
        if let Some(new) = &new
            && inside.any_var(&|y| y == x)
        {
            // the proofs in the body are from what the binder gave
            if !is_prop {
                return Err(Fixed);
            }
            let e = Equation {
                right: var(VALUE),
                proof: var(EQUAL),
                ..self.e.clone()
            };
            let given = back(&motive(new.clone()).ok_or(Fixed)?, &e, var(&x));
            inside = inside.subst(&[(x.clone(), given)]);
        }
        let body = binding::var(inside, &x).ok_or(Fixed)?;
        Ok(Some((new.unwrap_or_else(|| domain.clone()), body)))
    }
}

/// `t = value` where `t` is known to be `value`, for any other `t` itself.
fn plain(t: &Tm) -> Tm {
    match t {
        Tm::IsBool { t, value } => is(t, *value),
        _ => t.clone(),
    }
}
