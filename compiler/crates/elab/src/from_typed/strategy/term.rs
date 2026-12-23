//! Terms as a strategy sees them (`logic.strategy.term`), and the rewrites
//! and comparisons that its steps are made of.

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
        };
        let mut ty = self.type_of(&l, constant).map(|(ty, _)| ty);
        while let Some(Tm::Pi { domain, body }) = ty {
            let witness = spine(&domain).is_some_and(|(h, _, _)| h.ends_with(".interface"));
            let of_types = matches!(*domain, Tm::Sort { u } if u > 0);
            if params.hidden == l.len() && (witness || of_types) {
                params.hidden += 1;
            }
            params.proofs.push(self.is_prop(&l, &domain));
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
            if !self.alike(a, b) && !self.params(f).proofs.get(i).is_some_and(|p| *p) {
                return false;
            }
            (t, u) = (g, h);
        }
        true
    }

    /// Whether the last argument of the call `t` is a proof.
    pub fn holds_proof(&mut self, t: &Tm) -> bool {
        match head(t) {
            (f @ Tm::Const { .. }, n @ 1..) => self.params(f).proofs.get(n - 1).is_some_and(|p| *p),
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

    /// `t` as a function of `left`, its variable `under` binders out: none
    /// where `t` does not mention `left`.
    fn abstracted(&mut self, t: &Tm, left: &Tm, under: u32) -> Option<Tm> {
        let mut found: Vec<Tm> = vec![];
        binding::visit(t, 0, &mut |u, _| {
            let same = self.alike(u, left);
            if same && !found.contains(u) {
                found.push(u.clone());
            }
            same
        })?;
        if found.is_empty() {
            return None;
        }
        binding::bind(t.clone(), &|u| found.contains(u).then_some(under))
    }

    /// `t` with each `left` replaced by `right`, or none where there is no
    /// `left` in it.
    pub fn rewrite(&mut self, t: &Tm, left: &Tm, right: &Tm) -> Option<Rewrite> {
        Some(Rewrite {
            result: {
                let open = self.abstracted(t, left, 0)?;
                self.settle(&instantiate(&open, right))
            },
            motive: self.abstracted(t, left, 1)?,
        })
    }

    /// `t` with each `if` on the condition of `known`, which says what it
    /// is, replaced by the branch it takes. Elsewhere the condition stays:
    /// a branch may hold a proof from what it knows.
    pub fn decide(&mut self, t: &Tm, known: &Equation) -> Option<Rewrite> {
        let mut any = false;
        let at = self.on(t, &known.left, (&known.right, &known.proof), 0, &mut any);
        if !any {
            return None;
        }
        let (b, h) = (Tm::Bound { i: 1 }, Tm::Bound { i: 0 });
        Some(Rewrite {
            result: self.settle(&at),
            motive: self.on(t, &known.left, (&b, &h), 0, &mut any),
        })
    }

    /// `t`, under `depth` binders, with each `if` on `condition` as if this
    /// were its value, by this proof.
    fn on(&mut self, t: &Tm, condition: &Tm, is: (&Tm, &Tm), depth: u32, any: &mut bool) -> Tm {
        let mut go = |t: &Tm, by| Box::new(self.on(t, condition, is, depth + by, any));
        match t {
            Tm::App { f, a } => {
                let (f, a) = (go(f, 0), go(a, 0));
                if !conditional(t).is_some_and(|(c, _, _)| self.alike(c, condition)) {
                    return Tm::App { f, a };
                }
                let Tm::App { f, .. } = *f else {
                    unreachable!("an `if` is given its condition and what it is")
                };
                *any = true;
                Tm::App {
                    f: Box::new(Tm::App {
                        f,
                        a: Box::new(shift(is.0, depth)),
                    }),
                    a: Box::new(shift(is.1, depth)),
                }
            }
            Tm::Lam { domain, body } => Tm::Lam {
                domain: go(domain, 0),
                body: go(body, 1),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: go(domain, 0),
                body: go(body, 1),
            },
            Tm::IsBool { t, value } => Tm::IsBool {
                t: go(t, 0),
                value: *value,
            },
            _ => t.clone(),
        }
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
    /// A proof of the result from `proof`, one of the term.
    pub fn forward(self, e: &Equation, proof: Tm) -> Tm {
        forward(&e.ty, &e.left, &e.right, &e.proof, self.motive, proof)
    }

    /// A proof of the term from `proof`, one of the result.
    pub fn back(&self, e: &Equation, proof: Tm) -> Tm {
        // along `right = b`, from which `left = b`
        let (b, h) = (Tm::Bound { i: 1 }, Tm::Bound { i: 0 });
        let same = eq(e.ty.clone(), e.left.clone(), Tm::Bound { i: 1 });
        let same = forward(&e.ty, &e.right, &b, &h, same, e.proof.clone());
        let motive = map_free(&self.motive, 0, &|i, depth| match i {
            0 => shift(&same, depth),
            i => Tm::Bound { i: i + depth },
        });
        transport(&e.ty, &e.left, &e.right, &e.proof, motive, proof)
    }
}

/// `t = value` where `t` is known to be `value`, for any other `t` itself.
fn plain(t: &Tm) -> Tm {
    match t {
        Tm::IsBool { t, value } => is(t, *value),
        _ => t.clone(),
    }
}
