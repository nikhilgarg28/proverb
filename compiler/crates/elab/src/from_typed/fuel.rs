//! A logic fn with a measure, `#[decreases(m)]` (`logic.fn.total`), lowered
//! to recursion on fuel (spec ch14, "Recursion with a measure").
//!
//! The fn's body is lowered once, as the functional `f.body`, which takes
//! the fn's binders and then `r`, the recursion: each recursive call
//! `f(ys)` is `r ys hy`, `hy` the proof (a hole for the search) that the
//! call's measure is below the fn's own. In an arm of a `match` on a value
//! the measure mentions, the hole is stated at the arm's constructor, and a
//! proof that the `match` takes, that the measure there is at most the
//! fn's own, completes `hy` (`Bound` in `logic.rs`). Then
//!
//! * `f.fuel k xs h`, for `h: m(xs) < k`, is `Nat.rec` on `k`: at `0`, `h`
//!   is absurd; at `k + 1`, `f.body xs` with `f.fuel k` as the recursion;
//! * `f xs` is `f.fuel (m(xs) + 1) xs` (with `m(xs) < m(xs) + 1`).
//!
//! Logic fns that call each other (`logic.fn.total.group`) are lowered
//! together: each `f.body` takes a recursion for every fn of the cycle, and
//! there is one `f.fuel`, named for the first of them, whose value is a tuple
//! with a function for each (nested `PSigma`s, and for one fn alone the
//! function itself). `f` is its part of that.
//!
//! So a call at closed arguments computes in the kernel, as `Nat.mod`'s
//! fuel recursion does, and nothing is added to the trusted kernel. Calls
//! are not unfolded by conversion at open arguments; `unfold!(f(xs))` is
//! `f.body xs (fun ys _ => f ys)`, and its equation with the call is the
//! theorem `f.unfold`, proved here once per fn from two lemmas:
//!
//! * `f.unfold.irrel`: any two enough fuels give the same value, by
//!   induction on the first fuel;
//! * `f.unfold.ext`: `f.body xs` gives equal values for two recursions
//!   that agree at every call, by congruence through the body (`cong`):
//!   applications by the prelude's `Eq.congrArg'`, `Eq.congrFun'`,
//!   `Eq.congr'`, and eliminations by the same elimination of the
//!   equation. A function that makes recursive calls, as the right side
//!   of `Bool.and_then` is, passes by what is done with it (`binding`). A
//!   form congruence does not pass (a recursive call's result in a type)
//!   is refused.
//!
//! Every term built here is checked by the kernel when admitted.

use std::cell::Cell;
use std::sync::Arc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::Tm;
use proverb_core::chapter13::kernel::Kernel;
use proverb_core::chapter13::terms::{self, Terms, View, mk};
use proverb_core::chapter13::tree::{app, apps};
use proverb_store::terms::Store;

use super::binding;
use super::holes::{map_free, shift};

/// A logic fn lowered to fuel recursion, and those it is lowered with.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Fuel {
    /// The fns that call each other, in the order of their paths; the fn
    /// itself where it calls no other that calls it.
    pub group: Vec<Shape>,
    /// Which of them this one is.
    pub me: usize,
}

/// What a caller of a logic fn with a measure knows of it, over its binders.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Shape {
    pub path: String,
    /// How many of its binders are for its generic parameters.
    pub generic: usize,
    /// Each binder's type (generic binders, logical parameters, parameters,
    /// `needs` proofs), over those before it.
    pub domains: Vec<c::TmTree>,
    /// The result's type, over all the binders.
    pub ret: c::TmTree,
    /// The measure, a `Nat` over all the binders.
    pub measure: c::TmTree,
    /// The universe of the result's type: 0 for a proof, else 1.
    pub level: u32,
}

/// The variable that a call of the group's fn `j` is a call of, in a
/// functional's body.
fn rec_name(j: usize) -> String {
    format!("{REC}{j}")
}

const REC: &str = "$rec";

pub fn body_name(f: &str) -> String {
    format!("{f}.body")
}

pub fn fuel_name(f: &str) -> String {
    format!("{f}.fuel")
}

pub fn unfold_name(f: &str) -> String {
    format!("{f}.unfold")
}

fn v(x: &str) -> c::TmTree {
    c::TmTree::Var { x: x.to_string() }
}

fn k(name: &str, levels: &[u32]) -> c::TmTree {
    c::tree::c(name, levels)
}

fn nat() -> c::TmTree {
    k("Nat", &[])
}

fn succ(t: c::TmTree) -> c::TmTree {
    app(k("Nat.succ", &[]), t)
}

fn le(a: c::TmTree, b: c::TmTree) -> c::TmTree {
    c::tree::nat_le(a, b)
}

fn eq1(ty: c::TmTree, a: c::TmTree, b: c::TmTree) -> c::TmTree {
    c::tree::eq(ty, a, b)
}

fn close(x: &str, t: c::TmTree) -> c::TmTree {
    binding::var(t, x).expect("a term over named variables abstracts")
}

fn lam(x: &str, domain: c::TmTree, body: c::TmTree) -> c::TmTree {
    c::TmTree::Lam {
        domain: Arc::new(domain),
        body: Arc::new(close(x, body)),
    }
}

fn pi(x: &str, domain: c::TmTree, body: c::TmTree) -> c::TmTree {
    c::TmTree::Pi {
        domain: Arc::new(domain),
        body: Arc::new(close(x, body)),
    }
}

fn lams(binders: &[(String, c::TmTree)], body: c::TmTree) -> c::TmTree {
    binders
        .iter()
        .rev()
        .fold(body, |b, (x, d)| lam(x, d.clone(), b))
}

fn pis(binders: &[(String, c::TmTree)], body: c::TmTree) -> c::TmTree {
    binders
        .iter()
        .rev()
        .fold(body, |b, (x, d)| pi(x, d.clone(), b))
}

fn vars(xs: &[String]) -> Vec<c::TmTree> {
    xs.iter().map(|x| v(x)).collect()
}

/// `t`, a term over the binders `xs` (outermost first), with each of them
/// written as its name.
pub(super) fn named(t: &c::TmTree, xs: &[String]) -> c::TmTree {
    let n = xs.len() as u32;
    map_free(t, 0, &|j, d| {
        if j < n {
            v(&xs[(n - 1 - j) as usize])
        } else {
            c::TmTree::Bound { i: j - n + d }
        }
    })
}

/// Fresh names, none a source name (they start with `$`).
struct Names(Cell<u32>);

impl Names {
    fn fresh(&self, base: &str) -> String {
        let i = self.0.get();
        self.0.set(i + 1);
        format!("${base}{i}")
    }

    fn many(&self, base: &str, n: usize) -> Vec<String> {
        (0..n).map(|_| self.fresh(base)).collect()
    }
}

impl Shape {
    /// What a caller knows of the fn `path`, whose generic binders are
    /// `generics`, each a variable of `domains`, `ret` and `measure`. None
    /// where one of these is not closed under them.
    pub fn new(
        path: &str,
        generics: &[(String, c::TmTree)],
        domains: &[c::TmTree],
        ret: &c::TmTree,
        measure: &c::TmTree,
        level: u32,
    ) -> Option<Self> {
        let names: Vec<String> = generics.iter().map(|(x, _)| x.clone()).collect();
        // `t` over the first `n` of `domains`, with the generic binders
        // around them
        let over = |t: &c::TmTree, n: usize| {
            let bound = (0..n).fold(t.clone(), |t, _| c::tree::lam(nat(), t));
            let mut t = binding::under(bound, &names)?;
            for _ in 0..n {
                let c::TmTree::Lam { body, .. } = t else {
                    return None;
                };
                t = Arc::unwrap_or_clone(body);
            }
            Some(t)
        };
        let own = generics.iter().enumerate();
        let own = own.map(|(i, (_, ty))| binding::under(ty.clone(), &names[..i]));
        let taken = domains.iter().enumerate().map(|(i, d)| over(d, i));
        Some(Shape {
            path: path.to_string(),
            generic: generics.len(),
            domains: own.chain(taken).collect::<Option<_>>()?,
            ret: over(ret, domains.len())?,
            measure: over(measure, domains.len())?,
            level,
        })
    }

    /// The terms it is made of.
    pub fn parts(&self) -> impl Iterator<Item = &c::TmTree> {
        self.domains.iter().chain([&self.ret, &self.measure])
    }

    fn tele(&self, xs: &[String]) -> Vec<(String, c::TmTree)> {
        xs.iter()
            .enumerate()
            .map(|(i, x)| (x.clone(), named(&self.domains[i], &xs[..i])))
            .collect()
    }

    fn ret_at(&self, xs: &[String]) -> c::TmTree {
        named(&self.ret, xs)
    }

    fn m(&self, xs: &[String]) -> c::TmTree {
        named(&self.measure, xs)
    }

    /// Fresh names for the binders.
    fn binders(&self, names: &Names, base: &str) -> Vec<String> {
        names.many(base, self.domains.len())
    }

    /// The universe of the type of a function over the binders.
    fn sort(&self) -> u32 {
        match (self.level, self.generic) {
            (0, _) => 0,
            // the type of a generic binder is itself in the next one
            (level, 0) => level,
            (level, _) => level.max(2),
        }
    }

    /// The type of the recursion for calls of this fn in the body of `of`
    /// at its binders `xs`: `(ys) -> m(ys) < m(xs) -> R(ys)`.
    fn rec_ty(&self, names: &Names, of: &Shape, xs: &[String]) -> c::TmTree {
        let ys = self.binders(names, "y");
        let hy = names.fresh("hy");
        pis(
            &self.tele(&ys),
            pi(&hy, le(succ(self.m(&ys)), of.m(xs)), self.ret_at(&ys)),
        )
    }

    /// `m(ys) < k` from `hy: m(ys) < m(xs)` and `h: m(xs) < k + 1`, `xs` the
    /// binders of `of`.
    fn below(
        &self,
        ys: &[String],
        (of, xs): (&Shape, &[String]),
        k: c::TmTree,
        hy: c::TmTree,
        h: c::TmTree,
    ) -> c::TmTree {
        apps(
            self::k("Nat.le_trans", &[]),
            [
                succ(self.m(ys)),
                of.m(xs),
                k.clone(),
                hy,
                apps(self::k("Nat.le_of_succ_le_succ'", &[]), [of.m(xs), k, h]),
            ],
        )
    }
}

/// Types over named variables, each with its universe, and the tuples with a
/// value of each: nested pairs, or the value itself where there is one type.
struct Tuple(Vec<(c::TmTree, u32)>);

impl Tuple {
    /// The type of the tuples from the type `i` on, and its universe.
    fn from(&self, i: usize) -> (c::TmTree, u32) {
        let mut all = self.0[i..].iter().rev().cloned();
        let last = all.next().expect("a type");
        all.fold(last, |(rest, v), (a, u)| {
            let ty = apps(k("PSigma", &[u, v]), Self::sides(&a, &rest));
            (ty, u.max(v).max(1))
        })
    }

    /// The arguments by which a pair of an `a` and a `rest` is typed.
    fn sides(a: &c::TmTree, rest: &c::TmTree) -> [c::TmTree; 2] {
        // `rest` is over named variables: it is no other under a binder
        let family = c::tree::lam(a.clone(), rest.clone());
        [a.clone(), family]
    }

    fn ty(&self) -> c::TmTree {
        self.from(0).0
    }

    fn sort(&self) -> u32 {
        self.from(0).1
    }

    fn make(&self, values: Vec<c::TmTree>) -> c::TmTree {
        let mut all = values.into_iter().enumerate().rev();
        let (_, last) = all.next().expect("a value");
        all.fold(last, |rest, (i, value)| {
            let ((a, u), (b, v)) = (&self.0[i], self.from(i + 1));
            let sides = Self::sides(a, &b).into_iter();
            apps(k("PSigma.mk", &[*u, v]), sides.chain([value, rest]))
        })
    }

    /// The value `i` of the tuple `of`.
    fn part(&self, i: usize, of: c::TmTree) -> c::TmTree {
        let get = |name: &str, j: usize, of: c::TmTree| {
            let ((a, u), (b, v)) = (&self.0[j], self.from(j + 1));
            let sides = Self::sides(a, &b).into_iter();
            apps(k(name, &[*u, v]), sides.chain([of]))
        };
        let rest = (0..i).fold(of, |of, j| get("PSigma.snd", j, of));
        match i + 1 == self.0.len() {
            true => rest,
            false => get("PSigma.fst", i, rest),
        }
    }
}

impl Fuel {
    /// `shape`, whose fn is in no cycle with others.
    pub fn alone(shape: Shape) -> Self {
        Fuel {
            group: vec![shape],
            me: 0,
        }
    }

    pub fn own(&self) -> &Shape {
        &self.group[self.me]
    }

    /// What the type of a functional and the types of its recursions name.
    pub fn constants(&self) -> std::collections::BTreeSet<&str> {
        let parts = self.group.iter().flat_map(Shape::parts);
        parts.flat_map(|t| t.constants()).collect()
    }
}

/// The types of the recursions over the fn's binders and the recursions
/// before them (as de Bruijn indices): the domains of the functional's last
/// binders, one for each fn of the group. Its generic binders are the
/// variables `generics`.
pub fn rec_domains(fuel: &Fuel, generics: &[String]) -> Vec<c::TmTree> {
    let names = Names(Cell::new(0));
    let own = fuel.own();
    let rest = own.binders(&names, "x").into_iter().skip(own.generic);
    let xs: Vec<String> = generics.iter().cloned().chain(rest).collect();
    (fuel.group.iter().enumerate())
        .map(|(j, callee)| {
            let t = callee.rec_ty(&names, own, &xs);
            let t = binding::under(t, &xs[own.generic..]);
            shift(&t.expect("a term over named variables abstracts"), j as u32)
        })
        .collect()
}

/// For each fn `g` of the group, `fun ys (_: m(ys) < m(args)) => g ys`: the fns
/// as their own recursions at the arguments `args` of a call of the fn (terms
/// where the call stands).
pub fn rec_values(fuel: &Fuel, args: &[c::TmTree]) -> Vec<c::TmTree> {
    let n = args.len();
    let at_args = map_free(&fuel.own().measure, 0, &|j, d| {
        let j = j as usize;
        if j < n {
            shift(&args[n - 1 - j], d)
        } else {
            c::TmTree::Bound {
                i: (j - n) as u32 + d,
            }
        }
    });
    let closed = |t: c::TmTree, names: &[String]| {
        binding::under(t, names).expect("a term over named variables abstracts")
    };
    (fuel.group.iter())
        .map(|callee| {
            let names = Names(Cell::new(0));
            let ys = callee.binders(&names, "y");
            let n = ys.len() as u32;
            // `args` may read run-time places, which are never abstracted, so
            // they are put in where the binders `ys` are indices already
            let smaller = c::TmTree::Lam {
                domain: Arc::new(le(closed(succ(callee.m(&ys)), &ys), shift(&at_args, n))),
                body: Arc::new(apps(
                    k(&callee.path, &[]),
                    (1..=n).rev().map(|i| c::TmTree::Bound { i }),
                )),
            };
            let tele = callee.tele(&ys).into_iter().enumerate();
            tele.rev()
                .fold(smaller, |body, (j, (_, domain))| c::TmTree::Lam {
                    domain: Arc::new(closed(domain, &ys[..j])),
                    body: Arc::new(body),
                })
        })
        .collect()
}

/// A definition this module builds, before lowering.
pub struct Def {
    pub name: String,
    pub ty: c::TmTree,
    pub value: c::TmTree,
}

/// The type of `f.body`, the functional: `(xs) -> rec(xs) -> .. -> R(xs)`.
pub fn body_type(fuel: &Fuel) -> c::TmTree {
    let names = Names(Cell::new(0));
    let own = fuel.own();
    let xs = own.binders(&names, "x");
    let mut binders = own.tele(&xs);
    for callee in &fuel.group {
        binders.push((names.fresh("r"), callee.rec_ty(&names, own, &xs)));
    }
    pis(&binders, own.ret_at(&xs))
}

/// The fns of a group as this module writes terms about them.
struct Group<'a> {
    shapes: &'a [Shape],
    names: Names,
    fuel: c::TmTree,
}

impl<'a> Group<'a> {
    fn new(shapes: &'a [Shape]) -> Self {
        Group {
            shapes,
            names: Names(Cell::new(0)),
            fuel: k(&fuel_name(&shapes[0].path), &[]),
        }
    }

    /// What `f.fuel` gives at the fuel `kv`: for each fn
    /// `(xs) -> m(xs) < kv -> R(xs)`.
    fn at(&self, kv: &c::TmTree) -> Tuple {
        let of = |s: &Shape| {
            let xs = s.binders(&self.names, "x");
            let h = self.names.fresh("h");
            let ty = pi(&h, le(succ(s.m(&xs)), kv.clone()), s.ret_at(&xs));
            (pis(&s.tele(&xs), ty), s.sort())
        };
        Tuple(self.shapes.iter().map(of).collect())
    }

    /// The fn `i` with the fuel `kv` at `xs`, `h` the proof that it is enough.
    fn fuel_at(&self, i: usize, kv: c::TmTree, xs: &[String], h: c::TmTree) -> c::TmTree {
        let part = self.at(&kv).part(i, app(self.fuel.clone(), kv));
        apps(part, vars(xs).into_iter().chain([h]))
    }

    /// `f.body xs recs`, `f` the fn `i`.
    fn body(&self, i: usize, xs: &[String], recs: Vec<c::TmTree>) -> c::TmTree {
        let body = k(&body_name(&self.shapes[i].path), &[]);
        apps(body, vars(xs).into_iter().chain(recs))
    }

    /// Functions over what a recursion takes in the body of the fn `i` at
    /// `xs`, one for each fn of the group: `value` is given the fn, its
    /// binders `ys` and the proof that the measure there is smaller.
    fn recursions(
        &self,
        i: usize,
        xs: &[String],
        value: &dyn Fn(usize, &[String], c::TmTree) -> c::TmTree,
    ) -> Vec<c::TmTree> {
        (0..self.shapes.len())
            .map(|j| self.recursion(i, xs, j, value))
            .collect()
    }

    fn recursion(
        &self,
        i: usize,
        xs: &[String],
        j: usize,
        value: &dyn Fn(usize, &[String], c::TmTree) -> c::TmTree,
    ) -> c::TmTree {
        let callee = &self.shapes[j];
        let ys = callee.binders(&self.names, "y");
        let hy = self.names.fresh("hy");
        let smaller = le(succ(callee.m(&ys)), self.shapes[i].m(xs));
        lams(&callee.tele(&ys), lam(&hy, smaller, value(j, &ys, v(&hy))))
    }

    /// A value of `ty`, a type of the universe `level`, from `h: m(xs) < 0`.
    fn absurd(&self, i: usize, xs: &[String], h: &str, ty: c::TmTree, level: u32) -> c::TmTree {
        let never = apps(
            k("Nat.not_succ_le_zero'", &[]),
            [self.shapes[i].m(xs), v(h)],
        );
        apps(k("False.elim", &[level]), [ty, never])
    }
}

/// `f.fuel` for the group and then each fn itself, given each `f.body`
/// (`logic.fn.total`).
pub fn definitions(shapes: &[Shape]) -> Vec<Def> {
    let group = Group::new(shapes);
    let names = &group.names;
    let kn = names.fresh("k");
    let motive = group.at(&v(&kn));
    let level = motive.sort();
    let p = lam(&kn, nat(), motive.ty());
    let zero = c::tree::nat(0);
    let base = (shapes.iter().enumerate())
        .map(|(i, s)| {
            let xs = s.binders(names, "x");
            let h = names.fresh("h");
            let none = group.absurd(i, &xs, &h, s.ret_at(&xs), s.level);
            lams(
                &s.tele(&xs),
                lam(&h, le(succ(s.m(&xs)), zero.clone()), none),
            )
        })
        .collect();
    let base = group.at(&zero).make(base);
    let step = {
        let kk = names.fresh("k");
        let ih = names.fresh("ih");
        let before = group.at(&v(&kk));
        let values = (shapes.iter().enumerate())
            .map(|(i, s)| {
                let xs = s.binders(names, "x");
                let h = names.fresh("h");
                let recs = group.recursions(i, &xs, &|j, ys, hy| {
                    let enough = shapes[j].below(ys, (s, &xs), v(&kk), hy, v(&h));
                    let part = before.part(j, v(&ih));
                    apps(part, vars(ys).into_iter().chain([enough]))
                });
                let body = group.body(i, &xs, recs);
                lams(
                    &s.tele(&xs),
                    lam(&h, le(succ(s.m(&xs)), succ(v(&kk))), body),
                )
            })
            .collect();
        let made = group.at(&succ(v(&kk))).make(values);
        lam(&kk, nat(), lam(&ih, before.ty(), made))
    };
    let t = names.fresh("t");
    let mut out = vec![Def {
        name: fuel_name(&shapes[0].path),
        ty: pi(&t, nat(), app(p.clone(), v(&t))),
        value: apps(k("Nat.rec", &[level]), [p, base, step]),
    }];
    for (i, s) in shapes.iter().enumerate() {
        let xs = s.binders(names, "x");
        let start = succ(s.m(&xs));
        let refl = app(k("Nat.le.refl", &[]), start.clone());
        out.push(Def {
            name: s.path.clone(),
            ty: pis(&s.tele(&xs), s.ret_at(&xs)),
            value: lams(&s.tele(&xs), group.fuel_at(i, start, &xs, refl)),
        });
    }
    out
}

/// Why the equation of a fn is not built: the body has a form congruence
/// does not pass.
pub type Refused = &'static str;

/// The equations `f(xs) = f.body xs (fun ys _ => g ys)`, named `f.unfold`, of
/// the group's fns whose results are not proofs, and the lemmas they are from,
/// `f.unfold.ext` for each and one `f.unfold.irrel`. `functionals` are the
/// values of each `f.body` (filled, closed) admitted in `k`.
pub fn equations(
    kernel: &Kernel,
    st: &mut Store,
    shapes: &[Shape],
    functionals: &[c::TmTree],
) -> Result<Vec<Def>, Refused> {
    let group = Group::new(shapes);
    let names = &group.names;
    // two proofs of one proposition are the same, so only values are compared
    let values: Vec<usize> = (0..shapes.len())
        .filter(|&i| shapes[i].level == 1)
        .collect();
    let ext_name = |i: usize| format!("{}.ext", unfold_name(&shapes[i].path));
    let mut out = vec![];
    // `ext`: `(xs) (r1s r2s: recs(xs)) (H: (ys) (hy) -> r1 ys hy = r2 ys hy)..
    //   -> f.body xs r1s = f.body xs r2s`
    for &i in &values {
        let s = &shapes[i];
        let xs = s.binders(names, "x");
        let mut binders = s.tele(&xs);
        let rec_tys: Vec<_> = shapes.iter().map(|g| g.rec_ty(names, s, &xs)).collect();
        let [r1, r2] = [(); 2].map(|()| names.many("r", shapes.len()));
        for r in [&r1, &r2] {
            binders.extend(r.iter().cloned().zip(rec_tys.iter().cloned()));
        }
        let mut same = vec![None; shapes.len()];
        for &j in &values {
            let g = &shapes[j];
            let hh = names.fresh("H");
            let ys = g.binders(names, "y");
            let hy = names.fresh("hy");
            let at = |r: &str| apps(v(r), vars(&ys).into_iter().chain([v(&hy)]));
            let equal = eq1(g.ret_at(&ys), at(&r1[j]), at(&r2[j]));
            let ty = pis(&g.tele(&ys), pi(&hy, le(succ(g.m(&ys)), s.m(&xs)), equal));
            binders.push((hh.clone(), ty));
            same[j] = Some(hh);
        }
        let ty = pis(
            &binders,
            eq1(
                s.ret_at(&xs),
                group.body(i, &xs, vars(&r1)),
                group.body(i, &xs, vars(&r2)),
            ),
        );
        // the functional's body over named binders, each recursion too
        let recs: Vec<String> = (0..shapes.len()).map(rec_name).collect();
        let mut b = c::tree::id(st, &functionals[i]);
        for x in xs.iter().chain(&recs) {
            let View::Lam { body, .. } = st.tm_view(b) else {
                return Err("a functional of another shape");
            };
            let x = mk::var(st, x);
            b = terms::instantiate(st, body, x);
        }
        let recursions = recs.iter().cloned().zip(rec_tys);
        let recursions: Vec<(String, c::TmTree)> = recursions.collect();
        let ctx = binders
            .iter()
            .chain(&recursions)
            .map(|(x, d)| {
                let r#type = c::tree::id(st, d);
                (x.clone(), c::LogicalTy::Ty { r#type })
            })
            .collect();
        let firsts = vars(&r1);
        let mut var = |x: &String| mk::var(st, x);
        let [r1, r2] = [&r1, &r2].map(|r| r.iter().map(&mut var).collect());
        let same = same.iter().map(|h| h.as_ref().map(&mut var)).collect();
        let mut cx = Cong {
            kernel,
            names,
            ctx,
            r1,
            r2,
            same,
            splitting: vec![],
            st,
        };
        let proof = match cx.cong(b)? {
            Some(p) => c::tree::tree(st, p),
            // a body that calls no fn of the group is the same at both
            None => apps(
                k("Eq.refl", &[1]),
                [s.ret_at(&xs), group.body(i, &xs, firsts)],
            ),
        };
        out.push(Def {
            name: ext_name(i),
            ty,
            value: lams(&binders, proof),
        });
    }
    // `irrel`: `(k k')`, and for each fn `(xs) (h: m(xs) < k) (h': m(xs) < k')
    //   -> f.fuel k xs h = f.fuel k' xs h'`
    let irrel_name = format!("{}.irrel", unfold_name(&shapes[0].path));
    let enough = |i: usize, kv: &c::TmTree, kv2: &c::TmTree, xs: &[String], h: &str, h2: &str| {
        let s = &shapes[i];
        let mut binders = s.tele(xs);
        binders.push((h.to_string(), le(succ(s.m(xs)), kv.clone())));
        binders.push((h2.to_string(), le(succ(s.m(xs)), kv2.clone())));
        let equal = eq1(
            s.ret_at(xs),
            group.fuel_at(i, kv.clone(), xs, v(h)),
            group.fuel_at(i, kv2.clone(), xs, v(h2)),
        );
        (binders, equal)
    };
    let states = |kv: &c::TmTree, kv2: &c::TmTree| {
        let of = |&i: &usize| {
            let xs = shapes[i].binders(names, "x");
            let (h, h2) = (names.fresh("h"), names.fresh("h"));
            let (binders, equal) = enough(i, kv, kv2, &xs, &h, &h2);
            (pis(&binders, equal), 0)
        };
        Tuple(values.iter().map(of).collect())
    };
    // both sides at fuel `kv` and `kv2`, one of them 0: the proof `which`
    // says that it is enough
    let never = |kv: &c::TmTree, kv2: &c::TmTree, which: usize| {
        let of = |&i: &usize| {
            let xs = shapes[i].binders(names, "x");
            let hs = [names.fresh("h"), names.fresh("h")];
            let (binders, equal) = enough(i, kv, kv2, &xs, &hs[0], &hs[1]);
            lams(&binders, group.absurd(i, &xs, &hs[which], equal, 0))
        };
        states(kv, kv2).make(values.iter().map(of).collect())
    };
    let irrel = {
        let zero = c::tree::nat(0);
        let (kk, kk2) = (names.fresh("k"), names.fresh("k"));
        let both = states(&v(&kk), &v(&kk2));
        let level = both.sort();
        let q = lam(&kk, nat(), pi(&kk2, nat(), both.ty()));
        let ty = {
            let t = names.fresh("t");
            pi(&t, nat(), app(q.clone(), v(&t)))
        };
        let base = {
            let k2 = names.fresh("k");
            lam(&k2, nat(), never(&zero, &v(&k2), 0))
        };
        let step = {
            let (kk, ih) = (names.fresh("k"), names.fresh("ih"));
            let more = succ(v(&kk));
            // the inner induction, on `k'`, at `k + 1`
            let q2 = {
                let k3 = names.fresh("k");
                lam(&k3, nat(), states(&more, &v(&k3)).ty())
            };
            let base2 = never(&more, &zero, 1);
            let step2 = {
                let (k3, ih2) = (names.fresh("k"), names.fresh("ih"));
                let more3 = succ(v(&k3));
                let before = states(&v(&kk), &v(&k3));
                let of = |&i: &usize| {
                    let s = &shapes[i];
                    let xs = s.binders(names, "x");
                    let (h, h2) = (names.fresh("h"), names.fresh("h"));
                    let (binders, _) = enough(i, &more, &more3, &xs, &h, &h2);
                    let p1 = |j: usize, ys: &[String], hy| {
                        shapes[j].below(ys, (s, &xs), v(&kk), hy, v(&h))
                    };
                    let p2 = |j: usize, ys: &[String], hy| {
                        shapes[j].below(ys, (s, &xs), v(&k3), hy, v(&h2))
                    };
                    let with1 = group.recursions(i, &xs, &|j, ys, hy| {
                        group.fuel_at(j, v(&kk), ys, p1(j, ys, hy))
                    });
                    let with2 = group.recursions(i, &xs, &|j, ys, hy| {
                        group.fuel_at(j, v(&k3), ys, p2(j, ys, hy))
                    });
                    let same = values.iter().enumerate().map(|(at, &j)| {
                        group.recursion(i, &xs, j, &|j, ys, hy: c::TmTree| {
                            let all = app(v(&ih), v(&k3));
                            let proofs = [p1(j, ys, hy.clone()), p2(j, ys, hy)];
                            let part = before.part(at, all);
                            apps(part, vars(ys).into_iter().chain(proofs))
                        })
                    });
                    let args = vars(&xs).into_iter().chain(with1).chain(with2).chain(same);
                    lams(&binders, apps(k(&ext_name(i), &[]), args))
                };
                let made = states(&more, &more3).make(values.iter().map(of).collect());
                lam(&k3, nat(), lam(&ih2, app(q2.clone(), v(&k3)), made))
            };
            let k2 = names.fresh("k");
            let inner = apps(k("Nat.rec", &[level]), [q2, base2, step2, v(&k2)]);
            lam(
                &kk,
                nat(),
                lam(&ih, app(q.clone(), v(&kk)), lam(&k2, nat(), inner)),
            )
        };
        Def {
            name: irrel_name.clone(),
            ty,
            value: apps(k("Nat.rec", &[level]), [q, base, step]),
        }
    };
    out.push(irrel);
    // `unfold`: `(xs) -> f xs = f.body xs (fun ys _ => g ys)`
    for &i in &values {
        let s = &shapes[i];
        let xs = s.binders(names, "x");
        let m = s.m(&xs);
        let refl = |t: c::TmTree| app(k("Nat.le.refl", &[]), t);
        let below = |j: usize, ys: &[String], hy| {
            shapes[j].below(ys, (s, &xs), m.clone(), hy, refl(succ(m.clone())))
        };
        let itself = |j: usize, ys: &[String]| apps(k(&shapes[j].path, &[]), vars(ys));
        let with1 = group.recursions(i, &xs, &|j, ys, hy| {
            group.fuel_at(j, m.clone(), ys, below(j, ys, hy))
        });
        let with2 = group.recursions(i, &xs, &|j, ys, _| itself(j, ys));
        let same = values.iter().enumerate().map(|(at, &j)| {
            group.recursion(i, &xs, j, &|j, ys, hy| {
                let start = succ(shapes[j].m(ys));
                let all = apps(k(&irrel_name, &[]), [m.clone(), start.clone()]);
                let part = states(&m, &start).part(at, all);
                let proofs = [below(j, ys, hy), refl(start)];
                apps(part, vars(ys).into_iter().chain(proofs))
            })
        });
        let same: Vec<_> = same.collect();
        let equal = eq1(
            s.ret_at(&xs),
            itself(i, &xs),
            group.body(i, &xs, with2.clone()),
        );
        let args = vars(&xs).into_iter().chain(with1).chain(with2).chain(same);
        out.push(Def {
            name: unfold_name(&s.path),
            ty: pis(&s.tele(&xs), equal),
            value: lams(&s.tele(&xs), apps(k(&ext_name(i), &[]), args)),
        });
    }
    Ok(out)
}

/// Congruence through a functional's body: a proof that the body with each
/// recursion ([`rec_name`]) as in `r1` equals it with each as in `r2`, under
/// `ctx`.
struct Cong<'a> {
    kernel: &'a Kernel<'a>,
    st: &'a mut Store,
    names: &'a Names,
    /// The binders in scope, outermost first, each named.
    ctx: Vec<(String, c::LogicalTy)>,
    r1: Vec<Tm>,
    r2: Vec<Tm>,
    /// For each recursion that gives a value, a proof of
    /// `(ys) (hy) -> r1 ys hy = r2 ys hy`.
    same: Vec<Option<Tm>>,
    /// The eliminations being split on, so that a recursor met again
    /// inside its own arm is refused rather than split forever.
    splitting: Vec<Tm>,
}

/// Binders, outermost first, each named and with its type.
type Binders = [(String, Tm)];

/// Which fn of the group the variable `x` is the recursion for.
fn recursion_of(x: &str) -> Option<usize> {
    x.strip_prefix(REC)?.parse().ok()
}

fn has_rec(st: &Store, t: Tm) -> bool {
    t.any_var(st, &|x| recursion_of(x).is_some())
}

/// `t` with beta and let reduced at its head.
fn head_reduce(st: &mut Store, mut t: Tm) -> Tm {
    loop {
        if let View::LetE { value, body, .. } = st.tm_view(t) {
            t = terms::instantiate(st, body, value);
            continue;
        }
        let (head, args) = mk::spine(st, t);
        if let (View::Lam { body, .. }, Some((first, rest))) =
            (st.tm_view(head), args.split_first())
        {
            let reduced = terms::instantiate(st, body, *first);
            t = mk::apps(st, reduced, rest.iter().copied());
            continue;
        }
        return t;
    }
}

/// The body `t` of a binder it does not mention, outside it.
fn outside(st: &mut Store, t: Tm) -> Option<Tm> {
    terms::unshift(st, t, 1)
}

/// `t` with the variable `x` made the nearest bound variable.
fn bound(st: &mut Store, x: &str, t: Tm) -> Tm {
    debug_assert!(st.info(t.0).closed(), "a term over named variables");
    let x = st.sym(x);
    terms::bind_names(st, t, &[(x, 0)], 0)
}

fn bind_lams(st: &mut Store, binders: &Binders, body: Tm) -> Tm {
    binders.iter().rev().fold(body, |b, (x, d)| {
        let b = bound(st, x, b);
        mk::lam(st, *d, b)
    })
}

fn bind_pis(st: &mut Store, binders: &Binders, body: Tm) -> Tm {
    binders.iter().rev().fold(body, |b, (x, d)| {
        let b = bound(st, x, b);
        mk::pi(st, *d, b)
    })
}

impl Cong<'_> {
    fn call(&mut self, name: &str, levels: &[u32], args: impl IntoIterator<Item = Tm>) -> Tm {
        let f = mk::c(self.st, name, levels);
        mk::apps(self.st, f, args)
    }

    /// `t` with the recursions as in `r1`.
    fn first(&mut self, t: Tm) -> Tm {
        Self::with(self.st, t, &self.r1)
    }

    /// `t` with the recursions as in `r2`.
    fn second(&mut self, t: Tm) -> Tm {
        Self::with(self.st, t, &self.r2)
    }

    fn with(st: &mut Store, t: Tm, recs: &[Tm]) -> Tm {
        let recs = recs.iter().enumerate().map(|(j, r)| (rec_name(j), *r));
        let recs: Vec<(String, Tm)> = recs.collect();
        t.subst(st, &recs)
    }

    /// The type of `t`, the recursions taken as in `r1`.
    fn infer(&mut self, t: Tm) -> Result<Tm, Refused> {
        let t = self.first(t);
        let ty = self.kernel.type_of(self.st, &self.ctx, &t);
        Ok(ty.ok_or("a term whose type is not inferred")?.0)
    }

    fn whnf(&mut self, t: Tm) -> Result<Tm, Refused> {
        self.kernel
            .whnf(self.st, &self.ctx, &t)
            .ok_or("a type not reduced")
    }

    /// The head normal form of the type of `t`.
    fn infer_whnf(&mut self, t: Tm) -> Result<Tm, Refused> {
        let ty = self.infer(t)?;
        self.whnf(ty)
    }

    fn sort(&mut self, ty: Tm) -> Result<u32, Refused> {
        self.kernel
            .sort_of(self.st, &self.ctx, &ty)
            .ok_or("a type whose universe is not inferred")
    }

    /// Under a fresh binder of type `ty`, named.
    fn bind(&mut self, base: &str, ty: Tm) -> (String, Tm) {
        let x = self.names.fresh(base);
        self.ctx.push((x.clone(), c::LogicalTy::Ty { r#type: ty }));
        let var = mk::var(self.st, &x);
        (x, var)
    }

    /// A proof of `t[r1] = t[r2]`, or `None` when the two are the same
    /// term (no recursive call in `t`).
    fn cong(&mut self, t: Tm) -> Result<Option<Tm>, Refused> {
        if !has_rec(self.st, t) {
            return Ok(None);
        }
        let t = head_reduce(self.st, t);
        // An implication between propositions is `imp a b`, with
        // `imp = fun a b => a -> b`, so it is an application too.
        if let View::Pi { domain, body } = self.st.tm_view(t)
            && let Some(b) = outside(self.st, body)
            && {
                let ty = self.infer_whnf(domain)?;
                matches!(self.st.tm_view(ty), View::Sort { u: 0 })
            }
        {
            let imp = {
                let st = &mut *self.st;
                let (prop, arg) = (mk::sort(st, 0), mk::bound(st, 1));
                let implies = mk::pi(st, arg, arg);
                let of_b = mk::lam(st, prop, implies);
                mk::lam(st, prop, of_b)
            };
            return self.applied(imp, &[domain, b]);
        }
        let (head, args) = mk::spine(self.st, t);
        match self.st.tm_view(head) {
            View::Var { x } if let Some(j) = recursion_of(self.st.name(x)) => {
                if args.iter().any(|&a| has_rec(self.st, a)) {
                    return Err("a recursive call whose arguments make recursive calls");
                }
                let same = self.same[j].ok_or("a recursive call that gives a proof")?;
                Ok(Some(mk::apps(self.st, same, args)))
            }
            View::Const { name, .. } => {
                let name = self.st.name(name).to_string();
                if let Some((ind, by)) = c::snaps::Eliminator::read(&name)
                    && let Some(p) = self.split(head, (ind, by), &args)?
                {
                    return Ok(Some(p));
                }
                if args.iter().any(|&a| self.binds_rec(a)) {
                    return self.binding(t, head, &name, &args);
                }
                self.applied(head, &args)
            }
            View::Var { .. } => self.applied(head, &args),
            _ => Err("a recursive call under a binder"),
        }
    }

    /// The type `body` under a binder of type `domain`, outside it. `None`
    /// where it depends on the value bound, also when reduced: the motive of
    /// an `if` is constant only then.
    fn constant(&mut self, domain: Tm, body: Tm) -> Result<Option<Tm>, Refused> {
        if let Some(ty) = outside(self.st, body) {
            return Ok(Some(ty));
        }
        let saved = self.ctx.len();
        let (x, var) = self.bind("t", domain);
        let ty = terms::instantiate(self.st, body, var);
        let ty = self.whnf(ty);
        self.ctx.truncate(saved);
        let ty = ty?;
        Ok((!ty.any_var(self.st, &|y| y == x)).then_some(ty))
    }

    /// Whether `t` is a function whose body makes recursive calls.
    fn binds_rec(&self, t: Tm) -> bool {
        matches!(self.st.tm_view(t), View::Lam { body, .. } if has_rec(self.st, body))
    }

    /// Congruence through `t`, the definition `name` (`head`) at `args`, some
    /// of them functions that make recursive calls, as the right side of
    /// `Bool.and_then` is. Two functions are not equal because their results
    /// are, so the equation is one of what `name` does with them.
    fn binding(&mut self, t: Tm, head: Tm, name: &str, args: &[Tm]) -> Result<Option<Tm>, Refused> {
        let saved = self.ctx.len();
        let constant = self.over_results(head, args);
        self.ctx.truncate(saved);
        if let Some((head, args)) = constant? {
            return self.applied(head, &args);
        }
        let unfolded = self.kernel.unfold_head(self.st, &self.ctx, &t, name);
        match unfolded.filter(|&u| u != t) {
            Some(u) => self.cong(u),
            None => Err("a recursive call under a binder"),
        }
    }

    /// `head args` as a function of the arguments that make recursive calls,
    /// and those arguments, where one that is a function is constant and
    /// stands as its result: `Bool.and_then a (fun _ => b)` is
    /// `(fun a b => Bool.and_then a (fun _ => b)) a b`. `None` where one uses
    /// its argument.
    fn over_results(&mut self, head: Tm, args: &[Tm]) -> Result<Option<(Tm, Vec<Tm>)>, Refused> {
        let (mut call, mut binders, mut calls) = (head, vec![], vec![]);
        for &a in args {
            if !has_rec(self.st, a) {
                call = mk::app(self.st, call, a);
                continue;
            }
            let ty = self.infer_whnf(call)?;
            let View::Pi { domain, .. } = self.st.tm_view(ty) else {
                return Err("an application of a value that is not a function");
            };
            let (ty, result, of) = match self.st.tm_view(a) {
                View::Lam { body, .. } => {
                    let body = head_reduce(self.st, body);
                    let function = self.whnf(domain)?;
                    let View::Pi { domain, body: ty } = self.st.tm_view(function) else {
                        return Err("a function of another type");
                    };
                    let (Some(result), Some(ty)) = (outside(self.st, body), outside(self.st, ty))
                    else {
                        return Ok(None);
                    };
                    (ty, result, Some(domain))
                }
                _ => (domain, a, None),
            };
            let (x, var) = self.bind("c", ty);
            binders.push((x, ty));
            calls.push(result);
            let value = match of {
                Some(domain) => mk::lam(self.st, domain, var),
                None => var,
            };
            call = mk::app(self.st, call, value);
        }
        Ok(Some((bind_lams(self.st, &binders, call), calls)))
    }

    /// Congruence through an application `head args`, `head` with no
    /// recursive call, argument by argument.
    fn applied(&mut self, head: Tm, args: &[Tm]) -> Result<Option<Tm>, Refused> {
        let (mut g1, mut g2) = (head, head);
        let mut pf: Option<Tm> = None;
        for &a in args {
            let gty = self.infer_whnf(g1)?;
            let View::Pi {
                domain: alpha,
                body,
            } = self.st.tm_view(gty)
            else {
                return Err("an application of a value that is not a function");
            };
            let a_sort = self.sort(alpha)?;
            // A proof's two versions are the same proof (irrelevance).
            let pa = if a_sort == 0 { None } else { self.cong(a)? };
            let (a1, a2) = (self.first(a), self.second(a));
            if pf.is_some() || pa.is_some() {
                let Some(beta) = self.constant(alpha, body)? else {
                    return Err("a recursive call's result in a type");
                };
                if self.sort(beta)? != 1 || (pa.is_some() && a_sort != 1) {
                    return Err("a recursive call's result at a type of another universe");
                }
                let fun_at = if a_sort == 0 {
                    "Eq.congrFunP'"
                } else {
                    "Eq.congrFun'"
                };
                pf = Some(match (pf, pa) {
                    (None, Some(p)) => self.call("Eq.congrArg'", &[], [alpha, beta, g1, a1, a2, p]),
                    (Some(q), None) => self.call(fun_at, &[], [alpha, beta, g1, g2, q, a1]),
                    (Some(q), Some(p)) => {
                        self.call("Eq.congr'", &[], [alpha, beta, g1, g2, a1, a2, q, p])
                    }
                    (None, None) => unreachable!("one of them is a proof"),
                });
            }
            g1 = mk::app(self.st, g1, a1);
            g2 = mk::app(self.st, g2, a2);
        }
        Ok(pf)
    }

    /// An elimination of the inductive type `ind` by `head`, which is `by`,
    /// whose arms make recursive calls: the equation by the same
    /// elimination, arm by arm. `None` when the recursive calls are
    /// elsewhere than in the arms.
    fn split(
        &mut self,
        head: Tm,
        (ind, by): (&str, c::snaps::Eliminator),
        args: &[Tm],
    ) -> Result<Option<Tm>, Refused> {
        // The recursor's telescope: parameters, motive, minors, major. Its
        // result is the motive at the major, which says where the motive is.
        let mut rty = self.infer_whnf(head)?;
        let mut count: usize = 0;
        while let View::Pi { body, .. } = self.st.tm_view(rty) {
            count += 1;
            rty = body;
        }
        let (motive, at) = mk::spine(self.st, rty);
        let View::Bound { i: after } = self.st.tm_view(motive) else {
            return Ok(None);
        };
        let after = after as usize;
        // a family with an index is not a type of values
        if at.len() != 1 || after == 0 || after >= count {
            return Ok(None);
        }
        let (params, minors) = (count - 1 - after, after - 1);
        let major_at = params + 1 + minors;
        if args.len() <= major_at {
            return Ok(None);
        }
        if args[..=params]
            .iter()
            .chain(&args[major_at..])
            .any(|&a| has_rec(self.st, a))
        {
            return Ok(None);
        }
        // the recursor at its parameters, motive and minors
        let rec = mk::apps(self.st, head, args[..major_at].iter().copied());
        if self.splitting.contains(&rec) {
            return Err("a recursive call under structural recursion");
        }
        let extras = args.len() - major_at - 1;
        // motive': `z => (es) -> rec1 z es = rec2 z es`
        let major = args[major_at];
        let major_ty = self.infer(major)?;
        let saved = self.ctx.len();
        let (z, z_var) = self.bind("z", major_ty);
        let rec_z = mk::app(self.st, rec, z_var);
        let es = self.extras(rec_z, extras)?;
        let [lhs, rhs] = [self.first(rec_z), self.second(rec_z)].map(|f| {
            let es: Vec<Tm> = es.iter().map(|(x, _)| mk::var(self.st, x)).collect();
            mk::apps(self.st, f, es)
        });
        let ty = self.infer(lhs)?;
        let equal = self.call("Eq", &[1], [ty, lhs, rhs]);
        let motive = bind_pis(self.st, &es, equal);
        self.ctx.truncate(saved);
        let motive = bind_lams(self.st, &[(z, major_ty)], motive);
        // The minors' types at motive', each a telescope of the arm's
        // fields (and recursive results) before `motive' (ctor ..)`.
        // Only the motive changes. The scrutinee's type parameters keep
        // the universes of the elimination we are splitting.
        let View::Const { name, levels } = self.st.tm_view(head) else {
            return Ok(None);
        };
        let of = by.split_levels(self.st.name(name), self.st.items(levels));
        let Some((levels, _)) = of else {
            return Ok(None);
        };
        let (name, levels) = by.constant(ind, levels, 0);
        let known = args[..params].iter().copied().chain([motive]);
        let mut elim = self.call(&name, &levels, known);
        let mut ety = self.infer_whnf(elim)?;
        self.splitting.push(rec);
        for &m in &args[params + 1..major_at] {
            let View::Pi { domain, body } = self.st.tm_view(ety) else {
                return Err("an elimination of another shape");
            };
            let arm = self.arm(domain, m, rec, extras)?;
            ety = terms::instantiate(self.st, body, arm);
            elim = mk::app(self.st, elim, arm);
        }
        self.splitting.pop();
        Ok(Some(mk::apps(
            self.st,
            elim,
            args[major_at..].iter().copied(),
        )))
    }

    /// The binders of the type of `t` (applied to nothing yet) for its
    /// first `n` arguments, named and pushed to the context.
    fn extras(&mut self, t: Tm, n: usize) -> Result<Vec<(String, Tm)>, Refused> {
        let mut out = vec![];
        let mut cur = t;
        for _ in 0..n {
            let ty = self.infer_whnf(cur)?;
            let View::Pi { domain, .. } = self.st.tm_view(ty) else {
                return Err("an elimination of another shape");
            };
            let (e, var) = self.bind("e", domain);
            out.push((e, domain));
            cur = mk::app(self.st, cur, var);
        }
        Ok(out)
    }

    /// One arm of the split: `fun fields => fun es => <cong of the arm>`,
    /// for the minor `m` of the original elimination `rec` at its expected
    /// type `expected` (`(fields) -> motive' (ctor fields)`).
    fn arm(&mut self, expected: Tm, m: Tm, rec: Tm, extras: usize) -> Result<Tm, Refused> {
        let mut binders: Vec<(String, Tm)> = vec![];
        let saved = self.ctx.len();
        let mut args = vec![];
        let mut ty = expected;
        // fields and recursive results: binders until the motive' redex
        while let View::Pi { domain, body } = self.st.tm_view(ty) {
            let (x, var) = self.bind("f", domain);
            binders.push((x, domain));
            // A recursive result's binder has the motive' at a field as
            // its type; the arm receives the recursor at that field.
            let (dh, dargs) = mk::spine(self.st, domain);
            args.push(match (self.st.tm_view(dh), dargs.last()) {
                (View::Lam { .. }, Some(&field)) => mk::app(self.st, rec, field),
                _ => var,
            });
            ty = terms::instantiate(self.st, body, var);
        }
        // the arm's type `motive' (ctor ..)` opens to `(es) -> _ = _`
        let mut cur = self.whnf(ty)?;
        for _ in 0..extras {
            let View::Pi { domain, body } = self.st.tm_view(cur) else {
                return Err("an elimination of another shape");
            };
            let (e, var) = self.bind("e", domain);
            binders.push((e, domain));
            args.push(var);
            cur = terms::instantiate(self.st, body, var);
        }
        let t = mk::apps(self.st, m, args);
        let proof = match self.cong(t)? {
            Some(p) => p,
            None => {
                let ty = self.infer(t)?;
                let t = self.first(t);
                self.call("Eq.refl", &[1], [ty, t])
            }
        };
        self.ctx.truncate(saved);
        Ok(bind_lams(self.st, &binders, proof))
    }
}
