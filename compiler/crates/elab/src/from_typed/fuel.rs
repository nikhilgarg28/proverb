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
use super::holes::map_free;

/// A logic fn lowered to fuel recursion, over its binders.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Fuel {
    /// Each binder's type (logical parameters, parameters, `needs`
    /// proofs), over those before it.
    pub domains: Vec<c::TmTree>,
    /// The result's type, over all the binders.
    pub ret: c::TmTree,
    /// The measure, a `Nat` over all the binders.
    pub measure: c::TmTree,
    /// The universe of the result's type: 0 for a proof, else 1.
    pub level: u32,
}

/// The variable a recursive call is a call of, in the functional's body.
pub(super) const REC: &str = "$rec";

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

impl Fuel {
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

    /// The recursion's type at the fn's binders `xs`:
    /// `(ys) -> m(ys) < m(xs) -> R(ys)`.
    fn rec_ty(&self, names: &Names, xs: &[String]) -> c::TmTree {
        let ys = names.many("y", xs.len());
        let hy = names.fresh("hy");
        pis(
            &self.tele(&ys),
            pi(&hy, le(succ(self.m(&ys)), self.m(xs)), self.ret_at(&ys)),
        )
    }

    /// `m(ys) < k` from `hy: m(ys) < m(xs)` and `h: m(xs) < k + 1`.
    fn below(
        &self,
        ys: &[String],
        xs: &[String],
        k: c::TmTree,
        hy: c::TmTree,
        h: c::TmTree,
    ) -> c::TmTree {
        apps(
            self::k("Nat.le_trans", &[]),
            [
                succ(self.m(ys)),
                self.m(xs),
                k.clone(),
                hy,
                apps(self::k("Nat.le_of_succ_le_succ'", &[]), [self.m(xs), k, h]),
            ],
        )
    }
}

/// The recursion's type over the fn's binders (as de Bruijn indices):
/// the domain of the functional's last binder.
pub fn rec_domain(shape: &Fuel) -> c::TmTree {
    let names = Names(Cell::new(0));
    let xs = names.many("x", shape.domains.len());
    let t = shape.rec_ty(&names, &xs);
    binding::under(t, &xs).expect("a term over named variables abstracts")
}

/// `fun ys (_: m(ys) < m(args)) => f ys`: the fn as its own recursion at
/// a call's arguments `args` (terms where the call stands).
pub fn rec_value(shape: &Fuel, f: &str, args: &[c::TmTree]) -> c::TmTree {
    let names = Names(Cell::new(0));
    let n = shape.domains.len();
    let ys = names.many("y", n);
    let at_args = map_free(&shape.measure, 0, &|j, d| {
        let j = j as usize;
        if j < n {
            super::holes::shift(&args[n - 1 - j], d)
        } else {
            c::TmTree::Bound {
                i: (j - n) as u32 + d,
            }
        }
    });
    // `args` may read run-time places, which are never abstracted, so they
    // are put in where the binders `ys` are indices already
    let at_args = super::holes::shift(&at_args, n as u32);
    let closed = |t: c::TmTree, names: &[String]| {
        binding::under(t, names).expect("a term over named variables abstracts")
    };
    let smaller = c::TmTree::Lam {
        domain: Arc::new(le(closed(succ(shape.m(&ys)), &ys), at_args)),
        body: Arc::new(apps(
            k(f, &[]),
            (1..=n as u32).rev().map(|i| c::TmTree::Bound { i }),
        )),
    };
    let tele = shape.tele(&ys).into_iter().enumerate();
    tele.rev()
        .fold(smaller, |body, (j, (_, domain))| c::TmTree::Lam {
            domain: Arc::new(closed(domain, &ys[..j])),
            body: Arc::new(body),
        })
}

/// A definition this module builds, before lowering.
pub struct Def {
    pub name: String,
    pub ty: c::TmTree,
    pub value: c::TmTree,
}

/// The type of `f.body`, the functional: `(xs) -> rec(xs) -> R(xs)`.
pub fn body_type(shape: &Fuel) -> c::TmTree {
    let names = Names(Cell::new(0));
    let xs = names.many("x", shape.domains.len());
    let r = names.fresh("r");
    pis(
        &shape.tele(&xs),
        pi(&r, shape.rec_ty(&names, &xs), shape.ret_at(&xs)),
    )
}

/// `f.fuel` and `f` itself, given `f.body` (`logic.fn.total`).
pub fn definitions(f: &str, shape: &Fuel) -> [Def; 2] {
    let names = Names(Cell::new(0));
    let n = shape.domains.len();
    let level = shape.level;
    let body = k(&body_name(f), &[]);
    let fuel = k(&fuel_name(f), &[]);
    // the motive: `k => (xs) -> m(xs) < k -> R(xs)`
    let motive = |kv: c::TmTree| {
        let xs = names.many("x", n);
        let h = names.fresh("h");
        pis(
            &shape.tele(&xs),
            pi(&h, le(succ(shape.m(&xs)), kv), shape.ret_at(&xs)),
        )
    };
    let kn = names.fresh("k");
    let p = lam(&kn, nat(), motive(v(&kn)));
    let base = {
        let xs = names.many("x", n);
        let h = names.fresh("h");
        lams(
            &shape.tele(&xs),
            lam(
                &h,
                le(succ(shape.m(&xs)), c::tree::nat(0)),
                apps(
                    k("False.elim", &[level]),
                    [
                        shape.ret_at(&xs),
                        apps(k("Nat.not_succ_le_zero'", &[]), [shape.m(&xs), v(&h)]),
                    ],
                ),
            ),
        )
    };
    let step = {
        let kk = names.fresh("k");
        let ih = names.fresh("ih");
        let xs = names.many("x", n);
        let h = names.fresh("h");
        let ys = names.many("y", n);
        let hy = names.fresh("hy");
        let call = apps(
            v(&ih),
            vars(&ys)
                .into_iter()
                .chain([shape.below(&ys, &xs, v(&kk), v(&hy), v(&h))]),
        );
        let rec = lams(
            &shape.tele(&ys),
            lam(&hy, le(succ(shape.m(&ys)), shape.m(&xs)), call),
        );
        lam(
            &kk,
            nat(),
            lam(
                &ih,
                motive(v(&kk)),
                lams(
                    &shape.tele(&xs),
                    lam(
                        &h,
                        le(succ(shape.m(&xs)), succ(v(&kk))),
                        apps(body.clone(), vars(&xs).into_iter().chain([rec])),
                    ),
                ),
            ),
        )
    };
    let t = names.fresh("t");
    let fuel_def = Def {
        name: fuel_name(f),
        ty: pi(&t, nat(), app(p.clone(), v(&t))),
        value: apps(k("Nat.rec", &[level]), [p, base, step]),
    };
    let xs = names.many("x", n);
    let start = succ(shape.m(&xs));
    let f_def = Def {
        name: f.to_string(),
        ty: pis(&shape.tele(&xs), shape.ret_at(&xs)),
        value: lams(
            &shape.tele(&xs),
            apps(
                fuel,
                [start.clone()]
                    .into_iter()
                    .chain(vars(&xs))
                    .chain([app(k("Nat.le.refl", &[]), start)]),
            ),
        ),
    };
    [fuel_def, f_def]
}

/// Why the equation of a fn is not built: the body has a form congruence
/// does not pass.
pub type Refused = &'static str;

/// `f.unfold.irrel`, `f.unfold.ext` and `f.unfold`: the equation
/// `f(xs) = f.body xs (fun ys _ => f ys)`, for a fn whose result is not a
/// proof, with `f.body`'s value `functional` (filled, closed) admitted in
/// `k`.
pub fn equation(
    kernel: &Kernel,
    st: &mut Store,
    f: &str,
    shape: &Fuel,
    functional: &c::TmTree,
) -> Result<[Def; 3], Refused> {
    let names = Names(Cell::new(0));
    let n = shape.domains.len();
    let body = k(&body_name(f), &[]);
    let fuel = k(&fuel_name(f), &[]);
    let me = k(f, &[]);
    let ext_name = format!("{}.ext", unfold_name(f));
    let irrel_name = format!("{}.irrel", unfold_name(f));
    let ext_c = k(&ext_name, &[]);
    let irrel_c = k(&irrel_name, &[]);
    let fuel_at = |kv: c::TmTree, xs: &[String], h: c::TmTree| {
        apps(fuel.clone(), [kv].into_iter().chain(vars(xs)).chain([h]))
    };
    // `ext`: `(xs) (r1 r2: rec(xs)) (H: (ys) (hy) -> r1 ys hy = r2 ys hy)
    //   -> f.body xs r1 = f.body xs r2`
    let ext = {
        let xs = names.many("x", n);
        let (r1, r2, hh) = (names.fresh("r"), names.fresh("r"), names.fresh("H"));
        let ys = names.many("y", n);
        let hy = names.fresh("hy");
        let at = |r: &str| apps(v(r), vars(&ys).into_iter().chain([v(&hy)]));
        let h_ty = pis(
            &shape.tele(&ys),
            pi(
                &hy,
                le(succ(shape.m(&ys)), shape.m(&xs)),
                eq1(shape.ret_at(&ys), at(&r1), at(&r2)),
            ),
        );
        let mut binders = shape.tele(&xs);
        binders.push((r1.clone(), shape.rec_ty(&names, &xs)));
        binders.push((r2.clone(), shape.rec_ty(&names, &xs)));
        binders.push((hh.clone(), h_ty));
        let ty = pis(
            &binders,
            eq1(
                shape.ret_at(&xs),
                apps(body.clone(), vars(&xs).into_iter().chain([v(&r1)])),
                apps(body.clone(), vars(&xs).into_iter().chain([v(&r2)])),
            ),
        );
        // the functional's body over named binders, the recursion `REC`
        let mut b = c::tree::id(st, functional);
        for x in xs.iter().map(String::as_str).chain([REC]) {
            let View::Lam { body, .. } = st.tm_view(b) else {
                return Err("a functional of another shape");
            };
            let x = mk::var(st, x);
            b = terms::instantiate(st, body, x);
        }
        let recursion = (REC.to_string(), shape.rec_ty(&names, &xs));
        let ctx = binders
            .iter()
            .chain([&recursion])
            .map(|(x, d)| {
                let r#type = c::tree::id(st, d);
                (x.clone(), c::LogicalTy::Ty { r#type })
            })
            .collect();
        let mut cx = Cong {
            kernel,
            names: &names,
            ctx,
            r1: mk::var(st, &r1),
            r2: mk::var(st, &r2),
            h: mk::var(st, &hh),
            splitting: vec![],
            st,
        };
        let proof = match cx.cong(b)? {
            Some(p) => c::tree::tree(st, p),
            None => apps(
                k("Eq.refl", &[1]),
                [
                    shape.ret_at(&xs),
                    apps(body.clone(), vars(&xs).into_iter().chain([v(REC)])),
                ],
            ),
        };
        Def {
            name: ext_name,
            ty,
            value: lams(&binders, proof),
        }
    };
    // `irrel`: `(k k') (xs) (h: m(xs) < k) (h': m(xs) < k')
    //   -> f.fuel k xs h = f.fuel k' xs h'`
    let irrel = {
        let stmt = |kv: c::TmTree, kv2: c::TmTree, xs: &[String], h: &str, h2: &str| {
            let mut bs = shape.tele(xs);
            bs.push((h.to_string(), le(succ(shape.m(xs)), kv.clone())));
            bs.push((h2.to_string(), le(succ(shape.m(xs)), kv2.clone())));
            (
                bs,
                eq1(
                    shape.ret_at(xs),
                    fuel_at(kv, xs, v(h)),
                    fuel_at(kv2, xs, v(h2)),
                ),
            )
        };
        let (kk, kk2) = (names.fresh("k"), names.fresh("k"));
        let q = {
            let xs = names.many("x", n);
            let (h, h2) = (names.fresh("h"), names.fresh("h"));
            let (bs, e) = stmt(v(&kk), v(&kk2), &xs, &h, &h2);
            lam(&kk, nat(), pi(&kk2, nat(), pis(&bs, e)))
        };
        let ty = {
            let t = names.fresh("t");
            pi(&t, nat(), app(q.clone(), v(&t)))
        };
        let absurd = |xs: &[String], h: &str, goal: c::TmTree| {
            apps(
                k("False.elim", &[0]),
                [
                    goal,
                    apps(k("Nat.not_succ_le_zero'", &[]), [shape.m(xs), v(h)]),
                ],
            )
        };
        let zero = {
            let k2 = names.fresh("k");
            let xs = names.many("x", n);
            let (h, h2) = (names.fresh("h"), names.fresh("h"));
            let (bs, e) = stmt(c::tree::nat(0), v(&k2), &xs, &h, &h2);
            lam(&k2, nat(), lams(&bs, absurd(&xs, &h, e)))
        };
        let step = {
            let (kk, ih) = (names.fresh("k"), names.fresh("ih"));
            let k2 = names.fresh("k");
            // the inner induction, on `k'`, at `k + 1`
            let q2 = {
                let k3 = names.fresh("k");
                let xs = names.many("x", n);
                let (h, h2) = (names.fresh("h"), names.fresh("h"));
                let (bs, e) = stmt(succ(v(&kk)), v(&k3), &xs, &h, &h2);
                lam(&k3, nat(), pis(&bs, e))
            };
            let zero2 = {
                let xs = names.many("x", n);
                let (h, h2) = (names.fresh("h"), names.fresh("h"));
                let (bs, e) = stmt(succ(v(&kk)), c::tree::nat(0), &xs, &h, &h2);
                lams(&bs, absurd(&xs, &h2, e))
            };
            let step2 = {
                let (k3, ih2) = (names.fresh("k"), names.fresh("ih"));
                let xs = names.many("x", n);
                let (h, h2) = (names.fresh("h"), names.fresh("h"));
                let (bs, _) = stmt(succ(v(&kk)), succ(v(&k3)), &xs, &h, &h2);
                let ys = names.many("y", n);
                let hy = names.fresh("hy");
                let p1 = shape.below(&ys, &xs, v(&kk), v(&hy), v(&h));
                let p2 = shape.below(&ys, &xs, v(&k3), v(&hy), v(&h2));
                let rec = |kv: &str, p: &c::TmTree| {
                    lams(
                        &shape.tele(&ys),
                        lam(
                            &hy,
                            le(succ(shape.m(&ys)), shape.m(&xs)),
                            fuel_at(v(kv), &ys, p.clone()),
                        ),
                    )
                };
                let hh = lams(
                    &shape.tele(&ys),
                    lam(
                        &hy,
                        le(succ(shape.m(&ys)), shape.m(&xs)),
                        apps(
                            v(&ih),
                            [v(&k3)]
                                .into_iter()
                                .chain(vars(&ys))
                                .chain([p1.clone(), p2.clone()]),
                        ),
                    ),
                );
                lam(
                    &k3,
                    nat(),
                    lam(
                        &ih2,
                        app(q2.clone(), v(&k3)),
                        lams(
                            &bs,
                            apps(
                                ext_c.clone(),
                                vars(&xs)
                                    .into_iter()
                                    .chain([rec(&kk, &p1), rec(&k3, &p2), hh]),
                            ),
                        ),
                    ),
                )
            };
            lam(
                &kk,
                nat(),
                lam(
                    &ih,
                    app(q.clone(), v(&kk)),
                    lam(
                        &k2,
                        nat(),
                        apps(k("Nat.rec", &[0]), [q2, zero2, step2, v(&k2)]),
                    ),
                ),
            )
        };
        Def {
            name: irrel_name,
            ty,
            value: apps(k("Nat.rec", &[0]), [q, zero, step]),
        }
    };
    // `unfold`: `(xs) -> f xs = f.body xs (fun ys _ => f ys)`
    let unfold = {
        let xs = names.many("x", n);
        let ys = names.many("y", n);
        let hy = names.fresh("hy");
        let start = succ(shape.m(&xs));
        let refl = app(k("Nat.le.refl", &[]), start.clone());
        let p1 = shape.below(&ys, &xs, shape.m(&xs), v(&hy), refl);
        let under = |t: c::TmTree| {
            lams(
                &shape.tele(&ys),
                lam(&hy, le(succ(shape.m(&ys)), shape.m(&xs)), t),
            )
        };
        let r1 = under(fuel_at(shape.m(&xs), &ys, p1.clone()));
        let r2 = under(apps(me.clone(), vars(&ys)));
        let start_y = succ(shape.m(&ys));
        let hh = under(apps(
            irrel_c,
            [shape.m(&xs), start_y.clone()]
                .into_iter()
                .chain(vars(&ys))
                .chain([p1, app(k("Nat.le.refl", &[]), start_y)]),
        ));
        let ty = pis(
            &shape.tele(&xs),
            eq1(
                shape.ret_at(&xs),
                apps(me.clone(), vars(&xs)),
                apps(body.clone(), vars(&xs).into_iter().chain([r2.clone()])),
            ),
        );
        Def {
            name: unfold_name(f),
            ty,
            value: lams(
                &shape.tele(&xs),
                apps(ext_c, vars(&xs).into_iter().chain([r1, r2, hh])),
            ),
        }
    };
    Ok([ext, irrel, unfold])
}

/// Congruence through a functional's body: a proof that the body with
/// `REC` as `r1` equals it with `REC` as `r2`, under `ctx`.
struct Cong<'a> {
    kernel: &'a Kernel<'a>,
    st: &'a mut Store,
    names: &'a Names,
    /// The binders in scope, outermost first, each named.
    ctx: Vec<(String, c::LogicalTy)>,
    r1: Tm,
    r2: Tm,
    /// `H: (ys) (hy) -> r1 ys hy = r2 ys hy`.
    h: Tm,
    /// The eliminations being split on, so that a recursor met again
    /// inside its own arm is refused rather than split forever.
    splitting: Vec<Tm>,
}

/// Binders, outermost first, each named and with its type.
type Binders = [(String, Tm)];

fn has_rec(st: &Store, t: Tm) -> bool {
    t.any_var(st, &|x| x == REC)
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

    /// `t` with the recursion `r` for `REC`.
    fn with_rec(&mut self, t: Tm, r: Tm) -> Tm {
        t.subst(self.st, &[(REC.to_string(), r)])
    }

    /// The type of `t`, `REC` taken as `r1`.
    fn infer(&mut self, t: Tm) -> Result<Tm, Refused> {
        let t = self.with_rec(t, self.r1);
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
            View::Var { x } if self.st.name(x) == REC => {
                if args.iter().any(|&a| has_rec(self.st, a)) {
                    return Err("a recursive call whose arguments make recursive calls");
                }
                Ok(Some(mk::apps(self.st, self.h, args)))
            }
            View::Const { name, .. } => {
                let name = self.st.name(name).to_string();
                if let Some(ind) = name.strip_suffix(".rec")
                    && let Some(p) = self.split(head, ind, &args)?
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
            let (a1, a2) = (self.with_rec(a, self.r1), self.with_rec(a, self.r2));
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

    /// An elimination of the inductive type `ind` by its recursor `head`,
    /// whose arms make recursive calls: the equation by the same
    /// elimination, arm by arm. `None` when the recursive calls are
    /// elsewhere than in the arms.
    fn split(&mut self, head: Tm, ind: &str, args: &[Tm]) -> Result<Option<Tm>, Refused> {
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
        let [lhs, rhs] = [self.r1, self.r2].map(|r| {
            let f = self.with_rec(rec_z, r);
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
        // the universes of the recursor we are splitting.
        let View::Const { levels, .. } = self.st.tm_view(head) else {
            return Ok(None);
        };
        let mut levels = self.st.items(levels).to_vec();
        let Some(motive_level) = levels.last_mut() else {
            return Ok(None);
        };
        *motive_level = 0;
        let mut elim = self.call(
            &format!("{ind}.rec"),
            &levels,
            args[..params].iter().copied().chain([motive]),
        );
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
                let t = self.with_rec(t, self.r1);
                self.call("Eq.refl", &[1], [ty, t])
            }
        };
        self.ctx.truncate(saved);
        Ok(bind_lams(self.st, &binders, proof))
    }
}
