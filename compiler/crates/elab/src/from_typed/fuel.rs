//! A logic fn with a measure, `#[decreases(m)]` (`logic.fn.total`), lowered
//! to recursion on fuel (spec ch14, "Recursion with a measure").
//!
//! The fn's body is lowered once, as the functional `f.body`, which takes
//! the fn's binders and then `r`, the recursion: each recursive call
//! `f(ys)` is `r ys hy`, `hy` the proof (a hole for the search) that the
//! call's measure is below the fn's own. Then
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
//!   equation. A form congruence does not pass (a recursive call's result
//!   in a type, a function value built from one) is refused.
//!
//! Every term built here is checked by the kernel when admitted.

use std::cell::Cell;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::{Kernel, app, apps, embed, lower_under};
use proverb_core::proof_kernel::Inductive;

use super::holes::map_free;
use super::search::abstract_var;

/// A logic fn lowered to fuel recursion, over its binders.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Fuel {
    /// Each binder's type (logical parameters, parameters, `needs`
    /// proofs), over those before it.
    pub domains: Vec<c::Tm>,
    /// The result's type, over all the binders.
    pub ret: c::Tm,
    /// The measure, a `Nat` over all the binders.
    pub measure: c::Tm,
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

fn v(x: &str) -> c::Tm {
    c::Tm::Var { x: x.to_string() }
}

fn k(name: &str, levels: &[u32]) -> c::Tm {
    c::kernel::c(name, levels)
}

fn nat() -> c::Tm {
    k("Nat", &[])
}

fn succ(t: c::Tm) -> c::Tm {
    app(k("Nat.succ", &[]), t)
}

fn le(a: c::Tm, b: c::Tm) -> c::Tm {
    c::kernel::nat_le(a, b)
}

fn eq1(ty: c::Tm, a: c::Tm, b: c::Tm) -> c::Tm {
    c::kernel::eq(ty, a, b)
}

fn close(x: &str, t: &c::Tm) -> c::Tm {
    abstract_var(t, x, 0).expect("a term over named variables abstracts")
}

fn lam(x: &str, domain: c::Tm, body: c::Tm) -> c::Tm {
    c::Tm::Lam {
        domain: Box::new(domain),
        body: Box::new(close(x, &body)),
    }
}

fn pi(x: &str, domain: c::Tm, body: c::Tm) -> c::Tm {
    c::Tm::Pi {
        domain: Box::new(domain),
        body: Box::new(close(x, &body)),
    }
}

fn lams(binders: &[(String, c::Tm)], body: c::Tm) -> c::Tm {
    binders
        .iter()
        .rev()
        .fold(body, |b, (x, d)| lam(x, d.clone(), b))
}

fn pis(binders: &[(String, c::Tm)], body: c::Tm) -> c::Tm {
    binders
        .iter()
        .rev()
        .fold(body, |b, (x, d)| pi(x, d.clone(), b))
}

fn vars(xs: &[String]) -> Vec<c::Tm> {
    xs.iter().map(|x| v(x)).collect()
}

/// `t`, a term over the binders `xs` (outermost first), with each of them
/// written as its name.
fn named(t: &c::Tm, xs: &[String]) -> c::Tm {
    let n = xs.len() as u32;
    map_free(t, 0, &|j, d| {
        if j < n {
            v(&xs[(n - 1 - j) as usize])
        } else {
            c::Tm::Bound { i: j - n + d }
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
    fn tele(&self, xs: &[String]) -> Vec<(String, c::Tm)> {
        xs.iter()
            .enumerate()
            .map(|(i, x)| (x.clone(), named(&self.domains[i], &xs[..i])))
            .collect()
    }

    fn ret_at(&self, xs: &[String]) -> c::Tm {
        named(&self.ret, xs)
    }

    fn m(&self, xs: &[String]) -> c::Tm {
        named(&self.measure, xs)
    }

    /// The recursion's type at the fn's binders `xs`:
    /// `(ys) -> m(ys) < m(xs) -> R(ys)`.
    fn rec_ty(&self, names: &Names, xs: &[String]) -> c::Tm {
        let ys = names.many("y", xs.len());
        let hy = names.fresh("hy");
        pis(
            &self.tele(&ys),
            pi(&hy, le(succ(self.m(&ys)), self.m(xs)), self.ret_at(&ys)),
        )
    }

    /// `m(ys) < k` from `hy: m(ys) < m(xs)` and `h: m(xs) < k + 1`.
    fn below(&self, ys: &[String], xs: &[String], k: c::Tm, hy: c::Tm, h: c::Tm) -> c::Tm {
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
pub fn rec_domain(shape: &Fuel) -> c::Tm {
    let names = Names(Cell::new(0));
    let xs = names.many("x", shape.domains.len());
    let t = shape.rec_ty(&names, &xs);
    xs.iter().rev().enumerate().fold(t, |t, (i, x)| {
        abstract_var(&t, x, i as u32).expect("a term over named variables abstracts")
    })
}

/// `fun ys (_: m(ys) < m(args)) => f ys`: the fn as its own recursion at
/// a call's arguments `args` (terms where the call stands).
pub fn rec_value(shape: &Fuel, f: &str, args: &[c::Tm]) -> c::Tm {
    let names = Names(Cell::new(0));
    let n = shape.domains.len();
    let ys = names.many("y", n);
    let hy = names.fresh("hy");
    let at_args = map_free(&shape.measure, 0, &|j, d| {
        let j = j as usize;
        if j < n {
            super::holes::shift(&args[n - 1 - j], d)
        } else {
            c::Tm::Bound {
                i: (j - n) as u32 + d,
            }
        }
    });
    // under the binders `ys`
    let at_args = super::holes::shift(&at_args, n as u32);
    lams(
        &shape.tele(&ys),
        lam(
            &hy,
            le(succ(shape.m(&ys)), at_args),
            apps(k(f, &[]), vars(&ys)),
        ),
    )
}

/// A definition this module builds, before lowering.
pub struct Def {
    pub name: String,
    pub ty: c::Tm,
    pub value: c::Tm,
}

/// The type of `f.body`, the functional: `(xs) -> rec(xs) -> R(xs)`.
pub fn body_type(shape: &Fuel) -> c::Tm {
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
    let motive = |kv: c::Tm| {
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
                le(succ(shape.m(&xs)), c::kernel::nat(0)),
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
    inductives: &[Inductive],
    f: &str,
    shape: &Fuel,
    functional: &c::Tm,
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
    let fuel_at = |kv: c::Tm, xs: &[String], h: c::Tm| {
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
        let mut b = functional.clone();
        for x in xs.iter().chain([&REC.to_string()]) {
            let c::Tm::Lam { body, .. } = b else {
                return Err("a functional of another shape");
            };
            b = super::holes::instantiate(&body, &v(x));
        }
        let mut cx = Cong {
            kernel,
            inductives,
            names: &names,
            ctx: binders.clone(),
            r1,
            r2,
            h: hh,
            splitting: vec![],
        };
        let proof = match cx.cong(&b)? {
            Some(p) => p,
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
        let stmt = |kv: c::Tm, kv2: c::Tm, xs: &[String], h: &str, h2: &str| {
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
        let absurd = |xs: &[String], h: &str, goal: c::Tm| {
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
            let (bs, e) = stmt(c::kernel::nat(0), v(&k2), &xs, &h, &h2);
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
                let (bs, e) = stmt(succ(v(&kk)), c::kernel::nat(0), &xs, &h, &h2);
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
                let rec = |kv: &str, p: &c::Tm| {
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
        let under = |t: c::Tm| {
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
    inductives: &'a [Inductive],
    names: &'a Names,
    /// The binders in scope, outermost first, each named.
    ctx: Vec<(String, c::Tm)>,
    r1: String,
    r2: String,
    /// `H: (ys) (hy) -> r1 ys hy = r2 ys hy`.
    h: String,
    /// The eliminations being split on, so that a recursor met again
    /// inside its own arm is refused rather than split forever.
    splitting: Vec<c::Tm>,
}

fn has_rec(t: &c::Tm) -> bool {
    match t {
        c::Tm::Var { x } => x == REC,
        c::Tm::App { f, a } => has_rec(f) || has_rec(a),
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            has_rec(domain) || has_rec(body)
        }
        c::Tm::LetE { ty, value, body } => has_rec(ty) || has_rec(value) || has_rec(body),
        _ => false,
    }
}

fn with_rec(t: &c::Tm, r: &str) -> c::Tm {
    match t {
        c::Tm::Var { x } if x == REC => v(r),
        c::Tm::App { f, a } => app(with_rec(f, r), with_rec(a, r)),
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: Box::new(with_rec(domain, r)),
            body: Box::new(with_rec(body, r)),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: Box::new(with_rec(domain, r)),
            body: Box::new(with_rec(body, r)),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: Box::new(with_rec(ty, r)),
            value: Box::new(with_rec(value, r)),
            body: Box::new(with_rec(body, r)),
        },
        _ => t.clone(),
    }
}

fn spine(t: &c::Tm) -> (&c::Tm, Vec<c::Tm>) {
    let mut args = vec![];
    let mut head = t;
    while let c::Tm::App { f, a } = head {
        args.push((**a).clone());
        head = f;
    }
    args.reverse();
    (head, args)
}

/// `t` with beta and let reduced at its head.
fn head_reduce(mut t: c::Tm) -> c::Tm {
    loop {
        if let c::Tm::LetE { value, body, .. } = &t {
            t = super::holes::instantiate(body, value);
            continue;
        }
        let (head, args) = spine(&t);
        if let (c::Tm::Lam { body, .. }, Some(first)) = (head, args.first()) {
            let reduced = super::holes::instantiate(body, first);
            t = apps(reduced, args[1..].iter().cloned());
            continue;
        }
        return t;
    }
}

fn mentions_bound0(t: &c::Tm) -> bool {
    let found = Cell::new(false);
    map_free(t, 0, &|j, d| {
        if j == 0 {
            found.set(true);
        }
        c::Tm::Bound { i: j + d }
    });
    found.get()
}

impl Cong<'_> {
    fn lowered(&self, t: &c::Tm) -> Result<proverb_core::proof_kernel::Term, Refused> {
        let names: Vec<String> = self.ctx.iter().map(|(x, _)| x.clone()).collect();
        lower_under(&names, t).map_err(|_| "a term the kernel does not represent")
    }

    fn domains(&self) -> Result<Vec<proverb_core::proof_kernel::Term>, Refused> {
        let names: Vec<String> = self.ctx.iter().map(|(x, _)| x.clone()).collect();
        self.ctx
            .iter()
            .enumerate()
            .map(|(i, (_, d))| {
                lower_under(&names[..i], d).map_err(|_| "a binder the kernel does not represent")
            })
            .collect()
    }

    fn back(&self, t: &proverb_core::proof_kernel::Term) -> c::Tm {
        let names: Vec<String> = self.ctx.iter().map(|(x, _)| x.clone()).collect();
        named(&embed(t), &names)
    }

    /// The type of `t`, `REC` taken as `r1`.
    fn infer(&self, t: &c::Tm) -> Result<c::Tm, Refused> {
        let doms = self.domains()?;
        let t = self.lowered(&with_rec(t, &self.r1))?;
        let ty = self
            .kernel
            .with_env(|env| env.infer_in_context(&doms, &t))
            .map_err(|_| "a term whose type is not inferred")?;
        Ok(self.back(&ty))
    }

    fn whnf(&self, t: &c::Tm) -> Result<c::Tm, Refused> {
        let doms = self.domains()?;
        let t = self.lowered(t)?;
        let w = self
            .kernel
            .with_env(|env| env.whnf_in_context(&doms, &t))
            .map_err(|_| "a type not reduced")?;
        Ok(self.back(&w))
    }

    fn sort(&self, ty: &c::Tm) -> Result<u32, Refused> {
        let doms = self.domains()?;
        let t = self.lowered(ty)?;
        self.kernel
            .with_env(|env| env.sort_in_context(&doms, &t))
            .map_err(|_| "a type whose universe is not inferred")
    }

    /// Under a fresh binder of type `ty`, named.
    fn bind(&mut self, base: &str, ty: c::Tm) -> String {
        let x = self.names.fresh(base);
        self.ctx.push((x.clone(), ty));
        x
    }

    /// A proof of `t[r1] = t[r2]`, or `None` when the two are the same
    /// term (no recursive call in `t`).
    fn cong(&mut self, t: &c::Tm) -> Result<Option<c::Tm>, Refused> {
        if !has_rec(t) {
            return Ok(None);
        }
        let t = head_reduce(t.clone());
        // An implication between propositions is `imp a b`, with
        // `imp = fun a b => a -> b`, so it is an application too.
        if let c::Tm::Pi { domain, body } = &t
            && !mentions_bound0(body)
            && self.whnf(&self.infer(domain)?)? == (c::Tm::Sort { u: 0 })
        {
            let b = super::holes::unshift(body, 1).expect("checked above");
            let prop = c::Tm::Sort { u: 0 };
            let imp = c::Tm::Lam {
                domain: Box::new(prop.clone()),
                body: Box::new(c::Tm::Lam {
                    domain: Box::new(prop),
                    body: Box::new(c::Tm::Pi {
                        domain: Box::new(c::Tm::Bound { i: 1 }),
                        body: Box::new(c::Tm::Bound { i: 1 }),
                    }),
                }),
            };
            return self.applied(&imp, &[(**domain).clone(), b]);
        }
        let (head, args) = spine(&t);
        match head {
            c::Tm::Var { x } if x == REC => {
                if args.iter().any(has_rec) {
                    return Err("a recursive call whose arguments make recursive calls");
                }
                Ok(Some(apps(v(&self.h), args)))
            }
            c::Tm::Const { name, levels } if name.ends_with(".rec") => {
                let head = head.clone();
                match self.split(&head, name, levels, &args)? {
                    Some(p) => Ok(Some(p)),
                    None => self.applied(&head, &args),
                }
            }
            c::Tm::Const { .. } | c::Tm::Var { .. } => {
                let head = head.clone();
                self.applied(&head, &args)
            }
            _ => Err("a recursive call under a binder"),
        }
    }

    /// Congruence through an application `head args`, `head` with no
    /// recursive call, argument by argument.
    fn applied(&mut self, head: &c::Tm, args: &[c::Tm]) -> Result<Option<c::Tm>, Refused> {
        let (mut g1, mut g2) = (head.clone(), head.clone());
        let mut pf: Option<c::Tm> = None;
        for a in args {
            let gty = self.whnf(&self.infer(&with_rec(&g1, REC))?)?;
            let c::Tm::Pi { domain, body } = gty else {
                return Err("an application of a value that is not a function");
            };
            let alpha = *domain;
            let a_sort = self.sort(&alpha)?;
            // A proof's two versions are the same proof (irrelevance).
            let pa = if a_sort == 0 { None } else { self.cong(a)? };
            let (a1, a2) = (with_rec(a, &self.r1), with_rec(a, &self.r2));
            if pf.is_some() || pa.is_some() {
                if mentions_bound0(&body) {
                    return Err("a recursive call's result in a type");
                }
                let beta = super::holes::unshift(&body, 1).expect("checked above");
                if self.sort(&beta)? != 1 || (pa.is_some() && a_sort != 1) {
                    return Err("a recursive call's result at a type of another universe");
                }
                let fun_at = if a_sort == 0 {
                    "Eq.congrFunP'"
                } else {
                    "Eq.congrFun'"
                };
                pf = Some(match (pf, pa) {
                    (None, Some(p)) => apps(
                        k("Eq.congrArg'", &[]),
                        [alpha, beta, g1.clone(), a1.clone(), a2.clone(), p],
                    ),
                    (Some(q), None) => apps(
                        k(fun_at, &[]),
                        [alpha, beta, g1.clone(), g2.clone(), q, a1.clone()],
                    ),
                    (Some(q), Some(p)) => apps(
                        k("Eq.congr'", &[]),
                        [
                            alpha,
                            beta,
                            g1.clone(),
                            g2.clone(),
                            a1.clone(),
                            a2.clone(),
                            q,
                            p,
                        ],
                    ),
                    (None, None) => unreachable!("one of them is a proof"),
                });
            }
            g1 = app(g1, a1);
            g2 = app(g2, a2);
        }
        Ok(pf)
    }

    /// An elimination whose arms make recursive calls: the equation by the
    /// same elimination, arm by arm. `None` when the recursive calls are
    /// elsewhere than in the arms.
    fn split(
        &mut self,
        head: &c::Tm,
        name: &str,
        levels: &[u32],
        args: &[c::Tm],
    ) -> Result<Option<c::Tm>, Refused> {
        let ind = &name[..name.len() - ".rec".len()];
        let params = match ind {
            "Bool" | "Nat" | "Int" => 0,
            _ => match self.inductives.iter().find(|i| i.name == ind) {
                Some(i) => i.params as usize,
                None => return Ok(None),
            },
        };
        // The recursor's telescope: parameters, motive, minors, major.
        let mut rty = self.whnf(&self.infer(head)?)?;
        let mut count: usize = 0;
        while let c::Tm::Pi { body, .. } = &rty {
            count += 1;
            rty = (**body).clone();
        }
        let Some(minors) = count.checked_sub(params + 2) else {
            return Ok(None);
        };
        let major_at = params + 1 + minors;
        if args.len() <= major_at {
            return Ok(None);
        }
        let fixed = args[..=params].iter().chain(&args[major_at..]).any(has_rec);
        if fixed {
            return Ok(None);
        }
        let key = apps(head.clone(), args[..major_at].iter().cloned());
        if self.splitting.contains(&key) {
            return Err("a recursive call under structural recursion");
        }
        let extras = args.len() - major_at - 1;
        let pre: Vec<c::Tm> = args[..=params].to_vec();
        let ms: Vec<c::Tm> = args[params + 1..major_at].to_vec();
        // motive': `z => (es) -> rec1 z es = rec2 z es`
        let major = &args[major_at];
        let major_ty = self.infer(major)?;
        let saved = self.ctx.len();
        let z = self.bind("z", major_ty.clone());
        let rec_z = apps(
            head.clone(),
            pre.iter().cloned().chain(ms.iter().cloned()).chain([v(&z)]),
        );
        let es = self.extras(&rec_z, extras)?;
        let lhs = apps(
            with_rec(&rec_z, &self.r1),
            vars(&es.iter().map(|(x, _)| x.clone()).collect::<Vec<_>>()),
        );
        let rhs = apps(
            with_rec(&rec_z, &self.r2),
            vars(&es.iter().map(|(x, _)| x.clone()).collect::<Vec<_>>()),
        );
        let ty = self.infer(&lhs)?;
        let motive_body = pis(&es, eq1(ty, lhs, rhs));
        self.ctx.truncate(saved);
        let motive = lam(&z, major_ty, motive_body);
        // The minors' types at motive', each a telescope of the arm's
        // fields (and recursive results) before `motive' (ctor ..)`.
        let mut elim = k(name, &[0]);
        let _ = levels;
        elim = apps(elim, args[..params].iter().cloned().chain([motive.clone()]));
        let mut ety = self.whnf(&self.infer(&elim)?)?;
        self.splitting.push(key);
        let mut arms = vec![];
        for m in &ms {
            let c::Tm::Pi { domain, body } = ety else {
                return Err("an elimination of another shape");
            };
            let arm = self.arm(&domain, m, head, &pre, &ms, extras)?;
            ety = super::holes::instantiate(&body, &arm);
            arms.push(arm);
        }
        self.splitting.pop();
        Ok(Some(apps(
            elim,
            arms.into_iter()
                .chain([major.clone()])
                .chain(args[major_at + 1..].iter().cloned()),
        )))
    }

    /// The binders of the type of `t` (applied to nothing yet) for its
    /// first `n` arguments, named and pushed to the context.
    fn extras(&mut self, t: &c::Tm, n: usize) -> Result<Vec<(String, c::Tm)>, Refused> {
        let mut out = vec![];
        let mut cur = with_rec(t, REC);
        for _ in 0..n {
            let ty = self.whnf(&self.infer(&cur)?)?;
            let c::Tm::Pi { domain, .. } = ty else {
                return Err("an elimination of another shape");
            };
            let e = self.bind("e", *domain.clone());
            out.push((e.clone(), *domain));
            cur = app(cur, v(&e));
        }
        Ok(out)
    }

    /// One arm of the split: `fun fields => fun es => <cong of the arm>`,
    /// for the minor `m` of the original elimination at its expected type
    /// `expected` (`(fields) -> motive' (ctor fields)`).
    fn arm(
        &mut self,
        expected: &c::Tm,
        m: &c::Tm,
        head: &c::Tm,
        pre: &[c::Tm],
        ms: &[c::Tm],
        extras: usize,
    ) -> Result<c::Tm, Refused> {
        let saved = self.ctx.len();
        let motive = &pre[pre.len() - 1];
        let _ = motive;
        let mut fields: Vec<String> = vec![];
        let mut args: Vec<c::Tm> = vec![];
        let mut ty = expected.clone();
        // fields and recursive results: binders until the motive' redex
        while let c::Tm::Pi { domain, body } = ty {
            let x = self.bind("f", *domain.clone());
            // A recursive result's binder has the motive' at a field as
            // its type; the arm receives the recursor at that field.
            let (dh, dargs) = spine(&domain);
            let arg = match (dh, dargs.last()) {
                (c::Tm::Lam { .. }, Some(field)) => apps(
                    head.clone(),
                    pre.iter()
                        .cloned()
                        .chain(ms.iter().cloned())
                        .chain([field.clone()]),
                ),
                _ => v(&x),
            };
            fields.push(x.clone());
            args.push(arg);
            ty = super::holes::instantiate(&body, &v(&x));
        }
        // the arm's type `motive' (ctor ..)` opens to `(es) -> _ = _`
        let opened = self.whnf(&ty)?;
        let mut es = vec![];
        let mut cur = opened;
        for _ in 0..extras {
            let c::Tm::Pi { domain, body } = cur else {
                return Err("an elimination of another shape");
            };
            let e = self.bind("e", *domain.clone());
            es.push(e.clone());
            cur = super::holes::instantiate(&body, &v(&e));
        }
        let t = apps(m.clone(), args.into_iter().chain(vars(&es)));
        let proof = match self.cong(&t)? {
            Some(p) => p,
            None => {
                let ty = self.infer(&t)?;
                apps(k("Eq.refl", &[1]), [ty, with_rec(&t, &self.r1)])
            }
        };
        let binders: Vec<(String, c::Tm)> = self.ctx[saved..].to_vec();
        self.ctx.truncate(saved);
        Ok(lams(&binders, proof))
    }
}
