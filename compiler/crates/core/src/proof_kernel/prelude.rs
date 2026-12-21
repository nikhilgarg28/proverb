//! Types of the fixed kernel vocabulary. These are the constructors and
//! elimination principles of the admitted logical data, plus natural-number
//! operations. User text cannot add a bodyless declaration to this table.
use super::{Result, Term};

pub(super) fn arity(name: &str) -> Option<usize> {
    Some(match name {
        "Eq.rec" | "PSigma" | "PSigma.mk" | "PSigma.fst" | "PSigma.snd" | "PUnit.rec" => 2,
        "Int" | "Int.ofNat" | "Int.negSucc" => 0,
        "Nat.le" | "Nat.le.refl" | "Nat.le.step" | "Nat.le.rec" => 0,
        "Int.rec" | "Nat.rec" | "Bool.rec" | "False.elim" | "Eq" | "Eq.refl" | "PUnit"
        | "PUnit.unit" => 1,
        "Nat" | "Nat.zero" | "Nat.succ" | "Nat.pred" | "Nat.add" | "Nat.mul" | "Nat.sub"
        | "Nat.beq" | "Nat.ble" | "Bool" | "Bool.false" | "Bool.true" | "True" | "True.intro"
        | "False" | "And" | "And.intro" | "And.left" | "And.right" | "Or" | "Or.inl" | "Or.inr"
        | "Or.elim" => 0,
        n if memory(n) => 0,
        "funext" => 0,
        _ => return None,
    })
}

// Named templates are lowered hygienically to de Bruijn terms. They are only
// a notation for this fixed table, not a name-resolution shortcut in the kernel.
#[derive(Clone)]
enum T {
    V(&'static str),
    C(&'static str, Vec<u32>),
    Sort(u32),
    App(Box<T>, Box<T>),
    Pi(&'static str, Box<T>, Box<T>),
    Lam(&'static str, Box<T>, Box<T>),
    Nat(u32),
}
fn v(n: &'static str) -> T {
    T::V(n)
}
fn c(n: &'static str) -> T {
    T::C(n, vec![])
}
fn cu(n: &'static str, u: u32) -> T {
    T::C(n, vec![u])
}
fn app(f: T, a: T) -> T {
    T::App(Box::new(f), Box::new(a))
}
fn lam(n: &'static str, a: T, b: T) -> T {
    T::Lam(n, Box::new(a), Box::new(b))
}
fn apps(f: T, args: impl IntoIterator<Item = T>) -> T {
    args.into_iter().fold(f, app)
}
fn pi(n: &'static str, a: T, b: T) -> T {
    T::Pi(n, Box::new(a), Box::new(b))
}
fn arrow(a: T, b: T) -> T {
    pi("_", a, b)
}
fn close(t: &T, ctx: &mut Vec<&'static str>) -> Term {
    match t {
        T::V(n) => Term::Bound {
            index: ctx
                .iter()
                .rev()
                .position(|x| x == n)
                .expect("closed prelude template") as u32,
        },
        T::C(n, levels) => Term::Constant {
            name: (*n).into(),
            levels: levels.clone(),
        },
        T::Sort(level) => Term::Sort { level: *level },
        T::Nat(n) => Term::Nat {
            value: n.to_string(),
        },
        T::App(f, a) => Term::App {
            r#fn: Box::new(close(f, ctx)),
            arg: Box::new(close(a, ctx)),
        },
        T::Pi(n, a, b) | T::Lam(n, a, b) => {
            let domain = close(a, ctx);
            ctx.push(n);
            let body = close(b, ctx);
            ctx.pop();
            let domain = Box::new(domain);
            let body = Box::new(body);
            if matches!(t, T::Lam(..)) {
                Term::Lam { domain, body }
            } else {
                Term::Pi { domain, body }
            }
        }
    }
}

/// The memory prelude (RFC 0085 `logic.val`, `logic.store`), as in the Lean
/// model's `memoryPrelude`: `Val` is one small type, `Plain` and `Store`
/// predicates on the first universe, `Val.of` encodes a value of a storable
/// type, `Val.decode` reads one back (given a default of the type) and
/// `Val.decode_of` says decoding inverts encoding, so the encoding is
/// injective (proved, not assumed). The
/// closure facts are the only way to prove `Plain` or `Store`, with the
/// per-inductive facts `Plain[T]` and `Store[T]` added at admission.
/// `design/TRUST.md` lists them as `trusted.val-encoding`.
pub(super) const MEMORY: &[&str] = &[
    "Val",
    "Plain",
    "Store",
    "Val.of",
    "Val.decode",
    "Val.decode_of",
    "Store.val",
    "Plain.store",
    "Plain.prop",
    "Plain.nat",
    "Plain.int",
    "Plain.bool",
    "Plain.unit",
    "Plain.pi",
    "Store.pi",
    "Plain.sigma",
    "Store.sigma",
    "Plain.sigma_prop",
    "Store.sigma_prop",
    "Plain.prop_sigma",
    "Store.prop_sigma",
    "Plain.prop_pi",
    "Store.prop_pi",
];

fn memory(name: &str) -> bool {
    MEMORY.contains(&name)
}

/// The memory prelude's type of `name`.
fn memory_signature(name: &str) -> T {
    let ty = T::Sort(1);
    let plain: fn(T) -> T = |t| app(c("Plain"), t);
    let store: fn(T) -> T = |t| app(c("Store"), t);
    let val = c("Val");
    let of = |x: T| apps(c("Val.of"), [v("T"), v("s"), x]);
    let decode = |d: T, x: T| apps(c("Val.decode"), [v("T"), v("s"), d, x]);
    let eq = |ty: T, a: T, b: T| apps(cu("Eq", 1), [ty, a, b]);
    // `class A -> (forall x : A, class' (B x)) -> res (former A B)`, over
    // `A : Type` and `B : A -> Type`
    let former = |ha: fn(T) -> T, hb: fn(T) -> T, res: fn(T) -> T, build: T| {
        pi(
            "A",
            ty.clone(),
            pi(
                "B",
                arrow(v("A"), ty.clone()),
                arrow(
                    ha(v("A")),
                    arrow(pi("x", v("A"), hb(app(v("B"), v("x")))), res(build)),
                ),
            ),
        )
    };
    // `(A : Prop) (B : A -> Type), (forall x : A, class (B x)) -> class
    // (former A B)`: over a proposition (a proof field, a marker)
    let prop_former = |class: fn(T) -> T, build: T| {
        pi(
            "A",
            T::Sort(0),
            pi(
                "B",
                arrow(v("A"), ty.clone()),
                arrow(pi("x", v("A"), class(app(v("B"), v("x")))), class(build)),
            ),
        )
    };
    // `(A : Type) (B : A -> Prop), class A -> class (PSigma A B)`: a value
    // with a proof about it
    let sigma_prop = |class: fn(T) -> T| {
        pi(
            "A",
            ty.clone(),
            pi(
                "B",
                arrow(v("A"), T::Sort(0)),
                arrow(
                    class(v("A")),
                    class(apps(T::C("PSigma", vec![1, 0]), [v("A"), v("B")])),
                ),
            ),
        )
    };
    let prop_sigma = || apps(T::C("PSigma", vec![0, 1]), [v("A"), v("B")]);
    let function = || pi("x", v("A"), app(v("B"), v("x")));
    let sigma = || apps(T::C("PSigma", vec![1, 1]), [v("A"), v("B")]);
    match name {
        "Val" => ty,
        "Plain" | "Store" => arrow(ty, T::Sort(0)),
        "Val.of" => pi("T", ty, pi("s", store(v("T")), arrow(v("T"), val))),
        "Val.decode" => pi(
            "T",
            ty,
            pi("s", store(v("T")), arrow(v("T"), arrow(val, v("T")))),
        ),
        "Val.decode_of" => pi(
            "T",
            ty,
            pi(
                "s",
                store(v("T")),
                pi(
                    "d",
                    v("T"),
                    pi("x", v("T"), eq(v("T"), decode(v("d"), of(v("x"))), v("x"))),
                ),
            ),
        ),
        "Store.val" => store(val),
        "Plain.store" => pi("T", ty, arrow(plain(v("T")), store(v("T")))),
        "Plain.prop" => plain(T::Sort(0)),
        "Plain.nat" => plain(c("Nat")),
        "Plain.int" => plain(c("Int")),
        "Plain.bool" => plain(c("Bool")),
        "Plain.unit" => plain(cu("PUnit", 1)),
        "Plain.pi" => former(plain, plain, plain, function()),
        "Store.pi" => former(plain, store, store, function()),
        "Plain.sigma" => former(plain, plain, plain, sigma()),
        "Store.sigma" => former(store, store, store, sigma()),
        "Plain.sigma_prop" => sigma_prop(plain),
        "Store.sigma_prop" => sigma_prop(store),
        "Plain.prop_sigma" => prop_former(plain, prop_sigma()),
        "Store.prop_sigma" => prop_former(store, prop_sigma()),
        "Plain.prop_pi" => prop_former(plain, function()),
        "Store.prop_pi" => prop_former(store, function()),
        _ => unreachable!("not in the memory prelude"),
    }
}

pub(super) fn signature(name: &str, levels: &[u32]) -> Result<Term> {
    if arity(name) != Some(levels.len()) {
        return Err(format!("invalid primitive {name}"));
    }
    let u = levels.first().copied().unwrap_or(0);
    let prop = T::Sort(0);
    let nat = c("Nat");
    let bool_ = c("Bool");
    let pair = |op| apps(c(op), [v("a"), v("b")]);
    let binary_props = |body| pi("a", prop.clone(), pi("b", prop.clone(), body));
    let t = match name {
        "Nat" | "Int" | "Bool" => T::Sort(1),
        "Int.ofNat" | "Int.negSucc" => arrow(nat.clone(), c("Int")),
        "PUnit" => T::Sort(u),
        "PUnit.unit" => cu("PUnit", u),
        "PUnit.rec" => {
            let unit = cu("PUnit", levels[1]);
            pi(
                "motive",
                arrow(unit.clone(), T::Sort(u)),
                arrow(
                    app(v("motive"), cu("PUnit.unit", levels[1])),
                    pi("x", unit, app(v("motive"), v("x"))),
                ),
            )
        }
        "True" | "False" => prop.clone(),
        "Nat.zero" => nat.clone(),
        "Nat.succ" | "Nat.pred" => arrow(nat.clone(), nat.clone()),
        "Nat.add" | "Nat.mul" | "Nat.sub" => arrow(nat.clone(), arrow(nat.clone(), nat.clone())),
        "Nat.beq" | "Nat.ble" => arrow(nat.clone(), arrow(nat.clone(), bool_.clone())),
        "Bool.false" | "Bool.true" => bool_.clone(),
        "True.intro" => c("True"),
        "False.elim" => pi("C", T::Sort(u), arrow(c("False"), v("C"))),
        "And" | "Or" => binary_props(prop.clone()),
        "And.intro" => binary_props(arrow(v("a"), arrow(v("b"), pair("And")))),
        "And.left" => binary_props(arrow(pair("And"), v("a"))),
        "And.right" => binary_props(arrow(pair("And"), v("b"))),
        "Or.inl" => binary_props(arrow(v("a"), pair("Or"))),
        "Or.inr" => binary_props(arrow(v("b"), pair("Or"))),
        "Or.elim" => binary_props(pi(
            "C",
            prop.clone(),
            arrow(
                pair("Or"),
                arrow(arrow(v("a"), v("C")), arrow(arrow(v("b"), v("C")), v("C"))),
            ),
        )),
        "Eq" => pi("A", T::Sort(u), arrow(v("A"), arrow(v("A"), prop.clone()))),
        "Eq.refl" => pi(
            "A",
            T::Sort(u),
            pi("a", v("A"), apps(cu("Eq", u), [v("A"), v("a"), v("a")])),
        ),
        "Nat.le" => arrow(nat.clone(), arrow(nat.clone(), prop.clone())),
        "Nat.le.refl" => pi("n", nat.clone(), apps(c("Nat.le"), [v("n"), v("n")])),
        "Nat.le.step" => pi(
            "n",
            nat.clone(),
            pi(
                "m",
                nat.clone(),
                arrow(
                    apps(c("Nat.le"), [v("n"), v("m")]),
                    apps(c("Nat.le"), [v("n"), app(c("Nat.succ"), v("m"))]),
                ),
            ),
        ),
        "Nat.le.rec" => {
            let le = |x, y| apps(c("Nat.le"), [x, y]);
            let motive = |x, h| apps(v("motive"), [x, h]);
            let refl = app(c("Nat.le.refl"), v("n"));
            let next = apps(c("Nat.le.step"), [v("n"), v("m"), v("h")]);
            let step = pi(
                "m",
                nat.clone(),
                pi(
                    "h",
                    le(v("n"), v("m")),
                    arrow(
                        motive(v("m"), v("h")),
                        motive(app(c("Nat.succ"), v("m")), next),
                    ),
                ),
            );
            pi(
                "n",
                nat.clone(),
                pi(
                    "motive",
                    pi("m", nat.clone(), arrow(le(v("n"), v("m")), prop.clone())),
                    arrow(
                        motive(v("n"), refl),
                        arrow(
                            step,
                            pi(
                                "m",
                                nat.clone(),
                                pi("h", le(v("n"), v("m")), motive(v("m"), v("h"))),
                            ),
                        ),
                    ),
                ),
            )
        }
        "PSigma" | "PSigma.mk" | "PSigma.fst" | "PSigma.snd" => {
            let w = levels[1];
            let pair = || apps(T::C("PSigma", levels.to_vec()), [v("A"), v("B")]);
            let body = match name {
                "PSigma" => T::Sort(1.max(u).max(w)),
                "PSigma.mk" => pi("x", v("A"), arrow(app(v("B"), v("x")), pair())),
                "PSigma.fst" => arrow(pair(), v("A")),
                _ => pi(
                    "p",
                    pair(),
                    app(
                        v("B"),
                        apps(
                            T::C("PSigma.fst", levels.to_vec()),
                            [v("A"), v("B"), v("p")],
                        ),
                    ),
                ),
            };
            pi("A", T::Sort(u), pi("B", arrow(v("A"), T::Sort(w)), body))
        }
        "Eq.rec" => {
            let w = levels[1];
            let eq = |x, y| apps(cu("Eq", w), [v("A"), x, y]);
            let motive = |x, h| apps(v("motive"), [x, h]);
            let refl = apps(cu("Eq.refl", w), [v("A"), v("a")]);
            pi(
                "A",
                T::Sort(w),
                pi(
                    "a",
                    v("A"),
                    pi(
                        "motive",
                        pi("b", v("A"), arrow(eq(v("a"), v("b")), T::Sort(u))),
                        arrow(
                            motive(v("a"), refl),
                            pi(
                                "b",
                                v("A"),
                                pi("h", eq(v("a"), v("b")), motive(v("b"), v("h"))),
                            ),
                        ),
                    ),
                ),
            )
        }
        "Int.rec" => {
            let branch = |constructor| {
                pi(
                    "n",
                    nat.clone(),
                    app(v("motive"), app(c(constructor), v("n"))),
                )
            };
            pi(
                "motive",
                arrow(c("Int"), T::Sort(u)),
                arrow(
                    branch("Int.ofNat"),
                    arrow(
                        branch("Int.negSucc"),
                        pi("i", c("Int"), app(v("motive"), v("i"))),
                    ),
                ),
            )
        }
        "Bool.rec" => pi(
            "motive",
            arrow(bool_.clone(), T::Sort(u)),
            arrow(
                app(v("motive"), c("Bool.false")),
                arrow(
                    app(v("motive"), c("Bool.true")),
                    pi("b", bool_.clone(), app(v("motive"), v("b"))),
                ),
            ),
        ),
        "Nat.rec" => pi(
            "motive",
            arrow(nat.clone(), T::Sort(u)),
            arrow(
                app(v("motive"), c("Nat.zero")),
                arrow(
                    pi(
                        "n",
                        nat.clone(),
                        arrow(
                            app(v("motive"), v("n")),
                            app(v("motive"), app(c("Nat.succ"), v("n"))),
                        ),
                    ),
                    pi("n", nat.clone(), app(v("motive"), v("n"))),
                ),
            ),
        ),
        n if memory(n) => memory_signature(n),
        // Function extensionality (`logic.funext`), for functions between
        // two types of the first universe: as the Lean model admits it,
        // where it is Lean's own theorem.
        "funext" => {
            let ty = T::Sort(1);
            let eq = |t: T, a: T, b: T| apps(cu("Eq", 1), [t, a, b]);
            let fun = || arrow(v("A"), v("B"));
            pi(
                "A",
                ty.clone(),
                pi(
                    "B",
                    ty,
                    pi(
                        "f",
                        fun(),
                        pi(
                            "g",
                            fun(),
                            arrow(
                                pi(
                                    "x",
                                    v("A"),
                                    eq(v("B"), app(v("f"), v("x")), app(v("g"), v("x"))),
                                ),
                                eq(fun(), v("f"), v("g")),
                            ),
                        ),
                    ),
                ),
            )
        }
        _ => return Err(format!("unknown primitive {name}")),
    };
    Ok(close(&t, &mut vec![]))
}

/// The prelude's division and remainder on `Nat` (`Kernel.Integers` in the
/// Lean model, owner's decision 2026-12-10): `Nat.modGo`, `Nat.divGo`,
/// `Nat.mod` and `Nat.div`, by recursion on a fuel that doubles the divisor
/// at each step. They are ordinary definitions that both kernels unfold
/// alike; the kernel computes `Nat.div` and `Nat.mod` natively on two
/// numerals only when an admitted definition is exactly one of these
/// (`Admitted::native`), and its tests compare that with the unfolding.
pub fn quotient_definitions() -> Vec<super::Definition> {
    let nat = || c("Nat");
    let fn2 = || arrow(nat(), arrow(nat(), nat()));
    let bnat = |f: T, t: T, x: T| apps(cu("Bool.rec", 1), [lam("_", c("Bool"), nat()), f, t, x]);
    let ble = |a: T, b: T| apps(c("Nat.ble"), [a, b]);
    let twice = |m: T| apps(c("Nat.mul"), [T::Nat(2), m]);
    let succ = |x: T| app(c("Nat.succ"), x);
    let go = |zero: T, step: T| {
        lam(
            "fuel",
            nat(),
            apps(
                cu("Nat.rec", 1),
                [
                    lam("_", nat(), fn2()),
                    zero,
                    lam(
                        "_",
                        nat(),
                        lam("ih", fn2(), lam("n", nat(), lam("m", nat(), step))),
                    ),
                    v("fuel"),
                ],
            ),
        )
    };
    let recurse = || apps(v("ih"), [v("n"), twice(v("m"))]);
    let below = || ble(succ(v("n")), v("m"));
    let mod_step = bnat(
        app(
            lam(
                "r",
                nat(),
                bnat(
                    v("r"),
                    apps(c("Nat.sub"), [v("r"), v("m")]),
                    ble(v("m"), v("r")),
                ),
            ),
            recurse(),
        ),
        v("n"),
        below(),
    );
    let div_step = bnat(
        app(
            lam(
                "q",
                nat(),
                apps(
                    c("Nat.add"),
                    [
                        apps(c("Nat.mul"), [v("q"), T::Nat(2)]),
                        bnat(
                            T::Nat(0),
                            T::Nat(1),
                            ble(
                                v("m"),
                                apps(
                                    c("Nat.sub"),
                                    [v("n"), apps(c("Nat.mul"), [v("q"), twice(v("m"))])],
                                ),
                            ),
                        ),
                    ],
                ),
            ),
            recurse(),
        ),
        T::Nat(0),
        below(),
    );
    let top = |go_name: &'static str, zero_divisor: T| {
        lam(
            "n",
            nat(),
            lam(
                "m",
                nat(),
                bnat(
                    apps(c(go_name), [succ(v("n")), v("n"), v("m")]),
                    zero_divisor,
                    apps(c("Nat.beq"), [v("m"), T::Nat(0)]),
                ),
            ),
        )
    };
    // `Nat.bitwiseGo`'s step: `0` when `a + b = 0`, else
    // `2 * ih (a / 2) (b / 2) + f (a % 2) (b % 2)`, the bit last, so that
    // a stuck bit leaves the sum stuck without reducing the rest.
    let bitwise_step = || {
        let half = |x: &'static str| apps(c("Nat.div"), [v(x), T::Nat(2)]);
        let low = |x: &'static str| apps(c("Nat.mod"), [v(x), T::Nat(2)]);
        bnat(
            apps(
                c("Nat.add"),
                [
                    twice(apps(v("ih"), [half("a"), half("b")])),
                    apps(v("f"), [low("a"), low("b")]),
                ],
            ),
            T::Nat(0),
            apps(
                c("Nat.beq"),
                [apps(c("Nat.add"), [v("a"), v("b")]), T::Nat(0)],
            ),
        )
    };
    // `Nat.land` and the rest: `Nat.bitwiseGo` of the bit function over `p`
    // and `q`, on the fuel `a + b + 1`.
    let bitwise = |bit: T| {
        lam(
            "a",
            nat(),
            lam(
                "b",
                nat(),
                apps(
                    c("Nat.bitwiseGo"),
                    [
                        lam("p", nat(), lam("q", nat(), bit)),
                        succ(apps(c("Nat.add"), [v("a"), v("b")])),
                        v("a"),
                        v("b"),
                    ],
                ),
            ),
        )
    };
    let def = |name: &str, ty: T, value: T| super::Definition {
        name: name.into(),
        r#type: close(&ty, &mut vec![]),
        value: close(&value, &mut vec![]),
        opaque_body: false,
    };
    vec![
        def(
            "Nat.modGo",
            arrow(nat(), fn2()),
            go(lam("n", nat(), lam("_", nat(), v("n"))), mod_step),
        ),
        def(
            "Nat.divGo",
            arrow(nat(), fn2()),
            go(lam("_", nat(), lam("_", nat(), T::Nat(0))), div_step),
        ),
        def("Nat.mod", fn2(), top("Nat.modGo", v("n"))),
        def("Nat.div", fn2(), top("Nat.divGo", T::Nat(0))),
        def(
            "Nat.bitwiseGo",
            arrow(fn2(), arrow(nat(), fn2())),
            lam(
                "f",
                fn2(),
                lam(
                    "fuel",
                    nat(),
                    apps(
                        cu("Nat.rec", 1),
                        [
                            lam("_", nat(), fn2()),
                            lam("a", nat(), lam("b", nat(), T::Nat(0))),
                            lam(
                                "_",
                                nat(),
                                lam(
                                    "ih",
                                    fn2(),
                                    lam("a", nat(), lam("b", nat(), bitwise_step())),
                                ),
                            ),
                            v("fuel"),
                        ],
                    ),
                ),
            ),
        ),
        def(
            "Nat.land",
            fn2(),
            bitwise(apps(c("Nat.mul"), [v("p"), v("q")])),
        ),
        def(
            "Nat.lor",
            fn2(),
            bitwise(apps(
                c("Nat.sub"),
                [
                    apps(c("Nat.add"), [v("p"), v("q")]),
                    apps(c("Nat.mul"), [v("p"), v("q")]),
                ],
            )),
        ),
        def(
            "Nat.xor",
            fn2(),
            bitwise(apps(
                c("Nat.sub"),
                [
                    apps(c("Nat.add"), [v("p"), v("q")]),
                    twice(apps(c("Nat.mul"), [v("p"), v("q")])),
                ],
            )),
        ),
    ]
}
