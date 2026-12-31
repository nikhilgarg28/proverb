//! Types of the fixed kernel vocabulary. These are the constructors and
//! elimination principles of the admitted logical data, plus natural-number
//! operations, the logic's two assumptions, `Prop.classical` with its law
//! (`assumed.classical`) and function extensionality (`logic.funext`), and
//! the certificates of linear arithmetic (`logic.hole.linear.certificate`),
//! which `super::linear` computes. User text cannot add a bodyless
//! declaration to this table.
use super::{Level, Result, Store, Term};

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
        "funext" => 2,
        "Prop.classical" | "Prop.classical.law" => 0,
        "Lin.ok" | "Lin.Holds" | "Lin.holds" => 0,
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
fn close_in(st: &Store, t: &T, ctx: &mut Vec<&'static str>) -> Term {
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
            levels: levels.iter().map(|&u| Level::read(st, u)).collect(),
        },
        T::Sort(level) => Term::Sort {
            level: Level::read(st, *level),
        },
        T::Nat(n) => Term::Nat {
            value: n.to_string(),
        },
        T::App(f, a) => Term::App {
            r#fn: Box::new(close_in(st, f, ctx)),
            arg: Box::new(close_in(st, a, ctx)),
        },
        T::Pi(n, a, b) | T::Lam(n, a, b) => {
            let domain = close_in(st, a, ctx);
            ctx.push(n);
            let body = close_in(st, b, ctx);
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

pub(super) fn signature(name: &str, levels: &[u32]) -> Result<Term> {
    signature_in(&mut Store::new(), name, levels)
}
pub(super) fn signature_in(st: &mut Store, name: &str, levels: &[u32]) -> Result<Term> {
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
        // The `bool` that is `true` exactly when the proposition holds
        // (`logic.classical`). It has no body, so it has no value.
        "Prop.classical" => arrow(prop.clone(), bool_.clone()),
        "Lin.ok" => arrow(nat.clone(), arrow(nat.clone(), bool_.clone())),
        "Lin.Holds" => arrow(nat.clone(), prop.clone()),
        "Lin.holds" => pi(
            "s",
            nat.clone(),
            pi(
                "c",
                nat.clone(),
                arrow(
                    apps(
                        cu("Eq", 1),
                        [
                            bool_.clone(),
                            apps(c("Lin.ok"), [v("s"), v("c")]),
                            c("Bool.true"),
                        ],
                    ),
                    app(c("Lin.Holds"), v("s")),
                ),
            ),
        ),
        "Prop.classical.law" => {
            let value = app(c("Prop.classical"), v("p"));
            let holds = apps(cu("Eq", 1), [bool_.clone(), value, c("Bool.true")]);
            let halves = [arrow(holds.clone(), v("p")), arrow(v("p"), holds)];
            pi("p", prop.clone(), apps(c("And"), halves))
        }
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
                "PSigma" => T::Sort({
                    let a = st.level_max(1, u)?;
                    st.level_max(a, w)?
                }),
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
        // Lean checks this definition using its own funext.
        "funext" => {
            let (w, u) = (levels[0], levels[1]);
            let eq = |t: T, a: T, b: T| apps(cu("Eq", u), [t, a, b]);
            let max = if u == 0 { 0 } else { st.level_max(w, u)? };
            let whole = |a: T, b: T| apps(cu("Eq", max), [arrow(v("A"), v("B")), a, b]);
            let fun = || arrow(v("A"), v("B"));
            pi(
                "A",
                T::Sort(w),
                pi(
                    "B",
                    T::Sort(u),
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
                                whole(v("f"), v("g")),
                            ),
                        ),
                    ),
                ),
            )
        }
        _ => return Err(format!("unknown primitive {name}")),
    };
    Ok(close_in(st, &t, &mut vec![]))
}

/// The prelude's division and remainder on `Nat` (`Kernel.Integers` in the
/// Lean model, owner's decision 2026-12-10): `Nat.modGo`, `Nat.divGo`,
/// `Nat.mod` and `Nat.div`, by recursion on a fuel that doubles the divisor
/// at each step. They are ordinary definitions that both kernels unfold
/// alike; the kernel computes `Nat.div` and `Nat.mod` natively on two
/// numerals only when an admitted definition is exactly one of these
/// (`Admitted::native`), and its tests compare that with the unfolding.
pub fn quotient_definitions() -> Vec<super::Definition> {
    QUOTIENTS.clone()
}

/// Whether `d` is one of [`quotient_definitions`].
pub fn defines_quotient(d: &super::Definition) -> bool {
    let same = |q: &super::Definition| q.r#type == d.r#type && q.value == d.value;
    QUOTIENTS.iter().any(|q| q.name == d.name && same(q))
}

/// The operations on lists that the kernel looks through to read an element
/// (`Kernel::native_element`).
pub const LIST_OPERATIONS: [&str; 5] = [
    "List.get",
    "List.modify",
    "List.replicate",
    "List.take",
    "List.drop",
];

/// Whether `d` is the exported prelude's definition of one of
/// [`LIST_OPERATIONS`].
pub fn defines_list_operation(d: &super::Definition) -> bool {
    LIST_OPERATIONS.contains(&d.name.as_str())
        && (crate::chapter13::read_prelude().0.definitions.iter())
            .find(|p| p.name == d.name)
            .is_some_and(|p| {
                p.level_params == d.level_params && p.r#type == d.r#type && p.value == d.value
            })
}

static QUOTIENTS: std::sync::LazyLock<Vec<super::Definition>> =
    std::sync::LazyLock::new(define_quotients);

fn define_quotients() -> Vec<super::Definition> {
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
        level_params: 0,
        name: name.into(),
        r#type: close_in(&Store::new(), &ty, &mut vec![]).into(),
        value: close_in(&Store::new(), &value, &mut vec![]).into(),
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
