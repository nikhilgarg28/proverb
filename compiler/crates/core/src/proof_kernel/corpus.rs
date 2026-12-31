//! Fixed and generated comparison requests. These construct candidate terms;
//! they confer no authority on the kernel's environment.
mod linear;
pub use linear::damaged as damaged_certificates;

use super::{CheckedLogicEnv, Ctor, Definition, Inductive, Level, Request, Term, prelude};
fn c(n: &str) -> Term {
    cu(n, vec![])
}
fn cu(n: &str, levels: Vec<u32>) -> Term {
    Term::Constant {
        name: n.into(),
        levels: levels.iter().copied().map(Into::into).collect(),
    }
}
fn b(index: u32) -> Term {
    Term::Bound { index }
}
fn s(level: u32) -> Term {
    Term::Sort {
        level: level.into(),
    }
}
fn n(value: impl ToString) -> Term {
    Term::Nat {
        value: value.to_string(),
    }
}
fn a(f: Term, arg: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    }
}
fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, a)
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn eq(ty: Term, x: Term, y: Term) -> Term {
    apps(cu("Eq", vec![1]), [ty, x, y])
}
fn refl(ty: Term, x: Term) -> Term {
    apps(cu("Eq.refl", vec![1]), [ty, x])
}
fn r(term: Term, r#type: Term) -> Request {
    Request {
        inductives: vec![],
        definitions: vec![],
        level_params: 0,
        reserved: vec![],
        term,
        r#type,
    }
}

pub fn requests(generated: usize) -> Vec<(String, Request, bool)> {
    let id = lam(s(0), lam(b(0), b(0)));
    let id_ty = pi(s(0), pi(b(0), b(1)));
    let mut out: Vec<(String, Request, bool)> = vec![];
    let mut add = |name: &str, req: Request, accept: bool| out.push((name.into(), req, accept));
    let p = Level::param(0);
    let sort = |level| Term::Sort { level };
    let constant = |name: &str, levels| Term::Constant {
        name: name.into(),
        levels,
    };
    for arity in [1, 2] {
        let u = Level::param(1);
        let mut request = r(sort(u.clone()), sort(Level::Succ { u: Box::new(u) }));
        request.level_params = arity;
        add(
            &format!("open judgement with {arity} levels"),
            request,
            arity == 2,
        );
    }
    let generic_id = Definition {
        level_params: 1,
        name: "genericId".into(),
        r#type: pi(sort(p.clone()), pi(b(0), b(1))).into(),
        value: lam(sort(p.clone()), lam(b(0), b(0))).into(),
        opaque_body: false,
    };
    let mut opened = r(
        apps(constant("genericId", vec![1.into()]), [c("Nat"), n(3)]),
        c("Nat"),
    );
    opened.definitions = super::unfold::definition(
        &generic_id,
        Level::Succ {
            u: Box::new(p.clone()),
        },
        p.clone(),
        2,
    )
    .unwrap();
    add("open a sealed polymorphic identity", opened.clone(), true);
    opened.definitions[0].level_params = 0;
    add("sealed identity with missing level binders", opened, false);
    for (name, levels, ok) in [
        ("small", vec![1.into()], true),
        ("missing", vec![], false),
        ("extra", vec![1.into(), 2.into()], false),
        ("Prop", vec![0.into()], false),
        ("undeclared", vec![p.clone()], false),
        ("wrong size", vec![2.into()], false),
    ] {
        let mut req = r(
            apps(constant("genericId", levels), [c("Nat"), n(3)]),
            c("Nat"),
        );
        req.definitions.push(generic_id.clone());
        add(&format!("polymorphic identity {name}"), req, ok);
    }
    for arity in [1, 2] {
        let both = Level::Max {
            a: Box::new(p.clone()),
            b: Box::new(Level::param(1)),
        };
        let alias = Definition {
            name: "aliasId".into(),
            level_params: arity,
            r#type: pi(sort(both.clone()), pi(b(0), b(1))).into(),
            value: constant("genericId", vec![both]).into(),
            opaque_body: false,
        };
        let mut req = r(apps(cu("aliasId", vec![1, 2]), [s(1), c("Nat")]), s(1));
        req.definitions = vec![generic_id.clone(), alias];
        add(
            &format!("maximum under {arity} parameters"),
            req,
            arity == 2,
        );
    }
    for i in 0..generated.min(32) + 1 {
        let u = 1 + (i % 4) as u32;
        let field = sort(p.clone());
        let box_at = constant("Wrapper", vec![p.clone()]);
        let wrapper = Inductive {
            name: "Wrapper".into(),
            level_params: 1,
            params: 1,
            after: None,
            group: vec![],
            r#type: pi(field.clone(), field.clone()).into(),
            ctors: vec![Ctor {
                name: "Wrapper.mk".into(),
                r#type: pi(field, pi(b(0), a(box_at, b(1)))).into(),
            }],
        };
        let ty = if u == 1 { c("Nat") } else { s(u - 1) };
        let x = match u {
            1 => n(i),
            2 => c("Nat"),
            _ => s(u - 2),
        };
        let made = apps(cu("Wrapper.mk", vec![u]), [ty.clone(), x]);
        let wrapped = a(cu("Wrapper", vec![u]), ty.clone());
        let read = apps(
            cu("Wrapper.rec", vec![u, u]),
            [
                ty.clone(),
                lam(wrapped, ty.clone()),
                lam(ty.clone(), b(0)),
                made,
            ],
        );
        let mut req = r(read, ty);
        req.inductives.push(wrapper);
        add(&format!("level recursor {i}"), req.clone(), true);
        req.inductives[0].r#type = pi(sort(p.clone()), s(1)).into();
        add(&format!("oversized field {i}"), req, false);
    }
    add("Int is a type", r(c("Int"), s(1)), true);
    add(
        "Int has no universe parameters",
        r(cu("Int", vec![1]), s(1)),
        false,
    );
    add(
        "Int is not Nat",
        r(lam(c("Int"), b(0)), pi(c("Int"), c("Nat"))),
        false,
    );
    for constructor in ["Int.ofNat", "Int.negSucc"] {
        for magnitude in [
            "0",
            "1",
            "127",
            "9223372036854775808",
            "170141183460469231731687303715884105728",
            "9999999999999999999999999999999999999999999999999999999",
        ] {
            let value = a(c(constructor), n(magnitude));
            add("signed model constructor", r(value.clone(), c("Int")), true);
            add(
                "signed model reflexivity",
                r(
                    refl(c("Int"), value.clone()),
                    eq(c("Int"), value.clone(), value.clone()),
                ),
                true,
            );
            let other = a(
                c(if constructor == "Int.ofNat" {
                    "Int.negSucc"
                } else {
                    "Int.ofNat"
                }),
                n(magnitude),
            );
            add(
                "opposite signed constructors differ",
                r(refl(c("Int"), value.clone()), eq(c("Int"), value, other)),
                false,
            );
        }
        let tag = apps(
            cu("Int.rec", vec![1]),
            [
                lam(c("Int"), c("Nat")),
                lam(c("Nat"), b(0)),
                lam(c("Nat"), a(c("Nat.succ"), b(0))),
                a(c(constructor), n("41")),
            ],
        );
        for expected in ["41", "42"] {
            add(
                "signed recursor selects its constructor and binds the stored natural",
                r(
                    refl(c("Nat"), tag.clone()),
                    eq(c("Nat"), tag.clone(), n(expected)),
                ),
                (constructor == "Int.negSucc") == (expected == "42"),
            );
        }
        add(
            "signed constructor requires Nat",
            r(a(c(constructor), c("Bool.false")), c("Int")),
            false,
        );
        add(
            "signed constructor is monomorphic",
            r(cu(constructor, vec![1]), pi(c("Nat"), c("Int"))),
            false,
        );
    }
    add(
        "polymorphic proof identity",
        r(id.clone(), id_ty.clone()),
        true,
    );
    add(
        "False cannot be proved by True",
        r(c("True.intro"), c("False")),
        false,
    );
    add("unbound variable", r(b(0), c("Nat")), false);
    for (name, domains, term, ty, expected) in [
        (
            "context unused malformed domain",
            vec![n(7)],
            n(0),
            c("Nat"),
            false,
        ),
        ("context forward domain", vec![b(0)], n(0), c("Nat"), false),
        (
            "context different innermost type",
            vec![c("Nat"), c("Bool")],
            b(0),
            c("Nat"),
            false,
        ),
        (
            "context escaped binder",
            vec![c("Nat")],
            b(1),
            c("Nat"),
            false,
        ),
        (
            "context expected type malformed",
            vec![c("Nat")],
            n(0),
            n(1),
            false,
        ),
        (
            "context dependent model",
            vec![s(1), b(0)],
            b(0),
            b(1),
            true,
        ),
    ] {
        let term = domains
            .iter()
            .rev()
            .fold(term, |term, domain| lam(domain.clone(), term));
        let ty = domains
            .iter()
            .rev()
            .fold(ty, |ty, domain| pi(domain.clone(), ty));
        add(name, r(term, ty), expected);
    }

    for u in [0, 1, 2] {
        let unit = cu("PUnit", vec![u]);
        let value = cu("PUnit.unit", vec![u]);
        add("singleton unit type", r(unit.clone(), s(u)), true);
        add("singleton unit value", r(value.clone(), unit.clone()), true);
        add("unit is not a natural", r(value.clone(), c("Nat")), false);
        add(
            "unit retains its universe",
            r(value.clone(), cu("PUnit", vec![u + 1])),
            false,
        );
        let rec = apps(
            cu("PUnit.rec", vec![1, u]),
            [lam(unit.clone(), c("Nat")), n(42), value.clone()],
        );
        add(
            "unit recursor computes",
            r(refl(c("Nat"), rec.clone()), eq(c("Nat"), rec, n(42))),
            true,
        );
        let bad = apps(
            cu("PUnit.rec", vec![1, u]),
            [lam(unit.clone(), c("Nat")), c("True.intro"), value],
        );
        add("unit recursor checks its branch", r(bad, c("Nat")), false);
        add(
            "unit singleton eta",
            r(
                lam(
                    unit.clone(),
                    apps(cu("Eq.refl", vec![u]), [unit.clone(), b(0)]),
                ),
                pi(
                    unit.clone(),
                    apps(
                        cu("Eq", vec![u]),
                        [unit.clone(), b(0), cu("PUnit.unit", vec![u])],
                    ),
                ),
            ),
            true,
        );
        let neutral = apps(
            cu("PUnit.rec", vec![1, u]),
            [lam(unit.clone(), c("Nat")), n(42), b(0)],
        );
        add(
            "neutral unit recursor preserves the Prop boundary",
            r(
                lam(unit.clone(), refl(c("Nat"), neutral.clone())),
                pi(unit.clone(), eq(c("Nat"), neutral, n(42))),
            ),
            u > 0,
        );
    }
    add(
        "application checks its argument",
        r(a(lam(c("Nat"), b(0)), c("True.intro")), c("Nat")),
        false,
    );
    add(
        "unused let value is checked",
        r(
            Term::LetE {
                r#type: Box::new(c("Nat")),
                value: Box::new(c("True.intro")),
                body: Box::new(n(0)),
            },
            c("Nat"),
        ),
        false,
    );

    add("Type is not its own type", r(s(1), s(1)), false);
    add(
        "claim is itself a proof",
        r(c("True.intro"), c("True.intro")),
        false,
    );
    add(
        "unknown imports confer no authority",
        r(c("sorryAx"), c("False")),
        false,
    );
    add(
        "wrong primitive universe arity",
        r(c("Eq.refl"), c("True")),
        false,
    );
    add(
        "dependent let",
        r(
            Term::LetE {
                r#type: Box::new(s(0)),
                value: Box::new(c("True")),
                body: Box::new(lam(b(0), b(0))),
            },
            pi(c("True"), c("True")),
        ),
        true,
    );
    add(
        "dependent let retains its definition",
        r(
            Term::LetE {
                r#type: Box::new(s(0)),
                value: Box::new(c("True")),
                body: Box::new(Term::LetE {
                    r#type: Box::new(b(0)),
                    value: Box::new(c("True.intro")),
                    body: Box::new(b(0)),
                }),
            },
            c("True"),
        ),
        true,
    );
    add(
        "dependent let cannot change its definition",
        r(
            Term::LetE {
                r#type: Box::new(s(0)),
                value: Box::new(c("False")),
                body: Box::new(Term::LetE {
                    r#type: Box::new(b(0)),
                    value: Box::new(c("True.intro")),
                    body: Box::new(b(0)),
                }),
            },
            c("False"),
        ),
        false,
    );
    add(
        "let annotation is checked",
        r(
            Term::LetE {
                r#type: Box::new(c("False")),
                value: Box::new(c("True.intro")),
                body: Box::new(b(0)),
            },
            c("False"),
        ),
        false,
    );
    add(
        "admitted ordinary definition",
        Request {
            inductives: vec![],
            definitions: vec![Definition {
                level_params: 0,
                name: "id".into(),
                r#type: id_ty.clone().into(),
                value: id.into(),
                opaque_body: false,
            }],
            ..r(apps(c("id"), [c("True"), c("True.intro")]), c("True"))
        },
        true,
    );
    for (name, value) in [
        ("unused false law", c("True.intro")),
        ("law cannot assume itself", c("lie")),
    ] {
        add(
            name,
            Request {
                inductives: vec![],
                definitions: vec![Definition {
                    level_params: 0,
                    name: "lie".into(),
                    r#type: c("False").into(),
                    value: value.into(),
                    opaque_body: false,
                }],
                ..r(c("True.intro"), c("True"))
            },
            false,
        );
    }
    for opaque in [false, true] {
        add(
            if opaque {
                "opaque definition does not unfold"
            } else {
                "transparent definition unfolds"
            },
            Request {
                inductives: vec![],
                definitions: vec![Definition {
                    level_params: 0,
                    name: "number".into(),
                    r#type: c("Nat").into(),
                    value: n(42).into(),
                    opaque_body: opaque,
                }],
                ..r(refl(c("Nat"), c("number")), eq(c("Nat"), n(42), n(42)))
            },
            !opaque,
        );
    }
    let irrelevant = lam(
        s(0),
        lam(b(0), lam(b(1), apps(cu("Eq.refl", vec![0]), [b(2), b(1)]))),
    );
    let irrelevant_ty = pi(
        s(0),
        pi(b(0), pi(b(1), apps(cu("Eq", vec![0]), [b(2), b(1), b(0)]))),
    );
    add(
        "proof irrelevance retains the proposition",
        r(irrelevant, irrelevant_ty),
        true,
    );
    let captured = apps(lam(c("Nat"), lam(c("Nat"), b(1))), [n(1), n(2)]);
    add(
        "beta substitution avoids capture",
        r(refl(c("Nat"), captured.clone()), eq(c("Nat"), n(1), n(1))),
        true,
    );
    add(
        "capture mutation cannot prove one equals two",
        r(refl(c("Nat"), captured), eq(c("Nat"), n(1), n(2))),
        false,
    );
    let eta = lam(
        pi(c("Nat"), c("Nat")),
        refl(pi(c("Nat"), c("Nat")), lam(c("Nat"), a(b(1), b(0)))),
    );
    let eta_ty = pi(
        pi(c("Nat"), c("Nat")),
        eq(pi(c("Nat"), c("Nat")), b(0), b(0)),
    );
    add("function eta", r(eta, eta_ty), true);
    let bool_rec = apps(
        cu("Bool.rec", vec![1]),
        [lam(c("Bool"), c("Nat")), n(3), n(7), c("Bool.true")],
    );
    add(
        "boolean elimination computes",
        r(refl(c("Nat"), bool_rec), eq(c("Nat"), n(7), n(7))),
        true,
    );
    let nat_rec = apps(
        cu("Nat.rec", vec![1]),
        [
            lam(c("Nat"), c("Nat")),
            n(0),
            lam(c("Nat"), lam(c("Nat"), a(c("Nat.succ"), b(0)))),
            n(4),
        ],
    );
    add(
        "structural natural elimination computes",
        r(refl(c("Nat"), nat_rec), eq(c("Nat"), n(4), n(4))),
        true,
    );
    let add_zero = apps(c("Nat.add"), [b(0), n(0)]);
    add(
        "open natural addition zero equation",
        r(
            lam(c("Nat"), refl(c("Nat"), b(0))),
            pi(c("Nat"), eq(c("Nat"), add_zero, b(0))),
        ),
        true,
    );
    // Division and remainder are the prelude's definitions: on numerals
    // the Rust kernel computes them natively and Lean's unfolds them.
    for (operation, a, b2, value) in [
        ("Nat.div", "17", "5", "3"),
        ("Nat.mod", "17", "5", "2"),
        ("Nat.div", "17", "0", "0"),
        ("Nat.mod", "17", "0", "17"),
        ("Nat.div", "0", "9", "0"),
        ("Nat.mod", "8", "9", "8"),
        (
            "Nat.div",
            "18446744073709551615",
            "7",
            "2635249153387078802",
        ),
        ("Nat.mod", "18446744073709551615", "7", "1"),
        (
            "Nat.div",
            "340282366920938463463374607431768211455",
            "4294967296",
            "79228162514264337593543950335",
        ),
        (
            "Nat.mod",
            "340282366920938463463374607431768211455",
            "4294967296",
            "4294967295",
        ),
    ] {
        let mut req = r(
            refl(c("Nat"), n(value)),
            eq(c("Nat"), apps(c(operation), [n(a), n(b2)]), n(value)),
        );
        req.definitions = prelude::quotient_definitions();
        add(&format!("numeral {operation} {a} {b2} computes"), req, true);
    }
    for (operation, a, b2, value) in [
        ("Nat.land", 12, 10, 8),
        ("Nat.lor", 12, 10, 14),
        ("Nat.xor", 12, 10, 6),
    ] {
        let mut req = r(
            refl(c("Nat"), n(value)),
            eq(c("Nat"), apps(c(operation), [n(a), n(b2)]), n(value)),
        );
        req.definitions = prelude::quotient_definitions();
        add(&format!("numeral {operation} {a} {b2} computes"), req, true);
    }
    for (operation, a, b2, value) in [
        ("Nat.beq", 7, 7, true),
        ("Nat.beq", 7, 8, false),
        ("Nat.ble", 7, 8, true),
        ("Nat.ble", 8, 7, false),
    ] {
        let value = if value { "Bool.true" } else { "Bool.false" };
        add(
            &format!("numeral {operation} {a} {b2} decides"),
            r(
                refl(c("Bool"), c(value)),
                eq(c("Bool"), apps(c(operation), [n(a), n(b2)]), c(value)),
            ),
            true,
        );
    }
    // The deciders' defining equations on open constructors, under `n m`.
    let succ_ = |x| a(c("Nat.succ"), x);
    for (name, lhs, rhs, ok) in [
        (
            "beq succ succ",
            apps(c("Nat.beq"), [succ_(b(1)), succ_(b(0))]),
            apps(c("Nat.beq"), [b(1), b(0)]),
            true,
        ),
        (
            "beq zero succ",
            apps(c("Nat.beq"), [c("Nat.zero"), succ_(b(0))]),
            c("Bool.false"),
            true,
        ),
        (
            "beq succ zero",
            apps(c("Nat.beq"), [succ_(b(1)), n(0)]),
            c("Bool.false"),
            true,
        ),
        (
            "ble zero open",
            apps(c("Nat.ble"), [n(0), b(0)]),
            c("Bool.true"),
            true,
        ),
        (
            "ble succ zero",
            apps(c("Nat.ble"), [succ_(b(1)), c("Nat.zero")]),
            c("Bool.false"),
            true,
        ),
        (
            "ble succ succ",
            apps(c("Nat.ble"), [succ_(b(1)), succ_(b(0))]),
            apps(c("Nat.ble"), [b(1), b(0)]),
            true,
        ),
        (
            "beq open zero is stuck",
            apps(c("Nat.beq"), [b(1), n(0)]),
            c("Bool.false"),
            false,
        ),
        (
            "ble open open is stuck",
            apps(c("Nat.ble"), [b(1), b(0)]),
            c("Bool.true"),
            false,
        ),
    ] {
        add(
            &format!("open decider equation {name}"),
            r(
                lam(c("Nat"), lam(c("Nat"), refl(c("Bool"), rhs.clone()))),
                pi(c("Nat"), pi(c("Nat"), eq(c("Bool"), lhs, rhs))),
            ),
            ok,
        );
    }
    for operation in ["Nat.add", "Nat.mul", "Nat.sub"] {
        let recursive = apps(c(operation), [b(1), b(0)]);
        let lhs = apps(c(operation), [b(1), a(c("Nat.succ"), b(0))]);
        let rhs = match operation {
            "Nat.add" => a(c("Nat.succ"), recursive),
            "Nat.mul" => apps(c("Nat.add"), [recursive, b(1)]),
            _ => a(c("Nat.pred"), recursive),
        };
        add(
            &format!("open successor equation {operation}"),
            r(
                lam(c("Nat"), lam(c("Nat"), refl(c("Nat"), rhs.clone()))),
                pi(c("Nat"), pi(c("Nat"), eq(c("Nat"), lhs, rhs))),
            ),
            true,
        );
    }
    // `t * j` and `u * k` are the same value exactly when `t` is `u` and `j`
    // is `k`, unless both are numerals (or `j` and `k` are zero).
    let factors = [
        ("x", b(0)),
        ("y", b(1)),
        ("x + 1", a(c("Nat.succ"), b(0))),
        ("y + 1", a(c("Nat.succ"), b(1))),
        ("x + 2", apps(c("Nat.add"), [b(0), n(2)])),
        ("x * 2", apps(c("Nat.mul"), [b(0), n(2)])),
        ("3", n(3)),
        ("6", n(6)),
    ];
    for (i, (left, t)) in factors.iter().enumerate() {
        for (j, (right, u)) in factors.iter().enumerate() {
            for (m, l) in [(0u32, 0u32), (2, 2), (1, 2), (3, 2), (0, 2)] {
                let same = match (*left, *right) {
                    ("3", "6") => 3 * m == 6 * l,
                    ("6", "3") => 6 * m == 3 * l,
                    _ => i == j && m == l || m == 0 && l == 0,
                };
                let lhs = apps(c("Nat.mul"), [t.clone(), n(m)]);
                let rhs = apps(c("Nat.mul"), [u.clone(), n(l)]);
                add(
                    &format!("{left} times {m} against {right} times {l}"),
                    r(
                        lam(c("Nat"), lam(c("Nat"), refl(c("Nat"), rhs.clone()))),
                        pi(c("Nat"), pi(c("Nat"), eq(c("Nat"), lhs, rhs))),
                    ),
                    same,
                );
            }
        }
    }
    // A second operand with units over an open value gives them up at once.
    // `t * (v + m)` and `u * (w + l)` are the same value only when their
    // operands are; a numeral `t` also takes the units out as `t * v + t * m`.
    let sum = |t: Term, u: Term| apps(c("Nat.add"), [t, u]);
    let open = [
        ("x + 1", sum(b(0), n(1))),
        ("x + 3", sum(b(0), n(3))),
        ("y + 3", sum(b(1), n(3))),
    ];
    let mut wide = vec![];
    for (left, t) in &factors {
        for (right, k) in &open {
            let product = apps(c("Nat.mul"), [t.clone(), k.clone()]);
            wide.push((format!("{left} times {right}"), product));
        }
        for (what, units, same) in [("its", 0, true), ("too many", 1, false)] {
            let split = |f: &str, m| sum(apps(c(f), [t.clone(), b(1)]), m);
            let whole = |f: &str| apps(c(f), [t.clone(), sum(b(1), n(3))]);
            let count: Option<u32> = left.parse().ok();
            let product = split("Nat.mul", n(3 * count.unwrap_or(1) + units));
            for (f, rhs, same) in [
                ("Nat.add", split("Nat.add", n(3 + units)), same),
                ("Nat.mul", product, same && count.is_some()),
            ] {
                add(
                    &format!("{left} {f} y + 3 against {what} units"),
                    r(
                        lam(c("Nat"), lam(c("Nat"), refl(c("Nat"), rhs.clone()))),
                        pi(c("Nat"), pi(c("Nat"), eq(c("Nat"), whole(f), rhs))),
                    ),
                    same,
                );
            }
        }
    }
    for (i, (left, lhs)) in wide.iter().enumerate() {
        for (j, (right, rhs)) in wide.iter().enumerate() {
            add(
                &format!("{left} against {right}"),
                r(
                    lam(c("Nat"), lam(c("Nat"), refl(c("Nat"), rhs.clone()))),
                    pi(
                        c("Nat"),
                        pi(c("Nat"), eq(c("Nat"), lhs.clone(), rhs.clone())),
                    ),
                ),
                i == j,
            );
        }
    }
    let recurse = |value| {
        apps(
            cu("Nat.rec", vec![1]),
            [
                lam(c("Nat"), c("Nat")),
                n(0),
                lam(c("Nat"), lam(c("Nat"), a(c("Nat.succ"), b(0)))),
                value,
            ],
        )
    };
    let lhs = recurse(a(c("Nat.succ"), b(0)));
    let rhs = a(c("Nat.succ"), recurse(b(0)));
    add(
        "recursor computes on an open successor",
        r(
            lam(c("Nat"), refl(c("Nat"), rhs.clone())),
            pi(c("Nat"), eq(c("Nat"), lhs.clone(), rhs)),
        ),
        true,
    );
    add(
        "recursor successor cannot lose a step",
        r(
            lam(c("Nat"), refl(c("Nat"), recurse(b(0)))),
            pi(c("Nat"), eq(c("Nat"), lhs, recurse(b(0)))),
        ),
        false,
    );
    let eq_motive = lam(c("Nat"), eq(c("Nat"), b(0), b(0)));
    let step = lam(
        c("Nat"),
        lam(
            eq(c("Nat"), b(0), b(0)),
            refl(c("Nat"), a(c("Nat.succ"), b(1))),
        ),
    );
    let proof = apps(
        cu("Nat.rec", vec![0]),
        [eq_motive.clone(), refl(c("Nat"), n(0)), step.clone(), n(5)],
    );
    add(
        "dependent natural proof motive",
        r(proof, eq(c("Nat"), n(5), n(5))),
        true,
    );
    let bad_proof = apps(
        cu("Nat.rec", vec![0]),
        [eq_motive, refl(c("Nat"), n(1)), step, n(5)],
    );
    add(
        "dependent natural base proof mutation",
        r(bad_proof, eq(c("Nat"), n(5), n(5))),
        false,
    );
    let bool_proof = apps(
        cu("Bool.rec", vec![0]),
        [
            lam(c("Bool"), eq(c("Bool"), b(0), b(0))),
            refl(c("Bool"), c("Bool.false")),
            refl(c("Bool"), c("Bool.true")),
            c("Bool.true"),
        ],
    );
    add(
        "dependent boolean proof motive",
        r(bool_proof, eq(c("Bool"), c("Bool.true"), c("Bool.true"))),
        true,
    );
    for data in ["Nat", "Bool"] {
        let value = if data == "Nat" {
            apps(
                cu("Nat.rec", vec![2]),
                [
                    lam(c("Nat"), s(1)),
                    c("Nat"),
                    lam(c("Nat"), lam(s(1), c("Bool"))),
                    n(3),
                ],
            )
        } else {
            apps(
                cu("Bool.rec", vec![2]),
                [lam(c("Bool"), s(1)), c("Nat"), c("Bool"), c("Bool.true")],
            )
        };
        let proof = apps(cu("Eq.refl", vec![2]), [s(1), value]);
        let goal = apps(cu("Eq", vec![2]), [s(1), c("Bool"), c("Bool")]);
        add(&format!("{data} recursor into Type"), r(proof, goal), true);
    }
    // h:P and k:Q do not become interchangeable merely because both are proofs.
    let wrong_proposition = lam(s(0), lam(s(0), lam(b(1), lam(b(1), b(1)))));
    let wrong_proposition_type = pi(s(0), pi(s(0), pi(b(1), pi(b(1), b(2)))));
    add(
        "proof irrelevance does not equate different propositions",
        r(wrong_proposition, wrong_proposition_type),
        false,
    );
    let one = Definition {
        level_params: 0,
        name: "one".into(),
        r#type: c("Nat").into(),
        value: n(1).into(),
        opaque_body: false,
    };
    add(
        "duplicate declaration",
        Request {
            inductives: vec![],
            definitions: vec![one.clone(), one],
            ..r(n(0), c("Nat"))
        },
        false,
    );
    add(
        "fixed prelude cannot be shadowed",
        Request {
            inductives: vec![],
            definitions: vec![Definition {
                level_params: 0,
                name: "Nat".into(),
                r#type: s(1).into(),
                value: c("Bool").into(),
                opaque_body: false,
            }],
            ..r(n(0), c("Nat"))
        },
        false,
    );
    add(
        "forward mutual laws are not assumptions",
        Request {
            inductives: vec![],
            definitions: vec![
                Definition {
                    level_params: 0,
                    name: "left".into(),
                    r#type: c("False").into(),
                    value: c("right").into(),
                    opaque_body: false,
                },
                Definition {
                    level_params: 0,
                    name: "right".into(),
                    r#type: c("False").into(),
                    value: c("left").into(),
                    opaque_body: false,
                },
            ],
            ..r(c("True.intro"), c("True"))
        },
        false,
    );
    let beta = lam(c("Nat"), eq(c("Nat"), b(0), b(0)));
    let pair_ty = apps(cu("PSigma", vec![1, 0]), [c("Nat"), beta.clone()]);
    let pair = apps(
        cu("PSigma.mk", vec![1, 0]),
        [c("Nat"), beta.clone(), n(42), refl(c("Nat"), n(42))],
    );
    let first = apps(
        cu("PSigma.fst", vec![1, 0]),
        [c("Nat"), beta.clone(), c("bundle")],
    );
    let proof = apps(
        cu("PSigma.snd", vec![1, 0]),
        [c("Nat"), beta.clone(), c("bundle")],
    );
    let definition = Definition {
        level_params: 0,
        name: "bundle".into(),
        r#type: pair_ty.clone().into(),
        value: pair.into(),
        opaque_body: true,
    };
    add(
        "opaque dependent bundle exposes its certified law",
        Request {
            inductives: vec![],
            definitions: vec![definition.clone()],
            ..r(proof, eq(c("Nat"), first.clone(), first.clone()))
        },
        true,
    );
    add(
        "opaque bundle does not expose the chosen value",
        Request {
            inductives: vec![],
            definitions: vec![definition],
            ..r(refl(c("Nat"), first), eq(c("Nat"), n(42), n(42)))
        },
        false,
    );
    let fst = apps(cu("PSigma.fst", vec![1, 0]), [c("Nat"), beta.clone(), b(0)]);
    let snd = apps(cu("PSigma.snd", vec![1, 0]), [c("Nat"), beta.clone(), b(0)]);
    let rebuilt = apps(cu("PSigma.mk", vec![1, 0]), [c("Nat"), beta, fst, snd]);
    add(
        "dependent record eta",
        r(
            lam(pair_ty.clone(), refl(pair_ty.clone(), rebuilt)),
            pi(pair_ty.clone(), eq(pair_ty, b(0), b(0))),
        ),
        true,
    );
    add(
        "order reflexivity",
        r(
            a(c("Nat.le.refl"), n(42)),
            apps(c("Nat.le"), [n(42), n(42)]),
        ),
        true,
    );
    add(
        "reflexivity does not reverse a strict order",
        r(
            a(c("Nat.le.refl"), n(42)),
            apps(c("Nat.le"), [n(42), n(41)]),
        ),
        false,
    );
    let motive = lam(c("Nat"), lam(eq(c("Nat"), n(3), b(0)), c("Nat")));
    let cast = |target, proof| {
        apps(
            cu("Eq.rec", vec![1, 1]),
            [c("Nat"), n(3), motive.clone(), n(42), target, proof],
        )
    };
    add(
        "explicit equality transport computes",
        r(
            refl(c("Nat"), cast(n(3), refl(c("Nat"), n(3)))),
            eq(c("Nat"), n(42), n(42)),
        ),
        true,
    );
    add(
        "transport requires the actual endpoint equality",
        r(cast(n(4), refl(c("Nat"), n(3))), c("Nat")),
        false,
    );
    add(
        "reflexive transport retains proof irrelevance",
        r(
            lam(eq(c("Nat"), n(3), n(3)), refl(c("Nat"), cast(n(3), b(0)))),
            pi(eq(c("Nat"), n(3), n(3)), eq(c("Nat"), n(42), n(42))),
        ),
        true,
    );
    // Distinct proof variables are definitionally equal. K reduction must
    // use that typed equality, not just identical WHNF nodes.
    let proof_eq = apps(cu("Eq", vec![0]), [c("True"), b(1), b(0)]);
    let proof_motive = lam(
        c("True"),
        lam(apps(cu("Eq", vec![0]), [c("True"), b(3), b(0)]), c("Nat")),
    );
    let proof_cast = apps(
        cu("Eq.rec", vec![1, 0]),
        [c("True"), b(2), proof_motive, n(42), b(1), b(0)],
    );
    add(
        "transport across irrelevant endpoints",
        r(
            lam(
                c("True"),
                lam(c("True"), lam(proof_eq.clone(), refl(c("Nat"), proof_cast))),
            ),
            pi(
                c("True"),
                pi(c("True"), pi(proof_eq, eq(c("Nat"), n(42), n(42)))),
            ),
        ),
        true,
    );
    let forbidden = apps(
        c("Nat.le.rec"),
        [
            n(0),
            lam(c("Nat"), lam(apps(c("Nat.le"), [n(0), b(0)]), c("Nat"))),
            n(0),
            lam(
                c("Nat"),
                lam(
                    apps(c("Nat.le"), [n(0), b(0)]),
                    lam(c("Nat"), a(c("Nat.succ"), b(0))),
                ),
            ),
            n(0),
            a(c("Nat.le.refl"), n(0)),
        ],
    );
    add(
        "order proof cannot eliminate into data",
        r(forbidden, c("Nat")),
        false,
    );
    let fields = vec![
        (
            Definition {
                level_params: 0,
                name: "source_identity".into(),
                r#type: pi(c("Nat"), c("Nat")).into(),
                value: lam(c("Nat"), b(0)).into(),
                opaque_body: false,
            },
            1,
        ),
        (
            Definition {
                level_params: 0,
                name: "source_law".into(),
                r#type: pi(c("Nat"), eq(c("Nat"), a(c("source_identity"), b(0)), b(0))).into(),
                value: lam(c("Nat"), refl(c("Nat"), b(0))).into(),
                opaque_body: false,
            },
            0,
        ),
    ];
    let sealed = super::seal::definitions("source_file".into(), &fields);
    add(
        "sealed file exports checked dependent law",
        Request {
            inductives: vec![],
            definitions: sealed.clone(),
            ..r(
                a(c("source_law"), n(42)),
                eq(c("Nat"), a(c("source_identity"), n(42)), n(42)),
            )
        },
        true,
    );
    add(
        "sealed file does not export body unfolding",
        Request {
            inductives: vec![],
            definitions: sealed,
            ..r(
                refl(c("Nat"), n(42)),
                eq(c("Nat"), a(c("source_identity"), n(42)), n(42)),
            )
        },
        false,
    );
    let mut invalid = fields.clone();
    invalid[1].0.value = lam(c("Nat"), c("True.intro")).into();
    add(
        "unused false law cannot enter sealed file",
        Request {
            inductives: vec![],
            definitions: super::seal::definitions("source_file".into(), &invalid),
            ..r(c("True.intro"), c("True"))
        },
        false,
    );
    let mut wrong_level = fields.clone();
    wrong_level[0].1 = 0;
    add(
        "sealed field universe annotations are checked",
        Request {
            inductives: vec![],
            definitions: super::seal::definitions("source_file".into(), &wrong_level),
            ..r(c("True.intro"), c("True"))
        },
        false,
    );
    let mut circular = fields.clone();
    circular[0].0.value = c("source_identity").into();
    add(
        "sealed file cannot assume its unfinished witness",
        Request {
            inductives: vec![],
            definitions: super::seal::definitions("source_file".into(), &circular),
            ..r(c("True.intro"), c("True"))
        },
        false,
    );
    for (label, extra, expected) in [
        ("law", fields.clone(), true),
        ("false law", invalid, false),
        ("wrong universe", wrong_level, false),
        ("unfinished witness", circular, false),
    ] {
        let mut partitioned = vec![(
            Definition {
                level_params: 0,
                name: "unrelated".into(),
                r#type: c("True").into(),
                value: c("True.intro").into(),
                opaque_body: false,
            },
            0,
        )];
        partitioned.extend(extra);
        add(
            &format!("partitioned file {label}"),
            Request {
                inductives: vec![],
                definitions: super::seal::file("partitioned", &partitioned),
                ..r(c("True.intro"), c("True"))
            },
            expected,
        );
    }
    let mut value_dependency = fields.clone();
    value_dependency.push((
        Definition {
            level_params: 0,
            name: "alias".into(),
            r#type: pi(c("Nat"), c("Nat")).into(),
            value: c("source_identity").into(),
            opaque_body: false,
        },
        1,
    ));
    value_dependency.push((
        Definition {
            level_params: 0,
            name: "alias_law".into(),
            r#type: pi(c("Nat"), eq(c("Nat"), a(c("alias"), b(0)), b(0))).into(),
            value: lam(c("Nat"), refl(c("Nat"), b(0))).into(),
            opaque_body: false,
        },
        0,
    ));
    add(
        "partitioning retains a body-only dependency",
        Request {
            inductives: vec![],
            definitions: super::seal::file("partitioned", &value_dependency),
            ..r(
                a(c("alias_law"), n(42)),
                eq(c("Nat"), a(c("alias"), n(42)), n(42)),
            )
        },
        true,
    );
    add(
        "partitioned file retains opacity",
        Request {
            inductives: vec![],
            definitions: super::seal::file("partitioned", &value_dependency),
            ..r(
                refl(c("Nat"), n(42)),
                eq(c("Nat"), a(c("alias"), n(42)), n(42)),
            )
        },
        false,
    );
    // Splitting body-only opaque dependencies may reorder whole components.
    // A type edge joins first/last; the intervening opaque value must precede
    // that component. A second edge can instead require the conservative join.
    for cycle in [false, true] {
        let component_fields = vec![
            (
                Definition {
                    level_params: 0,
                    name: "first_opaque".into(),
                    r#type: c("Nat").into(),
                    value: n(7).into(),
                    opaque_body: true,
                },
                1,
            ),
            (
                Definition {
                    level_params: 0,
                    name: "middle_opaque".into(),
                    r#type: c("Nat").into(),
                    value: if cycle { c("first_opaque") } else { n(8) }.into(),
                    opaque_body: true,
                },
                1,
            ),
            (
                Definition {
                    level_params: 0,
                    name: "last_dependent".into(),
                    r#type: eq(c("Nat"), c("first_opaque"), c("first_opaque")).into(),
                    value: Term::LetE {
                        r#type: Box::new(c("Nat")),
                        value: Box::new(c("middle_opaque")),
                        body: Box::new(refl(c("Nat"), c("first_opaque"))),
                    }
                    .into(),
                    opaque_body: true,
                },
                0,
            ),
        ];
        let label = if cycle {
            "component cycle"
        } else {
            "component order"
        };
        let sealed = super::seal::file("opaque_components", &component_fields);
        add(
            &format!("opaque {label} retains dependent signature"),
            Request {
                inductives: vec![],
                definitions: sealed.clone(),
                ..r(
                    c("last_dependent"),
                    eq(c("Nat"), c("first_opaque"), c("first_opaque")),
                )
            },
            true,
        );
        add(
            &format!("opaque {label} hides implementation value"),
            Request {
                inductives: vec![],
                definitions: sealed,
                ..r(refl(c("Nat"), n(7)), eq(c("Nat"), c("first_opaque"), n(7)))
            },
            false,
        );
        let mut forged = component_fields;
        forged[2].0.value = n(0).into();
        add(
            &format!("opaque {label} checks unused dependent proof"),
            Request {
                inductives: vec![],
                definitions: super::seal::file("opaque_components", &forged),
                ..r(c("True.intro"), c("True"))
            },
            false,
        );
    }
    let opaque_typed_fields = vec![
        (
            Definition {
                level_params: 0,
                name: "LocalType".into(),
                r#type: s(1).into(),
                value: c("Nat").into(),
                opaque_body: false,
            },
            2,
        ),
        (
            Definition {
                level_params: 0,
                name: "opaque_element".into(),
                r#type: c("LocalType").into(),
                value: n(42).into(),
                opaque_body: true,
            },
            1,
        ),
        (
            Definition {
                level_params: 0,
                name: "converted_element".into(),
                r#type: c("Nat").into(),
                value: c("opaque_element").into(),
                opaque_body: true,
            },
            1,
        ),
    ];
    add(
        "opaque value retains its transparent type conversion while sealing",
        Request {
            inductives: vec![],
            definitions: super::seal::file("typed_components", &opaque_typed_fields),
            ..r(c("converted_element"), c("Nat"))
        },
        true,
    );
    add(
        "sealed opaque value does not expose its transparent type",
        Request {
            inductives: vec![],
            definitions: super::seal::file("typed_components", &opaque_typed_fields),
            ..r(c("opaque_element"), c("Nat"))
        },
        false,
    );
    let dependent_fields = vec![
        (
            Definition {
                level_params: 0,
                name: "Carrier".into(),
                r#type: Term::Sort { level: 1.into() }.into(),
                value: c("Nat").into(),
                opaque_body: false,
            },
            2,
        ),
        (
            Definition {
                level_params: 0,
                name: "element".into(),
                r#type: c("Carrier").into(),
                value: n(42).into(),
                opaque_body: false,
            },
            1,
        ),
        (
            Definition {
                level_params: 0,
                name: "witness".into(),
                r#type: eq(c("Carrier"), c("element"), c("element")).into(),
                value: refl(c("Carrier"), c("element")).into(),
                opaque_body: false,
            },
            0,
        ),
        (
            Definition {
                level_params: 0,
                name: "last_law".into(),
                r#type: eq(c("Carrier"), c("element"), c("element")).into(),
                value: c("witness").into(),
                opaque_body: false,
            },
            0,
        ),
    ];
    let chain = super::seal::definitions("dependent_chain".into(), &dependent_fields);
    add(
        "shared suffixes retain dependent carrier, value and proof",
        Request {
            inductives: vec![],
            definitions: chain.clone(),
            ..r(c("last_law"), eq(c("Carrier"), c("element"), c("element")))
        },
        true,
    );
    add(
        "shared suffixes do not unfold the opaque carrier",
        Request {
            inductives: vec![],
            definitions: chain,
            ..r(c("element"), c("Nat"))
        },
        false,
    );
    let mut bad_chain = dependent_fields;
    bad_chain[3].0.value = n(42).into();
    add(
        "shared suffixes still check the final proof field",
        Request {
            inductives: vec![],
            definitions: super::seal::definitions("dependent_chain".into(), &bad_chain),
            ..r(c("True.intro"), c("True"))
        },
        false,
    );
    let huge = "340282366920938463463374607431768211456";
    add(
        "logical naturals are unbounded",
        r(refl(c("Nat"), n(huge)), eq(c("Nat"), n(huge), n(huge))),
        true,
    );
    for bad in ["", "-1", "2x"] {
        add("malformed natural", r(n(bad), c("Nat")), false);
    }
    // `Prop.classical` (`logic.classical`): its law decides every
    // proposition, and nothing else is known of it.
    let of = |p: Term| a(c("Prop.classical"), p);
    let holds = |p: Term, value: &str| eq(c("Bool"), of(p), c(value));
    let not = |p: Term| pi(p, c("False"));
    // `False` from `false = true`
    let absurd = |h: Term| {
        let by_value = apps(
            cu("Bool.rec", vec![1]),
            [lam(c("Bool"), s(0)), c("True"), c("False"), b(1)],
        );
        let motive = lam(
            c("Bool"),
            lam(eq(c("Bool"), c("Bool.false"), b(0)), by_value),
        );
        apps(
            cu("Eq.rec", vec![0, 1]),
            [
                c("Bool"),
                c("Bool.false"),
                motive,
                c("True.intro"),
                c("Bool.true"),
                h,
            ],
        )
    };
    // the half `side` of the law at the proposition `p`
    let half = |side: &str, p: u32| {
        let sound = pi(holds(b(p), "Bool.true"), b(p + 1));
        let complete = pi(b(p), holds(b(p + 1), "Bool.true"));
        apps(c(side), [sound, complete, a(c("Prop.classical.law"), b(p))])
    };
    let either = |p: u32| apps(c("Or"), [b(p), not(b(p))]);
    let middle = {
        let yes = apps(c("Or.inl"), [b(1), not(b(1)), a(half("And.left", 1), b(0))]);
        // under `p`, `h : classical p = false` and `x : p`
        let moved = apps(
            cu("Eq.rec", vec![0, 1]),
            [
                c("Bool"),
                of(b(2)),
                lam(
                    c("Bool"),
                    lam(
                        eq(c("Bool"), of(b(3)), b(0)),
                        eq(c("Bool"), b(1), c("Bool.true")),
                    ),
                ),
                a(half("And.right", 2), b(0)),
                c("Bool.false"),
                b(1),
            ],
        );
        let no = apps(c("Or.inr"), [b(1), not(b(1)), lam(b(1), absurd(moved))]);
        let motive = lam(c("Bool"), pi(eq(c("Bool"), of(b(1)), b(0)), either(2)));
        lam(
            s(0),
            apps(
                cu("Bool.rec", vec![0]),
                [
                    motive,
                    lam(holds(b(0), "Bool.false"), no),
                    lam(holds(b(0), "Bool.true"), yes),
                    of(b(0)),
                    refl(c("Bool"), of(b(0))),
                ],
            ),
        )
    };
    add(
        "the classical law gives excluded middle",
        r(middle, pi(s(0), either(0))),
        true,
    );
    for value in ["Bool.true", "Bool.false"] {
        add(
            &format!("classical of True has no value, {value}"),
            r(refl(c("Bool"), c(value)), holds(c("True"), value)),
            false,
        );
    }
    add(
        "classical takes a proposition up to conversion",
        r(
            lam(s(0), refl(c("Bool"), of(b(0)))),
            pi(s(0), eq(c("Bool"), of(b(0)), of(a(lam(s(0), b(0)), b(0))))),
        ),
        true,
    );
    add(
        "classical of two propositions may differ",
        r(
            lam(s(0), lam(s(0), refl(c("Bool"), of(b(1))))),
            pi(s(0), pi(s(0), eq(c("Bool"), of(b(1)), of(b(0))))),
        ),
        false,
    );
    add(
        "the classical law does not prove its proposition",
        r(lam(s(0), half("And.left", 0)), pi(s(0), b(0))),
        false,
    );
    add(
        "classical takes a proposition, not a bool",
        r(of(c("Bool.true")), c("Bool")),
        false,
    );
    for primitive in [
        "Nat",
        "Nat.zero",
        "Nat.succ",
        "Nat.pred",
        "Nat.rec",
        "Int.rec",
        "Nat.add",
        "Nat.mul",
        "Nat.sub",
        "Nat.beq",
        "Nat.ble",
        "Bool",
        "Bool.false",
        "Bool.true",
        "Bool.rec",
        "PUnit",
        "PUnit.unit",
        "PUnit.rec",
        "True",
        "True.intro",
        "False",
        "False.elim",
        "And",
        "And.intro",
        "And.left",
        "And.right",
        "Or",
        "Or.inl",
        "Or.inr",
        "Or.elim",
        "Eq",
        "Eq.refl",
        "Eq.rec",
        "Nat.le",
        "Nat.le.refl",
        "Nat.le.step",
        "Nat.le.rec",
        "PSigma",
        "PSigma.mk",
        "PSigma.fst",
        "PSigma.snd",
        "Prop.classical",
        "Prop.classical.law",
        "Lin.ok",
        "Lin.Holds",
        "Lin.holds",
    ] {
        let levels = vec![1; prelude::arity(primitive).unwrap()];
        add(
            &format!("primitive type {primitive}"),
            r(
                cu(primitive, levels.clone()),
                prelude::signature(primitive, &levels).unwrap(),
            ),
            true,
        );
    }
    let mut seed = 0x29f4cd7u64;
    for i in 0..generated {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let value = seed % 1000;
        let wrong = i % 3 == 0;
        if i % 4 == 1 {
            let transport = apps(
                cu("Eq.rec", vec![1, 1]),
                [
                    c("Nat"),
                    n(value),
                    lam(c("Nat"), lam(eq(c("Nat"), n(value), b(0)), c("Nat"))),
                    n(value + 10),
                    n(value),
                    refl(c("Nat"), n(value + u64::from(wrong))),
                ],
            );
            out.push((
                format!("generated equality transport {i}"),
                r(
                    refl(c("Nat"), transport),
                    eq(c("Nat"), n(value + 10), n(value + 10)),
                ),
                !wrong,
            ));
            continue;
        }
        if i % 4 == 2 {
            let family = lam(c("Nat"), eq(c("Nat"), b(0), b(0)));
            let pair = apps(
                cu("PSigma.mk", vec![1, 0]),
                [
                    c("Nat"),
                    family.clone(),
                    n(value),
                    refl(c("Nat"), n(value + u64::from(wrong))),
                ],
            );
            let proof = apps(cu("PSigma.snd", vec![1, 0]), [c("Nat"), family, pair]);
            out.push((
                format!("generated dependent pair {i}"),
                r(proof, eq(c("Nat"), n(value), n(value))),
                !wrong,
            ));
            continue;
        }
        if i % 4 == 3 {
            let mut proof = a(c("Nat.le.refl"), n(value));
            let distance = (seed >> 32) % 5;
            for j in 0..distance {
                proof = apps(c("Nat.le.step"), [n(value), n(value + j), proof]);
            }
            out.push((
                format!("generated order derivation {i}"),
                r(
                    proof,
                    apps(
                        c("Nat.le"),
                        [n(value), n(value + distance + u64::from(wrong))],
                    ),
                ),
                !wrong,
            ));
            continue;
        }
        let mut computed = n(value);
        for _ in 0..(seed >> 32) % 7 {
            computed = a(lam(c("Nat"), b(0)), computed);
        }
        out.push((
            format!("generated beta/equality {i}"),
            r(
                refl(c("Nat"), computed),
                eq(c("Nat"), n(value), n(value + u64::from(wrong))),
            ),
            !wrong,
        ));
    }
    for i in 0..generated {
        let offset = (i % 17 + 1) as u64;
        let definition = Definition {
            level_params: 0,
            name: "next".into(),
            r#type: pi(c("Nat"), c("Nat")).into(),
            value: lam(c("Nat"), apps(c("Nat.add"), [b(0), n(offset)])).into(),
            opaque_body: true,
        };
        let mut definitions = super::unfold::definition(&definition, 1, 1, 1).unwrap();
        let argument = (i % 31) as u64;
        let mut term = a(c(&super::unfold::equation_name("next")), n(argument));
        let mut ty = eq(c("Nat"), a(c("next"), n(argument)), n(argument + offset));
        match i % 4 {
            1 => {
                ty = eq(
                    c("Nat"),
                    a(c("next"), n(argument + 1)),
                    n(argument + offset),
                )
            }
            2 => term = refl(c("Nat"), n(argument + offset)),
            3 => {
                let mut changed = Term::clone(&definitions[0].value);
                let Term::LetE { value, .. } = &mut changed else {
                    unreachable!()
                };
                **value = lam(c("Nat"), n(0));
                definitions[0].value = changed.into();
            }
            _ => {}
        }
        out.push((
            format!("generated explicit opening {i}"),
            Request {
                inductives: vec![],
                definitions,
                level_params: 0,
                reserved: vec![],
                term,
                r#type: ty,
            },
            i % 4 == 0,
        ));
    }
    out.extend(inductive_requests());
    out.extend(group_requests());
    out.extend(proposition_requests());
    out.extend(linear::requests(generated / 4));
    out
}

/// `List (A : Type) : Type` with `nil` and `cons`.
pub fn list_inductive() -> Inductive {
    let list = |a: Term| a_(c("List"), a);
    Inductive {
        level_params: 0,
        group: vec![],
        name: "List".into(),
        params: 1,
        r#type: pi(s(1), s(1)).into(),
        ctors: vec![
            Ctor {
                name: "List.nil".into(),
                r#type: pi(s(1), list(b(0))).into(),
            },
            Ctor {
                name: "List.cons".into(),
                r#type: pi(s(1), pi(b(0), pi(list(b(1)), list(b(2))))).into(),
            },
        ],
        after: None,
    }
}

fn a_(f: Term, x: Term) -> Term {
    a(f, x)
}

/// `Tree : Type` with `leaf` and `node (Nat -> Tree)`: a recursive field
/// under a function.
fn tree_inductive() -> Inductive {
    Inductive {
        level_params: 0,
        group: vec![],
        name: "Tree".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: vec![
            Ctor {
                name: "Tree.leaf".into(),
                r#type: c("Tree").into(),
            },
            Ctor {
                name: "Tree.node".into(),
                r#type: pi(pi(c("Nat"), c("Tree")), c("Tree")).into(),
            },
        ],
        after: None,
    }
}

fn with(inductives: Vec<Inductive>, term: Term, r#type: Term) -> Request {
    Request {
        inductives,
        definitions: vec![],
        level_params: 0,
        reserved: vec![],
        term,
        r#type,
    }
}

/// Inductive types admitted by a request (RFC 0031).
fn inductive_requests() -> Vec<(String, Request, bool)> {
    let mut out = vec![];
    let mut add = |name: &str, req: Request, accept: bool| out.push((name.into(), req, accept));
    // The constructor type and the minor premise used by iota must
    // refer to the same declaration, even at equal field counts.
    let duplicate = Inductive {
        level_params: 0,
        group: vec![],
        name: "D".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: ["Bool", "True"]
            .map(|domain| Ctor {
                name: "D.mk".into(),
                r#type: pi(c(domain), c("D")).into(),
            })
            .to_vec(),
        after: None,
    };
    add(
        "reject duplicate constructors before checking an unrelated proof",
        with(vec![duplicate.clone()], c("True.intro"), c("True")),
        false,
    );
    add(
        "constructor lookup and reduction cannot disagree about a field",
        with(
            vec![duplicate],
            apps(
                cu("D.rec", vec![1]),
                [
                    lam(c("D"), c("Bool")),
                    lam(c("Bool"), b(0)),
                    lam(c("True"), c("Bool.false")),
                    a(c("D.mk"), c("True.intro")),
                ],
            ),
            c("Bool"),
        ),
        false,
    );
    let list = list_inductive();
    let l = |a: Term| a_(c("List"), a);
    let nil = |a: Term| a_(c("List.nil"), a);
    let cons = |a: Term, h: Term, t: Term| apps(c("List.cons"), [a, h, t]);
    add(
        "an admitted inductive type is a type",
        with(vec![list.clone()], l(c("Nat")), s(1)),
        true,
    );
    // List.rec.{u} : (A : Type) -> (motive : List A -> Sort u) ->
    //   motive (nil A) -> ((h : A) -> (t : List A) -> motive t ->
    //   motive (cons A h t)) -> (t : List A) -> motive t
    let rec_ty = pi(
        s(1),
        pi(
            pi(l(b(0)), s(1)),
            pi(
                a_(b(0), nil(b(1))),
                pi(
                    pi(
                        b(2),
                        pi(
                            l(b(3)),
                            pi(a_(b(3), b(0)), a_(b(4), cons(b(5), b(2), b(1)))),
                        ),
                    ),
                    pi(l(b(3)), a_(b(3), b(0))),
                ),
            ),
        ),
    );
    add(
        "a recursor has Lean's type",
        with(vec![list.clone()], cu("List.rec", vec![1]), rec_ty),
        true,
    );
    add(
        "a recursor takes the motive's universe",
        with(vec![list.clone()], c("List.rec"), s(1)),
        false,
    );
    // length A l := List.rec.{1} A (fun _ => Nat) 0 (fun _ _ ih => ih + 1) l
    let length = |a: Term, xs: Term| {
        apps(
            cu("List.rec", vec![1]),
            [
                a.clone(),
                lam(l(a.clone()), c("Nat")),
                n(0),
                lam(a.clone(), lam(l(a), lam(c("Nat"), a_(c("Nat.succ"), b(0))))),
                xs,
            ],
        )
    };
    let two = cons(c("Nat"), n(7), cons(c("Nat"), n(8), nil(c("Nat"))));
    add(
        "iota computes a recursor on constructors",
        with(
            vec![list.clone()],
            refl(c("Nat"), n(2)),
            eq(c("Nat"), length(c("Nat"), two.clone()), n(2)),
        ),
        true,
    );
    // Pair := mk (a b : Nat): a structure; its recursor projects a field.
    let pair = Inductive {
        level_params: 0,
        group: vec![],
        name: "Pair".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: vec![Ctor {
            name: "Pair.mk".into(),
            r#type: pi(c("Nat"), pi(c("Nat"), c("Pair"))).into(),
        }],
        after: None,
    };
    let first = |p: Term| {
        apps(
            cu("Pair.rec", vec![1]),
            [
                lam(c("Pair"), c("Nat")),
                lam(c("Nat"), lam(c("Nat"), b(1))),
                p,
            ],
        )
    };
    let made = apps(c("Pair.mk"), [n(3), n(4)]);
    for (value, accept) in [(3, true), (4, false)] {
        add(
            &format!("a structure's recursor projects its first field, {value}"),
            with(
                vec![pair.clone()],
                refl(c("Nat"), n(value)),
                eq(c("Nat"), first(made.clone()), n(value)),
            ),
            accept,
        );
    }
    add(
        "iota computes the length, not another",
        with(
            vec![list.clone()],
            refl(c("Nat"), n(3)),
            eq(c("Nat"), length(c("Nat"), two), n(3)),
        ),
        false,
    );
    add(
        "a constructor is applied to the parameters first",
        with(
            vec![list.clone()],
            cons(c("Nat"), n(1), nil(c("Nat"))),
            l(c("Nat")),
        ),
        true,
    );
    add(
        "a constructor's field has its type",
        with(
            vec![list.clone()],
            cons(c("Nat"), c("True.intro"), nil(c("Nat"))),
            l(c("Nat")),
        ),
        false,
    );
    // depth t := Tree.rec.{1} (fun _ => Nat) 0 (fun f ih => ih 0 + 1) t
    let tree = tree_inductive();
    let depth = |t: Term| {
        apps(
            cu("Tree.rec", vec![1]),
            [
                lam(c("Tree"), c("Nat")),
                n(0),
                lam(
                    pi(c("Nat"), c("Tree")),
                    lam(pi(c("Nat"), c("Nat")), a_(c("Nat.succ"), a_(b(0), n(0)))),
                ),
                t,
            ],
        )
    };
    let node = a_(
        c("Tree.node"),
        lam(c("Nat"), a_(c("Tree.node"), lam(c("Nat"), c("Tree.leaf")))),
    );
    add(
        "iota passes a function field's hypothesis as a function",
        with(
            vec![tree.clone()],
            refl(c("Nat"), n(2)),
            eq(c("Nat"), depth(node), n(2)),
        ),
        true,
    );
    let bad = |name: &str, field: Term| Inductive {
        level_params: 0,
        group: vec![],
        name: "Bad".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: vec![
            Ctor {
                name: "Bad.none".into(),
                r#type: c("Bad").into(),
            },
            Ctor {
                name: name.into(),
                r#type: pi(field, c("Bad")).into(),
            },
        ],
        after: None,
    };
    add(
        "a field is not negative in the type",
        with(vec![bad("Bad.mk", pi(c("Bad"), c("Nat")))], c("Nat"), s(1)),
        false,
    );
    add(
        "a field is no larger than Type",
        with(vec![bad("Bad.mk", s(1))], c("Nat"), s(1)),
        false,
    );
    add(
        "a constructor is named in its type",
        with(vec![bad("Other.mk", c("Nat"))], c("Nat"), s(1)),
        false,
    );
    // Rose := leaf | node (List Rose): a nested occurrence, an auxiliary
    // type `List Rose` of the block with List's constructors; recursors
    // Rose.rec and Rose.rec_1 take both motives and all four minors.
    let rose = Inductive {
        level_params: 0,
        group: vec![],
        name: "Rose".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: vec![
            Ctor {
                name: "Rose.leaf".into(),
                r#type: c("Rose").into(),
            },
            Ctor {
                name: "Rose.node".into(),
                r#type: pi(l(c("Rose")), c("Rose")).into(),
            },
        ],
        after: None,
    };
    let roses = |xs: Vec<Term>| {
        xs.into_iter()
            .rev()
            .fold(nil(c("Rose")), |t, h| cons(c("Rose"), h, t))
    };
    let leaf = c("Rose.leaf");
    let node = |xs: Vec<Term>| a_(c("Rose.node"), roses(xs));
    let plus = |x: Term, y: Term| apps(c("Nat.add"), [x, y]);
    // size, of a rose or of a list of roses: leaves count 1, a node 1 more
    // than its children
    let size = |rec: &str, t: Term| {
        apps(
            cu(rec, vec![1]),
            [
                lam(c("Rose"), c("Nat")),
                lam(l(c("Rose")), c("Nat")),
                n(1),
                lam(l(c("Rose")), lam(c("Nat"), a_(c("Nat.succ"), b(0)))),
                n(0),
                lam(
                    c("Rose"),
                    lam(l(c("Rose")), lam(c("Nat"), lam(c("Nat"), plus(b(1), b(0))))),
                ),
                t,
            ],
        )
    };
    add(
        "a nested occurrence makes a type of the block",
        with(
            vec![list.clone(), rose.clone()],
            node(vec![leaf.clone(), node(vec![])]),
            c("Rose"),
        ),
        true,
    );
    for (value, accept) in [(4, true), (5, false)] {
        add(
            &format!("iota computes through a nested occurrence, {value}"),
            with(
                vec![list.clone(), rose.clone()],
                refl(c("Nat"), n(value)),
                eq(
                    c("Nat"),
                    size(
                        "Rose.rec",
                        node(vec![leaf.clone(), node(vec![leaf.clone()])]),
                    ),
                    n(value),
                ),
            ),
            accept,
        );
    }
    add(
        "the auxiliary type's recursor computes on its constructors",
        with(
            vec![list.clone(), rose.clone()],
            refl(c("Nat"), n(2)),
            eq(
                c("Nat"),
                size("Rose.rec_1", roses(vec![leaf.clone(), leaf.clone()])),
                n(2),
            ),
        ),
        true,
    );
    add(
        "a block has no recursor past its auxiliary types",
        with(
            vec![list.clone(), rose.clone()],
            cu("Rose.rec_2", vec![1]),
            s(1),
        ),
        false,
    );
    add(
        "a nested occurrence needs the other type admitted first",
        with(vec![rose.clone(), list.clone()], c("Nat"), s(1)),
        false,
    );
    // Pred A := mk (A -> Nat); Worse := w (Pred Worse): the nested type
    // uses its parameter negatively
    let pred = Inductive {
        level_params: 0,
        group: vec![],
        name: "Pred".into(),
        params: 1,
        r#type: pi(s(1), s(1)).into(),
        ctors: vec![Ctor {
            name: "Pred.mk".into(),
            r#type: pi(s(1), pi(pi(b(0), c("Nat")), a_(c("Pred"), b(1)))).into(),
        }],
        after: None,
    };
    let worse = Inductive {
        level_params: 0,
        group: vec![],
        name: "Worse".into(),
        params: 0,
        r#type: s(1).into(),
        ctors: vec![Ctor {
            name: "Worse.w".into(),
            r#type: pi(a_(c("Pred"), c("Worse")), c("Worse")).into(),
        }],
        after: None,
    };
    add(
        "a nested occurrence is positive in the other type's fields",
        with(vec![pred, worse], c("Nat"), s(1)),
        false,
    );
    add(
        "an inductive type's name is fresh",
        with(vec![list.clone(), list], c("Nat"), s(1)),
        false,
    );
    out
}

/// A type's name, and each constructor's name with the types of its fields.
type Declared<'a> = (&'a str, &'a [(&'a str, Vec<Term>)]);

/// Types declared together, each with its constructors' names and fields. A
/// field is under the `params` parameters, which are types, and the fields
/// before it.
fn group(params: u32, types: &[Declared<'_>]) -> Vec<Inductive> {
    group_over(0, params, types)
}

/// [`group`] with one level parameter for each of `levels`, where the first is
/// the universe of the parameters and of the types; without any, that is
/// `Type`.
fn group_over(levels: u32, params: u32, types: &[Declared<'_>]) -> Vec<Inductive> {
    let us: Vec<Level> = (0..levels).map(Level::param).collect();
    let sort = || Term::Sort {
        level: us.first().cloned().unwrap_or(1.into()),
    };
    let names: Vec<String> = types.iter().map(|(t, _)| t.to_string()).collect();
    let under = |t: Term| (0..params).fold(t, |t, _| pi(sort(), t));
    let ctor = |t: &str, name: &str, fields: &[Term]| {
        let depth = params + fields.len() as u32;
        let own = at_levels(t, &us);
        let made = apps(own, (0..params).map(|p| b(depth - 1 - p)));
        let made = fields
            .iter()
            .rev()
            .fold(made, |made, f| pi(f.clone(), made));
        Ctor {
            name: format!("{t}.{name}"),
            r#type: under(made).into(),
        }
    };
    let declared = |(t, ctors): &(&str, &[(&str, Vec<Term>)])| Inductive {
        level_params: levels,
        name: t.to_string(),
        params,
        r#type: under(sort()).into(),
        ctors: ctors.iter().map(|(n, fields)| ctor(t, n, fields)).collect(),
        after: None,
        group: names.clone(),
    };
    types.iter().map(declared).collect()
}

/// The constant `name` at `levels`.
fn at_levels(name: &str, levels: &[Level]) -> Term {
    Term::Constant {
        name: name.into(),
        levels: levels.to_vec(),
    }
}

/// Types declared together (RFC 0127).
fn group_requests() -> Vec<(String, Request, bool)> {
    let mut out = vec![];
    let mut add = |name: &str, req: Request, accept: bool| out.push((name.into(), req, accept));
    let ok = |types: Vec<Inductive>| with(types, c("Nat"), s(1));
    let list = list_inductive();
    let l = |a: Term| a_(c("List"), a);
    let even_odd = || {
        group(
            0,
            &[
                ("Even", &[("zero", vec![]), ("next", vec![c("Odd")])]),
                ("Odd", &[("next", vec![c("Even")])]),
            ],
        )
    };
    let one = |t: Term| a_(c("Nat.succ"), t);
    // each type's recursor takes the motives of both, and then the minor
    // premises of both
    let count = |rec: &str, t: Term| {
        apps(
            cu(rec, vec![1]),
            [
                lam(c("Even"), c("Nat")),
                lam(c("Odd"), c("Nat")),
                n(0),
                lam(c("Odd"), lam(c("Nat"), one(b(0)))),
                lam(c("Even"), lam(c("Nat"), one(b(0)))),
                t,
            ],
        )
    };
    let odd = |t: Term| a_(c("Odd.next"), t);
    let even = |t: Term| a_(c("Even.next"), t);
    let zero = || c("Even.zero");
    for (rec, t, value, accept) in [
        ("Even.rec", even(odd(zero())), 2, true),
        ("Even.rec", even(odd(zero())), 1, false),
        ("Odd.rec", odd(even(odd(zero()))), 3, true),
        ("Odd.rec", zero(), 0, false),
        ("Even.rec_1", zero(), 0, false),
        ("Odd.rec_1", odd(zero()), 1, false),
    ] {
        add(
            &format!("a group's recursors compute, {rec} {value} {accept}"),
            with(
                even_odd(),
                refl(c("Nat"), n(value)),
                eq(c("Nat"), count(rec, t), n(value)),
            ),
            accept,
        );
    }
    let mut swapped = even_odd();
    swapped.swap(0, 1);
    add("a group is listed in its order", ok(swapped), false);
    add(
        "a group is listed whole",
        ok(even_odd()[..1].to_vec()),
        false,
    );
    let mut apart = even_odd();
    apart.insert(1, list.clone());
    add("a group is listed together", ok(apart), false);
    let mut one_sided = even_odd();
    one_sided[1].group = vec![];
    add("each type of a group names it", ok(one_sided), false);
    let mut alone = even_odd();
    alone.iter_mut().for_each(|i| i.group = vec![]);
    add("a type names only those declared with it", ok(alone), false);
    let mut placed = even_odd();
    placed[1].after = Some("d".into());
    add("a group is declared at one place", ok(placed), false);
    let mut same_ctor = even_odd();
    same_ctor[1].ctors[0].name = "Even.next".into();
    add(
        "a constructor is named in its own type",
        ok(same_ctor),
        false,
    );
    let mut other_result = even_odd();
    other_result[1].ctors[0].r#type = pi(c("Odd"), c("Even")).into();
    add("a constructor makes its own type", ok(other_result), false);
    let mut large = even_odd();
    large[1].r#type = s(2).into();
    add("a group has one universe", ok(large), false);
    let mut other_params = group(1, &[("A", &[]), ("B", &[])]);
    other_params[1].r#type = pi(s(0), s(1)).into();
    other_params[1].ctors.clear();
    add("a group has the same parameters", ok(other_params), false);
    let mut props = even_odd();
    props.iter_mut().for_each(|i| i.r#type = s(0).into());
    add("propositions are declared alone", ok(props), false);
    // Expr | lit Nat | block (List Statement) Expr, Statement | let Expr
    let syntax = |held: Term| {
        let mut out = vec![list.clone()];
        out.extend(group(
            0,
            &[
                (
                    "Expr",
                    &[("lit", vec![c("Nat")]), ("block", vec![held, c("Expr")])],
                ),
                ("Statement", &[("let", vec![c("Expr")])]),
            ],
        ));
        out
    };
    let parts = |rec: &str, t: Term| {
        let add = |x: Term, y: Term| apps(c("Nat.add"), [x, y]);
        apps(
            cu(rec, vec![1]),
            [
                lam(c("Expr"), c("Nat")),
                lam(c("Statement"), c("Nat")),
                lam(l(c("Statement")), c("Nat")),
                lam(c("Nat"), n(1)),
                lam(
                    l(c("Statement")),
                    lam(c("Expr"), lam(c("Nat"), lam(c("Nat"), add(b(1), b(0))))),
                ),
                lam(c("Expr"), lam(c("Nat"), b(0))),
                n(0),
                lam(
                    c("Statement"),
                    lam(
                        l(c("Statement")),
                        lam(c("Nat"), lam(c("Nat"), add(b(1), b(0)))),
                    ),
                ),
                t,
            ],
        )
    };
    let lit = || a_(c("Expr.lit"), n(7));
    let statement = || a_(c("Statement.let"), lit());
    let cons = |h: Term, t: Term| apps(c("List.cons"), [c("Statement"), h, t]);
    let two = cons(
        statement(),
        cons(statement(), a_(c("List.nil"), c("Statement"))),
    );
    let block = apps(c("Expr.block"), [two.clone(), lit()]);
    for (rec, t, value, accept) in [
        ("Expr.rec", block.clone(), 3, true),
        ("Expr.rec", block.clone(), 2, false),
        ("Statement.rec", a_(c("Statement.let"), block), 3, true),
        ("Expr.rec_1", two.clone(), 2, true),
        ("Statement.rec_1", two, 2, false),
    ] {
        add(
            &format!("a group holds its types in another, {rec} {value} {accept}"),
            with(
                syntax(l(c("Statement"))),
                refl(c("Nat"), n(value)),
                eq(c("Nat"), parts(rec, t), n(value)),
            ),
            accept,
        );
    }
    add(
        "a group's type is not left of an arrow in another",
        ok(syntax(pi(c("Statement"), c("Nat")))),
        false,
    );
    let generic = |arg: Term| {
        group(
            1,
            &[
                ("Dir", &[("mk", vec![b(0), a_(c("Entry"), b(1))])]),
                (
                    "Entry",
                    &[("end", vec![]), ("dir", vec![a_(c("Dir"), arg)])],
                ),
            ],
        )
    };
    add("a group passes its parameters on", ok(generic(b(0))), true);
    add("a group does not change them", ok(generic(c("Nat"))), false);
    // Dir T | mk T (Entry T), Entry T | end | dir (Dir T), over the universe
    // of `T`
    let p = || Level::param(0);
    let over = |levels: u32, at: Level| {
        let dir = a_(at_levels("Dir", &[at]), b(0));
        let entry = a_(at_levels("Entry", &[p()]), b(1));
        let entries = [("end", vec![]), ("dir", vec![dir])];
        group_over(
            levels,
            1,
            &[("Dir", &[("mk", vec![b(0), entry])]), ("Entry", &entries)],
        )
    };
    // how many directories there are in Dir.mk x (Entry.dir (Dir.mk x end))
    let depth = |rec: &str, u: u32, ty: Term, x: Term| {
        let at = |name: &str| a_(cu(name, vec![u]), ty.clone());
        let dir = |e: Term| apps(at("Dir.mk"), [x.clone(), e]);
        let of = dir(a_(at("Entry.dir"), dir(at("Entry.end"))));
        let hypothesis = |t: Term| lam(t, lam(c("Nat"), one(b(0))));
        apps(
            cu(rec, vec![u, 1]),
            [
                ty.clone(),
                lam(at("Dir"), c("Nat")),
                lam(at("Entry"), c("Nat")),
                lam(ty.clone(), hypothesis(at("Entry"))),
                n(0),
                lam(at("Dir"), lam(c("Nat"), b(0))),
                of,
            ],
        )
    };
    for (rec, u, ty, x, value, accept) in [
        ("Dir.rec", 1, c("Nat"), n(5), 2, true),
        ("Dir.rec", 1, c("Nat"), n(5), 1, false),
        ("Dir.rec", 2, s(1), c("Nat"), 2, true),
        ("Dir.rec", 1, s(1), c("Nat"), 2, false),
        ("Entry.rec", 2, s(1), c("Nat"), 2, false),
    ] {
        add(
            &format!("a group over a universe, {rec} at {u} is {value} {accept}"),
            with(
                over(1, p()),
                refl(c("Nat"), n(value)),
                eq(c("Nat"), depth(rec, u, ty, x), n(value)),
            ),
            accept,
        );
    }
    add(
        "a group passes its universe on",
        ok(over(1, 1.into())),
        false,
    );
    let mut fewer = over(2, p());
    fewer[1].level_params = 1;
    add("a group has the same level parameters", ok(fewer), false);
    let mut unused = over(1, p());
    unused[0].level_params = 2;
    unused[1].level_params = 2;
    add(
        "a group names its types at all its levels",
        ok(unused),
        false,
    );
    // `R` holds one number. It is a structure, equal to its constructor at
    // its field, only when no type of its group is recursive.
    for (name, other, accept) in [("recursive", c("S"), false), ("plain", c("Bool"), true)] {
        let types = group(
            0,
            &[
                ("R", &[("mk", vec![c("Nat")])]),
                ("S", &[("end", vec![]), ("mk", vec![other])]),
            ],
        );
        let read = apps(
            cu("R.rec", vec![1]),
            [
                lam(c("R"), c("R")),
                lam(c("S"), c("Nat")),
                lam(c("Nat"), a_(c("R.mk"), b(0))),
                n(0),
            ],
        );
        let last = match accept {
            true => lam(c("Bool"), n(0)),
            false => lam(c("S"), lam(c("Nat"), n(0))),
        };
        let read = apps(read, [last, b(0)]);
        add(
            &format!("a structure in a {name} group"),
            with(
                types,
                lam(c("R"), refl(c("R"), b(0))),
                pi(c("R"), eq(c("R"), read, b(0))),
            ),
            accept,
        );
    }
    out
}

/// Groups of one to three types with fields taken at random from those that
/// may and may not stand there. Where this kernel admits one, the request
/// asks for each of its recursors at the type this kernel gives it.
pub fn arbitrary_groups(count: usize) -> Vec<(String, Request)> {
    let mut seed = 0x5eed_0127u64;
    let mut next = |n: usize| {
        seed = seed
            .wrapping_mul(2862933555777941757)
            .wrapping_add(3037000493);
        (seed >> 33) as usize % n
    };
    let names = ["A", "B", "C"];
    let mut out = vec![];
    for i in 0..count {
        let (types, params) = (1 + next(3), next(2) as u32);
        // a third of them over the universe of their parameter
        let levels = u32::from(params == 1 && next(3) == 0);
        let us: Vec<Level> = (0..levels).map(Level::param).collect();
        let c = |name: &str| match name {
            "Nat" => c(name),
            _ => at_levels(name, &us),
        };
        let mut fields = |depth: u32| {
            let own = |t: usize| apps(c(names[t]), (0..params).map(|p| b(depth - 1 - p)));
            let l = |t: Term| a_(c("List"), t);
            let of = own(next(types));
            let up = |t: usize| apps(c(names[t]), (0..params).map(|p| b(depth - p)));
            match next(12) {
                0 | 1 => of,
                2 | 3 => l(of),
                4 => l(l(of)),
                5 => pi(c("Nat"), up(next(types))),
                6 => apps(
                    cu("PSigma", vec![1, 1]),
                    [of, lam(own(0), l(up(next(types))))],
                ),
                7 if next(3) == 0 => pi(of, c("Nat")),
                8 if next(3) == 0 => apps(c(names[next(types)]), (0..params).map(|_| c("Nat"))),
                9 if params == 1 => b(depth - 1),
                10 => a_(c(["P", "Q"][next(2)]), of),
                11 => a_(c(["P", "Q"][next(2)]), l(of)),
                _ => c("Nat"),
            }
        };
        let ctors: Vec<Vec<Vec<Term>>> = (0..types)
            .map(|_| {
                [0, 1]
                    .map(|j| {
                        (0..j + (i as u32 % 2))
                            .map(|r| fields(params + r))
                            .collect()
                    })
                    .to_vec()
            })
            .collect();
        let ctors: Vec<Vec<(&str, Vec<Term>)>> = (ctors.into_iter())
            .map(|cs| ["x", "y"].into_iter().zip(cs).collect())
            .collect();
        let types: Vec<Declared<'_>> = names
            .into_iter()
            .zip(ctors.iter().map(|c| &c[..]))
            .collect();
        let list = [
            ("nil", vec![]),
            ("cons", vec![b(0), a_(at_levels("List", &us), b(1))]),
        ];
        let mut list = group_over(levels, 1, &[("List", &list)]);
        list[0].group = vec![];
        let mut declared = list;
        // Two containers declared together. In every other request `Q` does not
        // contain `P`, which is a type of the block all the same when `Q` is.
        let of = |t: &str, x| a_(at_levels(t, &us), x);
        let p = [
            ("p", vec![]),
            ("more", vec![b(0), of("List", of("Q", b(1)))]),
        ];
        let inside = if i % 2 == 0 { b(0) } else { of("P", b(0)) };
        let q = [("q", vec![inside])];
        declared.extend(group_over(levels, 1, &[("P", &p), ("Q", &q)]));
        declared.extend(group_over(levels, params, &types));
        let request = |term, ty| with(declared.clone(), term, ty);
        let mut asked = vec![("admission".to_string(), request(c("Nat"), s(1)))];
        if let Ok(mut env) = super::CheckedLogicEnv::with_inductives(&declared, vec![]) {
            let own = types.iter().map(|(t, _)| format!("{t}.rec"));
            for rec in own.chain((1..).map(|k| format!("A.rec_{k}"))) {
                // at the universe of small types, and then into it
                let rec_at = cu(&rec, vec![1; levels as usize + 1]);
                let Ok(ty) = env.infer_in_context([], &rec_at) else {
                    break;
                };
                asked.push((rec.clone(), request(rec_at, ty)));
            }
        }
        out.extend(
            asked
                .into_iter()
                .map(|(what, r)| (format!("random group {i}: {what}"), r)),
        );
    }
    out
}

/// Declared propositions (RFC 0070), as source writes them:
///
/// ```text
/// prop Reachable(from: Nat, to: Nat) {
///     Same => { from === to }
///     Via(middle: Nat) => { step(from, middle) && Reachable(middle, to) }
/// }
/// ```
///
/// `step(a, b)` is a definition, `b === a + 1`, so the proposition is
/// admitted after it.
fn reachable() -> (Definition, Inductive) {
    let relation = || pi(c("Nat"), pi(c("Nat"), s(0)));
    let eq = |a: Term, b: Term| apps(cu("Eq", vec![1]), [c("Nat"), a, b]);
    let at = |a: Term, b: Term| apps(c("Reachable"), [a, b]);
    let step = Definition {
        level_params: 0,
        name: "step".into(),
        r#type: relation().into(),
        value: lam(c("Nat"), lam(c("Nat"), eq(b(0), a(c("Nat.succ"), b(1))))).into(),
        opaque_body: false,
    };
    let ends = |body: Term| pi(c("Nat"), pi(c("Nat"), body));
    let reachable = Inductive {
        level_params: 0,
        group: vec![],
        name: "Reachable".into(),
        params: 0,
        r#type: relation().into(),
        ctors: vec![
            Ctor {
                name: "Reachable.Same".into(),
                r#type: ends(pi(eq(b(1), b(0)), at(b(2), b(1)))).into(),
            },
            Ctor {
                name: "Reachable.Via".into(),
                r#type: ends(pi(
                    c("Nat"),
                    pi(
                        apps(c("step"), [b(2), b(0)]),
                        pi(at(b(1), b(2)), at(b(4), b(3))),
                    ),
                ))
                .into(),
            },
        ],
        after: Some("step".into()),
    };
    (step, reachable)
}

/// Declared propositions admitted by a request (RFC 0070).
fn proposition_requests() -> Vec<(String, Request, bool)> {
    let mut out = vec![];
    let mut add = |name: &str, req: Request, accept: bool| out.push((name.into(), req, accept));
    let (step, reachable) = reachable();
    let with_step = |i: Inductive, term: Term, r#type: Term| Request {
        definitions: vec![step.clone()],
        ..with(vec![i], term, r#type)
    };
    let at = |a: Term, b: Term| apps(c("Reachable"), [a, b]);
    let refl = |a: Term| apps(cu("Eq.refl", vec![1]), [c("Nat"), a]);
    let same = |a: u64| apps(c("Reachable.Same"), [n(a), n(a), refl(n(a))]);
    add(
        "a step of a recursive proposition",
        with_step(
            reachable.clone(),
            apps(c("Reachable.Via"), [n(0), n(1), n(1), refl(n(1)), same(1)]),
            at(n(0), n(1)),
        ),
        true,
    );
    add(
        "a proposition uses only definitions before it",
        with_step(
            Inductive {
                level_params: 0,
                after: None,
                ..reachable.clone()
            },
            c("Nat"),
            s(1),
        ),
        false,
    );
    add(
        "a proposition follows a definition that is declared",
        with_step(
            Inductive {
                level_params: 0,
                after: Some("stride".into()),
                ..reachable.clone()
            },
            c("Nat"),
            s(1),
        ),
        false,
    );
    add(
        "a parameter does not change in a self-reference",
        with_step(
            Inductive {
                level_params: 0,
                params: 2,
                ..reachable
            },
            c("Nat"),
            s(1),
        ),
        false,
    );
    // Lean would let this one, whose one arm holds only a proof, be taken
    // apart into any type; here no proposition is.
    let known = Inductive {
        level_params: 0,
        group: vec![],
        name: "Known".into(),
        params: 1,
        r#type: pi(s(0), s(0)).into(),
        ctors: vec![Ctor {
            name: "Known.Yes".into(),
            r#type: pi(s(0), pi(b(0), a(c("Known"), b(1)))).into(),
        }],
        after: None,
    };
    let from_known = |levels: Vec<u32>, to: Term, value: Term, sort: Term| {
        with(
            vec![known.clone()],
            lam(
                a(c("Known"), c("True")),
                apps(
                    cu("Known.rec", levels),
                    [
                        c("True"),
                        lam(a(c("Known"), c("True")), to.clone()),
                        lam(c("True"), value),
                        b(0),
                    ],
                ),
            ),
            pi(a(c("Known"), c("True")), sort),
        )
    };
    add(
        "a proof of a proposition proves another",
        from_known(vec![], c("True"), b(0), c("True")),
        true,
    );
    add(
        "a proof of a proposition computes no value",
        from_known(vec![], c("Nat"), n(0), c("Nat")),
        false,
    );
    add(
        "a proposition's recursor has no universe parameter",
        from_known(vec![1], c("Nat"), n(0), c("Nat")),
        false,
    );
    let arm = |name: &str, r#type: Term, arm: Term| Inductive {
        level_params: 0,
        group: vec![],
        name: name.into(),
        params: 1,
        r#type: r#type.into(),
        ctors: vec![Ctor {
            name: format!("{name}.Arm"),
            r#type: arm.into(),
        }],
        after: None,
    };
    let bad = |field: Term| {
        with(
            vec![arm(
                "Bad",
                pi(c("Nat"), s(0)),
                pi(c("Nat"), pi(field, a(c("Bad"), b(1)))),
            )],
            c("Nat"),
            s(1),
        )
    };
    add(
        "a proposition is not left of an implication in its own arm",
        bad(pi(a(c("Bad"), b(0)), c("False"))),
        false,
    );
    add(
        "a proposition is not nested in another in its own arm",
        bad(apps(c("Or"), [c("True"), a(c("Bad"), b(0))])),
        false,
    );
    add(
        "a logical type is not nested in a proposition",
        with(
            vec![
                arm("Has", pi(s(1), s(0)), pi(s(1), pi(b(0), a(c("Has"), b(1))))),
                Inductive {
                    level_params: 0,
                    group: vec![],
                    name: "Loop".into(),
                    params: 0,
                    r#type: s(1).into(),
                    ctors: vec![Ctor {
                        name: "Loop.mk".into(),
                        r#type: pi(a(c("Has"), c("Loop")), c("Loop")).into(),
                    }],
                    after: None,
                },
            ],
            c("Nat"),
            s(1),
        ),
        false,
    );
    add(
        "a logical type has no index",
        with(
            vec![Inductive {
                level_params: 0,
                group: vec![],
                name: "Vect".into(),
                params: 0,
                r#type: pi(c("Nat"), s(1)).into(),
                ctors: vec![Ctor {
                    name: "Vect.nil".into(),
                    r#type: a(c("Vect"), n(0)).into(),
                }],
                after: None,
            }],
            c("Nat"),
            s(1),
        ),
        false,
    );
    out
}

/// Small random declared propositions, each with the type the Rust kernel
/// gives its recursor, or an unrelated judgement when it is not admitted:
/// Lean must agree on both. Each arm has fields that are a `Nat`, an
/// equality, or a self-reference, alone, under a `forall`, or somewhere it
/// may not be.
pub fn arbitrary_propositions(count: usize) -> Vec<(String, Request)> {
    let mut seed = 0x0070_a5137cfcu64;
    let mut below = move |n: u64| {
        seed = seed
            .wrapping_mul(2862933555777941757)
            .wrapping_add(3037000493);
        (seed >> 33) % n
    };
    (0..count)
        .map(|k| {
            let params = below(3) as u32;
            let arity = params + below(3) as u32;
            let mut ctors = vec![];
            for j in 0..below(3) {
                // the types of the binders so far: a constructor takes the
                // parameters, and sometimes its own index variables
                let own = if below(4) == 0 { params } else { arity };
                let mut nats: Vec<bool> = vec![true; own as usize];
                let mut fields = vec![c("Nat"); own as usize];
                // the proposition, `under` binders below `nats`
                let reference =
                    |nats: &[bool], under: u32, keep: bool, below: &mut dyn FnMut(u64) -> u64| {
                        let depth = nats.len() as u32 + under;
                        let value = |below: &mut dyn FnMut(u64) -> u64| {
                            let x = below(nats.len() as u64 + 1) as usize;
                            if x < nats.len() && nats[x] {
                                b(depth - 1 - x as u32)
                            } else {
                                n(below(3))
                            }
                        };
                        let args: Vec<Term> = (0..arity)
                            .map(|p| {
                                if p < params && (keep || below(12) != 0) {
                                    b(depth - 1 - p)
                                } else {
                                    value(below)
                                }
                            })
                            .collect();
                        apps(c("P"), args)
                    };
                for _ in 0..below(4) {
                    let depth = nats.len() as u32;
                    let (field, is_nat) = match below(8) {
                        0 | 1 => (c("Nat"), true),
                        2 if depth > 0 => (
                            apps(cu("Eq", vec![1]), [c("Nat"), b(0), b(depth - 1)]),
                            false,
                        ),
                        3 | 4 => (reference(&nats, 0, false, &mut below), false),
                        5 => (pi(c("Nat"), reference(&nats, 1, false, &mut below)), false),
                        6 if below(3) == 0 => {
                            let p = reference(&nats, 0, true, &mut below);
                            (pi(p, c("False")), false)
                        }
                        7 if below(3) == 0 => {
                            let p = reference(&nats, 0, true, &mut below);
                            (apps(c("Or"), [c("True"), p]), false)
                        }
                        _ => (c("True"), false),
                    };
                    fields.push(field);
                    nats.push(is_nat);
                }
                let result = reference(&nats, 0, true, &mut below);
                ctors.push(Ctor {
                    name: format!("P.c{j}"),
                    r#type: fields
                        .into_iter()
                        .rev()
                        .fold(result, |t, d| pi(d, t))
                        .into(),
                });
            }
            let p = Inductive {
                level_params: 0,
                group: vec![],
                name: "P".into(),
                params,
                r#type: (0..arity).fold(s(0), |t, _| pi(c("Nat"), t)).into(),
                ctors,
                after: None,
            };
            let request = CheckedLogicEnv::with_inductives(std::slice::from_ref(&p), vec![])
                .and_then(|mut env| env.infer(c("P.rec")))
                .map(|recursor| recursor.request());
            (
                format!("arbitrary proposition {k}"),
                request.unwrap_or_else(|_| with(vec![p], c("Nat"), s(1))),
            )
        })
        .collect()
}

/// Arbitrary small dependent syntax, compared without a guessed expected
/// verdict. Ill-typed terms exercise failure paths; generated binders, lets and
/// applications must not get authority merely from well-formed JSON.
pub fn arbitrary(count: usize) -> Vec<(String, Request)> {
    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(2862933555777941757)
            .wrapping_add(3037000493);
        *seed
    }
    fn term(seed: &mut u64, depth: usize) -> Term {
        let choice = next(seed) % if depth == 0 { 7 } else { 12 };
        match choice {
            0 => s((next(seed) % 3) as u32),
            1 => b((next(seed) % 5) as u32),
            2 => c("True"),
            3 => c("True.intro"),
            4 => c("False"),
            5 => c("Nat"),
            6 => n(next(seed) % 5),
            7 => a(term(seed, depth - 1), term(seed, depth - 1)),
            8 => lam(term(seed, depth - 1), term(seed, depth - 1)),
            9 => pi(term(seed, depth - 1), term(seed, depth - 1)),
            10 => Term::LetE {
                r#type: Box::new(term(seed, depth - 1)),
                value: Box::new(term(seed, depth - 1)),
                body: Box::new(term(seed, depth - 1)),
            },
            _ => apps(
                cu("Eq", vec![(next(seed) % 3) as u32]),
                [
                    term(seed, depth - 1),
                    term(seed, depth - 1),
                    term(seed, depth - 1),
                ],
            ),
        }
    }
    let mut seed = 0xa5137cfcu64;
    (0..count)
        .map(|i| {
            let value = term(&mut seed, 4);
            let ty = if i % 2 == 0 {
                term(&mut seed, 3)
            } else {
                match next(&mut seed) % 3 {
                    0 => c("Nat"),
                    1 => c("True"),
                    _ => c("False"),
                }
            };
            (format!("arbitrary dependent term {i}"), r(value, ty))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn explicit_proof_terms_are_checked() {
        for (name, request, expected) in super::requests(200) {
            let result = super::super::check(&request);
            assert_eq!(result.is_ok(), expected, "{name}: {result:?}");
        }
    }
}
