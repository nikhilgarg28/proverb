//! Fixed and generated comparison requests. These construct candidate terms;
//! they confer no authority on the kernel's environment.
use super::{Ctor, Definition, Inductive, Request, Term, prelude};
fn c(n: &str) -> Term {
    cu(n, vec![])
}
fn cu(n: &str, levels: Vec<u32>) -> Term {
    Term::Constant {
        name: n.into(),
        levels,
    }
}
fn b(index: u32) -> Term {
    Term::Bound { index }
}
fn s(level: u32) -> Term {
    Term::Sort { level }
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
                name: "id".into(),
                r#type: id_ty.clone(),
                value: id,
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
                    name: "lie".into(),
                    r#type: c("False"),
                    value,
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
                    name: "number".into(),
                    r#type: c("Nat"),
                    value: n(42),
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
        name: "one".into(),
        r#type: c("Nat"),
        value: n(1),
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
                name: "Nat".into(),
                r#type: s(1),
                value: c("Bool"),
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
                    name: "left".into(),
                    r#type: c("False"),
                    value: c("right"),
                    opaque_body: false,
                },
                Definition {
                    name: "right".into(),
                    r#type: c("False"),
                    value: c("left"),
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
        name: "bundle".into(),
        r#type: pair_ty.clone(),
        value: pair,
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
                name: "source_identity".into(),
                r#type: pi(c("Nat"), c("Nat")),
                value: lam(c("Nat"), b(0)),
                opaque_body: false,
            },
            1,
        ),
        (
            Definition {
                name: "source_law".into(),
                r#type: pi(c("Nat"), eq(c("Nat"), a(c("source_identity"), b(0)), b(0))),
                value: lam(c("Nat"), refl(c("Nat"), b(0))),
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
    invalid[1].0.value = lam(c("Nat"), c("True.intro"));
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
    circular[0].0.value = c("source_identity");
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
                name: "unrelated".into(),
                r#type: c("True"),
                value: c("True.intro"),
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
            name: "alias".into(),
            r#type: pi(c("Nat"), c("Nat")),
            value: c("source_identity"),
            opaque_body: false,
        },
        1,
    ));
    value_dependency.push((
        Definition {
            name: "alias_law".into(),
            r#type: pi(c("Nat"), eq(c("Nat"), a(c("alias"), b(0)), b(0))),
            value: lam(c("Nat"), refl(c("Nat"), b(0))),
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
                    name: "first_opaque".into(),
                    r#type: c("Nat"),
                    value: n(7),
                    opaque_body: true,
                },
                1,
            ),
            (
                Definition {
                    name: "middle_opaque".into(),
                    r#type: c("Nat"),
                    value: if cycle { c("first_opaque") } else { n(8) },
                    opaque_body: true,
                },
                1,
            ),
            (
                Definition {
                    name: "last_dependent".into(),
                    r#type: eq(c("Nat"), c("first_opaque"), c("first_opaque")),
                    value: Term::LetE {
                        r#type: Box::new(c("Nat")),
                        value: Box::new(c("middle_opaque")),
                        body: Box::new(refl(c("Nat"), c("first_opaque"))),
                    },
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
        forged[2].0.value = n(0);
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
                name: "LocalType".into(),
                r#type: s(1),
                value: c("Nat"),
                opaque_body: false,
            },
            2,
        ),
        (
            Definition {
                name: "opaque_element".into(),
                r#type: c("LocalType"),
                value: n(42),
                opaque_body: true,
            },
            1,
        ),
        (
            Definition {
                name: "converted_element".into(),
                r#type: c("Nat"),
                value: c("opaque_element"),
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
                name: "Carrier".into(),
                r#type: Term::Sort { level: 1 },
                value: c("Nat"),
                opaque_body: false,
            },
            2,
        ),
        (
            Definition {
                name: "element".into(),
                r#type: c("Carrier"),
                value: n(42),
                opaque_body: false,
            },
            1,
        ),
        (
            Definition {
                name: "witness".into(),
                r#type: eq(c("Carrier"), c("element"), c("element")),
                value: refl(c("Carrier"), c("element")),
                opaque_body: false,
            },
            0,
        ),
        (
            Definition {
                name: "last_law".into(),
                r#type: eq(c("Carrier"), c("element"), c("element")),
                value: c("witness"),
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
    bad_chain[3].0.value = n(42);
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
            name: "next".into(),
            r#type: pi(c("Nat"), c("Nat")),
            value: lam(c("Nat"), apps(c("Nat.add"), [b(0), n(offset)])),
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
                let Term::LetE { value, .. } = &mut definitions[0].value else {
                    unreachable!()
                };
                **value = lam(c("Nat"), n(0));
            }
            _ => {}
        }
        out.push((
            format!("generated explicit opening {i}"),
            Request {
                inductives: vec![],
                definitions,
                reserved: vec![],
                term,
                r#type: ty,
            },
            i % 4 == 0,
        ));
    }
    out.extend(inductive_requests());
    out.extend(closure_fact_requests());
    out
}

/// `List (A : Type) : Type` with `nil` and `cons`.
pub fn list_inductive() -> Inductive {
    let list = |a: Term| a_(c("List"), a);
    Inductive {
        after: None,
        name: "List".into(),
        params: 1,
        r#type: pi(s(1), s(1)),
        ctors: vec![
            Ctor {
                name: "List.nil".into(),
                r#type: pi(s(1), list(b(0))),
            },
            Ctor {
                name: "List.cons".into(),
                r#type: pi(s(1), pi(b(0), pi(list(b(1)), list(b(2))))),
            },
        ],
    }
}

fn a_(f: Term, x: Term) -> Term {
    a(f, x)
}

/// `Tree : Type` with `leaf` and `node (Nat -> Tree)`: a recursive field
/// under a function.
fn tree_inductive() -> Inductive {
    Inductive {
        after: None,
        name: "Tree".into(),
        params: 0,
        r#type: s(1),
        ctors: vec![
            Ctor {
                name: "Tree.leaf".into(),
                r#type: c("Tree"),
            },
            Ctor {
                name: "Tree.node".into(),
                r#type: pi(pi(c("Nat"), c("Tree")), c("Tree")),
            },
        ],
    }
}

fn with(inductives: Vec<Inductive>, term: Term, r#type: Term) -> Request {
    Request {
        inductives,
        definitions: vec![],
        reserved: vec![],
        term,
        r#type,
    }
}

/// The memory prelude's per-inductive closure facts (RFC 0085
/// `logic.store`), as `lean/ClosureFactTests.lean` states them.
fn closure_fact_requests() -> Vec<(String, Request, bool)> {
    let ty = || s(1);
    let one_field = |name: &str, field: Term| Inductive {
        after: None,
        name: name.into(),
        params: 1,
        r#type: pi(ty(), ty()),
        ctors: vec![Ctor {
            name: format!("{name}.mk"),
            r#type: pi(ty(), pi(field, a(c(name), b(1)))),
        }],
    };
    let plain_nat = || c("Plain.nat");
    let store_nat = || apps(c("Plain.store"), [c("Nat"), plain_nat()]);
    let fact = |f: &str, t: &str, h: Term| apps(c(&format!("{f}[{t}]")), [c("Nat"), h]);
    let of = |f: &str, t: &str| a(c(f), a(c(t), c("Nat")));
    let boxed = one_field("Box", b(0));
    let cell = one_field("Cell", c("Val"));
    let pred = one_field("Pred", pi(c("Val"), s(0)));
    let set = one_field("Set", pi(b(0), s(0)));
    let list = Inductive {
        after: None,
        name: "L".into(),
        params: 1,
        r#type: pi(ty(), ty()),
        ctors: vec![
            Ctor {
                name: "L.nil".into(),
                r#type: pi(ty(), a(c("L"), b(0))),
            },
            Ctor {
                name: "L.cons".into(),
                r#type: pi(ty(), pi(b(0), pi(a(c("L"), b(1)), a(c("L"), b(2))))),
            },
        ],
    };
    let clash = Inductive {
        after: None,
        name: "Plain[Box]".into(),
        ctors: vec![],
        ..boxed.clone()
    };
    vec![
        (
            "a box of a plain type is plain",
            with(
                vec![boxed.clone()],
                fact("Plain", "Box", plain_nat()),
                of("Plain", "Box"),
            ),
            true,
        ),
        (
            "a box of a storable type is storable",
            with(
                vec![boxed.clone()],
                fact("Store", "Box", store_nat()),
                of("Store", "Box"),
            ),
            true,
        ),
        (
            "a cell of Val is storable",
            with(
                vec![cell.clone()],
                fact("Store", "Cell", store_nat()),
                of("Store", "Cell"),
            ),
            true,
        ),
        (
            "a cell of Val is not plain",
            with(
                vec![cell],
                fact("Plain", "Cell", plain_nat()),
                of("Plain", "Cell"),
            ),
            false,
        ),
        (
            "a predicate over Val is not storable",
            with(
                vec![pred],
                fact("Store", "Pred", store_nat()),
                of("Store", "Pred"),
            ),
            false,
        ),
        (
            "a set of A is plain when A is",
            with(
                vec![set.clone()],
                fact("Plain", "Set", plain_nat()),
                of("Plain", "Set"),
            ),
            true,
        ),
        (
            "a set of A is storable when A is plain",
            with(
                vec![set],
                fact("Store", "Set", plain_nat()),
                of("Store", "Set"),
            ),
            true,
        ),
        (
            "a list of a plain type is plain",
            with(
                vec![list.clone()],
                fact("Plain", "L", plain_nat()),
                of("Plain", "L"),
            ),
            true,
        ),
        (
            "a list of a storable type is storable",
            with(
                vec![list],
                fact("Store", "L", store_nat()),
                of("Store", "L"),
            ),
            true,
        ),
        (
            "a fact name can't be declared",
            with(
                vec![boxed.clone(), clash],
                fact("Plain", "Box", plain_nat()),
                of("Plain", "Box"),
            ),
            false,
        ),
    ]
    .into_iter()
    .map(|(n, r, ok)| (format!("closure facts: {n}"), r, ok))
    .collect()
}

/// Inductive types admitted by a request (RFC 0031).
fn inductive_requests() -> Vec<(String, Request, bool)> {
    let mut out = vec![];
    let mut add = |name: &str, req: Request, accept: bool| out.push((name.into(), req, accept));
    // The constructor type and the minor premise used by iota must
    // refer to the same declaration, even at equal field counts.
    let duplicate = Inductive {
        after: None,
        name: "D".into(),
        params: 0,
        r#type: s(1),
        ctors: ["Bool", "True"]
            .map(|domain| Ctor {
                name: "D.mk".into(),
                r#type: pi(c(domain), c("D")),
            })
            .to_vec(),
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
        after: None,
        name: "Pair".into(),
        params: 0,
        r#type: s(1),
        ctors: vec![Ctor {
            name: "Pair.mk".into(),
            r#type: pi(c("Nat"), pi(c("Nat"), c("Pair"))),
        }],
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
        after: None,
        name: "Bad".into(),
        params: 0,
        r#type: s(1),
        ctors: vec![
            Ctor {
                name: "Bad.none".into(),
                r#type: c("Bad"),
            },
            Ctor {
                name: name.into(),
                r#type: pi(field, c("Bad")),
            },
        ],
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
        after: None,
        name: "Rose".into(),
        params: 0,
        r#type: s(1),
        ctors: vec![
            Ctor {
                name: "Rose.leaf".into(),
                r#type: c("Rose"),
            },
            Ctor {
                name: "Rose.node".into(),
                r#type: pi(l(c("Rose")), c("Rose")),
            },
        ],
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
        after: None,
        name: "Pred".into(),
        params: 1,
        r#type: pi(s(1), s(1)),
        ctors: vec![Ctor {
            name: "Pred.mk".into(),
            r#type: pi(s(1), pi(pi(b(0), c("Nat")), a_(c("Pred"), b(1)))),
        }],
    };
    let worse = Inductive {
        after: None,
        name: "Worse".into(),
        params: 0,
        r#type: s(1),
        ctors: vec![Ctor {
            name: "Worse.w".into(),
            r#type: pi(a_(c("Pred"), c("Worse")), c("Worse")),
        }],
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
