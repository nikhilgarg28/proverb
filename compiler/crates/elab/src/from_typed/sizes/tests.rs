use super::*;
use proverb_core::chapter13::snaps::recursor_type;
use proverb_core::proof_kernel::{CheckedLogicEnv, Ctor, Inductive, Term};
use proverb_core::shared::SharedTerm;
use proverb_store::terms::Store;

/// The types of a constructor's fields.
type Fields<'a> = &'a dyn Fn(&mut Store) -> Vec<Tm>;

/// An inductive type with `stored` type parameters, each constructor with
/// its fields' types, under the parameters and the fields before them.
fn inductive(st: &mut Store, name: &str, params: u32, ctors: &[(&str, Fields<'_>)]) -> Inductive {
    let ty = mk::sort(st, 1);
    let scope = vec![ty; params as usize];
    let shared = |st: &Store, t: Tm| SharedTerm::alone(st, t.0).unwrap();
    let ctors = (ctors.iter())
        .map(|(c, fields)| {
            let fields = fields(st);
            let head = mk::c(st, name, &[]);
            let at = bounds(st, params, fields.len() as u32);
            let made = mk::apps(st, head, at);
            let made = close(st, mk::pi, &fields, made);
            let made = close(st, mk::pi, &scope, made);
            Ctor {
                name: format!("{name}.{c}"),
                r#type: shared(st, made),
            }
        })
        .collect();
    let whole = close(st, mk::pi, &scope, ty);
    Inductive {
        level_params: 0,
        name: name.into(),
        params,
        r#type: shared(st, whole),
        ctors,
        after: None,
    }
}

fn at(st: &mut Store, name: &str, args: &[Tm]) -> Tm {
    let head = mk::c(st, name, &[]);
    mk::apps(st, head, args.iter().copied())
}

fn pair(st: &mut Store, a: Tm, b: Tm) -> Tm {
    let b = shift(st, b, 1);
    let family = mk::lam(st, a, b);
    let head = mk::c(st, "PSigma", &[1, 1]);
    mk::apps(st, head, [a, family])
}

/// Every type of the test, those it is nested in before it.
fn types(st: &mut Store) -> Vec<Inductive> {
    let v = |st: &mut Store, i| mk::bound(st, i);
    let n = |st: &mut Store| mk::c(st, "Nat", &[]);
    vec![
        inductive(
            st,
            "Opt",
            1,
            &[("none", &|_| vec![]), ("some", &|st| vec![v(st, 0)])],
        ),
        inductive(st, "Bx", 1, &[("mk", &|st| vec![n(st), v(st, 1)])]),
        inductive(
            st,
            "Li",
            1,
            &[
                ("nil", &|_| vec![]),
                ("cons", &|st| {
                    let a = v(st, 1);
                    vec![v(st, 0), at(st, "Li", &[a])]
                }),
            ],
        ),
        // a list through `Bx`
        inductive(
            st,
            "Node",
            0,
            &[("mk", &|st| {
                let node = at(st, "Node", &[]);
                let next = at(st, "Bx", &[node]);
                vec![n(st), at(st, "Opt", &[next])]
            })],
        ),
        // a tree of any type
        inductive(
            st,
            "Rose",
            1,
            &[("mk", &|st| {
                let rose = v(st, 1);
                let rose = at(st, "Rose", &[rose]);
                vec![v(st, 0), at(st, "Li", &[rose])]
            })],
        ),
        // nested in a type that is itself nested in another
        inductive(
            st,
            "Deep",
            0,
            &[
                ("leaf", &|_| vec![]),
                ("kids", &|st| {
                    let deep = at(st, "Deep", &[]);
                    let deep = at(st, "Opt", &[deep]);
                    vec![at(st, "Rose", &[deep])]
                }),
            ],
        ),
        // through a pair, and with two types stored
        inductive(
            st,
            "Trie",
            2,
            &[("mk", &|st| {
                let (k, t) = (v(st, 2), v(st, 1));
                let trie = at(st, "Trie", &[k, t]);
                let edge = pair(st, k, trie);
                vec![v(st, 0), at(st, "Li", &[edge])]
            })],
        ),
        // a use at a type without a size of its own
        inductive(
            st,
            "Bytes",
            0,
            &[("mk", &|st| {
                let n = n(st);
                vec![at(st, "Li", &[n]), at(st, "Trie", &[n, n])]
            })],
        ),
    ]
}

#[test]
fn the_reserved_types_are_the_preludes() {
    let reserved = &proverb_core::chapter13::prelude().reserved;
    assert!(reserved.iter().all(|t| super::super::is_reserved(t)));
    assert_eq!(reserved.len(), 1);
}

#[test]
fn the_kernel_admits_the_size_of_nested_types_and_its_equations() {
    let mut st = Store::default();
    let types = types(&mut st);
    let params: Vec<(String, u32)> = types.iter().map(|i| (i.name.clone(), i.params)).collect();
    let stored = |c: &str| {
        let (_, n) = params.iter().find(|(t, _)| t == c)?;
        Some(vec![true; *n as usize])
    };
    let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &types, vec![]).unwrap();
    for (name, _) in &params {
        let made = definitions(&mut st, name, None, &stored, 0, |st, u| {
            recursor_type(st, &mut env, &format!("{name}.rec"), u)
        });
        for d in made.unwrap() {
            let shown = d.name.clone();
            env.with_store(&mut st, |env| env.admit(d))
                .unwrap_or_else(|why| panic!("{shown}: {why}"));
        }
    }
    // the size of the list 1 -> 2, by computation: one for each `Node`,
    // `Opt` and `Bx` in it
    let c = |x: &str, args: &[Term]| {
        let f = Term::Constant {
            name: x.into(),
            levels: vec![],
        };
        args.iter().fold(f, |f, a| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a.clone()),
        })
    };
    let n = |n: u32| Term::Nat {
        value: n.to_string(),
    };
    let (node, bx) = (c("Node", &[]), c("Bx", &[c("Node", &[])]));
    let two = c("Node.mk", &[n(2), c("Opt.none", std::slice::from_ref(&bx))]);
    let next = c("Bx.mk", &[node, n(7), two]);
    let one = c("Node.mk", &[n(1), c("Opt.some", &[bx, next])]);
    let size = c("Node.measure_by", &[one]);
    env.with_store(&mut st, |env| {
        assert!(env.equal_here(&size, &n(5)).unwrap());
        assert!(!env.equal_here(&size, &n(4)).unwrap());
    });
}
