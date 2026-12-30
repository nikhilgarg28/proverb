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
        group: vec![],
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

/// Admits the sizes of `types` and their equations, where `stores` says
/// which parameters each stores. Gives the equations' types.
fn admit_sizes(
    st: &mut Store,
    env: &mut CheckedLogicEnv,
    types: &[Inductive],
    stores: &dyn Fn(&Inductive) -> Vec<bool>,
) -> Vec<String> {
    let stored = |c: &str| types.iter().find(|i| i.name == c).map(stores);
    let mut names = vec![];
    for i in types {
        if i.group.first().is_some_and(|first| *first != i.name) {
            continue;
        }
        let group = match i.group.is_empty() {
            true => vec![i.name.clone()],
            false => i.group.clone(),
        };
        let group: Vec<Member> = (group.into_iter())
            .map(|name| Member { name, fields: None })
            .collect();
        let made = definitions(st, &group, &stored, i.level_params, |st, u| {
            recursor_type(st, env, &format!("{}.rec", i.name), u)
        });
        for d in made.unwrap() {
            names.push(d.name.clone());
            let shown = d.name.clone();
            env.with_store(st, |env| env.admit(d))
                .unwrap_or_else(|why| panic!("{shown}: {why}"));
        }
    }
    names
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
    let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &types, vec![]).unwrap();
    let every = |i: &Inductive| vec![true; i.params as usize];
    admit_sizes(&mut st, &mut env, &types, &every);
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

/// Types declared together, over what they hold (`types.group.size`): one
/// member takes no size function, because it only names the parameter.
#[test]
fn the_kernel_admits_the_sizes_of_types_declared_together() {
    let mut st = Store::default();
    let st = &mut st;
    let v = |st: &mut Store, i| mk::bound(st, i);
    let group = |mut types: Vec<Inductive>| {
        let names: Vec<String> = types.iter().map(|i| i.name.clone()).collect();
        types.iter_mut().for_each(|i| i.group = names.clone());
        types
    };
    let mut types = types(st);
    types.truncate(3);
    // a type that names its parameter and stores nothing of it
    types.push(inductive(
        st,
        "Tag",
        1,
        &[("mk", &|st| vec![mk::c(st, "Nat", &[])])],
    ));
    // syntax: each of the first two reaches the other through `Bx` and `Li`
    types.extend(group(vec![
        inductive(
            st,
            "Ex",
            1,
            &[
                ("lit", &|st| vec![v(st, 0)]),
                ("block", &|st| {
                    let a = v(st, 0);
                    let s = at(st, "Stm", &[a]);
                    let e = at(st, "Ex", &[a]);
                    let all = at(st, "Li", &[s]);
                    let last = at(st, "Bx", &[e]);
                    let last = shift(st, last, 1);
                    vec![all, last]
                }),
            ],
        ),
        inductive(
            st,
            "Mark",
            1,
            &[("mk", &|st| {
                let a = v(st, 0);
                let e = at(st, "Ex", &[a]);
                vec![at(st, "Tag", &[e])]
            })],
        ),
        inductive(
            st,
            "Stm",
            1,
            &[
                ("skip", &|_| vec![]),
                ("let", &|st| {
                    let a = v(st, 0);
                    let e = at(st, "Ex", &[a]);
                    let m = at(st, "Mark", &[a]);
                    let m = at(st, "Li", &[m]);
                    vec![e, shift(st, m, 1)]
                }),
            ],
        ),
    ]));
    let mut env = CheckedLogicEnv::with_inductives_in(st, &types, vec![]).unwrap();
    let stores = |i: &Inductive| vec![!matches!(&*i.name, "Tag" | "Mark"); i.params as usize];
    let names = admit_sizes(st, &mut env, &types, &stores);
    // what the recursor of the group gives the member that differs
    assert!(names.iter().any(|n| n == "Ex.size#1"), "{names:?}");
    // a block of a `let` and an expression, over numbers that are their own
    // size, by computation
    let n = |st: &mut Store, i| mk::nat(st, i);
    let nat = mk::c(st, "Nat", &[]);
    let [ex, stm, mark] = ["Ex", "Stm", "Mark"].map(|t| at(st, t, &[nat]));
    let lit = |st: &mut Store, i| {
        let i = n(st, i);
        at(st, "Ex.lit", &[nat, i])
    };
    let one = |st: &mut Store, t: Tm, x: Tm| {
        let nil = at(st, "Li.nil", &[t]);
        at(st, "Li.cons", &[t, x, nil])
    };
    let (five, two) = (lit(st, 5), lit(st, 2));
    let nine = n(st, 9);
    let tag = at(st, "Tag.mk", &[ex, nine]);
    let marked = at(st, "Mark.mk", &[nat, tag]);
    let marks = one(st, mark, marked);
    let bound = at(st, "Stm.let", &[nat, five, marks]);
    let all = one(st, stm, bound);
    let three = n(st, 3);
    let last = at(st, "Bx.mk", &[ex, three, two]);
    let block = at(st, "Ex.block", &[nat, all, last]);
    let x = mk::bound(st, 0);
    let same = mk::lam(st, nat, x);
    let size = at(st, "Ex.measure_by", &[nat, same, block]);
    // the `let` is 1 + 6 + (1 + (1 + 1) + 1), the block 1 + 13 + 4
    let mut is = |st: &mut Store, k: u32| {
        let k_term = n(st, k);
        let (claim, proof) = (equal(st, size, k_term), refl(st, k_term));
        let d = definition(st, 0, format!("size_is_{k}"), claim, proof);
        env.with_store(st, |env| env.admit(d))
    };
    assert!(is(st, 17).is_err());
    is(st, 18).unwrap();
}
