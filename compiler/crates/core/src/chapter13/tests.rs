use super::terms;
use super::{Fixture, Program};
use proverb_store::terms::Store;
use std::path::PathBuf;

/// `json` read with its terms interned in `st`.
fn from_json<T: serde::de::DeserializeOwned>(st: &mut Store, json: serde_json::Value) -> T {
    terms::with_store(st, || serde_json::from_value(json)).unwrap()
}

/// `t` written back as JSON, its terms as trees.
fn to_json<T: serde::Serialize>(st: &mut Store, t: &T) -> serde_json::Value {
    terms::with_store(st, || serde_json::to_value(t)).unwrap()
}

/// Independently pin the number of programs exported by the Lean model
/// so that deleting a fixture cannot make the comparisons pass.
const CORPUS_SIZE: usize = 884;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

/// A fixture's JSON, not the prelude and not a fixture's text.
fn is_fixture(path: &std::path::Path) -> bool {
    path.extension().is_some_and(|e| e == "json")
        && path.file_name().is_some_and(|n| n != "prelude.json")
}

fn read(path: &std::path::Path) -> serde_json::Value {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Every program the model exports reads into these types and writes back
/// to the same JSON, so no field of the form is lost or renamed.
#[test]
fn the_exported_corpus_reads_and_writes_back_unchanged() {
    let mut st = super::new_store();
    let prelude_json = read(&corpus().join("prelude.json"));
    let prelude: Program = from_json(&mut st, prelude_json.clone());
    assert_eq!(to_json(&mut st, &prelude), prelude_json);
    assert!(
        prelude
            .trusted
            .iter()
            .any(|(name, _)| name == "Deed::create")
    );
    let mut count = 0;
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .expect("the corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| is_fixture(p))
        .collect();
    paths.sort();
    for path in paths {
        let json = read(&path);
        let mut st = super::new_store();
        let fixture: Fixture = terms::with_store(&mut st, || serde_json::from_value(json.clone()))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert_eq!(to_json(&mut st, &fixture), json, "{}", path.display());
        let kind = if fixture.accept { "accept" } else { "reject" };
        assert!(path.to_string_lossy().ends_with(&format!(".{kind}.json")));
        assert_eq!(
            fixture.accept,
            fixture.error.is_none(),
            "{}",
            path.display()
        );
        let whole = fixture.program.after(&prelude);
        assert!(
            whole.bodies.len() + whole.erased_fns.len() > 0,
            "{}",
            path.display()
        );
        count += 1;
    }

    assert_eq!(count, CORPUS_SIZE);
}

/// The compiler's chapter 13 checker gives every program of the corpus the
/// model's verdict, and rejects with the model's message.
/// The model's search (`Exec.solve`): the newest fact in scope whose type
/// converts to the proposition. Elaboration has its own; this one is the
/// model's, for comparing with it.
struct NewestFact;

impl super::check::Search for NewestFact {
    fn solve(
        &self,
        k: &super::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, super::LogicalTy)],
        a: &super::LogicalTy,
    ) -> Option<super::Tm> {
        let (x, _) = l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, super::LogicalTy::Ty { .. }) && k.conv(st, l, b, a))?;
        Some(terms::mk::var(st, x))
    }
}

#[test]
fn the_checker_agrees_with_the_model_on_every_program() {
    let prelude = super::prelude();
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .expect("the corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| is_fixture(p))
        .collect();
    paths.sort();
    let mut disagreements = vec![];
    for path in &paths {
        let mut st = super::new_store();
        let fixture: Fixture = from_json(&mut st, read(path));
        let whole = fixture.program.after(prelude);
        if let Some(want) = &fixture.fills {
            // A program to fill in: the fill's verdict, and what it resolves to.
            let got = super::check::check_program_with(&mut st, &whole, Some(&NewestFact));
            let same = match &got {
                Ok(fs) => fixture.error.is_none() && fs == want,
                Err(e) => fixture.error.as_ref() == Some(e) && want.is_empty(),
            };
            if !same {
                disagreements.push(format!(
                    "{}: model {:?} {:?}, compiler {:?}",
                    fixture.name, fixture.error, want, got
                ));
            }
            continue;
        }
        let verdict = super::check::check_program(&mut st, &whole);
        if verdict.as_ref().err() != fixture.error.as_ref() {
            disagreements.push(format!(
                "{}: model {:?}, compiler {:?}",
                fixture.name, fixture.error, verdict
            ));
        }
    }
    assert_eq!(paths.len(), CORPUS_SIZE);
    assert!(
        disagreements.is_empty(),
        "{} of {} disagree:\n{}",
        disagreements.len(),
        paths.len(),
        disagreements.join("\n")
    );
}

/// An integer constant covers both 128-bit types and reads back from its
/// decimal form.
#[test]
fn an_integer_covers_u128_and_i128() {
    use super::Integer;
    let max: Integer = u128::MAX.to_string().parse().unwrap();
    assert_eq!(max.to_u128(), Some(u128::MAX));
    assert_eq!(max.to_i128(), None);
    assert!(max.fits(128, false) && !max.fits(128, true));
    let min: Integer = i128::MIN.to_string().parse().unwrap();
    assert_eq!(min.to_i128(), Some(i128::MIN));
    assert!(min.fits(128, true) && !min.fits(128, false));
    assert_eq!(min.bits(128), 1u128 << 127);
    assert_eq!(Integer::from(-1i128).bits(8), 0xff);
    assert!(
        "-170141183460469231731687303715884105729"
            .parse::<Integer>()
            .is_err()
    );
    assert!(
        "340282366920938463463374607431768211456"
            .parse::<Integer>()
            .is_err()
    );
    assert_eq!(Integer::from(0i128), "-0".parse().unwrap());
    let json = serde_json::to_string(&max).unwrap();
    assert_eq!(serde_json::from_str::<Integer>(&json).unwrap(), max);
}

/// The compiler's printer writes every program of the corpus as the model's
/// printer does (`CoreSpec.Print`), which `export chapter13` writes beside
/// each fixture.
#[test]
fn the_printer_agrees_with_the_model_on_every_program() {
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .expect("the corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| is_fixture(p))
        .collect();
    paths.sort();
    let mut differ = Vec::new();
    for path in &paths {
        let mut st = super::new_store();
        let fixture: Fixture = from_json(&mut st, read(path));
        let text = path.with_extension("core");
        let expected =
            std::fs::read_to_string(&text).unwrap_or_else(|e| panic!("{}: {e}", text.display()));
        let printed = super::print::program(&st, &fixture.program);
        if printed != expected {
            let at = printed
                .lines()
                .zip(expected.lines())
                .position(|(a, b)| a != b)
                .unwrap_or(printed.lines().count().min(expected.lines().count()));
            differ.push(format!(
                "{}: line {}\n  compiler: {}\n  model:    {}",
                path.display(),
                at + 1,
                printed.lines().nth(at).unwrap_or(""),
                expected.lines().nth(at).unwrap_or("")
            ));
        }
    }

    assert_eq!(paths.len(), CORPUS_SIZE);
    assert!(
        differ.is_empty(),
        "{} of {} differ:\n{}",
        differ.len(),
        paths.len(),
        differ.join("\n")
    );
}

/// The snapshot a proved unsigned operation gives for its result is well
/// typed: its fit follows from the proof parameter, at every width.
#[test]
fn an_exact_result_snapshot_checks() {
    use super::check::prim_value;
    use super::kernel::Kernel;
    use super::tree::{apps, c, id, int_model, nat_lt, pow2};
    use super::{ArithOp, Intrinsic, LogicalTy, OpMode, Ty};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    for w in [8, 16, 32, 64, 128] {
        let t = Ty::Int {
            width: w,
            signed: false,
            size: false,
        };
        for op in [ArithOp::Add, ArithOp::Mul] {
            let name = if op == ArithOp::Add {
                "Nat.add"
            } else {
                "Nat.mul"
            };
            let exact = apps(
                c(name, &[]),
                [int_model(w, false, "x"), int_model(w, false, "y")],
            );
            let snap = k.snap(&mut st, &t);
            let l = vec![
                ("x".to_string(), snap.clone()),
                ("y".to_string(), snap.clone()),
                (
                    "pf".to_string(),
                    LogicalTy::Ty {
                        r#type: id(&mut st, &nat_lt(exact, pow2(w))),
                    },
                ),
            ];
            let i = Intrinsic::Arith {
                op,
                mode: OpMode::Proved,
            };
            let v = prim_value(&mut st, i, &[("x", &t), ("y", &t)], &t, &["pf"]).expect("a value");
            assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()), "width {w}");
        }
    }
}

/// A wrapping result's snapshot checks with no proof in scope: its value
/// is the mathematical result modulo `2^W`, which fits by `Nat.mod_lt`;
/// an overflowing one's is that value with a `bool`. A shift's is stated
/// with the prelude's `pow2`.
#[test]
fn a_wrapping_result_snapshot_checks() {
    use super::check::prim_value;
    use super::kernel::Kernel;
    use super::{ArithOp, Intrinsic, OpMode, Ty};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    for w in [8, 16, 32, 64, 128] {
        let t = Ty::Int {
            width: w,
            signed: false,
            size: false,
        };
        let snap = k.snap(&mut st, &t);
        let l = vec![
            ("x".to_string(), snap.clone()),
            ("y".to_string(), snap.clone()),
        ];
        let i = Intrinsic::Arith {
            op: ArithOp::Shr,
            mode: OpMode::Wrapping,
        };
        let v = prim_value(&mut st, i, &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
        assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()), "Shr width {w}");
        for op in [ArithOp::Add, ArithOp::Sub, ArithOp::Mul, ArithOp::Shl] {
            let i = Intrinsic::Arith {
                op,
                mode: OpMode::Wrapping,
            };
            let v = prim_value(&mut st, i, &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
            assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()), "{op:?} width {w}");
            let i = Intrinsic::Arith {
                op,
                mode: OpMode::Overflowing,
            };
            let pair = Ty::Tuple {
                elems: vec![t.clone(), Ty::Bool],
            };
            let v = prim_value(&mut st, i, &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
            let pair = k.snap(&mut st, &pair);
            assert_eq!(
                k.check(&mut st, &l, &v, &pair),
                Ok(()),
                "overflowing {op:?} width {w}"
            );
        }
    }
}

#[test]
fn a_definition_the_kernel_does_not_admit_is_named() {
    use crate::proof_kernel::{Definition, Term};
    let mut p = super::prelude().clone();
    let k = |n: &str| Term::Constant {
        name: n.into(),
        levels: vec![],
    };
    // `ok : Prop := Bool.true`, a bool where a proposition is claimed.
    p.definitions.push(Definition {
        name: "ok".into(),
        r#type: Term::Sort { level: 0 },
        value: k("Bool.true"),
        opaque_body: false,
    });
    let e = super::check::check_program(&mut super::new_store(), &p).expect_err("not admitted");
    assert_eq!(e.rule, super::error::Rule::SyntaxDecls);
    assert!(e.detail.contains("`ok`"), "{}", e.detail);
}

/// `cases` on an enum value reduces to the arm of its variant applied to
/// the payload, and on a variable it is a term of the result type.
#[test]
fn enum_cases_reduce_on_a_variant() {
    use super::kernel::Kernel;
    use super::{ShapeTree as Shape, TmTree as Tm};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    let con = |n: &str, ls: &[u32]| Tm::Const {
        name: n.into(),
        levels: ls.to_vec(),
    };
    let app = |f: Tm, a: Tm| Tm::App {
        f: Box::new(f),
        a: Box::new(a),
    };
    let nat = con("Nat", &[]);
    let num = |n: &str| Tm::Nat { n: n.into() };
    let shape = Shape::Enum {
        name: "Opt".into(),
        variants: vec![
            (
                "None".into(),
                Shape::Record {
                    name: "Opt::None".into(),
                    fields: vec![],
                },
            ),
            (
                "Some".into(),
                Shape::Record {
                    name: "Opt::Some".into(),
                    fields: vec![(
                        "0".into(),
                        Shape::Scalar {
                            r#type: Box::new(nat.clone()),
                        },
                    )],
                },
            ),
        ],
    };
    let cases = |t: Tm| Tm::Cases {
        s: shape.clone(),
        t: Box::new(t),
        r: Box::new(nat.clone()),
        arms: vec![
            num("0"),
            Tm::Lam {
                domain: Box::new(nat.clone()),
                body: Box::new(app(app(con("Nat.add", &[]), Tm::Bound { i: 0 }), num("1"))),
            },
        ],
    };
    let variant = |v: &str, values: Vec<Tm>| Tm::Variant {
        s: shape.clone(),
        v: v.into(),
        values,
    };
    let eq = |a: Tm, b: Tm| app(app(app(con("Eq", &[1]), nat.clone()), a), b);
    let refl = |a: Tm| app(app(con("Eq.refl", &[1]), nat.clone()), a);
    let some = cases(variant("Some", vec![num("5")]));
    assert_eq!(
        check(&k, &mut st, &[], &refl(num("6")), &eq(some, num("6"))),
        Ok(())
    );
    let none = cases(variant("None", vec![]));
    assert_eq!(
        check(&k, &mut st, &[], &refl(num("0")), &eq(none, num("0"))),
        Ok(())
    );
    let wrong = cases(variant("Some", vec![num("5")]));
    assert!(check(&k, &mut st, &[], &refl(num("5")), &eq(wrong, num("5"))).is_err());
    let l = vec![("o".to_string(), snap(&mut st, &shape))];
    let on_var = cases(Tm::Var { x: "o".into() });
    assert_eq!(check(&k, &mut st, &l, &on_var, &nat), Ok(()));
}

/// `model t : r` of a struct or enum value reduces to the constructor of
/// `r` for its variant applied to the fields' models, nested ones too.
#[test]
fn models_of_struct_and_enum_values_reduce() {
    use super::kernel::Kernel;
    use super::{ShapeTree as Shape, TmTree as Tm};
    use crate::proof_kernel::{Ctor, Inductive, Term};
    let kc = |n: &str| Term::Constant {
        name: n.into(),
        levels: vec![],
    };
    let pi = |d: Term, b: Term| Term::Pi {
        domain: Box::new(d),
        body: Box::new(b),
    };
    let kapp = |f: Term, a: Term| Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    };
    let s1 = || Term::Sort { level: 1 };
    let mut p = super::prelude().clone();
    // `Opt.model T` with `None` and `Some(T)`; `Pair.model` with `mk(Nat, Opt.model Nat)`.
    let opt_t = |t: Term| kapp(kc("Opt.model"), t);
    p.inductives.push(Inductive {
        name: "Opt.model".into(),
        params: 1,
        r#type: pi(s1(), s1()),
        ctors: vec![
            Ctor {
                name: "Opt.model.None".into(),
                r#type: pi(s1(), opt_t(Term::Bound { index: 0 })),
            },
            Ctor {
                name: "Opt.model.Some".into(),
                r#type: pi(
                    s1(),
                    pi(Term::Bound { index: 0 }, opt_t(Term::Bound { index: 1 })),
                ),
            },
        ],
    });
    p.inductives.push(Inductive {
        name: "Pair.model".into(),
        params: 0,
        r#type: s1(),
        ctors: vec![Ctor {
            name: "Pair.model.mk".into(),
            r#type: pi(kc("Nat"), pi(opt_t(kc("Nat")), kc("Pair.model"))),
        }],
    });
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, &p);
    let con = |n: &str, ls: &[u32]| Tm::Const {
        name: n.into(),
        levels: ls.to_vec(),
    };
    let app = |f: Tm, a: Tm| Tm::App {
        f: Box::new(f),
        a: Box::new(a),
    };
    let nat = con("Nat", &[]);
    let num = |n: &str| Tm::Nat { n: n.into() };
    let scalar = || Shape::Scalar {
        r#type: Box::new(nat.clone()),
    };
    let record = |name: &str, fields: Vec<(&str, Shape)>| Shape::Record {
        name: name.into(),
        fields: fields
            .into_iter()
            .map(|(f, s)| (f.to_string(), s))
            .collect(),
    };
    let opt = Shape::Enum {
        name: "Opt".into(),
        variants: vec![
            ("None".into(), record("Opt::None", vec![])),
            ("Some".into(), record("Opt::Some", vec![("0", scalar())])),
        ],
    };
    let pair = record("Pair", vec![("a", scalar()), ("b", opt.clone())]);
    let opt_nat = app(con("Opt.model", &[]), nat.clone());
    let model = |t: Tm, r: Tm| Tm::Model {
        t: Box::new(t),
        r: Box::new(r),
    };
    let eq = |ty: Tm, a: Tm, b: Tm| app(app(app(con("Eq", &[1]), ty), a), b);
    let refl = |ty: Tm, a: Tm| app(app(con("Eq.refl", &[1]), ty), a);
    let some = |v: Tm| app(app(con("Opt.model.Some", &[]), nat.clone()), v);
    let some5 = Tm::Variant {
        s: opt.clone(),
        v: "Some".into(),
        values: vec![num("5")],
    };
    // model Some(5) === Opt.model.Some Nat 5
    let lhs = model(some5.clone(), opt_nat.clone());
    assert_eq!(
        check(
            &k,
            &mut st,
            &[],
            &refl(opt_nat.clone(), some(num("5"))),
            &eq(opt_nat.clone(), lhs, some(num("5")))
        ),
        Ok(())
    );
    // model Pair{a: 1, b: Some(5)} === Pair.model.mk 1 (Opt.model.Some Nat 5)
    let pair_nat = con("Pair.model", &[]);
    let v = Tm::Record {
        s: pair.clone(),
        values: vec![num("1"), some5],
    };
    let want = app(app(con("Pair.model.mk", &[]), num("1")), some(num("5")));
    assert_eq!(
        check(
            &k,
            &mut st,
            &[],
            &refl(pair_nat.clone(), want.clone()),
            &eq(
                pair_nat.clone(),
                model(v.clone(), pair_nat.clone()),
                want.clone()
            )
        ),
        Ok(())
    );
    // The shape after substituting Pair for the scalar T in Opt<T>.
    let mut applied = opt;
    let Shape::Enum { variants, .. } = &mut applied else {
        unreachable!()
    };
    variants[1].1 = record(
        "Opt::Some",
        vec![(
            "0",
            Shape::Scalar {
                r#type: Box::new(Tm::ShapeTy { s: pair.clone() }),
            },
        )],
    );
    let wrapped = Tm::Variant {
        s: applied,
        v: "Some".into(),
        values: vec![v],
    };
    let opt_pair = app(con("Opt.model", &[]), pair_nat.clone());
    let want_pair = app(app(con("Opt.model.Some", &[]), pair_nat.clone()), want);
    assert_eq!(
        check(
            &k,
            &mut st,
            &[],
            &refl(opt_pair.clone(), want_pair.clone()),
            &eq(
                opt_pair.clone(),
                model(wrapped.clone(), opt_pair),
                want_pair
            )
        ),
        Ok(())
    );
    assert!(check(&k, &mut st, &[], &model(wrapped, opt_nat.clone()), &opt_nat).is_err());
    // On a variable, a term of the model type; at the wrong type, refused.
    let l = vec![("o".to_string(), snap(&mut st, &pair))];
    let on_var = model(Tm::Var { x: "o".into() }, pair_nat.clone());
    assert_eq!(check(&k, &mut st, &l, &on_var, &pair_nat), Ok(()));
    // Under a binder whose domain is the snapshot type.
    let shape_ty = Tm::ShapeTy { s: pair.clone() };
    let under = Tm::Lam {
        domain: Box::new(shape_ty.clone()),
        body: Box::new(model(Tm::Bound { i: 0 }, pair_nat.clone())),
    };
    let fun_ty = Tm::Pi {
        domain: Box::new(shape_ty),
        body: Box::new(pair_nat.clone()),
    };
    assert_eq!(check(&k, &mut st, &[], &under, &fun_ty), Ok(()));
    let wrong = model(Tm::Var { x: "o".into() }, opt_nat.clone());
    assert!(check(&k, &mut st, &l, &wrong, &opt_nat).is_err());
}

/// `L |- t : a`, the two trees interned first.
fn check(
    k: &super::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, super::LogicalTy)],
    t: &super::TmTree,
    a: &super::TmTree,
) -> Result<(), String> {
    let t = terms::intern(st, t).unwrap();
    let a = super::LogicalTy::Ty {
        r#type: terms::intern(st, a).unwrap(),
    };
    k.check(st, l, &t, &a)
}

/// The snapshot type of a shape tree, interned.
fn snap(st: &mut Store, s: &super::ShapeTree) -> super::LogicalTy {
    super::LogicalTy::Snap {
        s: terms::intern_shape(st, s).unwrap(),
    }
}

#[test]
fn a_stored_permission_uses_the_key_under_the_same_binder() {
    use super::tree::{bool_ty, bound, eq, family_shape, lam, proof_shape, var};
    use super::{ShapeTree as Shape, TmTree as Tm, kernel::Kernel};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    let flag = Shape::Scalar {
        r#type: Box::new(bool_ty()),
    };
    let mut owner = vec![("key".into(), flag.clone())];
    let mut data = vec![("saved".into(), flag)];
    let proof = proof_shape(&data, &eq(bool_ty(), var("saved"), var("key"))).unwrap();
    data.push(("same".into(), proof));
    let family = family_shape(
        &owner,
        Shape::Record {
            name: "Receipt".into(),
            fields: data,
        },
    );
    owner.push(("receipt".into(), family));
    let s = Shape::Record {
        name: "Owner".into(),
        fields: owner,
    };
    let field = |t, f: &str| Tm::Field {
        t: Box::new(t),
        f: f.into(),
    };
    let evidence = |x| field(field(x, "receipt"), "same");
    let goal = |x, y| {
        eq(
            bool_ty(),
            field(field(x, "receipt"), "saved"),
            field(y, "key"),
        )
    };
    let locals = vec![
        ("key".into(), snap(&mut st, &s)),
        ("t".into(), snap(&mut st, &s)),
    ];
    let p = evidence(var("t"));
    assert_eq!(
        check(&k, &mut st, &locals, &p, &goal(var("t"), var("t"))),
        Ok(())
    );
    assert!(check(&k, &mut st, &locals, &p, &goal(var("t"), var("key"))).is_err());
    let ty = Tm::ShapeTy { s };
    let pi = Tm::Pi {
        domain: Box::new(ty.clone()),
        body: Box::new(goal(bound(0), bound(0))),
    };
    assert_eq!(
        check(&k, &mut st, &[], &lam(ty, evidence(bound(0))), &pi),
        Ok(())
    );
}

#[test]
fn dependent_proof_belongs_to_the_selected_snapshot() {
    use super::tree::{apps, bool_ty, bound, c, eq, lam, proof_shape, var};
    use super::{ShapeTree as Shape, TmTree as Tm, kernel::Kernel};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    let scalar = || Shape::Scalar {
        r#type: Box::new(bool_ty()),
    };
    let mut fields = vec![("a".into(), scalar()), ("b".into(), scalar())];
    let proof = proof_shape(&fields, &eq(bool_ty(), var("a"), var("b"))).unwrap();
    fields.push(("same".into(), proof));
    fields.push(("c".into(), scalar()));
    let s = Shape::Record {
        name: "Same".into(),
        fields,
    };
    let field = |t: Tm, f: &str| Tm::Field {
        t: Box::new(t),
        f: f.into(),
    };
    let l = vec![
        ("a".into(), snap(&mut st, &scalar())),
        ("t".into(), snap(&mut st, &s)),
    ];
    let goal = |t: Tm, f: &str| eq(bool_ty(), field(t.clone(), "a"), field(t, f));
    let pf = field(var("t"), "same");
    assert_eq!(check(&k, &mut st, &l, &pf, &goal(var("t"), "b")), Ok(()));
    assert!(check(&k, &mut st, &l, &pf, &goal(var("t"), "c")).is_err());
    let ty = Tm::ShapeTy { s: s.clone() };
    let f = lam(ty.clone(), field(bound(0), "same"));
    let pi = Tm::Pi {
        domain: Box::new(ty.clone()),
        body: Box::new(goal(bound(0), "b")),
    };
    assert_eq!(check(&k, &mut st, &[], &f, &pi), Ok(()));
    let yes = c("Bool.true", &[]);
    let no = c("Bool.false", &[]);
    let value = Tm::Record {
        s,
        values: vec![
            yes.clone(),
            yes.clone(),
            apps(c("Eq.refl", &[1]), [bool_ty(), yes]),
            no.clone(),
        ],
    };
    assert_eq!(check(&k, &mut st, &[], &value, &ty), Ok(()));
    let stale = Tm::SetField {
        t: Box::new(value),
        f: "b".into(),
        v: Box::new(no),
    };
    assert!(check(&k, &mut st, &[], &stale, &ty).is_err());
}

#[test]
fn lengths_have_a_kind_and_use_the_targets_usize_range() {
    use super::{Len, Ty, TyParam, kernel::Kernel};
    let mut st = super::new_store();
    let program = Program {
        pointer_width: Some(32),
        ..Program::default()
    };
    let mut k = Kernel::new(&mut st, &program);
    k.scope = ["T", "N"]
        .into_iter()
        .map(|name| TyParam {
            name: name.into(),
            length_param: name == "N",
            bounds: vec![],
            maybe_linear: false,
            copy: false,
        })
        .collect();
    let array = |len| Ty::Array {
        elem: Box::new(Ty::Bool),
        len,
    };
    let param = |name: &str| Len::Param { name: name.into() };
    assert!(k.valid_layout(&array(Len::Lit { n: 0 })));
    assert!(k.valid_layout(&array(Len::Lit { n: u32::MAX.into() })));
    assert!(!k.valid_layout(&array(Len::Lit { n: 1 << 32 })));
    assert!(k.valid_layout(&array(param("N"))));
    assert!(!k.valid_layout(&array(param("Unknown"))));
    assert!(!k.valid_layout(&array(param("T"))));
    assert!(!k.valid_layout(&Ty::Param { name: "N".into() }));
    assert!(!k.valid_layout(&Ty::Tuple {
        elems: vec![Ty::Bool, Ty::ConstLen { len: param("N") }]
    }));

    // A caller's M must not be captured by an unrelated M in the callee.
    let args = [
        ("N".into(), Ty::ConstLen { len: param("M") }),
        (
            "M".into(),
            Ty::ConstLen {
                len: Len::Lit { n: 2 },
            },
        ),
    ];
    let ty = array(param("N"));
    assert_eq!(ty.subst_types(&args), array(param("M")));
    assert_eq!(ty.subst(&mut st, &args, &[]), array(param("M")));

    use super::kernel::{match_ty, unify_ty};
    let two = array(Len::Lit { n: 2 });
    let three = array(Len::Lit { n: 3 });
    let mut subst = vec![];
    match_ty(&["N"], &mut subst, &ty, &two).unwrap();
    assert_eq!(ty.subst_types(&subst), two);
    assert!(match_ty(&["N"], &mut subst, &ty, &three).is_none());
    let vars = ["N".to_string()];
    subst.clear();
    unify_ty(&vars, &mut subst, &two, &ty).unwrap();
    assert_eq!(ty.subst_types(&subst), two);
    assert!(unify_ty(&vars, &mut subst, &three, &ty).is_none());
    assert!(
        unify_ty(
            &vars,
            &mut vec![],
            &Ty::Param { name: "N".into() },
            &Ty::ConstLen {
                len: Len::Lit { n: 2 }
            }
        )
        .is_none()
    );
}

#[test]
fn permission_indices_keep_nested_payload_identity() {
    use super::{
        Len, LogicalTy, Ty,
        kernel::{Kernel, permission_identity},
    };
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    let payload = |seed: u32| {
        let word = Ty::Int {
            width: 64,
            signed: seed & 1 != 0,
            size: seed & 2 != 0,
        };
        let inner = Ty::Named {
            name: if seed & 4 != 0 {
                "left::Item"
            } else {
                "right::Item"
            }
            .into(),
            args: vec![word],
            indices: vec![],
        };
        let elem = if seed & 8 == 0 {
            inner
        } else {
            Ty::Tuple { elems: vec![inner] }
        };
        Ty::Array {
            elem: Box::new(elem),
            len: Len::Lit {
                n: (seed >> 4).into(),
            },
        }
    };
    let mut seed = 17_u32;
    for _ in 0..32 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let index = |st: &mut Store, n| LogicalTy::Perm {
            name: "Storage".into(),
            indices: vec![permission_identity(st, &payload(n)).unwrap()],
        };
        let cell = index(&mut st, seed);
        for bit in [0, 1, 2, 4, 8, 16] {
            let other = index(&mut st, seed ^ bit);
            assert_eq!(
                k.conv(&mut st, &[], &cell, &other),
                bit == 0,
                "seed {seed} bit {bit}"
            );
        }
    }
}
