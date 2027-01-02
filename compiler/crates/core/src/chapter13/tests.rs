use super::terms;
use super::{Fixture, Program};
use proverb_store::terms::Store;
use std::path::PathBuf;
use std::sync::Arc;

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
const CORPUS_SIZE: usize = 2213;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

#[test]
fn made_static_addresses_include_projected_places() {
    use super::{Datum, Operand, Place};
    let pointer = |p| Datum::Pointer {
        o: Box::new(Operand::StaticAddr { p }),
    };
    let data = Datum::Run {
        f: "make".into(),
        x: Box::new(Datum::Fields {
            xs: vec![
                pointer(Place::Stat { x: "A".into() }),
                pointer(Place::Field {
                    p: Box::new(Place::Stat { x: "TABLE".into() }),
                    f: "x".into(),
                }),
            ],
        }),
    };
    assert_eq!(data.addresses(), ["A", "TABLE"]);
}

/// Pin both sides of the trusted boundary independently of the exporter.
#[test]
fn made_statics() {
    use super::error::Rule::{CheckRun, CheckStatic, CheckStaticMade};
    for (case, expected) in [
        ("cell-with-checked-contents", None),
        ("cell-without-bytes", None),
        ("the-abort-loan", None),
        ("callback-reading-its-own-static", None),
        ("callback-with-no-body", None),
        ("thread-local-number", None),
        ("safe-helper", None),
        ("a-parameter", Some(CheckRun)),
        ("a-missing-initializer", Some(CheckRun)),
        ("an-open-type", Some(CheckRun)),
        ("shared-access", Some(CheckRun)),
        ("shared-access-through-a-helper", Some(CheckRun)),
        ("data-that-omits-a-number", Some(CheckStaticMade)),
        ("forged-nested-run", Some(CheckStaticMade)),
        ("a-globals-loan", Some(CheckRun)),
        ("a-false-entry", Some(CheckRun)),
        ("reads-its-own-proof", Some(CheckRun)),
        ("an-erased-helper-reads-the-proof", Some(CheckRun)),
        ("bodyless-bound-names-shared-access", Some(CheckRun)),
        ("shared-access-through-a-parameter-bound", Some(CheckRun)),
        ("a-function-pointer-call", Some(CheckRun)),
        ("a-trait-value-call", Some(CheckRun)),
        ("an-erased-member-reads-the-proof", Some(CheckRun)),
        ("a-machine-query", Some(CheckRun)),
        ("a-c-call", Some(CheckRun)),
        ("an-open-type-marked-closed", Some(CheckRun)),
        ("a-different-result-type", Some(CheckStaticMade)),
        ("unwritten-number", Some(CheckStaticMade)),
        ("out-of-range-content", Some(CheckStaticMade)),
        ("data-that-omits-a-cell", Some(CheckStaticMade)),
        ("callback-of-another-type", Some(CheckStaticMade)),
        ("a-non-send-value", Some(CheckStatic)),
        ("handle-into-a-thread-local", Some(CheckStatic)),
    ] {
        let kind = if expected.is_none() {
            "check"
        } else {
            "reject"
        };
        let mut st = super::new_store();
        let fixture: Fixture = from_json(
            &mut st,
            read(&corpus().join(format!("made-statics-{case}.{kind}.json"))),
        );
        let p = fixture.program.complete_after(&mut st, super::prelude());
        let got = super::check::check_program(&mut st, &p);
        assert_eq!(got.err().map(|e| e.rule), expected, "{case}");
    }
}

/// The initializer is unchanged. Only a helper body begins using shared
/// storage. A live checker must reject it and recover on the next edit.
#[test]
fn made_static_helper_edit() {
    helper_edit(
        "statics",
        "safe-helper.check",
        "shared-access-through-a-helper.reject",
        "probe",
    );
}

/// A helper starts calling the function which uses its result in an array.
#[test]
fn made_array_helper_edit() {
    helper_edit(
        "arrays",
        "through-a-helper.check",
        "helper-calls-the-enclosing-function.reject",
        "helper",
    );
}

fn helper_edit(group: &str, safe: &str, bad: &str, name: &str) {
    let mut st = super::new_store();
    let mut load = |case: &str| -> Fixture {
        from_json(
            &mut st,
            read(&corpus().join(format!("made-{group}-{case}.json"))),
        )
    };
    let safe = load(safe);
    let bad = load(bad);
    let mut p = safe.program.complete_after(&mut st, super::prelude());
    let mut session = super::check::Session::default();
    session.check(&mut st, &p, 1).unwrap();
    let i = p.bodies.position(name).unwrap();
    let original = p.bodies.read(i).into_owned();
    let changed = bad.program.bodies.find(name).unwrap().read().into_owned();
    p.bodies.replace(i, &changed);
    let fresh = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(fresh.rule, super::error::Rule::CheckRun);
    assert_eq!(session.check(&mut st, &p, 1).unwrap_err(), fresh);
    p.bodies.replace(i, &original);
    session.check(&mut st, &p, 1).unwrap();
    super::check::check_program(&mut st, &p).unwrap();
}

#[test]
fn made_arrays() {
    use super::error::Rule::{CheckArrayMade, CheckJoin, CheckRun};
    for (case, expected) in [
        ("three-numbers", None),
        ("zero-elements", None),
        ("variable-count", None),
        ("noncopy-cells", None),
        ("noncopy-literal", None),
        ("known-element", None),
        ("generic-literal", None),
        ("false-model-at-zero", Some(CheckArrayMade)),
        ("concrete-type", None),
        ("concrete-logical-argument", None),
        ("through-a-helper", None),
        ("through-a-second-block", None),
        ("missing-literal", Some(CheckArrayMade)),
        ("false-model", Some(CheckArrayMade)),
        ("no-model", Some(CheckArrayMade)),
        ("data-proves-nothing", Some(CheckJoin)),
        ("bad-data-at-zero", Some(CheckArrayMade)),
        ("unknown-maker", Some(CheckRun)),
        ("a-proof-from-its-own-result", Some(CheckRun)),
        ("direct-cycle", Some(CheckRun)),
        ("two-blocks-form-a-cycle", Some(CheckRun)),
        ("helper-calls-the-enclosing-function", Some(CheckRun)),
        ("open-parameter", Some(CheckRun)),
        ("closed-parameter", Some(CheckRun)),
        ("hidden-parameter", Some(CheckRun)),
        ("variable-length-in-argument", Some(CheckRun)),
        ("open-logical-argument", Some(CheckRun)),
        ("erased-body", Some(CheckRun)),
        ("run-in-a-constant", Some(CheckArrayMade)),
    ] {
        let kind = if expected.is_none() {
            "check"
        } else {
            "reject"
        };
        let mut st = super::new_store();
        let fixture: Fixture = from_json(
            &mut st,
            read(&corpus().join(format!("made-arrays-{case}.{kind}.json"))),
        );
        let p = fixture.program.complete_after(&mut st, super::prelude());
        let got = super::check::check_program(&mut st, &p);
        assert_eq!(got.err().map(|e| e.rule), expected, "{case}");
    }
}

#[test]
fn structural_class_depth() {
    use super::{Len, Ty, TyParam, kernel::Kernel};
    let mut st = super::new_store();
    let param: TyParam = from_json(
        &mut st,
        serde_json::json!({
            "name": "T", "bounds": [], "maybeLinear": true
        }),
    );
    let program = Program::default();
    let kernel = Kernel::new(&mut st, &program).scoped(vec![param]);
    for (innermost, expected) in [(Ty::Bool, true), (Ty::Param { name: "T".into() }, false)] {
        let nested = (0..100).fold(innermost, |inner, _| Ty::Tuple {
            elems: vec![
                Ty::Bool,
                Ty::Array {
                    elem: Box::new(inner),
                    len: Len::Lit { n: 1 },
                },
            ]
            .into(),
            proofs: vec![].into(),
        });
        assert_eq!(kernel.copy(&mut st, &nested), expected);
        assert_eq!(kernel.plain(&mut st, &nested), expected);
        assert_eq!(kernel.discard(&mut st, 64, &nested), expected);
    }
}

/// A fixture's JSON, not the prelude and not a fixture's text.
/// Three routes to the same supertrait must leave the first path to its
/// ancestors available for a dictionary projection.
#[test]
fn inherited_bounds_follow_the_first_complete_path() {
    use super::{Bound, Ty, kernel::Impls};
    let mut store = super::new_store();
    let mut program = Program::default();
    for (name, supers) in [
        ("Root", vec!["Left", "Middle", "Right"]),
        ("Left", vec!["Shared"]),
        ("Middle", vec!["Shared"]),
        ("Right", vec!["Shared"]),
        ("Shared", vec!["Parent"]),
        ("Parent", vec!["Base"]),
        ("Base", vec![]),
    ] {
        program.traits.push(from_json(&mut store, serde_json::json!({
            "name": name, "supers": supers,
            "interface": {"lam": {"domain": {"sort": {"u": 1}}, "body": {"const": {"name": "Bool", "levels": []}}}}
        })));
    }
    let impls = Impls::new(&program, &[]);
    let receiver = Ty::Param { name: "T".into() };
    let bound = Bound::new("Root");
    let closure = impls.closure_at(&mut store, &receiver, &bound);
    let names: Vec<_> = closure.iter().map(|b| b.r#trait.as_str()).collect();
    assert_eq!(
        names,
        [
            "Root", "Left", "Middle", "Right", "Shared", "Parent", "Base"
        ]
    );
    let path = |name: &str, store: &mut Store| {
        impls.path_to(
            store,
            &receiver,
            std::slice::from_ref(&bound),
            &mut |_, b| b.r#trait == name,
        )
    };
    assert_eq!(path("Base", &mut store), Some((0, vec![0, 0, 0, 0])));
    assert_eq!(path("Missing", &mut store), None);
}

fn is_fixture(path: &std::path::Path) -> bool {
    path.extension().is_some_and(|e| e == "json")
        && path.file_name().is_some_and(|n| n != "prelude.json")
}

fn read(path: &std::path::Path) -> serde_json::Value {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    terms::from_json(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Every program the model exports reads into these types and writes back
/// to the same JSON, so no field of the form is lost or renamed.
#[test]
fn the_exported_corpus_reads_and_writes_back_unchanged() {
    let mut st = super::new_store();
    let prelude_json = read(&corpus().join("prelude.json"));
    let prelude: Program = from_json(&mut st, prelude_json.clone());
    assert_eq!(to_json(&mut st, &prelude), prelude_json);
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
        // `check` is for the accepted programs that erasure cannot lower yet
        let kinds: &[&str] = match fixture.accept {
            true => &[".accept.json", ".check.json"],
            false => &[".reject.json"],
        };
        let name = path.to_string_lossy();
        assert!(kinds.iter().any(|kind| name.ends_with(kind)), "{name}");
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

/// Whether the compiler's error is the model's. Where the model's detail is
/// only that Lean's kernel rejected a declaration, the compiler's kernel
/// says why in its own words; the declaration and the rule are the same.
fn same_error(
    model: Option<&super::error::CoreError>,
    compiler: Option<&super::error::CoreError>,
) -> bool {
    const LEAN_REJECTS: &str = "Lean kernel rejected the declaration, term, or type";
    match (model, compiler) {
        (Some(m), Some(c)) if m.detail.ends_with(LEAN_REJECTS) => {
            (&m.decl, m.rule, &m.path) == (&c.decl, c.rule, &c.path)
        }
        _ => model == compiler,
    }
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
        context: super::check::SearchContext<'_, '_>,
        st: &mut Store,
        l: &[(String, super::LogicalTy)],
        a: &super::LogicalTy,
    ) -> Option<super::Tm> {
        let (x, _) = l.iter().rev().find(|(_, b)| {
            matches!(b, super::LogicalTy::Ty { .. }) && context.kernel.conv(st, l, b, a)
        })?;
        Some(terms::mk::var(st, x))
    }
}

#[test]
fn indexed_argument_bound_uses_the_actual_index_even_under_shadowing() {
    use super::error::Rule::CheckEvidence;
    for (case, expected) in [
        ("c.accept", None),
        ("d.reject", Some(CheckEvidence)),
        ("by.reject", Some(CheckEvidence)),
    ] {
        let path = corpus().join(format!(
            "trait-members-indexed-argument-bound-at-{case}.json"
        ));
        let mut st = super::new_store();
        let fixture: Fixture = from_json(&mut st, read(&path));
        let program = fixture.program.complete_after(&mut st, super::prelude());
        let result = super::check::check_program(&mut st, &program);
        assert_eq!(result.as_ref().err(), fixture.error.as_ref(), "{case}");
        assert_eq!(result.err().map(|e| e.rule), expected, "{case}");
    }
}

#[test]
fn partial_join_types() {
    use super::error::Rule::{CheckBind, CheckJoin};
    for (case, expected) in [
        ("break-claim.reject", Some(CheckJoin)),
        ("break-claim-reversed.reject", Some(CheckJoin)),
        ("break-single.reject", Some(CheckJoin)),
        ("claim-branch-fact.reject", Some(CheckJoin)),
        ("claim-branch-fact-reversed.reject", Some(CheckJoin)),
        ("fresh-sibling.accept", None),
        ("refill-permission.accept", None),
        ("stale-proof-w.accept", None),
        ("same-moved-sibling-x.accept", None),
        ("different-moved-siblings-y.accept", None),
        ("ignore-logical-data.accept", None),
        ("read-logical-data.reject", Some(CheckBind)),
    ] {
        let path = corpus().join(format!("joins-partial-type-{case}.json"));
        let mut st = super::new_store();
        let fixture: Fixture = from_json(&mut st, read(&path));
        let program = fixture.program.complete_after(&mut st, super::prelude());
        let result = super::check::check_program(&mut st, &program);
        assert_eq!(result.as_ref().err(), fixture.error.as_ref(), "{case}");
        assert_eq!(result.err().map(|e| e.rule), expected, "{case}");
    }
}

#[test]
fn the_checker_agrees_with_the_model_on_every_program() {
    check_corpus(false);
}

#[test]
fn parallel_checking_preserves_the_models_verdicts_messages_and_fills() {
    check_corpus(true);
}

fn check_corpus(parallel: bool) {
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
        let whole = fixture.program.complete_after(&mut st, prelude);
        if let Some(want) = &fixture.fills {
            // A program to fill in: the fill's verdict, and what it resolves to.
            let got = if parallel {
                super::check::check_parallel(&mut st, &whole, Some(&NewestFact), None, 2)
            } else {
                super::check::check_program_with(&mut st, &whole, Some(&NewestFact))
            };
            if parallel {
                let mut direct = whole.clone();
                let status =
                    super::check::check_and_fill(&mut st, &mut direct, &NewestFact, None, 2);
                assert_eq!(
                    status.as_ref().err(),
                    got.as_ref().err(),
                    "{}",
                    fixture.name
                );
                let expected = match &got {
                    Ok(fs) => whole.clone().filled(&mut st, fs),
                    Err(_) => whole.clone(),
                };
                assert_eq!(direct, expected, "{}", fixture.name);
                if status.is_ok() {
                    // A successful search must produce independently checkable
                    // Core, even for current-value and index substitutions.
                    super::check::check_program(&mut st, &direct)
                        .unwrap_or_else(|e| panic!("{}: {e}", fixture.name));
                }
                let mut session = super::check::FillingSession::new(NewestFact, None);
                for threads in [2, 1] {
                    let mut live = whole.clone();
                    let outcome = session.check_and_fill(&mut st, &mut live, threads);
                    assert_eq!(
                        outcome.as_ref().err(),
                        got.as_ref().err(),
                        "{}",
                        fixture.name
                    );
                    if let Ok(reused) = outcome {
                        assert_eq!(reused > 0, threads == 1, "{}", fixture.name);
                        assert_eq!(
                            session.changes().is_some_and(|c| c.declarations_reused),
                            threads == 1,
                            "{}",
                            fixture.name
                        );
                    }
                    assert_eq!(live, expected, "{}", fixture.name);
                }
            }
            let same = match &got {
                Ok(fs) => fixture.error.is_none() && fs == want,
                Err(e) => same_error(fixture.error.as_ref(), Some(e)) && want.is_empty(),
            };
            if !same {
                disagreements.push(format!(
                    "{}: model {:?} {:?}, compiler {:?}",
                    fixture.name, fixture.error, want, got
                ));
            }
            continue;
        }
        let verdict = if parallel {
            super::check::check_parallel(&mut st, &whole, None, None, 2).map(|_| ())
        } else {
            super::check::check_program(&mut st, &whole)
        };
        if parallel && verdict.is_ok() {
            // Replay all accepted ordinary cases as well as the hole
            // fixtures above. Vary the worker count on the warm pass.
            let mut session = super::check::Session::default();
            assert_eq!(session.check(&mut st, &whole, 2), Ok(0), "{}", fixture.name);
            let warm = session.check(&mut st, &whole, 1);
            assert_eq!(
                warm,
                Ok(whole.bodies.len() + whole.erased_fns.len()),
                "{}",
                fixture.name
            );
            assert!(
                session.changes().unwrap().declarations_reused,
                "{}",
                fixture.name
            );
        }
        // The instances of an accepted program are followed after this check;
        // `generics::instances` compares those verdicts.
        let model = fixture.error.as_ref();
        let model = model.filter(|e| !crate::generics::instances::RULES.contains(&e.rule));
        if !same_error(model, verdict.as_ref().err()) {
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

/// Float bits preserve the bounded word itself. A signed, size-dependent
/// or differently sized operand cannot obtain that equality.
#[test]
fn float_bits_preserve_only_the_matching_word() {
    use super::check::prim_value;
    use super::kernel::Kernel;
    use super::{Intrinsic, Ty};
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    for width in [32, 64] {
        let f = Ty::Float { width };
        let bits = Ty::Int {
            width,
            signed: false,
            size: false,
        };
        for (src, dst) in [(&bits, &f), (&f, &bits)] {
            let l = [("x".to_string(), k.snap(&mut st, src))];
            let snap = k.snap(&mut st, dst);
            let v =
                prim_value(&mut st, Intrinsic::FloatBits, &[], &[("x", src)], dst, &[]).unwrap();
            assert_eq!(v, super::tree::id(&mut st, &super::tree::var("x")));
            assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()));
        }
        for wrong in [
            Ty::Int {
                width,
                signed: true,
                size: false,
            },
            Ty::Int {
                width,
                signed: false,
                size: true,
            },
            Ty::Int {
                width: 96 - width,
                signed: false,
                size: false,
            },
        ] {
            for (src, dst) in [(&wrong, &f), (&f, &wrong)] {
                assert!(
                    prim_value(&mut st, Intrinsic::FloatBits, &[], &[("x", src)], dst, &[])
                        .is_none()
                );
            }
        }
    }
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
            let v =
                prim_value(&mut st, i, &[], &[("x", &t), ("y", &t)], &t, &["pf"]).expect("a value");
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
        let v = prim_value(&mut st, i, &[], &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
        assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()), "Shr width {w}");
        for op in [ArithOp::Add, ArithOp::Sub, ArithOp::Mul, ArithOp::Shl] {
            let i = Intrinsic::Arith {
                op,
                mode: OpMode::Wrapping,
            };
            let v = prim_value(&mut st, i, &[], &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
            assert_eq!(k.check(&mut st, &l, &v, &snap), Ok(()), "{op:?} width {w}");
            let i = Intrinsic::Arith {
                op,
                mode: OpMode::Overflowing,
            };
            let pair = Ty::tuple(vec![t.clone(), Ty::Bool]);
            let v = prim_value(&mut st, i, &[], &[("x", &t), ("y", &t)], &t, &[]).expect("a value");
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
        level_params: 0,
        name: "ok".into(),
        r#type: Term::Sort { level: 0.into() }.into(),
        value: k("Bool.true").into(),
        opaque_body: false,
    });
    let e = super::check::check_program(&mut super::new_store(), &p).expect_err("not admitted");
    assert_eq!(e.rule, super::error::Rule::SyntaxDecls);
    assert!(e.detail.contains("`ok`"), "{}", e.detail);
}

/// `enum Opt { None, Some(Nat) }`.
fn opt_json() -> serde_json::Value {
    let nat = serde_json::json!({"logical": {"ty": {"ty": {"type": nat_json()}}}});
    serde_json::json!({"name": "Opt", "typeParams": [], "variants": [["None", []], ["Some", [nat]]]})
}

/// `cases` on an enum value reduces to the arm of its variant applied to
/// the payload, and on a variable it is a term of the result type.
#[test]
fn enum_cases_reduce_on_a_variant() {
    use super::kernel::Kernel;
    use super::{ShapeTree as Shape, TmTree as Tm};
    let mut st = super::new_store();
    let p = Program {
        enums: from_json(&mut st, serde_json::json!([opt_json()])),
        ..Program::default()
    };
    let p = p.complete_after(&mut st, super::prelude());
    let k = Kernel::new(&mut st, &p);
    let con = |n: &str, ls: &[u32]| Tm::Const {
        name: n.into(),
        levels: ls.iter().copied().map(Into::into).collect(),
    };
    let app = |f: Tm, a: Tm| Tm::App {
        f: Arc::new(f),
        a: Arc::new(a),
    };
    let nat = con("Nat", &[]);
    let num = |n: &str| Tm::Nat { n: n.into() };
    let shape = Shape::Named {
        name: "Opt".into(),
        args: vec![],
    };
    let cases = |t: Tm| Tm::Cases {
        s: Arc::new(shape.clone()),
        t: Arc::new(t),
        r: Arc::new(Tm::Lam {
            domain: Arc::new(Tm::ShapeTy {
                s: Arc::new(shape.clone()),
            }),
            body: Arc::new(nat.clone()),
        }),
        u: 1.into(),
        arms: vec![
            num("0"),
            Tm::Lam {
                domain: Arc::new(nat.clone()),
                body: Arc::new(app(app(con("Nat.add", &[]), Tm::Bound { i: 0 }), num("1"))),
            },
        ],
    };
    let variant = |v: &str, values: Vec<Tm>| Tm::Variant {
        s: Arc::new(shape.clone()),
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

    // The motive mentions the scrutinee. Each arm must prove the
    // proposition at its own constructor, even for an unknown value.
    let ty = Tm::ShapeTy {
        s: Arc::new(shape.clone()),
    };
    let at = |x: Tm| app(app(app(con("Eq", &[1]), ty.clone()), x.clone()), x);
    let witness = |x: Tm| app(app(con("Eq.refl", &[1]), ty.clone()), x);
    let o = Tm::Var { x: "o".into() };
    let proof = |u: u32, some| Tm::Cases {
        s: Arc::new(shape.clone()),
        t: Arc::new(o.clone()),
        r: Arc::new(Tm::Lam {
            domain: Arc::new(ty.clone()),
            body: Arc::new(at(Tm::Bound { i: 0 })),
        }),
        u: u.into(),
        arms: vec![
            witness(variant("None", vec![])),
            Tm::Lam {
                domain: Arc::new(nat.clone()),
                body: Arc::new(witness(some)),
            },
        ],
    };
    let right = variant("Some", vec![Tm::Bound { i: 0 }]);
    let goal = at(o.clone());
    assert_eq!(
        check(&k, &mut st, &l, &proof(0, right.clone()), &goal),
        Ok(())
    );
    assert!(check(&k, &mut st, &l, &proof(0, variant("None", vec![])), &goal).is_err());
    assert!(check(&k, &mut st, &l, &proof(1, right), &goal).is_err());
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
    let s1 = || Term::Sort { level: 1.into() };
    let mut p = super::prelude().clone();
    // `Opt.model T` with `None` and `Some(T)`; `Pair.model` with `mk(Nat, Opt.model Nat)`.
    let opt_t = |t: Term| kapp(kc("Opt.model"), t);
    p.inductives.push(Inductive {
        level_params: 0,
        group: vec![],
        name: "Opt.model".into(),
        params: 1,
        r#type: pi(s1(), s1()).into(),
        ctors: vec![
            Ctor {
                name: "Opt.model.None".into(),
                r#type: pi(s1(), opt_t(Term::Bound { index: 0 })).into(),
            },
            Ctor {
                name: "Opt.model.Some".into(),
                r#type: pi(
                    s1(),
                    pi(Term::Bound { index: 0 }, opt_t(Term::Bound { index: 1 })),
                )
                .into(),
            },
        ],
        after: None,
    });
    p.inductives.push(Inductive {
        level_params: 0,
        group: vec![],
        name: "Pair.model".into(),
        params: 0,
        r#type: s1().into(),
        ctors: vec![Ctor {
            name: "Pair.model.mk".into(),
            r#type: pi(kc("Nat"), pi(opt_t(kc("Nat")), kc("Pair.model"))).into(),
        }],
        after: None,
    });
    // `Grid.model` with `mk(List Pair.model)`, the model of a struct with
    // an array field.
    p.inductives.push(Inductive {
        level_params: 0,
        group: vec![],
        name: "Grid.model".into(),
        params: 0,
        r#type: s1().into(),
        ctors: vec![Ctor {
            name: "Grid.model.mk".into(),
            r#type: pi(
                kapp(super::kernel::kc("List", &[1]), kc("Pair.model")),
                kc("Grid.model"),
            )
            .into(),
        }],
        after: None,
    });
    let mut st = super::new_store();
    let nat_ty = serde_json::json!({"logical": {"ty": {"ty": {"type": nat_json()}}}});
    let plain =
        |name: &str| serde_json::json!({"named": {"name": name, "args": [], "indices": []}});
    let array = serde_json::json!({"array": {"elem": plain("Pair"), "len": {"lit": {"n": 1}}}});
    p.enums = from_json(&mut st, serde_json::json!([opt_json()]));
    p.structs = from_json(
        &mut st,
        serde_json::json!([
            {"name": "Pair", "typeParams": [], "indices": [], "plain": true,
             "fields": [["a", nat_ty], ["b", plain("Opt")]]},
            {"name": "Grid", "typeParams": [], "indices": [], "plain": true, "fields": [["rows", array]]},
        ]),
    );
    let p = p.complete_after(&mut st, &Program::default());
    let k = Kernel::new(&mut st, &p);
    let con = |n: &str, ls: &[u32]| Tm::Const {
        name: n.into(),
        levels: ls.iter().copied().map(Into::into).collect(),
    };
    let app = |f: Tm, a: Tm| Tm::App {
        f: Arc::new(f),
        a: Arc::new(a),
    };
    let nat = con("Nat", &[]);
    let num = |n: &str| Tm::Nat { n: n.into() };
    let named = |name: &str| Shape::Named {
        name: name.into(),
        args: vec![],
    };
    let (opt, pair) = (named("Opt"), named("Pair"));
    let opt_nat = app(con("Opt.model", &[]), nat.clone());
    let model = |t: Tm, r: Tm| Tm::Model {
        t: Arc::new(t),
        r: Arc::new(r),
    };
    let eq = |ty: Tm, a: Tm, b: Tm| app(app(app(con("Eq", &[1]), ty), a), b);
    let refl = |ty: Tm, a: Tm| app(app(con("Eq.refl", &[1]), ty), a);
    let some = |v: Tm| app(app(con("Opt.model.Some", &[]), nat.clone()), v);
    let some5 = Tm::Variant {
        s: Arc::new(opt.clone()),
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
        s: Arc::new(pair.clone()),
        values: vec![num("1"), some5],
    };
    let pair_want = app(app(con("Pair.model.mk", &[]), num("1")), some(num("5")));
    assert_eq!(
        check(
            &k,
            &mut st,
            &[],
            &refl(pair_nat.clone(), pair_want.clone()),
            &eq(
                pair_nat.clone(),
                model(v.clone(), pair_nat.clone()),
                pair_want.clone()
            )
        ),
        Ok(())
    );
    // On a variable, a term of the model type; at the wrong type, refused.
    let l = vec![("o".to_string(), snap(&mut st, &pair))];
    let on_var = model(Tm::Var { x: "o".into() }, pair_nat.clone());
    assert_eq!(check(&k, &mut st, &l, &on_var, &pair_nat), Ok(()));
    // Under a binder whose domain is the snapshot type.
    let shape_ty = Tm::ShapeTy {
        s: Arc::new(pair.clone()),
    };
    let under = Tm::Lam {
        domain: Arc::new(shape_ty.clone()),
        body: Arc::new(model(Tm::Bound { i: 0 }, pair_nat.clone())),
    };
    let fun_ty = Tm::Pi {
        domain: Arc::new(shape_ty),
        body: Arc::new(pair_nat.clone()),
    };
    assert_eq!(check(&k, &mut st, &[], &under, &fun_ty), Ok(()));
    let wrong = model(Tm::Var { x: "o".into() }, opt_nat.clone());
    assert!(check(&k, &mut st, &l, &wrong, &opt_nat).is_err());
    // An array field's model is the list of its elements' models
    // (`types.logical.model.structural`):
    // model Grid{rows: [pair]} === Grid.model.mk [Pair.model.mk 1 (Some 5)]
    let pair_s = Tm::ShapeTy {
        s: Arc::new(pair.clone()),
    };
    let list = |e: Tm| app(con("List", &[1]), e);
    let range = Tm::Lam {
        domain: Arc::new(list(pair_s.clone())),
        body: Arc::new(eq(
            nat.clone(),
            app(
                app(con("List.length", &[1]), pair_s.clone()),
                Tm::Bound { i: 0 },
            ),
            num("1"),
        )),
    };
    let grid = named("Grid");
    let grid_m = con("Grid.model", &[]);
    let one = app(
        app(app(con("List.Cons", &[1]), pair_s.clone()), v.clone()),
        app(con("List.Nil", &[1]), pair_s.clone()),
    );
    let rows = [
        list(pair_s.clone()),
        range,
        one,
        refl(nat.clone(), num("1")),
    ]
    .into_iter()
    .fold(con("PSigma.mk", &[1, 0]), app);
    let g = Tm::Record {
        s: Arc::new(grid.clone()),
        values: vec![rows],
    };
    let models = |xs: Vec<Tm>| {
        xs.into_iter()
            .rev()
            .fold(app(con("List.Nil", &[1]), pair_nat.clone()), |acc, x| {
                app(app(app(con("List.Cons", &[1]), pair_nat.clone()), x), acc)
            })
    };
    let want = app(con("Grid.model.mk", &[]), models(vec![pair_want.clone()]));
    assert_eq!(
        check(
            &k,
            &mut st,
            &[],
            &refl(grid_m.clone(), want.clone()),
            &eq(grid_m.clone(), model(g.clone(), grid_m.clone()), want)
        ),
        Ok(())
    );
    let empty = app(con("Grid.model.mk", &[]), models(vec![]));
    assert!(
        check(
            &k,
            &mut st,
            &[],
            &refl(grid_m.clone(), empty.clone()),
            &eq(grid_m.clone(), model(g, grid_m.clone()), empty)
        )
        .is_err()
    );
    let l = vec![("g".to_string(), snap(&mut st, &grid))];
    let on_var = model(Tm::Var { x: "g".into() }, grid_m.clone());
    assert_eq!(check(&k, &mut st, &l, &on_var, &grid_m), Ok(()));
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

/// Worker stores and the reducer share the prelude but may assign
/// different ids to every term built afterwards.
#[test]
fn moving_a_signature_preserves_associated_bindings() {
    use super::ids::Moved;
    use super::terms::mk;
    use super::{Bound, LogicalTy, NeedsParam, Ty, TyParam};

    let mut from = super::new_store();
    let mut into = super::new_store();
    let index = mk::var(&mut from, "worker_index");
    let model = mk::var(&mut from, "worker_model");
    // Stale ids remain readable, but represent the wrong variables.
    for name in ["unrelated_a", "unrelated_b"] {
        mk::var(&mut into, name);
    }
    let mut sig: super::FnSig = from_json(
        &mut from,
        serde_json::json!({
            "typeParams": [], "generic": [], "params": [], "needs": [],
            "ret": {"owned": {"ty": {"tuple": {"elems": []}}}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": true,
        }),
    );
    let subject = Ty::Assoc {
        r#trait: "Family".into(),
        name: "Item".into(),
        args: [Ty::Param { name: "T".into() }].into(),
        indices: [index].into(),
        evidence: Default::default(),
    };
    sig.type_params.push(TyParam {
        literal: false,
        any_level: false,
        name: "T".into(),
        r#const: false,
        bounds: vec![Bound {
            r#trait: "Family".into(),
            args: super::List::new(),
            indices: [index].into(),
            bindings: vec![("Item".into(), Ty::logical(LogicalTy::Ty { r#type: model }))].into(),
        }],
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        byte_extent: false,
        phantom: false,
        maybe_foreign: false,
    });
    sig.needs.push(NeedsParam {
        name: "entry".into(),
        ty: LogicalTy::Ty { r#type: model },
    });
    sig.params
        .push(("subject".into(), (super::Mode::Val, subject)));
    let expected = to_json(&mut from, &sig);
    sig.ids(&mut Moved::new(&from, &mut into));
    assert_eq!(to_json(&mut into, &sig), expected);
}

/// The Lean byte round trips now copy the intermediate byte array. Keep
/// the former move programs as independent negative controls.
#[test]
fn moving_a_copy_byte_array_is_still_rejected() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/byte-moves");
    let mut count = 0;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if !is_fixture(&path) {
            continue;
        }
        let mut st = super::new_store();
        let fixture: Fixture = from_json(&mut st, read(&path));
        assert!(!fixture.accept);
        let printed = super::print::program(&st, &fixture.program);
        assert_eq!(
            printed,
            std::fs::read_to_string(path.with_extension("core")).unwrap()
        );
        let whole = fixture.program.complete_after(&mut st, super::prelude());
        let error = super::check::check_program(&mut st, &whole).unwrap_err();
        assert_eq!(error.rule, super::error::Rule::CheckMove);
        assert_eq!(Some(error), fixture.error);
        count += 1;
    }
    assert_eq!(count, 5);
}

// -- RFC 0080: transport (`logic.transport`) ---------------------------------

fn nat_json() -> serde_json::Value {
    serde_json::json!({"const": {"levels": [], "name": "Nat"}})
}

/// The logical parameter `x: Nat`.
fn index_json(x: &str) -> serde_json::Value {
    serde_json::json!([x, {"ty": {"type": nat_json()}}])
}

fn var_json(x: &str) -> serde_json::Value {
    serde_json::json!({"var": {"x": x}})
}

/// `Eq.{1} A a b`.
fn eq_json(
    a_ty: serde_json::Value,
    a: serde_json::Value,
    b: serde_json::Value,
) -> serde_json::Value {
    serde_json::json!({"app": {"f": {"app": {"f": {"app": {
        "f": {"const": {"levels": [1], "name": "Eq"}}, "a": a_ty}}, "a": a}}, "a": b}})
}

fn named_json(name: &str, index: &str) -> serde_json::Value {
    serde_json::json!({"named": {"name": name, "args": [], "indices": [var_json(index)]}})
}

/// A program with `struct Tag<; i> { b: bool }`, `struct Dep<; i> { b:
/// bool, f: i = i -> Nat }`, whose snapshot's type depends on its index,
/// and `fn f<; a: Nat, b: Nat>(x: S<; from>; h: Eq Nat ha hb)
/// -> S<; to> { r := move x by (proofs) as S<; to>; return move r }`.
fn transport_program(
    st: &mut Store,
    s: &str,
    (from, to): (&str, &str),
    (ha, hb): (&str, &str),
    proofs: Vec<serde_json::Value>,
) -> Program {
    let logical =
        |t: serde_json::Value| serde_json::json!({"logical": {"ty": {"ty": {"type": t}}}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [],
        "structs": [
            {"name": "Tag", "typeParams": [], "indices": [index_json("i")], "fields": [["b", "bool"]],
             "plain": true},
            {"name": "Dep", "typeParams": [], "indices": [index_json("i")],
             "fields": [["b", "bool"], ["f", logical(serde_json::json!({"pi": {
                 "domain": eq_json(nat_json(), var_json("i"), var_json("i")),
                 "body": nat_json()}}))]],
             "plain": true},
            {"name": "Prf", "typeParams": [], "indices": [index_json("i")],
             "fields": [["b", "bool"], ["p", logical(eq_json(nat_json(), var_json("i"), var_json("i")))]],
             "proofs": ["p"], "plain": true},
        ],
        "fns": [["f", {
            "typeParams": [],
            "generic": [["a", {"ty": {"type": nat_json()}}], ["b", {"ty": {"type": nat_json()}}]],
            "params": [["x", ["val", named_json(s, from)]]],
            "needs": [{"name": "h", "mode": "val", "perm": false, "after": null,
                       "ty": {"ty": {"type": eq_json(nat_json(), var_json(ha), var_json(hb))}}}],
            "ret": {"owned": {"ty": named_json(s, to)}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        }]],
        "bodies": [["f", {"var": {"x": "r", "ty": named_json(s, to), "rest": {"assign": {
            "p": {"loc": {"x": "r"}},
            "r": {"transport": {"o": {"move": {"p": {"loc": {"x": "x"}}}},
                                "ty": named_json(s, to), "proofs": proofs}},
            "rest": {"ret": {"o": {"move": {"p": {"loc": {"x": "r"}}}}, "gives": []}},
        }}}}]],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn transport_moves_a_value_between_equal_indices() {
    for s in ["Tag", "Dep", "Prf"] {
        let mut st = super::new_store();
        let p = transport_program(&mut st, s, ("a", "b"), ("a", "b"), vec![var_json("h")]);
        assert_eq!(super::check::check_program(&mut st, &p), Ok(()), "{s}");
    }
}

#[test]
fn transport_needs_a_proof_of_each_change() {
    use super::error::Rule;
    let cases = [
        // no proof for the index that changes
        (("a", "b"), ("a", "b"), vec![]),
        // a proof of another equation
        (("a", "b"), ("b", "a"), vec![var_json("h")]),
        // a proof where nothing changes
        (("a", "a"), ("a", "b"), vec![var_json("h")]),
    ];
    for s in ["Tag", "Dep", "Prf"] {
        for (types, eq, proofs) in cases.clone() {
            let mut st = super::new_store();
            let p = transport_program(&mut st, s, types, eq, proofs);
            let e = super::check::check_program(&mut st, &p).unwrap_err();
            assert_eq!(e.rule, Rule::LogicTransport, "{s} {types:?} {eq:?}: {e:?}");
        }
    }
}

// -- RFC 0080: Phantom declarations and sealing -------------------------------

/// `struct S { _seal: () }` (declared as `decl` adds), and `fn make() -> S
/// { r := S { _seal: () }; return move r }` in `module`.
fn seal_program(st: &mut Store, decl: serde_json::Value, module: Option<&str>) -> Program {
    seal_program_alone(st, decl, module).complete_after(st, super::prelude())
}

/// [`seal_program`] without the prelude.
fn seal_program_alone(st: &mut Store, decl: serde_json::Value, module: Option<&str>) -> Program {
    let s = serde_json::json!({"named": {"name": "S", "args": [], "indices": []}});
    let mut d = serde_json::json!({"name": "S", "typeParams": [], "indices": [],
                                   "fields": [["_seal", {"tuple": {"elems": []}}]], "plain": true});
    d.as_object_mut()
        .unwrap()
        .extend(decl.as_object().unwrap().clone());
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [],
        "structs": [d],
        "fns": [["make", {
            "typeParams": [], "generic": [], "params": [], "needs": [],
            "ret": {"owned": {"ty": s}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false, "module": module,
        }]],
        "bodies": [["make", {"var": {"x": "r", "ty": s, "rest": {"assign": {
            "p": {"loc": {"x": "r"}},
            "r": {"struct": {"ty": s, "fields": [["_seal", {"const": {"c": "unit"}}]], "logical": []}},
            "rest": {"ret": {"o": {"move": {"p": {"loc": {"x": "r"}}}}, "gives": []}},
        }}}}]],
    });
    from_json::<Program>(st, json)
}

#[test]
fn a_sealed_struct_is_built_only_under_its_module() {
    use super::error::Rule;
    let sealed = serde_json::json!({"sealed": "app::ticket"});
    for (module, ok) in [
        (Some("app::ticket"), true),
        (Some("app::ticket::inner"), true),
        (Some("app"), false),
        (Some("app::tickets"), false),
        (None, false),
    ] {
        let mut st = super::new_store();
        let p = seal_program(&mut st, sealed.clone(), module);
        let r = super::check::check_program(&mut st, &p);
        match ok {
            true => assert_eq!(r, Ok(()), "{module:?}"),
            false => assert_eq!(r.unwrap_err().rule, Rule::PermStruct, "{module:?}"),
        }
    }
    // with every field visible everywhere, any body builds it
    let mut st = super::new_store();
    let p = seal_program(&mut st, serde_json::json!({}), None);
    assert_eq!(super::check::check_program(&mut st, &p), Ok(()));
}

#[test]
fn a_phantom_declaration_has_only_phantom_parts() {
    use super::error::Rule;
    // `_seal: ()` alone
    let mut st = super::new_store();
    let p = seal_program(&mut st, serde_json::json!({"phantom": true}), None);
    assert_eq!(super::check::check_program(&mut st, &p), Ok(()));
    // a runtime field
    let mut st = super::new_store();
    let decl = serde_json::json!({"phantom": true, "fields": [
        ["_seal", {"tuple": {"elems": []}}],
        ["n", {"int": {"width": 8, "signed": false}}]]});
    let mut p = seal_program(&mut st, decl, None);
    p.bodies = Default::default();
    p.fns = Default::default();
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(e.rule, Rule::TypesClassPhantom);
    // enums: one variant of Phantom payloads, never two
    for (variants, ok) in [
        (
            serde_json::json!([["Only", [{"tuple": {"elems": []}}]]]),
            true,
        ),
        (serde_json::json!([["A", []], ["B", []]]), false),
        (serde_json::json!([["Only", ["bool"]]]), false),
    ] {
        let mut st = super::new_store();
        let mut p = seal_program_alone(&mut st, serde_json::json!({}), None);
        p.enums = from_json(
            &mut st,
            serde_json::json!([{"name": "E", "typeParams": [], "variants": variants, "phantom": true}]),
        );
        let p = p.complete_after(&mut st, super::prelude());
        let r = super::check::check_program(&mut st, &p);
        match ok {
            true => assert_eq!(r, Ok(()), "{variants}"),
            false => assert_eq!(r.unwrap_err().rule, Rule::TypesClassPhantom, "{variants}"),
        }
    }
}

/// `#[attr(Erase)] fn ghost<T>(x: t) -> t { return move x }` beside
/// [`seal_program`]'s `S`, where `T` is bounded `Phantom` when `phantom`.
fn ghost_program(
    st: &mut Store,
    decl: serde_json::Value,
    t: serde_json::Value,
    phantom: bool,
) -> Program {
    let mut p = seal_program_alone(st, decl, None);
    let json = serde_json::json!([["ghost", {
        "typeParams": [{"name": "T", "bounds": [], "phantom": phantom}],
        "generic": [], "params": [["x", ["val", t]]], "needs": [],
        "ret": {"owned": {"ty": t}},
        "result": "result", "gives": [],
        "cAbi": false, "dropDef": false, "erased": true,
    }]]);
    let body = serde_json::json!([["ghost",
        {"ret": {"o": {"move": {"p": {"loc": {"x": "x"}}}}, "gives": []}}]]);
    let fns: Vec<(String, super::FnSig)> = from_json(st, json);
    let bodies: Vec<(String, super::Stmt)> = from_json(st, body);
    p.fns.extend(fns);
    p.bodies.extend(bodies);
    p.complete_after(st, super::prelude())
}

#[test]
fn an_erased_function_takes_only_phantom_values() {
    use super::error::Rule;
    let s = serde_json::json!({"named": {"name": "S", "args": [], "indices": []}});
    let t = serde_json::json!({"param": {"name": "T"}});
    let runtime = serde_json::json!({"fields": [["n", {"int": {"width": 8, "signed": false}}]]});
    let cases = [
        // a declared Phantom struct, and a Phantom-bounded parameter
        (serde_json::json!({"phantom": true}), s.clone(), false, None),
        (serde_json::json!({}), t.clone(), true, None),
        // a runtime field, and an unbounded parameter
        (
            runtime.clone(),
            s.clone(),
            false,
            Some(Rule::FnEraseSignature),
        ),
        (
            serde_json::json!({}),
            t,
            false,
            Some(Rule::FnEraseSignature),
        ),
    ];
    for (decl, ty, phantom, want) in cases {
        let mut st = super::new_store();
        let mut p = ghost_program(&mut st, decl.clone(), ty.clone(), phantom);
        if decl == runtime {
            // `make` builds `S` from a unit, which no longer fits
            p.fns.retain(|f| f.0 != "make");
            p.bodies.retain(|row| row.name() != "make");
        }
        let r = super::check::check_program(&mut st, &p);
        match want {
            None => assert_eq!(r, Ok(()), "{decl} {ty}"),
            Some(rule) => assert_eq!(r.unwrap_err().rule, rule, "{decl} {ty}"),
        }
    }
}

/// `struct L { n: Nat, b: bool }` and `fn g(x: L) { <between>; bind m
/// := x.field; let e: Eq Nat m m := Eq.refl Nat m; return () }`.
fn bind_program(
    st: &mut Store,
    between: impl FnOnce(serde_json::Value) -> serde_json::Value,
    field: &str,
) -> Program {
    let l = serde_json::json!({"named": {"name": "L", "args": [], "indices": []}});
    let refl = serde_json::json!({"app": {"f": {"app": {"f": {"const": {"levels": [1], "name": "Eq.refl"}},
                                  "a": nat_json()}}, "a": var_json("m")}});
    let after = serde_json::json!({"bind": {"x": "m", "p": {"field": {"p": {"loc": {"x": "x"}}, "f": field}},
        "rest": {"letE": {
        "x": "e", "ty": {"ty": {"type": eq_json(nat_json(), var_json("m"), var_json("m"))}},
        "value": refl,
        "rest": {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}}}}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [],
        "structs": [{"name": "L", "typeParams": [], "indices": [], "plain": true,
                     "fields": [["n", {"logical": {"ty": {"ty": {"type": nat_json()}}}}], ["b", "bool"]]}],
        "fns": [["g", {
            "typeParams": [], "generic": [],
            "params": [["x", ["val", l]]], "needs": [], "ret": {"owned": {"ty": {"tuple": {"elems": []}}}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        }]],
        "bodies": [["g", between(after)]],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn bind_names_the_logical_value_in_a_place() {
    use super::error::Rule;
    let check = |between: fn(serde_json::Value) -> serde_json::Value, field: &str| {
        let mut st = super::new_store();
        let p = bind_program(&mut st, between, field);
        super::check::check_program(&mut st, &p)
    };
    assert_eq!(check(|after| after, "n"), Ok(()));
    // after an unpack, the field is read in place
    let unpack = |after| serde_json::json!({"unpack": {"p": {"loc": {"x": "x"}}, "rest": after}});
    assert_eq!(check(unpack, "n"), Ok(()));
    // a runtime field holds no logical value
    assert_eq!(check(|after| after, "b").unwrap_err().rule, Rule::CheckBind);
    // a moved-out struct has no field to read
    let clear = |after| serde_json::json!({"clear": {"p": {"loc": {"x": "x"}}, "rest": after}});
    assert!(check(clear, "n").is_err());
}

/// `struct Tag<; i> { b: bool }` and `fn make<; a: Nat, c: Nat>() ->
/// Tag<; k> gives (k: Nat) { r := Tag<; a> { b: true }; return move r
/// gives (given) }`, `k` a logical result.
fn logical_result_program(st: &mut Store, given: &str) -> Program {
    let tag = |i: &str| named_json("Tag", i);
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [],
        "structs": [{"name": "Tag", "typeParams": [], "indices": [index_json("i")], "fields": [["b", "bool"]],
                     "plain": true}],
        "fns": [["make", {
            "typeParams": [],
            "generic": [["a", {"ty": {"type": nat_json()}}], ["c", {"ty": {"type": nat_json()}}]],
            "params": [], "needs": [],
            "ret": {"owned": {"ty": tag("k")}},
            "result": "result", "gives": [["k", {"ty": {"type": nat_json()}}]], "results": 1,

            "cAbi": false, "dropDef": false, "erased": false,
        }]],
        "bodies": [["make", {"var": {"x": "r", "ty": tag("a"), "rest": {"assign": {
            "p": {"loc": {"x": "r"}},
            "r": {"struct": {"ty": tag("a"), "fields": [["b", {"const": {"c": {"bool": {"value": true}}}}]],
                             "logical": []}},
            "rest": {"ret": {"o": {"move": {"p": {"loc": {"x": "r"}}}},
                             "gives": [{"term": {"t": var_json(given)}}]}},
        }}}}]],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn a_body_returns_its_logical_results_first() {
    use super::error::Rule;
    let mut st = super::new_store();
    let p = logical_result_program(&mut st, "a");
    assert_eq!(super::check::check_program(&mut st, &p), Ok(()));
    // the result's type names another value than the one given
    let mut st = super::new_store();
    let p = logical_result_program(&mut st, "c");
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(e.rule, Rule::CheckReturn, "{e:?}");
}

/// `fn g<; a: Nat>(; h: a a) { let e: Eq Nat a a := Eq.refl Nat a;
/// return () }`: when a check fails under an entry context the kernel
/// cannot take, the error names the entry.
#[test]
fn an_ill_formed_entry_is_named_in_the_error() {
    let mut st = super::new_store();
    let refl = serde_json::json!({"app": {"f": {"app": {"f": {"const": {"levels": [1], "name": "Eq.refl"}},
                                  "a": nat_json()}}, "a": var_json("a")}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [], "structs": [],
        "fns": [["g", {
            "typeParams": [], "generic": [["a", {"ty": {"type": nat_json()}}]],
            "params": [],
            "needs": [{"name": "h", "mode": "val", "perm": false, "after": null,
                       "ty": {"ty": {"type": {"app": {"f": var_json("a"), "a": var_json("a")}}}}}],
            "ret": {"owned": {"ty": {"tuple": {"elems": []}}}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        }]],
        "bodies": [["g", {"letE": {"x": "e",
            "ty": {"ty": {"type": eq_json(nat_json(), var_json("a"), var_json("a"))}},
            "value": refl,
            "rest": {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}}}]],
    });
    let p = from_json::<Program>(&mut st, json).complete_after(&mut st, super::prelude());
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert!(
        e.detail.contains("the context entry h does not check"),
        "{e:?}"
    );
}

/// `struct Pair<; m> { k: Nat, t: Tag<; k> }` and `fn g<; a>(p: Pair<;
/// a>) { destruct p; bind k := p.k; var t: Tag<; k>; t := move p.t by
/// (proofs); clear t; return () }`: the opened field's index is the
/// snapshot's part, which `k` is defined as.
fn bind_index_program(st: &mut Store, proofs: Vec<serde_json::Value>) -> Program {
    let tag_k = named_json("Tag", "k");
    let refl = serde_json::json!({"app": {"f": {"app": {"f": {"const": {"levels": [1], "name": "Eq.refl"}},
                                  "a": nat_json()}}, "a": var_json("k")}});
    let proofs: Vec<_> = proofs
        .into_iter()
        .map(|p| if p == "refl" { refl.clone() } else { p })
        .collect();
    let pt = serde_json::json!({"field": {"p": {"loc": {"x": "p"}}, "f": "t"}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [],
        "erasedFns": [],
        "structs": [
            {"name": "Tag", "typeParams": [], "indices": [index_json("i")], "fields": [["b", "bool"]], "plain": true},
            {"name": "Pair", "typeParams": [], "indices": [index_json("m")], "plain": true,
             "fields": [["k", {"logical": {"ty": {"ty": {"type": nat_json()}}}}], ["t", tag_k]]},
        ],
        "fns": [["g", {
            "typeParams": [], "generic": [["a", {"ty": {"type": nat_json()}}]],
            "params": [["p", ["val", named_json("Pair", "a")]]], "needs": [],
            "ret": {"owned": {"ty": {"tuple": {"elems": []}}}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        }]],
        "bodies": [["g", {"destruct": {"p": {"loc": {"x": "p"}}, "rest":
            {"bind": {"x": "k", "p": {"field": {"p": {"loc": {"x": "p"}}, "f": "k"}}, "rest":
            {"var": {"x": "t", "ty": tag_k, "rest": {"assign": {"p": {"loc": {"x": "t"}},
                "r": {"transport": {"o": {"move": {"p": pt}}, "ty": tag_k, "proofs": proofs}},
                "rest": {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}}}}}}}}}]],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn a_bound_field_moves_a_later_field_to_its_name() {
    let mut st = super::new_store();
    let p = bind_index_program(&mut st, vec![serde_json::json!("refl")]);
    assert_eq!(super::check::check_program(&mut st, &p), Ok(()));
}

#[test]
fn abort_takes_one_lent_authority_and_returns_never() {
    use super::Intrinsic;
    let sig = |mode: &str, ret: serde_json::Value| {
        let mut st = super::new_store();
        let json = serde_json::json!({
            "typeParams": [], "generic": [],
            "params": [["a", [mode, {"tuple": {"elems": []}}]]], "needs": [],
            "ret": {"owned": {"ty": ret}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false, "intrinsic": "abort",
        });
        from_json::<super::FnSig>(&mut st, json)
    };
    let never = serde_json::json!("never");
    let ok = |s: &super::FnSig| {
        super::check::intrinsic_ok(Intrinsic::Abort, s, &mut |_| false, None, &|_| None)
    };
    assert!(ok(&sig("shr", never.clone())));
    assert!(!ok(&sig("val", never)));
    assert!(!ok(&sig(
        "shr",
        serde_json::json!({"tuple": {"elems": []}})
    )));
}

/// `struct A<; i> { _seal: () }`, `begin(x: &bool) -> (key: Nat; (bool,
/// A<; key>))` entering the scope whose exit is `end<; k>(x: &bool, a:
/// A<; k>)`, and `fn g(x: bool) { hold held := &x; enter v :=
/// begin(&held) -> (key); unpack v; <between>; r := end[key](&held, move
/// <exit>); release held; return () }`.
fn scope_program(
    st: &mut Store,
    between: impl FnOnce(serde_json::Value) -> serde_json::Value,
    exit: &str,
    exclusive: bool,
    mutable_entry: bool,
) -> Program {
    let a = |i: &str| named_json("A", i);
    let unit = serde_json::json!({"tuple": {"elems": []}});
    let part = |f: &str| serde_json::json!({"field": {"p": {"loc": {"x": "v"}}, "f": f}});
    let exit_arg = if exclusive {
        serde_json::json!({"mut": {"p": {"loc": {"x": "held"}}}})
    } else {
        serde_json::json!({"shr": {"p": {"loc": {"x": "held"}}}})
    };
    // part `0` is a `bool`, which is copied
    let exit_use = if exit == "0" { "copy" } else { "move" };
    let after = serde_json::json!({"var": {"x": "r", "ty": unit, "rest": {"assign": {
        "p": {"loc": {"x": "r"}},
        "r": {"call": {
            "f": {"callee": {"fn": {"g": "end"}}, "indices": [var_json("key")], "types": []},
            "args": [exit_arg, {"val": {"o": {(exit_use): {"p": part(exit)}}}}],
            "largs": [], "binds": [], "apart": []}},
        "rest": {"release": {"x": "held", "binds": [],
                             "rest": {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}}},
    }}}});
    let body = serde_json::json!({"hold": {"x": "held", "exclusive": exclusive, "p": {"loc": {"x": "x"}},
        "apart": [], "rest": {"enter": {
            "v": "v", "f": {"callee": {"fn": {"g": "begin"}}, "indices": [], "types": []},
            "x": "held", "args": [], "binds": ["key"],
            "rest": {"unpack": {"p": {"loc": {"x": "v"}}, "rest": between(after)}}}}}});
    let sig = |params: serde_json::Value, ret: serde_json::Value| {
        serde_json::json!({
            "typeParams": [], "generic": [], "params": params, "needs": [],
            "ret": {"owned": {"ty": ret}}, "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        })
    };
    let entry_mode = if mutable_entry { "mut" } else { "shr" };
    let exit_mode = if exclusive { "mut" } else { "shr" };
    let mut begin = sig(
        serde_json::json!([["x", [entry_mode, "bool"]]]),
        serde_json::json!({"tuple": {"elems": ["bool", a("key")]}}),
    );
    begin["gives"] = serde_json::json!([["key", {"ty": {"type": nat_json()}}]]);
    begin["results"] = serde_json::json!(1);
    let mut end = sig(
        serde_json::json!([["x", [exit_mode, "bool"]], ["a", ["val", a("k")]]]),
        unit.clone(),
    );
    end["generic"] = serde_json::json!([["k", {"ty": {"type": nat_json()}}]]);
    // `begin` and `end` are `enter` and `exit` of the implementation of the
    // language item `scope` for `bool` (`core.check.enter`)
    let on_self = |s: &serde_json::Value| {
        let mut s = s.clone();
        s["params"][0][1][1] = serde_json::json!({"param": {"name": "Self"}});
        s
    };
    let scope = serde_json::json!({
        "name": "Scope", "params": [], "indices": [], "assocs": [], "supers": [], "defaults": [],
        "interface": {"lam": {"body": {"const": {"levels": [], "name": "Bool"}},
                              "domain": {"sort": {"u": 1}}}},
        "members": [["enter", on_self(&begin)], ["exit", on_self(&end)]],
    });
    let scope_impl = serde_json::json!({
        "typeParams": [], "args": [], "assocTys": [], "indices": [], "traitIndices": [],
        "ty": "bool", "trait": "Scope", "members": [["enter", "begin"], ["exit", "end"]],
        "witness": {"const": {"levels": [], "name": "Bool.true"}},
    });
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [scope], "impls": [scope_impl],
        "scopeTrait": "Scope", "erasedFns": [],
        "structs": [{"name": "A", "typeParams": [], "indices": [index_json("i")],
                     "fields": [["_seal", unit]], "plain": true, "phantom": true}],
        "fns": [["begin", begin], ["end", end],
                ["g", sig(serde_json::json!([["x", ["val", "bool"]]]), unit.clone())]],
        "bodies": [["g", body]],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn exit_takes_the_permission_enter_gave() {
    use super::error::Rule;
    let check = |between: fn(serde_json::Value) -> serde_json::Value, exit: &str| {
        let mut st = super::new_store();
        let p = scope_program(&mut st, between, exit, false, false);
        super::check::check_program(&mut st, &p)
    };
    assert_eq!(check(|after| after, "1"), Ok(()));
    // another part of the result is read inside the scope
    let read = |after| {
        serde_json::json!({"var": {"x": "b", "ty": "bool", "rest": {"assign": {
            "p": {"loc": {"x": "b"}},
            "r": {"use": {"o": {"copy": {"p": {"field": {"p": {"loc": {"x": "v"}}, "f": "0"}}}}}},
            "rest": after}}}})
    };
    assert_eq!(check(read, "1"), Ok(()));
    // the permission is moved away before the exit
    let take = |after| {
        serde_json::json!({"var": {"x": "w", "ty": named_json("A", "key"), "rest": {"assign": {
            "p": {"loc": {"x": "w"}},
            "r": {"use": {"o": {"move": {"p": {"field": {"p": {"loc": {"x": "v"}}, "f": "1"}}}}}},
            "rest": after}}}})
    };
    let e = check(take, "1").unwrap_err();
    assert_eq!(e.rule, Rule::CheckMove, "{e:?}");
    // exit is passed a value of another type
    let e = check(|after| after, "0").unwrap_err();
    assert_eq!(e.rule, Rule::CheckCall, "{e:?}");
}

#[test]
fn scope_entry_must_match_the_hold_mode() {
    for (exclusive, mutable_entry) in [(true, true), (true, false), (false, true)] {
        let mut st = super::new_store();
        let p = scope_program(&mut st, |after| after, "1", exclusive, mutable_entry);
        let result = super::check::check_program(&mut st, &p);
        if exclusive == mutable_entry {
            assert_eq!(result, Ok(()));
        } else {
            assert_eq!(result.unwrap_err().rule, super::error::Rule::CheckEnter);
        }
    }
}

// -- RFC 0081: dependent tuples ----------------------------------------------

/// `(k: Nat, Tag<; k>)`, the tag's index the first component (`bound 0`
/// inside the second), with `@(Eq Nat k k)` appended when `proof`.
fn dep_tuple_json(proof: bool) -> serde_json::Value {
    let k = serde_json::json!({"bound": {"i": 0}});
    let tag = serde_json::json!({"named": {"name": "Tag", "args": [], "indices": [k]}});
    let mut elems = vec![
        serde_json::json!({"logical": {"ty": {"ty": {"type": nat_json()}}}}),
        tag,
    ];
    let mut json = serde_json::json!({"tuple": {"elems": []}});
    if proof {
        // inside the third component, `bound 1` is the first
        let k = serde_json::json!({"bound": {"i": 1}});
        elems.push(serde_json::json!({"logical": {"ty": {"ty": {"type": eq_json(nat_json(), k.clone(), k)}}}}));
        json["tuple"]["proofs"] = serde_json::json!([2]);
    }
    json["tuple"]["elems"] = serde_json::json!(elems);
    json
}

/// `struct Tag<; i> { b: bool }`, `fn make<; a: Nat, c: Nat>(x: Tag<; a>)
/// -> (k: Nat, Tag<; k>) { r := (given, move x) as ty; return move r }`
/// and `fn take<; a>(p: ty) { destruct p; bind k := p.0; var t: Tag<;
/// k>; t := move p.1 by (refl); clear t; return () }`.
fn tuple_program(st: &mut Store, proof: bool, given: &str, ty: bool) -> Program {
    tuple_program_with(st, proof, given, ty, "Tag")
}

/// [`tuple_program`], `take` moving the second component to `moved<; k>`.
fn tuple_program_with(st: &mut Store, proof: bool, given: &str, ty: bool, moved: &str) -> Program {
    tuple_program_at(st, proof, given, ty, moved, dep_tuple_json(proof))
}

fn tuple_program_at(
    st: &mut Store,
    proof: bool,
    given: &str,
    ty: bool,
    moved: &str,
    tup: serde_json::Value,
) -> Program {
    let tag_k = named_json(moved, "k");
    let refl = |x: &str| {
        serde_json::json!({"app": {"f": {"app": {"f": {"const": {"levels": [1], "name": "Eq.refl"}},
                                  "a": nat_json()}}, "a": var_json(x)}})
    };
    let mut logical = vec![var_json(given)];
    if proof {
        logical.push(refl(given));
    }
    let mut lit = serde_json::json!({"tuple": {"elems": [{"move": {"p": {"loc": {"x": "x"}}}}],
                                               "logical": logical}});
    if ty {
        lit["tuple"]["ty"] = tup.clone();
    }
    let unit = serde_json::json!({"tuple": {"elems": []}});
    let sig = |params: serde_json::Value, ret: serde_json::Value| {
        serde_json::json!({
            "typeParams": [],
            "generic": [["a", {"ty": {"type": nat_json()}}], ["c", {"ty": {"type": nat_json()}}]],
            "params": params, "needs": [], "ret": {"owned": {"ty": ret}},
            "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": false,
        })
    };
    let field = |f: &str| serde_json::json!({"field": {"p": {"loc": {"x": "p"}}, "f": f}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [], "erasedFns": [],
        "structs": [{"name": "Tag", "typeParams": [], "indices": [index_json("i")], "fields": [["b", "bool"]],
                     "plain": true},
                    {"name": "Other", "typeParams": [], "indices": [index_json("i")], "fields": [["b", "bool"]],
                     "plain": true}],
        "fns": [
            ["make", sig(serde_json::json!([["x", ["val", named_json("Tag", "a")]]]), tup.clone())],
            ["take", sig(serde_json::json!([["p", ["val", tup.clone()]]]), unit)],
        ],
        "bodies": [
            ["make", {"var": {"x": "r", "ty": tup, "rest": {"assign": {
                "p": {"loc": {"x": "r"}}, "r": lit,
                "rest": {"ret": {"o": {"move": {"p": {"loc": {"x": "r"}}}}, "gives": []}}}}}}],
            ["take", {"destruct": {"p": {"loc": {"x": "p"}}, "rest":
                {"bind": {"x": "k", "p": field("0"), "rest":
                {"var": {"x": "t", "ty": tag_k, "rest": {"assign": {"p": {"loc": {"x": "t"}},
                    "r": {"transport": {"o": {"move": {"p": field("1")}}, "ty": tag_k,
                                        "proofs": [refl("k")]}},
                    "rest": {"clear": {"p": {"loc": {"x": "t"}}, "rest":
                        {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}}}}}}}}}}}],
        ],
    });
    from_json::<Program>(st, json).complete_after(st, super::prelude())
}

#[test]
fn a_dependent_tuple_is_built_and_opened() {
    for proof in [false, true] {
        let mut st = super::new_store();
        let p = tuple_program(&mut st, proof, "a", true);
        assert_eq!(
            super::check::check_program(&mut st, &p),
            Ok(()),
            "proof {proof}"
        );
    }
}

#[test]
fn select_by_value_preserves_following_types_and_openings() {
    use serde_json::json;
    let mut st = super::new_store();
    let mut input: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../../litmus-chapter13/unions-a-union-s-payload-moved-out-by-a-select-by-value.accept.json"
    )).unwrap();
    let main = input["program"]["bodies"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry[0] == "main")
        .unwrap();
    let rest = &mut main[1]["selectVal"]["rest"];
    let ret = rest.take();
    *rest = json!({"var": {
        "x": "bad", "ty": {"tuple": {"elems": ["bool"], "proofs": [0]}}, "rest": ret
    }});
    let p = from_json::<Program>(&mut st, input["program"].take())
        .complete_after(&mut st, super::prelude());
    let result = super::check::check_program(&mut st, &p);
    assert_eq!(
        result.as_ref().err().map(|e| &e.rule),
        Some(&super::error::Rule::TypesTupleDependent),
        "{result:?}"
    );

    let sig = &p.fns.iter().find(|(name, _)| name == "main").unwrap().1;
    let body = from_json(
        &mut st,
        json!({"selectVal": {
            "o": {"move": {"p": {"loc": {"x": "s"}}}}, "v": "Full", "binds": ["x"],
            "proof": {"var": {"x":"h"}}, "h": "g",
            "rest": {"openAny": {"p": {"loc": {"x": "w"}}, "types": ["S"], "logicals": [],
                "ty": {"any": {"binders": [[[],false]], "body": "bool", "logicals": []}},
                "body": ret}}
        }}),
    );
    let scope = super::any::fn_scope(&mut st, sig, &body);
    assert_eq!(scope.last().map(|p| p.name.as_str()), Some("S"));
}

#[test]
fn an_unused_tuple_parameter_checks_its_proof_positions() {
    let plain = || serde_json::json!({"tuple": {"elems": ["bool"]}});
    for (mut tup, positions, valid) in [
        (plain(), vec![], true),
        (plain(), vec![0], false),
        (plain(), vec![1], false),
        (dep_tuple_json(true), vec![2], true),
        (dep_tuple_json(true), vec![], false),
        (dep_tuple_json(true), vec![0], false),
        (dep_tuple_json(true), vec![0, 2], false),
    ] {
        let mut st = super::new_store();
        tup["tuple"]["proofs"] = serde_json::json!(positions);
        let mut p = tuple_program_at(&mut st, false, "a", true, "Tag", tup);
        p.fns.retain(|(name, _)| name != "make");
        p.bodies.retain(|row| row.name() != "make");
        let at = p.bodies.position("take").unwrap();
        p.bodies.replace(
            at,
            &from_json(
                &mut st,
                serde_json::json!({"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}),
            ),
        );
        let result = super::check::check_program(&mut st, &p);
        assert_eq!(
            result.as_ref().err().map(|e| &e.rule),
            (!valid).then_some(&super::error::Rule::TypesTupleDependent),
            "{positions:?}: {result:?}"
        );
    }
}

#[test]
fn a_dependent_tuple_result_is_checked_without_a_constructor() {
    for positions in [vec![2], vec![], vec![0, 2]] {
        let mut st = super::new_store();
        let mut tup = dep_tuple_json(true);
        tup["tuple"]["proofs"] = serde_json::json!(positions);
        let mut p = tuple_program_at(&mut st, true, "a", true, "Tag", tup);
        p.fns.retain(|(name, _)| name != "take");
        p.bodies
            .retain(|row| row.name() != "take" && row.name() != "make");
        let result = super::check::check_program(&mut st, &p);
        assert_eq!(
            result.as_ref().err().map(|e| &e.rule),
            (positions != [2]).then_some(&super::error::Rule::TypesTupleDependent),
            "{positions:?}: {result:?}"
        );
    }
}

#[test]
fn a_dependent_tuple_literal_checks_its_proof_positions() {
    // Only the third component is a proof. The first holds a Nat and
    // the second a runtime tag. Change every occurrence of the type so
    // that comparison against the destination cannot catch the error.
    for positions in [vec![], vec![0, 2], vec![1, 2], vec![2, 2], vec![2, 3]] {
        let mut st = super::new_store();
        let mut tup = dep_tuple_json(true);
        tup["tuple"]["proofs"] = serde_json::json!(positions);
        let p = tuple_program_at(&mut st, true, "a", true, "Tag", tup);
        // Exercise the constructor even when admission would reject the signature.
        let k = super::kernel::Kernel::new(&mut st, &p);
        let (_, sig) = p.fns.iter().find(|(n, _)| n == "make").unwrap();
        let body = p.bodies.find("make").unwrap().read();
        let result = super::check::check_fn(&k, &mut st, sig, &body);
        assert_eq!(
            result.as_ref().err().map(|e| &e.rule),
            Some(&super::error::Rule::TypesTupleDependent),
            "{positions:?}: {result:?}"
        );
    }
}

#[test]
fn a_dependent_tuple_literal_checks_its_components() {
    use super::error::Rule;
    // the tag's index is not the logical component given
    let mut st = super::new_store();
    let p = tuple_program(&mut st, false, "c", true);
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(e.rule, Rule::TypesTupleDependent, "{e:?}");
    assert!(
        format!("{e:?}").contains("operand has another type"),
        "{e:?}"
    );
    // an opened component keeps its type
    let mut st = super::new_store();
    let p = tuple_program_with(&mut st, false, "a", true, "Other");
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(e.rule, Rule::LogicTransport, "{e:?}");
    // logical components need the literal's type
    let mut st = super::new_store();
    let p = tuple_program(&mut st, false, "a", false);
    let e = super::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(e.rule, Rule::TypesTupleDependent, "{e:?}");
}

#[test]
fn a_dependent_tuple_snapshot_leaves_out_proofs() {
    let mut st = super::new_store();
    let p = tuple_program(&mut st, true, "a", true);
    let k = super::kernel::Kernel::new(&mut st, &p);
    let t = from_json::<super::Ty>(&mut st, dep_tuple_json(true));
    let shape = k.shape_of_ty(&mut st, &t).unwrap();
    let printed = format!("{:?}", super::terms::unfold_shape(&st, shape));
    assert!(printed.contains("Proof"), "{printed}");
}

#[test]
fn a_dependent_tuple_model_leaves_out_proofs() {
    let mut st = super::new_store();
    let p = tuple_program(&mut st, true, "a", true);
    let k = super::kernel::Kernel::new(&mut st, &p);
    let one = serde_json::json!({"nat": {"n": "1"}});
    let with = serde_json::json!({"tuple": {"elems": ["bool", {"logical": {"ty": {"ty": {
        "type": eq_json(nat_json(), one.clone(), one)}}}}], "proofs": [1]}});
    let with = from_json::<super::Ty>(&mut st, with);
    let without =
        from_json::<super::Ty>(&mut st, serde_json::json!({"tuple": {"elems": ["bool"]}}));
    let a = k.model_of_ty(&mut st, &with);
    let b = k.model_of_ty(&mut st, &without);
    assert!(a.is_some());
    assert_eq!(
        a.map(|t| terms::unfold(&st, t)),
        b.map(|t| terms::unfold(&st, t))
    );
}

#[test]
fn stored_integer_types_match_the_tree_at_every_width() {
    let mut st = super::new_store();
    for width in [0, 7, 8, 16, 32, 64, 128, 129] {
        for signed in [false, true] {
            let ty = super::kernel::int_ty(&mut st, width, signed);
            let expected = super::tree::int_ty(width, signed);
            assert_eq!(ty, super::tree::id(&mut st, &expected));
            let parts = super::kernel::int_parts(width, signed).map(|(d, _)| d);
            let definition = crate::runtime_model::integer_snapshot(width, signed).map(|(d, _)| d);
            assert_eq!(parts, definition);
        }
    }
}

#[test]
fn bound_dictionary_uses_fixed_models_in_declaration_order() {
    use super::{
        Bound, LogicalTy, TraitDecl, Ty, TyParam,
        kernel::{Kernel, assoc_name, dict_name, dict_ty, model_name},
        terms::mk,
    };
    let st = &mut super::new_store();
    let mut program = super::prelude().clone();
    let tr = TraitDecl {
        param_decls: vec![],
        marked_params: vec![],
        marked_assocs: vec![],
        name: "Family".into(),
        interface: mk::var(st, "interface"),
        assocs: vec!["First".into(), "Second".into()],
        assoc_params: vec![],
        params: vec![],
        indices: vec![],
        maybe_linear_assocs: vec![],
        lent_assocs: vec![],
        maybe_local: false,
        maybe_local_assocs: vec![],
        maybe_linear_params: vec![],
        maybe_local_params: vec![],
        copy_assocs: vec![],
        assoc_bounds: vec![],
        supers: vec![],
        super_dicts: vec![],
        members: vec![],
        defaults: vec![],
    };
    program.traits.push(tr.clone());
    let k = Kernel::new(st, &program);
    let me = mk::var(st, &model_name("T"));
    let fresh = |st: &mut Store, field| mk::var(st, &model_name(&assoc_name("T", "Family", field)));
    let first = fresh(st, "First");
    let second = fresh(st, "Second");
    let boolean = k.model_image(st, &Ty::Bool);
    for (bindings, expected) in [
        (vec![], vec![first, second]),
        (vec![("Second".into(), Ty::Bool)], vec![first, boolean]),
        (
            vec![
                ("Second".into(), Ty::Bool),
                ("First".into(), Ty::Param { name: "T".into() }),
            ],
            vec![me, boolean],
        ),
    ] {
        let scoped = k.scoped(vec![TyParam {
            byte_extent: false,
            any_level: false,
            phantom: false,
            name: "T".into(),
            maybe_linear: false,
            maybe_local: false,
            copy: false,
            literal: false,
            r#const: false,
            bounds: vec![Bound {
                r#trait: tr.name.clone().into(),
                args: super::List::new(),
                indices: super::List::new(),
                bindings: bindings.into(),
            }],
            maybe_foreign: false,
        }]);
        let context = scoped.scope_context(st);
        let (_, LogicalTy::Ty { r#type }) = context
            .iter()
            .find(|(x, _)| *x == dict_name("T", "Family"))
            .unwrap()
        else {
            panic!("missing dictionary type")
        };
        assert_eq!(*r#type, dict_ty(st, &tr, me, vec![], expected, vec![]));
    }
}

/// The dictionary of a trait's bound may name an associated type of a
/// supertrait, whose own slot comes after it: the scope has every type
/// before the dictionaries.
#[test]
fn a_dictionary_names_a_supertraits_associated_type() {
    use super::{
        Bound, TraitDecl, Ty, TyParam,
        kernel::{Kernel, assoc_name, dict_name, model_name},
        terms::mk,
    };
    let st = &mut super::new_store();
    let mut program = super::prelude().clone();
    let decl = |interface, assoc: &str, supers| TraitDecl {
        param_decls: vec![],
        marked_params: vec![],
        marked_assocs: vec![],
        name: String::new(),
        interface,
        assocs: vec![assoc.into()],
        assoc_params: vec![],
        params: vec![],
        indices: vec![],
        maybe_linear_assocs: vec![],
        lent_assocs: vec![],
        maybe_local: false,
        maybe_local_assocs: vec![],
        maybe_linear_params: vec![],
        maybe_local_params: vec![],
        copy_assocs: vec![],
        assoc_bounds: vec![],
        supers,
        super_dicts: vec![],
        members: vec![],
        defaults: vec![],
    };
    let interface = mk::var(st, "interface");
    let at = |name: &str, bindings| Bound {
        r#trait: name.into(),
        args: vec![].into(),
        indices: vec![].into(),
        bindings,
    };
    program.traits.push(TraitDecl {
        name: "Base".into(),
        ..decl(interface, "Key", vec![])
    });
    let key = |recv: &str| Ty::Assoc {
        r#trait: "Base".into(),
        name: "Key".into(),
        args: vec![Ty::Param { name: recv.into() }].into(),
        indices: vec![].into(),
        evidence: Default::default(),
    };
    program.traits.push(TraitDecl {
        name: "Sub".into(),
        ..decl(interface, "key", vec![at("Base", vec![].into())])
    });
    let k = Kernel::new(st, &program).scoped(vec![TyParam {
        byte_extent: false,
        any_level: false,
        phantom: false,
        maybe_foreign: false,
        name: "T".into(),
        r#const: false,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        literal: false,
        bounds: vec![at("Sub", vec![("key".into(), key("T"))].into())],
    }]);
    let context = k.scope_context(st);
    let place = |x: &str| context.iter().position(|(y, _)| y == x).unwrap();
    let named = model_name(&assoc_name("T", "Base", "Key"));
    let dict = place(&dict_name("T", "Sub"));
    let super::LogicalTy::Ty { r#type } = context[dict].1 else {
        panic!("missing dictionary type")
    };
    assert!(r#type.any_var(st, &|x| x == named));
    assert!(place(&named) < dict);
}

#[test]
fn shared_tuple_shapes_use_each_leaf_once_in_order() {
    fn show(g: &super::Grouped<'_, &&str>) -> String {
        match g {
            super::Grouped::Leaf(x) => x.to_string(),
            super::Grouped::Node { parts, .. } => {
                let parts: Vec<_> = parts.iter().map(show).collect();
                format!("({})", parts.join(","))
            }
        }
    }
    let group = |shape: &[usize], leaves: &[&str]| {
        super::group_places(shape, &[], leaves.iter()).map(|g| show(&g))
    };
    let leaves = ["a", "b", "a"];
    assert_eq!(
        group(&[0, 0, 2, 0, 2], &leaves).as_deref(),
        Some("((a,b),a)")
    );
    assert_eq!(
        group(&[0, 0, 0, 2, 2], &leaves).as_deref(),
        Some("(a,(b,a))")
    );
    for shape in [
        &[0, 0, 2][..],
        &[0, 0, 0, 4],
        &[0, 0, 0, 0, 4],
        &[0, 0, 0, 2],
    ] {
        assert_eq!(group(shape, &leaves), None);
    }
    assert_eq!(group(&[0], &["x"]), None);
}

#[test]
fn embedded_prelude_matches_lean_including_store_numbering() {
    let mut store = Store::new();
    let source = std::fs::read_to_string(corpus().join("prelude.json")).unwrap();
    let fresh: Program = terms::with_store(&mut store, || serde_json::from_str(&source)).unwrap();
    assert_eq!(store.write(), super::prelude_store().write());
    assert_eq!(
        fresh.definitions.names().collect::<Vec<_>>(),
        super::prelude().definitions.names().collect::<Vec<_>>()
    );
    assert_eq!(&fresh, super::prelude());
}
/// A stake in a field can depend on the model function as well as the
/// model type. An outer T must not capture the T of Grant<U>.
#[test]
fn field_indices_instantiate_the_model_function_of_the_argument() {
    use super::Ty;
    use super::kernel::Kernel;
    let mut st = super::new_store();
    let decl = serde_json::json!({
        "name": "Grant", "typeParams": [{"name":"T", "bounds": []}],
        "plain": false, "indices": [], "fields": [["claim", named_json("Claim", "T::model_of")]]
    });
    let mut p = Program::default();
    p.structs.push(from_json(&mut st, decl));
    p.structs.push(from_json(
        &mut st,
        serde_json::json!({
            "name":"Claim", "typeParams":[], "indices":[["reader", {"ty": {"type": {"sort": {"u": 1}}}}]], "plain":false,
            "fields":[["evidence", {"logical":{"ty":{"ty":{"type":var_json("reader")}}}}]]
        }),
    ));
    let p = super::snaps::with_snapshots(&mut st, &p, &Program::default());
    let k = Kernel::new(&mut st, &p);
    let root = super::tree::id(&mut st, &super::tree::var("g"));
    for argument in [Ty::Param { name: "U".into() }, Ty::Bool] {
        let want = k.model_fn(&mut st, &argument);
        let grant = Ty::Named {
            name: "Grant".into(),
            args: vec![argument].into(),
            indices: vec![].into(),
            evidence: Default::default(),
        };
        let snapshot = k.image(&mut st, &grant);
        assert!(!snapshot.any_var(&st, &|x| x == "T::model_of"));
        assert_eq!(
            snapshot.any_var(&st, &|x| x == "U::model_of"),
            want.any_var(&st, &|x| x == "U::model_of")
        );
        for fields in [
            k.fields_of(&mut st, &grant),
            k.fields_at_snapshot(&mut st, &grant, root),
        ] {
            let fields = fields.unwrap();
            let Ty::Named { indices, .. } = &fields[0].1 else {
                panic!()
            };
            assert_eq!(indices[..], [want]);
        }
    }
}

#[test]
fn growing_supertrait_cycles_are_rejected_by_name() {
    use super::{Bound, TraitDecl, Ty};

    // Also enter a mutual cycle through a trait outside it. Checking its
    // dictionary must terminate without blaming it for the cycle.
    for edges in [
        &[("Grow", "Grow")][..],
        &[("Entry", "Grow"), ("Grow", "Other"), ("Other", "Grow")],
    ] {
        let mut st = super::new_store();
        let mut p = Program::default();
        for &(name, parent) in edges {
            let mut decl: TraitDecl = from_json(
                &mut st,
                serde_json::json!({"name": name, "params": ["T"], "interface": var_json("iface")}),
            );
            let arg = Ty::Param { name: "T".into() };
            let arg = if name == "Grow" {
                Ty::Ptr {
                    target: Box::new(arg),
                }
            } else {
                arg
            };
            decl.supers.push(Bound {
                args: vec![arg].into(),
                ..Bound::new(parent)
            });
            if name == "Entry" {
                decl.super_dicts.push(decl.supers[0].clone());
            }
            p.traits.push(decl);
        }
        let e = super::check::check_program(&mut st, &p).unwrap_err();
        assert_eq!(e.rule, super::error::Rule::CheckTrait);
        assert_eq!(e.decl, "Grow");
        assert_eq!(e.detail, "Grow is its own supertrait");

        // The name-only query visits each trait once.
        let impls = super::kernel::Impls::new(&p, &[]);
        let names = impls.bound_closure(edges[0].0);
        assert!(
            names
                .iter()
                .map(|n| n.as_str())
                .eq(edges.iter().map(|e| e.0))
        );
    }
}

/// S<A: G<bool>> before G acquires its cyclic supertraits.
fn bounded_struct(st: &mut Store) -> Program {
    use serde_json::json;
    let mut p = Program::default();
    // A depth limit based on the number of traits still permits a large tree.
    for i in 0..10 {
        p.traits.push(from_json(
            st,
            json!({
                "name": format!("L{i}"), "interface": var_json("iface")
            }),
        ));
    }
    p.traits.push(from_json(
        st,
        json!({
            "name": "G", "params": ["T"], "interface": var_json("iface")
        }),
    ));
    p.structs.push(from_json(
        st,
        json!({
            "name": "S", "plain": true, "indices": [], "fields": [["x", "bool"]],
            "typeParams": [{"name": "A", "bounds": [{"trait": "G", "args": ["bool"]}]}]
        }),
    ));
    p
}

fn grow_supertraits(st: &mut Store, p: &mut Program) {
    use serde_json::json;
    let t = json!({"param": {"name": "T"}});
    let ptr = json!({"ptr": {"target": t}});
    let g = p.traits.find_mut(|t| t.name == "G").unwrap();
    g.supers = from_json(
        st,
        json!([
            {"trait": "G", "args": [ptr]},
            {"trait": "G", "args": [{"ptr": {"target": ptr}}]},
            {"trait": "G", "args": [{"slice": {"elem": t}}]}
        ]),
    );
}

fn assert_g_cycle(e: super::error::CoreError) {
    assert_eq!(e.rule, super::error::Rule::CheckTrait);
    assert_eq!(e.decl, "G");
    assert_eq!(e.detail, "G is its own supertrait");
}

#[test]
fn branching_cycle_before_struct_bounds() {
    let mut st = super::new_store();
    let mut p = bounded_struct(&mut st);
    grow_supertraits(&mut st, &mut p);
    assert_g_cycle(super::check::check_program(&mut st, &p).unwrap_err());
}

fn with_bounded_snapshot(st: &mut Store) -> Program {
    let p = bounded_struct(st).complete_after(st, super::prelude());
    assert!(p.snaps.iter().any(|s| s.name == "S"));
    p
}

#[test]
fn branching_cycle_before_snapshot_diagnostics() {
    let mut st = super::new_store();
    let mut p = with_bounded_snapshot(&mut st);
    grow_supertraits(&mut st, &mut p);
    assert_g_cycle(super::check::check_program(&mut st, &p).unwrap_err());
}

#[test]
fn branching_cycle_in_a_live_trait_edit() {
    use serde_json::json;
    let mut st = super::new_store();
    let library = super::kernel::LibraryKernel::admit(&mut st, super::prelude()).unwrap();
    let mut live = super::check::FillingSession::new(NewestFact, Some(&library));
    let mut p = with_bounded_snapshot(&mut st);
    // A shared client function enables the live replacement path.
    p.fns.push(from_json(
        &mut st,
        json!(["run", {
            "cAbi": false, "dropDef": false, "erased": false, "generic": [],
            "gives": [], "needs": [], "params": [], "result": "result",
            "results": 0, "typeParams": [], "ret": {"owned": {"ty": "bool"}}
        }]),
    ));
    p.bodies.push(from_json(
        &mut st,
        json!(["run", {"ret": {
            "gives": [], "o": {"const": {"c": {"bool": {"value": true}}}}
        }}]),
    ));
    p.share_clients();
    live.check_and_fill(&mut st, &mut p, 1).unwrap();
    let mut bad = p.clone();
    grow_supertraits(&mut st, &mut bad);
    assert_g_cycle(live.check_and_fill(&mut st, &mut bad, 1).unwrap_err());
    live.check_and_fill(&mut st, &mut p, 1).unwrap();
    assert!(live.sparse());
}

#[test]
fn moving_a_trait_remaps_the_supertrait_dictionary() {
    use super::ids::Moved;
    use super::terms::mk;
    let mut from = super::new_store();
    let mut into = super::new_store();
    let mut decl: super::TraitDecl = from_json(
        &mut from,
        serde_json::json!({
            "name": "PlaceMut", "interface": var_json("iface"),
            "superDicts": [{"trait": "Place", "args": [], "indices": [var_json("location")],
                "bindings": [["Snapshot", {"logical":{"ty":{"ty":{"type":var_json("receiver")}}}}]]}]
        }),
    );
    for name in ["other", "not_location", "not_receiver"] {
        mk::var(&mut into, name);
    }
    decl.ids(&mut Moved::new(&from, &mut into));
    let bound = &decl.super_dicts[0];
    assert_eq!(bound.indices[..], [mk::var(&mut into, "location")]);
    assert_eq!(
        bound.bindings[0].1,
        super::Ty::logical(super::LogicalTy::Ty {
            r#type: mk::var(&mut into, "receiver")
        })
    );
}

/// [`TmTree::map`] counts the binders around each part, a record shape's
/// earlier fields among them, and shares what it leaves.
#[test]
fn a_mapped_tree_counts_binders_and_shares_the_rest() {
    use super::tree::{Part, app, bound, lam, var};
    use super::{ShapeTree, TmTree};
    let field = |t| ShapeTree::Scalar {
        r#type: Arc::new(t),
    };
    let term = |a: TmTree, b: TmTree, c: TmTree, d: TmTree| TmTree::Record {
        s: Arc::new(ShapeTree::Record {
            name: "S".into(),
            fields: vec![("a".into(), field(a)), ("b".into(), field(b))],
        }),
        values: vec![c, lam(var("y"), d)],
    };
    let x = || var("x");
    let mapped = term(x(), x(), x(), x()).map(3, &mut |t, d| match t {
        TmTree::Var { x } if x == "x" => Part::Is(Some(bound(d))),
        _ => Part::Within,
    });
    assert_eq!(mapped, term(bound(3), bound(4), bound(3), bound(4)));

    let t = app(app(var("f"), var("y")), x());
    let TmTree::App { f, .. } = &t else {
        unreachable!("an application")
    };
    let TmTree::App { f: kept, a } = t.subst(&[("x".into(), var("z"))]) else {
        unreachable!("an application stays one")
    };
    assert!(Arc::ptr_eq(f, &kept));
    assert_eq!(*a, var("z"));
}

#[test]
fn changing_cell_records_is_erased_and_consumes_only_permissions() {
    use super::{FnResult, FnSig, Intrinsic, MemOp, Mode, Ty};
    use serde_json::json;

    let mut st = super::new_store();
    let token = json!({"tuple": {"elems": []}});
    let mut sig: FnSig = from_json(
        &mut st,
        json!({
            "typeParams": [{"name":"T", "bounds":[]}, {"name":"U", "bounds":[]}],
            "generic": [], "params": [["g", ["val", token]]], "needs": [],
            "ret": {"owned": {"ty": token}}, "result": "result", "gives": [],
            "cAbi": false, "dropDef": false, "erased": true,
        }),
    );
    let ok = |op, s: &FnSig| {
        super::check::intrinsic_ok(
            Intrinsic::Mem { op },
            s,
            &mut |t| t == &Ty::unit(),
            None,
            &|_| None,
        )
    };
    assert!(ok(MemOp::CoerceCells, &sig));
    assert!(!ok(MemOp::Recast, &sig));
    sig.erased = false;
    assert!(!ok(MemOp::CoerceCells, &sig));
    sig.erased = true;
    sig.params.push(("rest".into(), (Mode::Val, Ty::unit())));
    sig.ret = FnResult::Owned {
        ty: Ty::Tuple {
            elems: vec![Ty::unit(), Ty::unit()].into(),
            proofs: vec![].into(),
        },
    };
    assert!(ok(MemOp::Recast, &sig));
    assert!(!ok(MemOp::CoerceCells, &sig));
    sig.params[0].1.0 = Mode::Shr;
    assert!(!ok(MemOp::Recast, &sig));
    sig.params[0].1 = (Mode::Val, Ty::Bool);
    assert!(!ok(MemOp::Recast, &sig));
    sig.params[0].1.1 = Ty::unit();
    sig.ret = FnResult::Owned {
        ty: Ty::Tuple {
            elems: vec![Ty::unit(), Ty::Bool].into(),
            proofs: vec![].into(),
        },
    };
    assert!(!ok(MemOp::Recast, &sig));
}

#[test]
fn snapshot_replay_checks_the_same_equations_for_stored_and_written_terms() {
    use super::{kernel::Kernel, snaps};
    let mut st = super::new_store();
    let mut p = Program::default();
    let nat = serde_json::json!({"logical": {"ty": {"ty": {"type": nat_json()}}}});
    p.structs.push(from_json(
        &mut st,
        serde_json::json!({"name": "Pair", "typeParams": [], "indices": [], "plain": true,
            "fields": [["a", nat], ["b", nat]]}),
    ));
    let p = snaps::with_snapshots(&mut st, &p, &Program::default());
    assert_eq!(p.snaps.len(), 1);
    let a = p
        .definitions
        .position(&snaps::get_name("Pair", "a"))
        .unwrap();
    let b = p
        .definitions
        .position(&snaps::get_name("Pair", "b"))
        .unwrap();
    assert!(p.definitions[a].value.is_stored());
    let mut written = p.clone();
    written.definitions[a].value = (*p.definitions[a].value).clone().into();
    written.definitions[b].value = (*p.definitions[b].value).clone().into();
    written.inductives[0].ctors[0].r#type = (*p.inductives[0].ctors[0].r#type).clone().into();
    let mut checks = |program: &Program| {
        let k = Kernel::of_types(program);
        snaps::checked(&k, &mut st, program, 0..program.snaps.len()).is_ok()
    };
    for original in [p, written] {
        assert!(checks(&original));
        let mut changed = original.clone();
        changed.definitions[a].value = original.definitions[b].value.clone();
        assert!(!checks(&changed));
        let mut changed = original.clone();
        changed.definitions[a].opaque_body = true;
        assert!(!checks(&changed));
        let mut changed = original.clone();
        changed.inductives[0].ctors[0].r#type = original.inductives[0].r#type.clone();
        assert!(!checks(&changed));
        let mut changed = original.clone();
        changed.inductives[0].ctors.clear();
        assert!(!checks(&changed));
        let mut changed = original.clone();
        changed.inductives.push(original.inductives[0].clone());
        assert!(!checks(&changed));
    }
}

#[test]
fn implementation_overlap_keeps_the_two_binder_scopes_disjoint() {
    use serde_json::{Value, json};

    let mut store = super::new_store();
    let mut head = |binder: &str, receiver: Value, argument: Value| -> super::Impl {
        from_json(
            &mut store,
            json!({
                "trait": "Relation",
                "witness": var_json("w"),
                "typeParams": [{"name": binder, "bounds": []}],
                "ty": receiver,
                "args": [argument],
            }),
        )
    };
    let left = head("T'", json!({"param": {"name": "T'"}}), json!("bool"));
    let right = head("T", json!("char"), json!({"param": {"name": "T"}}));

    let k = super::kernel::Kernel::new(&mut store, super::prelude());
    let mut overlap = |i, j| super::overlap::impls_overlap(&k, &mut store, i, j);
    assert!(overlap(&left, &right));
    assert!(overlap(&right, &left));
}

/// The program emitted by TypeLevelTests.lean. The argument disappears
/// completely on substitution, so checking only the signature misses it.
#[test]
fn ghost_argument_needs_a_mark() {
    let json: serde_json::Value =
        serde_json::from_str(include_str!("ghost-argument.json")).unwrap();
    for marked in [true, false] {
        let mut json = json.clone();
        json["fns"][0][1]["typeParams"][0]["anyLevel"] = marked.into();
        let mut st = super::new_store();
        let p: Program = from_json(&mut st, json);
        let result = super::check::check_program(&mut st, &p);
        if marked {
            result.unwrap()
        } else {
            assert_eq!(result.unwrap_err().rule, super::error::Rule::LevelCheck)
        }
    }
}

#[test]
fn marked_parameters_bind_independent_snapshot_and_model_levels() {
    use super::kernel::{Kernel, model_name};
    use super::terms::mk;
    let mut json: serde_json::Value =
        serde_json::from_str(include_str!("ghost-argument.json")).unwrap();
    // The context of a parameter names its layout and the bytes that
    // memory stores for it, which the prelude declares.
    let prelude = read(&corpus().join("prelude.json"));
    for kind in ["inductives", "definitions"] {
        let own = json[kind].as_array_mut().unwrap();
        for d in prelude[kind].as_array().unwrap() {
            if own.iter().all(|o| o["name"] != d["name"]) {
                own.push(d.clone());
            }
        }
    }
    let mut st = super::new_store();
    let p: Program = from_json(&mut st, json);
    let q = p.fns[0].1.type_params[0].clone();
    let mut small = q.clone();
    small.any_level = false;
    let k = Kernel::new(&mut st, &p);
    let under = k.scoped(vec![q.clone()]);
    let snap = mk::var(&mut st, "T");
    let model = mk::var(&mut st, &model_name("T"));
    let u = st.level_param(0).unwrap();
    let v = st.level_param(1).unwrap();
    assert_eq!(under.sort_of(&mut st, &[], &snap), Some(u));
    assert_eq!(under.sort_of(&mut st, &[], &model), Some(v));
    assert!(under.levels_ok(&mut st, &[], std::slice::from_ref(&q), &[q.arg()]));
    assert!(!under.levels_ok(&mut st, &[], std::slice::from_ref(&small), &[q.arg()]));
    let plain = k.scoped(vec![small]);
    assert_eq!(plain.sort_of(&mut st, &[], &model), Some(1));
    assert_eq!(under.sort_of(&mut st, &[], &model), Some(v));
}

#[test]
fn an_interface_takes_the_marked_models_in_order() {
    use super::kernel::Kernel;
    use super::terms::mk;
    let mut st = super::new_store();
    let p: Program = from_json(
        &mut st,
        serde_json::from_str(include_str!("ghost-argument.json")).unwrap(),
    );
    let trait_decl: super::TraitDecl = from_json(
        &mut st,
        serde_json::json!({
            "name":"Charter","assocs":["Stake"], "params":["Index"],
            "markedParams":["Self"], "markedAssocs":["Stake"],
            "interface":{"const":{"name":"Family","levels":[{"param":{"index":0}},{"param":{"index":1}}]}}
        }),
    );
    let rec = mk::c(&mut st, "Rec", &[]);
    let nat = mk::c(&mut st, "Nat", &[]);
    let k = Kernel::new(&mut st, &p);
    let at = k
        .interface_at(&mut st, &trait_decl, &[rec, nat, nat], &[])
        .unwrap();
    assert_eq!(at, mk::c(&mut st, "Family", &[2, 1]));
    let at = k
        .interface_at(&mut st, &trait_decl, &[nat, nat, rec], &[])
        .unwrap();
    assert_eq!(at, mk::c(&mut st, "Family", &[1, 2]));
}

#[test]
fn snapshot_projections_use_the_level_of_each_field_under_prior_binders() {
    use super::snaps::SnapDecl;
    use super::terms::mk;
    use crate::proof_kernel::CheckedLogicEnv;
    let mut st = super::new_store();
    let p = Program::default();
    let mut params = vec![];
    let mut fields = vec![];
    // The unused model of the first parameter leaves a gap at index 1.
    for (x, index) in [("A", 0), ("B", 2)] {
        let u = st.level_param(index).unwrap();
        let r#type = mk::sort(&mut st, u);
        params.push((x.to_string(), super::LogicalTy::Ty { r#type }));
        let var = mk::var(&mut st, x);
        fields.push((x.to_string(), mk::scalar(&mut st, var)));
    }
    let d = SnapDecl {
        name: "Pair".into(),
        params,
        variants: vec![("mk".into(), mk::record_shape(&mut st, "mk", &fields))],
        group: vec![],
        is_struct: true,
        recursive: false,
        level: 1,
    };
    let made = d.inductive(&mut st, p.types(), None).unwrap();
    assert_eq!(made.inductive.level_params, 3);
    let defs = d.get_defs(&mut st, &made);
    assert_eq!(defs.len(), 2);
    let mut env = CheckedLogicEnv::with_inductives_in(&mut st, &[made.inductive], vec![]).unwrap();
    env.with_store(&mut st, |e| {
        for def in defs {
            assert_eq!(def.level_params, 3);
            e.admit(def).unwrap();
        }
    });
}
