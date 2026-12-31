//! Exercise the serialized boundary, including states no source program
//! should produce. Keep these independent of the model's generated verdicts.
use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use serde_json::{Value, json};

fn cycle() -> Value {
    let mut fixture: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/erased-calls-cycle.reject.json"
    ))
    .unwrap();
    fixture["program"].take()
}

fn read(st: &mut Store, value: Value) -> c::Program {
    c::terms::with_store(st, || serde_json::from_value(value).unwrap())
}

fn rejected(value: Value, reason: &str) {
    let mut st = c::new_store();
    let p = read(&mut st, value).after(c::prelude());
    refused(&mut st, &p, reason);
}

fn refused(st: &mut Store, p: &c::Program, reason: &str) {
    let error = c::check::check_program(st, p).unwrap_err().to_string();
    assert!(error.contains(reason), "{error}");
}

#[test]
fn data_declarations_share_a_single_type_namespace() {
    let mut clean = cycle();
    for group in ["fns", "bodies", "erasedFns"] {
        clean[group] = json!([]);
    }
    let record = json!({"name":"Item","typeParams":[],"indices":[],"fields":[],"plain":true});
    let choice = json!({"name":"Item","typeParams":[],"variants":[["Some",["bool"]]]});
    let union = json!({"name":"Item","typeParams":[],"variants":[["Other",["char"]]],"union":true});
    let declarations = [("structs", record), ("enums", choice), ("enums", union)];
    for (left, a) in &declarations {
        for (right, b) in &declarations {
            let mut p = clean.clone();
            p[*left].as_array_mut().unwrap().push(a.clone());
            let mut distinct = b.clone();
            distinct["name"] = json!("OtherModule::Item");
            p[*right].as_array_mut().unwrap().push(distinct);
            let mut st = c::new_store();
            let program = read(&mut st, p.clone()).after(c::prelude());
            c::check::check_program(&mut st, &program).unwrap();

            *p[*right].as_array_mut().unwrap().last_mut().unwrap() = b.clone();
            let mut st = c::new_store();
            let program = read(&mut st, p).after(c::prelude());
            let fail = c::check::check_program(&mut st, &program).unwrap_err();
            assert_eq!(fail.rule.id(), "core.syntax.decls");
            assert_eq!(fail.decl, "Item");
            assert!(fail.detail.contains("duplicate type declaration"));
        }
    }
}

#[test]
fn declaration_order_cannot_choose_the_signature_or_body() {
    let mut p = cycle();
    let mut other = p["fns"][0].clone();
    other[1]["ret"] = json!({"owned":{"ty":"bool"}});
    p["fns"].as_array_mut().unwrap().push(other);
    rejected(p.clone(), "duplicate function signature");
    p["fns"].as_array_mut().unwrap().reverse();
    rejected(p, "duplicate function signature");

    let mut p = cycle();
    let body = p["bodies"][0].clone();
    p["bodies"].as_array_mut().unwrap().push(body);
    rejected(p, "duplicate function body");

    let mut p = cycle();
    p["erasedFns"][0][0] = p["fns"][0][0].clone();
    rejected(p, "duplicate function signature");
}

#[test]
fn inline_and_ordinary_functions_share_lookup_but_not_body_slots() {
    let mut p = cycle();
    let mut st = c::new_store();
    let program = read(&mut st, p.clone()).after(c::prelude());
    let kernel = c::kernel::Kernel::new(&mut st, &program);
    for (name, erased) in [("worker", true), ("main", false)] {
        let sig = kernel
            .sig(&mut st, &c::Callee::Fn { g: name.into() }, &[])
            .unwrap();
        assert_eq!(sig.erased, erased, "{name}");
    }
    p["bodies"][0][0] = p["erasedFns"][0][0].clone();
    rejected(p, "a body with no signature");
}

#[test]
fn erased_cycles_do_not_depend_on_body_storage() {
    let mut p = cycle();
    rejected(p.clone(), "fn.erase.body");
    let entry = p["erasedFns"].as_array_mut().unwrap().pop().unwrap();
    p["fns"]
        .as_array_mut()
        .unwrap()
        .push(json!([entry[0], entry[1][0]]));
    p["bodies"]
        .as_array_mut()
        .unwrap()
        .push(json!([entry[0], entry[1][1]]));
    rejected(p, "fn.erase.body");
}

struct Intro;
impl c::check::Search for Intro {
    fn solve(
        &self,
        _: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        _: &[(String, c::LogicalTy)],
        _: &c::LogicalTy,
    ) -> Option<c::Tm> {
        Some(c::terms::mk::c(st, "True.intro", &[]))
    }
}

#[test]
fn filled_erased_step_replays_in_a_new_store_without_search() {
    let mut st = c::new_store();
    let mut p = cycle();
    let mut sig = p["fns"][0][1].clone();
    sig["ret"] = json!({"owned":{"ty":{"tuple":{"elems":[]}}}});
    sig["erased"] = json!(true);
    sig["needs"] = json!([]);
    sig["params"] = json!([]);
    sig["gives"] = json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
    let body =
        json!({"ret":{"o":{"const":{"c":"unit"}},"gives":[{"term":{"t":{"hole":{"id":0}}}}]}});
    // Use the same hole id in all three locations. Each body must
    // receive its own fills, including the erased ordinary declaration.
    let mut runtime = sig.clone();
    runtime["erased"] = json!(false);
    p["fns"] = json!([["run", runtime], ["proof", sig]]);
    p["bodies"] = json!([["proof", body], ["run", body]]);
    p["erasedFns"] = json!([["step", [sig, body]]]);
    let p = read(&mut st, p);
    let full = p.clone().after(c::prelude());
    assert!(c::check::check_program(&mut st, &full).is_err());
    let fills = c::check::check_program_with(&mut st, &full, Some(&Intro)).unwrap();
    assert_eq!(fills.len(), 3);
    let sealed = p.filled(&mut st, &fills);
    let mut in_place = full.clone();
    c::check::check_and_fill(&mut st, &mut in_place, &Intro, None, 2).unwrap();
    assert_eq!(in_place, sealed.clone().after(c::prelude()));
    let value = c::terms::with_store(&mut st, || serde_json::to_value(&sealed).unwrap());
    let mut fresh = c::new_store();
    let replay = read(&mut fresh, value).after(c::prelude());
    c::check::check_program(&mut fresh, &replay).unwrap();
    let mut live = c::check::Session::default();
    let filled = sealed.after(c::prelude());
    assert_eq!(live.check(&mut st, &filled, 2).unwrap(), 0);
    assert_eq!(
        live.check(&mut st, &filled, 1).unwrap(),
        filled.bodies.len() + filled.erased_fns.len()
    );
    // Reintroducing the hole in the erased row invalidates the environment
    // even when every ordinary body matches the last successful revision.
    let mut damaged = filled;
    damaged.erased_fns = full.erased_fns;
    assert!(live.check(&mut st, &damaged, 2).is_err());
}

#[test]
fn slice_length_and_its_proof_use_the_checked_target() {
    let program = include_str!(
        "../../../../litmus-chapter13/sequence-contents-a-slice-s-len-is-its-list-s-length.accept.json"
    );
    for target in [32, 64] {
        for width in [32, 64] {
            // Instantiate the reference theorem at the chosen width too:
            // changing just the local storage type would miss a stale proof.
            let mut fixture: Value =
                serde_json::from_str(&program.replace("u64.fits", &format!("u{width}.fits")))
                    .unwrap();
            let mut p = fixture["program"].take();
            p["pointerWidth"] = json!(target);
            let sig = p["fns"].as_array_mut().unwrap().last_mut().unwrap();
            assert_eq!(sig[0], "main");
            sig[1]["ret"]["owned"]["ty"]["int"]["width"] = json!(width);
            let body = p["bodies"].as_array_mut().unwrap().last_mut().unwrap();
            assert_eq!(body[0], "main");
            body[1]["var"]["ty"]["int"]["width"] = json!(width);
            let mut st = c::new_store();
            let p = read(&mut st, p).complete_after(&mut st, c::prelude());
            // A malformed usize is rejected at admission. Check the assignment
            // separately so that earlier error cannot mask a stale proof.
            let admission = c::check::check_program(&mut st, &p);
            let k = c::kernel::Kernel::new(&mut st, &p);
            let (_, sig) = p.fns.iter().find(|(n, _)| n == "main").unwrap();
            let body = p.bodies.find("main").unwrap().read().into_owned();
            let assignment = c::check::check_fn(&k, &mut st, sig, &body);
            if target == width {
                admission.unwrap();
                assignment.unwrap();
            } else {
                assert_eq!(admission.unwrap_err().rule.id(), "core.syntax.types");
                assert_eq!(assignment.unwrap_err().rule.id(), "core.check.assign");
            }
        }
    }
    let mut p = cycle();
    p["pointerWidth"] = json!(17);
    rejected(p, "unsupported pointer width");
}

#[test]
fn library_definitions_are_rebound_after_client_inductives() {
    use proverb_core::proof_kernel::{Inductive, Term};
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut st = Store::over_sealed(std::sync::Arc::new(st));
    let mut client = c::Program::default();
    client.inductives.push(Inductive {
        level_params: 0,
        name: "ClientOnly".into(),
        params: 0,
        r#type: Term::Sort { level: 1.into() }.into(),
        ctors: vec![],
        after: None,
        group: vec![],
    });
    let p = client.clone().after(c::prelude());
    c::check::check_program_over(&mut st, &p, None, &library).unwrap();
    client.inductives.make_mut()[0].name = c::prelude().definitions[0].name.clone();
    let p = client.after(c::prelude());
    let error = c::check::check_program_over(&mut st, &p, None, &library).unwrap_err();
    assert!(
        error.to_string().contains("duplicate logical definition"),
        "{error}"
    );
}

/// The library's levels are not judged again, a client's are.
#[test]
fn a_client_of_a_stored_library_has_its_levels_checked() {
    for marked in [true, false] {
        let mut st = c::new_store();
        let mut fixture: Value =
            serde_json::from_str(include_str!("../src/chapter13/ghost-argument.json")).unwrap();
        fixture["fns"][0][1]["typeParams"][0]["anyLevel"] = marked.into();
        // The library is the program without its two functions.
        let mut without = fixture.clone();
        without["fns"] = json!([]);
        without["bodies"] = json!([]);
        let mut base = read(&mut st, without);
        c::check::check_program(&mut st, &base).unwrap();
        base.freeze();
        let library = c::kernel::LibraryKernel::admit(&mut st, &base).unwrap();
        let mut st = Store::over_sealed(std::sync::Arc::new(st));
        let client = read(&mut st, fixture);
        let result = c::check::check_program_over(&mut st, &client, None, &library);
        if marked {
            result.unwrap();
        } else {
            let rule = result.unwrap_err().rule;
            assert_eq!(rule, proverb_core::chapter13::error::Rule::LevelCheck);
        }
    }
}

#[test]
fn cached_library_requires_its_declarations_and_store() {
    let mut st = c::new_store();
    let mut fixture: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/sequence-contents-a-slice-s-len-is-its-list-s-length.accept.json"
    )).unwrap();
    let mut base = read(&mut st, fixture["program"].take()).complete_after(&mut st, c::prelude());
    c::check::check_program(&mut st, &base).unwrap();
    base.freeze();
    let library = c::kernel::LibraryKernel::admit(&mut st, &base).unwrap();
    let mut st = Store::over_sealed(std::sync::Arc::new(st));
    let p = c::Program::default().after(&base);
    c::check::check_program_over(&mut st, &p, None, &library).unwrap();
    let mismatch = |st: &mut Store, p: &c::Program| {
        let err = c::check::check_program_over(st, p, None, &library).unwrap_err();
        assert!(err.to_string().contains("does not extend"), "{err}");
    };
    mismatch(&mut c::new_store(), &p);
    let mut altered = p.clone();
    altered
        .bodies
        .replace(0, &p.bodies.read(p.bodies.len() - 1));
    mismatch(&mut st, &altered);
    let mut altered = p.clone();
    altered.definitions.make_mut()[0].opaque_body ^= true;
    mismatch(&mut st, &altered);

    // A client implementation is new even if all its methods refer to
    // library functions. It still has to name an actual trait.
    let mut client = p;
    client.impls.push(c::Impl {
        name: "client_impl".into(),
        r#trait: "UnknownTrait".into(),
        ty: c::Ty::Bool,
        members: vec![("run".into(), "main".into())],
        witness: c::terms::mk::c(&mut st, "True", &[]),
        type_params: vec![],
        indices: vec![],
        args: vec![],
        trait_indices: vec![],
        assoc_tys: vec![],
        supers: vec![],
        argument_evidence: vec![],
        assoc_evidence: vec![],
        member_evidence: vec![],
        assoc_binders: vec![],
    });
    let err = c::check::check_program_over(&mut st, &client, None, &library).unwrap_err();
    assert!(err.to_string().contains("no trait UnknownTrait"), "{err}");
}

fn two_bool_functions() -> Value {
    let mut p = cycle();
    let mut sig = p["fns"][0][1].clone();
    sig["ret"] = json!({"owned":{"ty":"bool"}});
    sig["needs"] = json!([]);
    sig["params"] = json!([]);
    sig["gives"] = json!([]);
    sig["erased"] = json!(false);
    let body = json!({"ret":{"o":{"const":{"c":{"bool":{"value":true}}}},"gives":[]}});
    p["erasedFns"] = json!([]);
    p["fns"] = json!([["a", sig], ["b", sig]]);
    p["bodies"] = json!([["a", body], ["b", body]]);
    p
}

#[test]
fn opaque_values_must_pass_admission_before_reusing_their_clients() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;

    let mut st = c::new_store();
    let mut local = read(&mut st, two_bool_functions());
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    local.definitions.push(Definition {
        level_params: 0,
        name: "hidden".into(),
        r#type: term("Bool"),
        value: term("Bool.true"),
        opaque_body: true,
    });
    let mut session = c::check::Session::default();
    for (opaque, value, reuse) in [
        (true, "Bool.true", false),
        (true, "Bool.false", true),
        (true, "True.intro", false),
        (true, "Bool.true", true),
        (false, "Bool.true", false),
        (false, "Bool.false", false),
        (true, "Bool.false", false),
    ] {
        local.definitions[0].opaque_body = opaque;
        local.definitions[0].value = term(value);
        let p = local.clone().after(c::prelude());
        let fresh = c::check::check_program(&mut st, &p);
        let live = session.check(&mut st, &p, 2);
        if value == "True.intro" {
            assert_eq!(live.unwrap_err(), fresh.unwrap_err());
            // A failed candidate never replaces the successful admission.
            local.definitions[0].value = term("Bool.false");
            let repaired = local.clone().after(c::prelude());
            session.check(&mut st, &repaired, 1).unwrap();
            assert!(session.admission_reused());
            continue;
        }
        fresh.unwrap();
        assert!(!session.admission_reused());
        let total = p.bodies.len() + p.erased_fns.len();
        assert_eq!(live.unwrap(), if reuse { total } else { 0 });
        assert_eq!(
            session
                .changes()
                .is_some_and(|delta| delta.declarations_reused),
            reuse
        );
    }
}

#[test]
fn logical_replay_tracks_the_visible_tail_across_storage_changes() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;
    let mut st = c::new_store();
    let mut session = c::check::Session::default();
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let mut p = read(&mut st, two_bool_functions()).after(c::prelude());
    let first = p.definitions.len();
    for name in ["hidden", "tail"] {
        p.definitions.push(Definition {
            level_params: 0,
            name: name.into(),
            r#type: term("Bool"),
            value: term("Bool.true"),
            opaque_body: true,
        });
    }
    let mut run = |p: &c::Program, exact, visible| {
        c::check::check_program(&mut st, p).unwrap();
        let reused = session.check(&mut st, p, 1).unwrap();
        assert_eq!(session.admission_reused(), exact);
        assert_eq!(reused > 0, visible);
    };
    run(&p, false, false);
    p.definitions.freeze();
    run(&p, true, true);
    let original = p.clone();
    p.definitions.make_mut()[first].value = term("Bool.false");
    run(&p, false, true);
    p.definitions.make_mut().pop();
    run(&p, false, false);
    run(&original, false, false);
    p.definitions.make_mut()[first].value = term("Bool.false");
    run(&p, false, false);
    run(&p, true, true);
}

#[test]
fn runtime_interfaces_and_reserved_logic_names_have_different_dependencies() {
    let mut st = c::new_store();
    let mut session = c::check::Session::default();
    let mut p = read(&mut st, two_bool_functions()).after(c::prelude());
    session.check(&mut st, &p, 1).unwrap();
    assert!(!session.admission_reused());
    p.fns.push((
        "another".into(),
        p.fns.iter().find(|(n, _)| n == "a").unwrap().1.clone(),
    ));
    c::check::check_program(&mut st, &p).unwrap();
    // A function that no body calls leaves every judgment as it was.
    let bodies = p.bodies.len() + p.erased_fns.len();
    assert_eq!(session.check(&mut st, &p, 2).unwrap(), bodies);
    let changes = session.changes().unwrap();
    assert!(!changes.declarations_reused);
    assert_eq!(
        changes.previous_signatures,
        [(p.fns.len() - 1, None)],
        "the new position, where nothing stood"
    );
    assert!(session.admission_reused());
    p.reserved.push("ExtraReservedName".into());
    c::check::check_program(&mut st, &p).unwrap();
    session.check(&mut st, &p, 1).unwrap();
    assert!(!session.admission_reused());
    session.check(&mut st, &p, 2).unwrap();
    assert!(session.admission_reused());
}

#[test]
fn live_reuse_requires_identical_interfaces_and_store_ancestry() {
    let mut st = c::new_store();
    let mut p = two_bool_functions();
    let mut session = c::check::Session::default();
    let check = |st: &mut Store, cache: &mut c::check::Session, p: Value, jobs| {
        let p = read(st, p).after(c::prelude());
        cache.check(st, &p, jobs)
    };
    assert_eq!(check(&mut st, &mut session, p.clone(), 2).unwrap(), 0);
    let total = check(&mut st, &mut session, p.clone(), 1).unwrap();
    assert!(total >= 2);
    p["bodies"][1][1]["ret"]["o"]["const"]["c"]["bool"]["value"] = json!(false);
    assert_eq!(
        check(&mut st, &mut session, p.clone(), 2).unwrap(),
        total - 1
    );
    assert!(session.changes().unwrap().declarations_reused);
    assert!(session.admission_reused());
    let mut removed = p.clone();
    removed["bodies"].as_array_mut().unwrap().pop();
    assert_eq!(check(&mut st, &mut session, removed, 1).unwrap(), total - 1);
    assert!(!session.changes().unwrap().declarations_reused);
    assert!(session.admission_reused());
    assert_eq!(
        check(&mut st, &mut session, p.clone(), 2).unwrap(),
        total - 1
    );
    assert!(!session.changes().unwrap().declarations_reused);
    let mut invalid = p.clone();
    invalid["bodies"][0][1]["ret"]["o"]["const"]["c"] = json!("unit");
    let err = check(&mut st, &mut session, invalid.clone(), 2).unwrap_err();
    let eager = read(&mut st, invalid).after(c::prelude());
    assert_eq!(err, c::check::check_program(&mut st, &eager).unwrap_err());
    assert_eq!(check(&mut st, &mut session, p.clone(), 2).unwrap(), total);
    let mut changed = p.clone();
    changed["fns"][0][1]["ret"] = json!({"owned":{"ty":{"tuple":{"elems":[]}}}});
    assert!(check(&mut st, &mut session, changed, 2).is_err());
    // Reordering bodies preserves identity. A successful edit under a
    // sealed extension must pin the new layer, even for a one-body delta.
    p["bodies"].as_array_mut().unwrap().reverse();
    assert_eq!(check(&mut st, &mut session, p.clone(), 1).unwrap(), total);
    let base = std::sync::Arc::new(st);
    let mut left = Store::over_sealed(base.clone());
    let mut right = Store::over_sealed(base);
    p["bodies"][0][1]["ret"]["o"]["const"]["c"]["bool"]["value"] = json!(true);
    assert_eq!(
        check(&mut left, &mut session, p.clone(), 1).unwrap(),
        total - 1
    );
    assert_eq!(check(&mut left, &mut session, p.clone(), 1).unwrap(), total);
    assert_eq!(check(&mut right, &mut session, p.clone(), 1).unwrap(), 0);
    assert!(session.changes().is_none());
    assert!(!session.admission_reused());
    assert_eq!(check(&mut c::new_store(), &mut session, p, 2).unwrap(), 0);
}

#[test]
fn replay_still_checks_cycles_introduced_by_an_ordinary_body() {
    // Keep the worker's signature fixed. In the ordinary body table
    // changing its contents alone must not invalidate the environment.
    let mut fixture: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/erased-calls-forward.accept.json"
    ))
    .unwrap();
    let mut good = fixture["program"].take();
    let worker = good["erasedFns"].as_array_mut().unwrap().pop().unwrap();
    good["fns"]
        .as_array_mut()
        .unwrap()
        .push(json!([worker[0], worker[1][0]]));
    good["bodies"]
        .as_array_mut()
        .unwrap()
        .push(json!([worker[0], worker[1][1]]));
    let mut bad = good.clone();
    let cyclic = cycle();
    assert_eq!(cyclic["erasedFns"][0][1][0], worker[1][0]);
    bad["bodies"].as_array_mut().unwrap().last_mut().unwrap()[1] =
        cyclic["erasedFns"][0][1][1].clone();
    let mut st = c::new_store();
    let good = read(&mut st, good).after(c::prelude());
    let bad = read(&mut st, bad).after(c::prelude());
    let eager = c::check::check_program(&mut st, &bad).unwrap_err();
    assert!(eager.to_string().contains("fn.erase.body"));
    for jobs in [1, 4] {
        let mut session = c::check::Session::default();
        assert_eq!(session.check(&mut st, &good, jobs).unwrap(), 0);
        let reused = session.check(&mut st, &good, jobs).unwrap();
        assert!(session.changes().unwrap().declarations_reused);
        assert!(session.changes().unwrap().erased_graph_reused);
        assert_eq!(session.check(&mut st, &bad, jobs).unwrap_err(), eager);
        assert_eq!(session.check(&mut st, &good, jobs).unwrap(), reused);
    }
}

#[test]
fn a_changed_initializer_requires_declaration_validation_before_publication() {
    let mut st = c::new_store();
    let mut live = c::check::Session::default();
    let mut p = cycle();
    p["bodies"] = json!([]);
    p["erasedFns"] = json!([]);
    p["fns"] = json!([]);
    for init in [
        json!({"const":{"c":{"bool":{"value":true}}}}),
        json!({"const":{"c":"unit"}}),
        json!({"const":{"c":{"bool":{"value":false}}}}),
    ] {
        p["statics"] = json!([
            {"name":"unchanged", "ty":"bool", "init":{"const":{"c":{"bool":{"value":true}}}}},
            {"name":"flag", "ty":"bool", "init":init}
        ]);
        let current = read(&mut st, p.clone()).after(c::prelude());
        let cold = c::check::check_program(&mut st, &current);
        assert_eq!(cold.is_err(), init["const"]["c"] == "unit");
        let result = live.check(&mut st, &current, 2);
        assert_eq!(result.map(|_| ()), cold);
        if init["const"]["c"] == "unit" {
            continue;
        }
        if let Some(delta) = live.changes() {
            let changed: Vec<_> = delta.previous_statics.iter().map(|(i, _)| *i).collect();
            assert_eq!(changed, [current.statics.len() - 1]);
            assert!(!delta.declarations_reused);
            assert!(delta.erased_graph_reused);
        }
        live.check(&mut st, &current, 1).unwrap();
        assert!(live.changes().unwrap().declarations_reused);
        assert!(live.changes().unwrap().previous_statics.is_empty());
    }
}

#[test]
fn live_search_can_read_a_static_that_the_body_does_not_name() {
    struct Enabled;
    impl c::check::Search for Enabled {
        fn solve(
            &self,
            mut context: c::check::SearchContext<'_, '_>,
            st: &mut Store,
            l: &[(String, c::LogicalTy)],
            goal: &c::LogicalTy,
        ) -> Option<c::Tm> {
            let d = context.static_decl("enabled")?;
            if matches!(
                d.init,
                c::Datum::Const {
                    c: c::Const::Bool { value: true }
                }
            ) {
                Intro.solve(context, st, l, goal)
            } else {
                None
            }
        }
    }
    let mut st = c::new_store();
    let mut p = cycle();
    let mut sig = p["fns"][0][1].clone();
    sig["ret"] = json!({"owned":{"ty":{"tuple":{"elems":[]}}}});
    sig["gives"] = json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
    let body =
        json!({"ret":{"o":{"const":{"c":"unit"}},"gives":[{"term":{"t":{"hole":{"id":0}}}}]}});
    p["fns"] = json!([["first", sig], ["second", sig]]);
    p["bodies"] = json!([["first", body], ["second", body]]);
    p["erasedFns"] = json!([]);
    let mut live = c::check::FillingSession::new(Enabled, None);
    // Only a change to the observed initializer can change this search.
    // A rejected revision must preserve the last successful snapshot.
    for (enabled, unrelated, threads, reuse) in [
        (true, false, 2, 0),
        (true, true, 1, 2),
        (false, true, 1, 0),
        (true, false, 2, 2),
        (false, false, 2, 0),
    ] {
        p["statics"] = json!([
            {"name":"enabled","ty":"bool","init":{"const":{"c":{"bool":{"value":enabled}}}}},
            {"name":"other","ty":"bool","init":{"const":{"c":{"bool":{"value":unrelated}}}}}
        ]);
        let mut current = read(&mut st, p.clone()).after(c::prelude());
        let mut control = current.clone();
        let fresh = c::check::check_and_fill(&mut st, &mut control, &Enabled, None, 1);
        assert_eq!(fresh.is_ok(), enabled);
        let actual = live.check_and_fill(&mut st, &mut current, threads);
        if enabled {
            assert_eq!(actual.as_ref().copied(), Ok(reuse));
        }
        assert_eq!(actual.map(|_| ()), fresh.map(|_| ()));
        assert_eq!(current, control);
    }
}

#[test]
fn a_new_static_reaches_only_the_searches_that_missed_a_name() {
    /// Finds a proof as long as no constant is named `disabled`.
    struct Permitted;
    impl c::check::Search for Permitted {
        fn solve(
            &self,
            mut context: c::check::SearchContext<'_, '_>,
            st: &mut Store,
            l: &[(String, c::LogicalTy)],
            goal: &c::LogicalTy,
        ) -> Option<c::Tm> {
            if context.static_decl("disabled").is_some() {
                return None;
            }
            Intro.solve(context, st, l, goal)
        }
    }
    let mut st = c::new_store();
    let mut p = cycle();
    let mut sig = p["fns"][0][1].clone();
    sig["ret"] = json!({"owned":{"ty":{"tuple":{"elems":[]}}}});
    sig["gives"] = json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
    let mut plain = sig.clone();
    plain["gives"] = json!([]);
    p["fns"] = json!([["searches", sig], ["plain", plain]]);
    p["bodies"] = json!([
        ["searches", {"ret":{"o":{"const":{"c":"unit"}},"gives":[{"term":{"t":{"hole":{"id":0}}}}]}}],
        ["plain", {"ret":{"o":{"const":{"c":"unit"}},"gives":[]}}]
    ]);
    p["erasedFns"] = json!([]);
    let mut live = c::check::FillingSession::new(Permitted, None);
    let flag = |name: &str| json!({"name":name,"ty":"bool","init":{"const":{"c":{"bool":{"value":true}}}}});
    for (names, reuse) in [
        (&["other"][..], Some(0)),
        (&["other", "another"], Some(1)),
        (&["other", "disabled"], None),
        // The rejected program leaves the last good one to compare with.
        (&["another"], Some(1)),
        (&["disabled"], None),
        // Nothing new to find.
        (&[], Some(2)),
    ] {
        p["statics"] = names.iter().copied().map(flag).collect();
        let mut current = read(&mut st, p.clone()).after(c::prelude());
        let mut control = current.clone();
        let fresh = c::check::check_and_fill(&mut st, &mut control, &Permitted, None, 1);
        let actual = live.check_and_fill(&mut st, &mut current, 2);
        assert_eq!(actual.as_ref().ok().copied(), reuse, "{names:?}");
        assert_eq!(actual.map(|_| ()), fresh.map(|_| ()));
        assert_eq!(current, control);
    }
}

#[test]
fn a_changed_static_reaches_the_bodies_that_read_its_address() {
    let mut st = c::new_store();
    let mut p = cycle();
    // `second` is the address of `first`, whose own is that of `flag`.
    let (address, twice) = (
        json!({"static":{"target":"bool"}}),
        json!({"static":{"target":{"static":{"target":"bool"}}}}),
    );
    let term = |name: &str| json!({"const":{"name":name, "levels":[]}});
    let apply = |f: &str, args: &[Value]| {
        let first = json!({"const":{"name":f, "levels":[1]}});
        let app = |f, a: &Value| json!({"app":{"f":f, "a":a}});
        args.iter().fold(first, app)
    };
    let mut reads = p["fns"][0][1].clone();
    reads["ret"] = json!({"owned":{"ty":twice}});
    reads["gives"] = json!([["h", {"ty":{"type":
        apply("Eq", &[term("Bool"), json!({"var":{"x":reads["result"]}}), term("Bool.true")])}}]]);
    let mut plain = p["fns"][0][1].clone();
    plain["ret"] = json!({"owned":{"ty":{"tuple":{"elems":[]}}}});
    plain["gives"] = json!([]);
    let proof = json!({"term":{"t":apply("Eq.refl", &[term("Bool"), term("Bool.true")])}});
    p["fns"] = json!([["reads", reads], ["plain", plain]]);
    p["bodies"] = json!([
        ["reads", {"ret":{"o":{"copy":{"p":{"stat":{"x":"second"}}}}, "gives":[proof]}}],
        ["plain", {"ret":{"o":{"const":{"c":"unit"}}, "gives":[]}}]
    ]);
    p["erasedFns"] = json!([]);
    let mut live = c::check::FillingSession::new(Intro, None);
    // Each address is of a static further down. The last edit leads `flag`
    // back to `second`, where it was a value.
    for (flag, other, reuse) in [
        (Some(true), true, Some(0)),
        (Some(true), false, Some(2)),
        (Some(false), false, None),
        (Some(true), true, Some(2)),
        (None, true, None),
    ] {
        let bool = |value: bool| json!({"const":{"c":{"bool":{"value":value}}}});
        let named = |name: &str, ty: &Value, init| json!({"name":name, "ty":ty, "init":init});
        let back = || json!({"address":{"x":"second"}});
        p["statics"] = json!([
            named("second", &twice, json!({"address":{"x":"first"}})),
            named("first", &address, json!({"address":{"x":"flag"}})),
            named("other", &json!("bool"), bool(other)),
            named("flag", &json!("bool"), flag.map_or_else(back, bool)),
        ]);
        let mut current = read(&mut st, p.clone()).after(c::prelude());
        let mut control = current.clone();
        let fresh = c::check::check_and_fill(&mut st, &mut control, &Intro, None, 1);
        let actual = live.check_and_fill(&mut st, &mut current, 2);
        assert_eq!(actual.as_ref().ok().copied(), reuse);
        assert_eq!(actual.map(|_| ()), fresh.map(|_| ()));
        assert_eq!(current, control);
    }
}

#[test]
fn signature_reads_through_scoped_search_invalidate_unchanged_bodies() {
    struct Enabled;
    impl c::check::Search for Enabled {
        fn solve(
            &self,
            context: c::check::SearchContext<'_, '_>,
            st: &mut Store,
            l: &[(String, c::LogicalTy)],
            goal: &c::LogicalTy,
        ) -> Option<c::Tm> {
            let scoped = context.kernel.scoped(vec![]);
            let sig = scoped.sig(st, &c::Callee::Fn { g: "switch".into() }, &[])?;
            if sig.gives.is_empty() {
                Intro.solve(context, st, l, goal)
            } else {
                None
            }
        }
    }
    let mut st = c::new_store();
    let mut p = two_bool_functions();
    let sig = p["fns"][0][1].clone();
    let gives = json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
    p["fns"][0][1]["gives"] = gives.clone();
    p["bodies"][0][1]["ret"]["gives"] = json!([{"term":{"t":{"hole":{"id":0}}}}]);
    p["fns"]
        .as_array_mut()
        .unwrap()
        .extend([json!(["switch", sig]), json!(["other", sig])]);
    let mut live = c::check::FillingSession::new(Enabled, None);
    for (enabled, other, threads, reuse) in [
        (true, false, 2, 0),
        (true, true, 1, 2),
        (false, true, 1, 0),
        (true, true, 2, 2),
        (false, false, 2, 0),
    ] {
        p["fns"][2][1]["gives"] = if enabled { json!([]) } else { gives.clone() };
        p["fns"][3][1]["gives"] = if other { gives.clone() } else { json!([]) };
        let mut current = read(&mut st, p.clone()).after(c::prelude());
        let mut control = current.clone();
        let fresh = c::check::check_and_fill(&mut st, &mut control, &Enabled, None, 1);
        assert_eq!(fresh.is_ok(), enabled, "{fresh:?}");
        let actual = live.check_and_fill(&mut st, &mut current, threads);
        if enabled {
            assert_eq!(actual.as_ref().copied(), Ok(reuse));
        }
        assert_eq!(actual.map(|_| ()), fresh.map(|_| ()));
        assert_eq!(current, control);
    }
}

/// `logic.strategy.crate`: a declaration that runs a strategy is checked
/// again when a body that the run read changes, and only then.
#[test]
fn an_edit_of_a_body_that_a_strategy_ran_checks_its_readers_again() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;

    struct Runs;
    impl c::check::Search for Runs {
        fn solve(
            &self,
            context: c::check::SearchContext<'_, '_>,
            st: &mut Store,
            l: &[(String, c::LogicalTy)],
            goal: &c::LogicalTy,
        ) -> Option<c::Tm> {
            let scoped = context.kernel.scoped(vec![]);
            let body = scoped.body_of(st, "strategy")?;
            if lower_closed(&constant("Bool.true", &[])).unwrap() == body {
                Intro.solve(context, st, l, goal)
            } else {
                None
            }
        }
    }
    let mut st = c::new_store();
    let mut p = two_bool_functions();
    p["fns"][0][1]["gives"] =
        json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
    p["bodies"][0][1]["ret"]["gives"] = json!([{"term":{"t":{"hole":{"id":0}}}}]);
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let truth = |b: bool| term(if b { "Bool.true" } else { "Bool.false" });
    let mut live = c::check::FillingSession::new(Runs, None);
    for (finds, other, threads, reuse) in [
        (true, false, 2, 0),
        (true, true, 1, 2),
        (true, true, 1, 2),
        (false, true, 1, 0),
        (true, false, 2, 2),
        (false, false, 2, 0),
    ] {
        let mut current = read(&mut st, p.clone());
        for (name, value) in [("strategy", finds), ("other", other)] {
            current.definitions.push(Definition {
                level_params: 0,
                name: name.into(),
                r#type: term("Bool"),
                value: truth(value),
                opaque_body: true,
            });
        }
        let mut current = current.after(c::prelude());
        let mut control = current.clone();
        let fresh = c::check::check_and_fill(&mut st, &mut control, &Runs, None, 1);
        assert_eq!(fresh.is_ok(), finds, "{fresh:?}");
        let actual = live.check_and_fill(&mut st, &mut current, threads);
        if finds {
            assert_eq!(actual.as_ref().copied(), Ok(reuse));
        }
        assert_eq!(actual.map(|_| ()), fresh.map(|_| ()));
        assert_eq!(current, control);
    }
}

#[test]
fn replay_observes_the_abi_of_a_function_used_only_by_address() {
    let mut p = two_bool_functions();
    p["fns"][0][1]["ret"]["owned"]["ty"] = json!({"fnPtr":{"modes":[],"params":[],"ret":"bool"}});
    p["bodies"][0][1]["ret"]["o"] = json!({"fnAddr":{"g":"b","indices":[],"types":[]}});
    let mut st = c::new_store();
    let mut session = c::check::Session::default();
    for (external, workers) in [(false, 2), (true, 1), (false, 1), (true, 2)] {
        p["fns"][1][1]["cAbi"] = json!(external);
        let program = read(&mut st, p.clone()).after(c::prelude());
        let fresh = c::check::check_program(&mut st, &program);
        assert_eq!(fresh.is_ok(), !external, "{fresh:?}");
        if let Err(err) = &fresh {
            assert_eq!(err.decl, "a");
        }
        let live = session.check(&mut st, &program, workers);
        assert_eq!(live.map(|_| ()), fresh);
    }
}

#[test]
fn opaque_edits_preserve_later_judgments_only_under_the_same_visible_prefix() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;
    let mut st = c::new_store();
    let local = read(&mut st, two_bool_functions());
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut session = c::check::FillingSession::new(Intro, Some(&library));
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let mut run = |first, third, middle, misses: Option<usize>| {
        let mut p = local.clone();
        for (name, value, opaque_body) in [
            ("first", first, true),
            ("middle", middle, false),
            ("third", third, true),
            ("last", "third", false),
        ] {
            p.definitions.push(Definition {
                level_params: 0,
                name: name.into(),
                r#type: term("Bool"),
                value: term(value),
                opaque_body,
            });
        }
        let mut p = p.after(c::prelude());
        let fresh = c::check::check_program(&mut st, &p);
        let live = session.check_and_fill(&mut st, &mut p, 2);
        match misses {
            None => assert_eq!(live.unwrap_err(), fresh.unwrap_err()),
            Some(n) => {
                fresh.unwrap();
                live.unwrap();
                assert_eq!(session.definition_reuse(), (4 - n, n));
            }
        }
    };
    run("Bool.true", "middle", "first", Some(4));
    run("Bool.false", "middle", "first", Some(1));
    // No forward reference to an unchanged row, even with the same type.
    run("last", "middle", "first", None);
    // A bad second edit cannot publish a partial replacement.
    run("Bool.true", "True.intro", "first", None);
    run("Bool.false", "middle", "first", Some(0));
    run("Bool.true", "Bool.false", "first", Some(2));
    // A transparent change ends reuse even after a valid opaque edit.
    run("Bool.false", "Bool.false", "Bool.true", Some(4));
}

#[test]
fn a_visible_logic_edit_invalidates_the_remaining_suffix() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;

    let mut st = c::new_store();
    let local = read(&mut st, two_bool_functions());
    let mut session = c::check::Session::default();
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let def = |name: &str, ty, value| Definition {
        level_params: 0,
        name: name.into(),
        r#type: term(ty),
        value: term(value),
        opaque_body: false,
    };
    let first = def("first", "Bool", "Bool.true");
    let next = def("next", "Bool", "first");
    let last = def("last", "Bool", "next");
    let changed = def("next", "True", "True.intro");
    let mut run = |defs: &[&Definition], misses: Option<usize>| {
        let mut p = local.clone();
        for d in defs {
            p.definitions.push((*d).clone());
        }
        let p = p.after(c::prelude());
        let fresh = c::check::check_program(&mut st, &p);
        let live = session.check(&mut st, &p, 2);
        if let Some(n) = misses {
            fresh.unwrap();
            live.unwrap();
            assert_eq!(session.definition_reuse(), (p.definitions.len() - n, n));
        } else {
            assert_eq!(live.unwrap_err(), fresh.unwrap_err());
        }
    };
    run(
        &[&first, &next, &last],
        Some(local.clone().after(c::prelude()).definitions.len() + 3),
    );
    // An old inference for the very same constant cannot prove last.
    run(&[&first, &changed, &last], None);
    run(&[&first, &last, &next], None);
    run(&[&first, &last], None);
    run(&[&first, &next, &last], Some(0));
    run(&[&first, &changed], Some(1));
    run(&[&first, &changed, &last], None);
    run(&[&first], Some(0));
    run(&[&first, &next, &last], Some(2));
    run(&[&first, &next, &def("last", "Bool", "first")], Some(1));
}

#[test]
fn parallel_body_checks_keep_the_live_store_depth_on_success_and_failure() {
    let mut st = c::new_store();
    let mut session = c::check::Session::default();
    let depth = st.lineage().len();
    for i in 0..10 {
        let mut source = two_bool_functions();
        let invalid = i % 3 == 1;
        for body in source["bodies"].as_array_mut().unwrap() {
            body[1]["ret"]["o"]["const"]["c"]["bool"]["value"] = json!(i % 2 == 0);
        }
        if invalid {
            source["bodies"][1][1]["ret"]["o"] = json!({"const":{"c":{"char":{"scalar":65}}}});
        }
        let p = read(&mut st, source).after(c::prelude());
        let live = session.check(&mut st, &p, 2);
        assert_eq!(live.is_err(), invalid);
        assert_eq!(st.lineage().len(), depth);
    }
}

#[test]
fn foreign_completeness_checks_the_full_layout() {
    let mut st = c::new_store();
    let mut p = two_bool_functions();
    let named = |name: &str| json!({"named":{"name":name,"args":[],"indices":[]}});
    let record = |name: &str, field: Value| {
        json!({
            "name":name, "cAbi":true, "copy":true, "plain":true, "typeParams":[],
            "indices":[], "fields":[["value",field]]
        })
    };
    for (field, allowed) in [
        (json!("bool"), true),
        (json!({"tuple":{"elems":[]}}), false),
        (named("Outer"), false),
        (named("Missing"), false),
    ] {
        p["structs"] = json!([record("Outer", named("Inner")), record("Inner", field)]);
        let program = read(&mut st, p.clone()).after(c::prelude());
        let kernel = c::kernel::Kernel::new(&mut st, &program);
        let ty = serde_json::from_value(named("Outer")).unwrap();
        assert_eq!(kernel.complete(&ty), allowed);
    }
}

#[test]
fn destruct_checks_the_seal_in_the_body_scope_on_replay() {
    let mut fixture: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/permission-structs-a-sealed-struct-destructured-in-its-own-module.accept.json"
    )).unwrap();
    let mut p = fixture["program"].take();
    let main = p["fns"]
        .as_array()
        .unwrap()
        .iter()
        .position(|f| f[0] == "main")
        .unwrap();
    let tok = p["structs"]
        .as_array()
        .unwrap()
        .iter()
        .position(|s| s["name"] == "Tok")
        .unwrap();
    let mut st = c::new_store();
    let mut live = c::check::Session::default();
    for (caller, accepted) in [
        (json!("perm"), true),
        (json!("perm2"), false),
        (json!("perm::child"), true),
        (Value::Null, false),
        (json!("client"), false),
    ] {
        p["fns"][main][1]["module"] = caller;
        let full = read(&mut st, p.clone()).complete_after(&mut st, c::prelude());
        let result = live.check(&mut st, &full, 2);
        if accepted {
            result.unwrap();
        } else {
            let err = result.unwrap_err().to_string();
            assert!(err.contains("perm.struct"), "{err}");
        }
    }
    p["structs"][tok]["sealed"] = Value::Null;
    let full = read(&mut st, p).complete_after(&mut st, c::prelude());
    live.check(&mut st, &full, 1).unwrap();
    let kernel = c::kernel::Kernel::new(&mut st, &full);
    assert!(!kernel.destructible(&c::Ty::Bool, None));
}

/// The checker takes the logic elaboration leaves, and elaboration is not
/// trusted. Whatever it hands over, the verdict and the logic coming out
/// are those of a check that starts from nothing.
#[test]
fn logic_left_by_elaboration_never_changes_the_verdict() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;

    let mut st = c::new_store();
    let local = read(&mut st, two_bool_functions());
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let define = |name: &str, ty, value| Definition {
        level_params: 0,
        name: name.into(),
        r#type: term(ty),
        value: term(value),
        opaque_body: false,
    };
    let good = define("extra", "Bool", "Bool.true");
    let forged = define("extra", "False", "True.intro");
    let program = |d: Option<&Definition>| {
        let mut p = local.clone();
        p.definitions.extend(d.cloned());
        p.after(c::prelude())
    };
    // `base` is what the elaborator claims was checked before.
    let left = |st: &mut Store, p: &c::Program, base: &c::Program| {
        c::kernel::Admission::new_after(st, p, base).logic()
    };
    let check = |st: &mut Store, p: &c::Program, logic| {
        let mut p = p.clone();
        c::check::check_and_fill_library(st, &mut p, &Intro, 1, logic)
            .map(|_| ())
            .map_err(|e| e.to_string())
    };

    let p = program(Some(&good));
    check(&mut st, &p, None).unwrap();
    for base in [&c::Program::default(), c::prelude(), &p] {
        let logic = left(&mut st, &p, base);
        check(&mut st, &p, Some(logic)).unwrap();
    }

    // Claimed as checked, by calling the whole program its own base.
    let p = program(Some(&forged));
    let expected = check(&mut st, &p, None).unwrap_err();
    assert!(expected.contains("`extra` is not admitted"), "{expected}");
    let logic = left(&mut st, &p, &p);
    assert_eq!(check(&mut st, &p, Some(logic)), Err(expected.clone()));

    // Left by another program: one without the definition, one with an
    // honest definition of the same name, one that reserves more names,
    // and one in another store.
    for other in [program(None), program(Some(&good))] {
        let logic = left(&mut st, &other, c::prelude());
        assert_eq!(check(&mut st, &p, Some(logic)), Err(expected.clone()));
    }
    let mut other = program(None);
    other.reserved.push("Bool".into());
    let logic = left(&mut st, &other, c::prelude());
    assert_eq!(check(&mut st, &p, Some(logic)), Err(expected.clone()));
    let logic = left(&mut c::new_store(), &program(None), c::prelude());
    assert_eq!(check(&mut st, &p, Some(logic)), Err(expected));
}

#[test]
fn checked_pages_are_tied_to_the_last_successful_revision() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut session = c::check::FillingSession::new(Intro, Some(&library));
    let mut p = read(&mut st, two_bool_functions()).after(c::prelude());
    p.fns.share_clients();
    p.bodies.share_clients();
    let i = c::prelude().bodies.len();
    let original = p.clone();
    session.check_and_fill(&mut st, &mut p, 1).unwrap();
    assert!(!session.sparse());
    let mut value = two_bool_functions();
    value["bodies"][1][1]["ret"]["o"]["const"]["c"]["bool"]["value"] = json!(false);
    p.bodies
        .replace(i + 1, &read(&mut st, value).bodies.read(1));
    assert_eq!(session.check_and_fill(&mut st, &mut p, 2).unwrap(), 1);
    assert!(session.sparse());
    for edit in 0..3 {
        let mut bad = p.clone();
        match edit {
            0 => bad.bodies.replace(
                i,
                &c::Stmt::Ret {
                    o: c::Operand::Const { c: c::Const::Unit },
                    gives: vec![],
                },
            ),
            1 => {
                let name = bad.bodies.name(i + 1).to_owned();
                let body = c::SharedBody::new(name, &bad.bodies.read(i));
                bad.bodies.set(i, body);
            }
            _ => bad.fns[c::prelude().fns.len()].0 = "different".into(),
        }
        let expected = c::check::check_program(&mut st, &bad).unwrap_err();
        assert_eq!(
            session.check_and_fill(&mut st, &mut bad, 1).unwrap_err(),
            expected
        );
        assert_eq!(session.check_and_fill(&mut st, &mut p, 1).unwrap(), 2);
        assert!(session.sparse());
    }
    let mut reverted = original;
    assert_eq!(
        session.check_and_fill(&mut st, &mut reverted, 2).unwrap(),
        1
    );
    assert!(session.sparse());
}

#[test]
fn sparse_edits_replay_proofs_only_for_unchanged_bodies() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut live = c::check::FillingSession::new(Intro, Some(&library));
    let mut value = two_bool_functions();
    for i in 0..2 {
        value["fns"][i][1]["gives"] =
            json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
        value["bodies"][i][1]["ret"]["gives"] = json!([{"term":{"t":{"hole":{"id":0}}}}]);
    }
    let mut base = read(&mut st, value).after(c::prelude());
    base.fns.share_clients();
    base.bodies.share_clients();
    let i = c::prelude().bodies.len();
    let mut filled = base.clone();
    assert_eq!(live.check_and_fill(&mut st, &mut filled, 1).unwrap(), 0);
    c::check::check_program(&mut st, &filled).unwrap();
    // Replace one hole by its explicit proof. The second function still
    // needs its own fill, despite using the same local hole number.
    let mut explicit = base.clone();
    explicit.bodies.replace(i, &filled.bodies.read(i));
    let mut bad = base.clone();
    bad.bodies.replace(
        i,
        &c::Stmt::Ret {
            o: c::Operand::Const { c: c::Const::Unit },
            gives: vec![],
        },
    );
    for (mut input, hits) in [
        (explicit.clone(), Some(1)),
        (bad, None),
        (explicit, Some(2)),
        (base, Some(1)),
    ] {
        let mut fresh = input.clone();
        let control = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
        let actual = live.check_and_fill(&mut st, &mut input, 2);
        assert_eq!(actual.as_ref().ok().copied(), hits);
        assert_eq!(actual.map(|_| ()), control);
        assert_eq!(input, fresh);
        if hits.is_some() {
            assert!(live.sparse());
        }
    }
}

#[test]
fn client_types_precede_checked_definitions_and_recheck_generated_names() {
    use proverb_core::proof_kernel::{Ctor, Definition, Inductive, Term};
    let constant = |name: &str| Term::Constant {
        name: name.into(),
        levels: vec![],
    };
    let mut base = c::Program::default();
    for name in ["Alias", "Color.rec", "Color.red"] {
        base.definitions.push(Definition {
            level_params: 0,
            name: name.into(),
            r#type: Term::Sort { level: 1.into() }.into(),
            value: constant("Bool").into(),
            opaque_body: false,
        });
    }
    let mut st = c::new_store();
    c::check::check_program(&mut st, &base).unwrap();
    base.freeze();
    let library = c::kernel::LibraryKernel::admit(&mut st, &base).unwrap();
    let sealed = std::sync::Arc::new(st);
    for (name, early) in [("Paint", true), ("Color", false), ("Paint", false)] {
        let mut st = Store::over_sealed(sealed.clone());
        let mut p = base.clone();
        p.inductives.push(Inductive {
            level_params: 0,
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: format!("{name}.red"),
                r#type: Term::Pi {
                    domain: Box::new(constant(if early { "Alias" } else { "Bool" })),
                    body: Box::new(constant(name)),
                }
                .into(),
            }],
            after: None,
            group: vec![],
        });
        let clean = c::check::check_program(&mut st, &p);
        let cached = c::check::check_program_over(&mut st, &p, None, &library).map(|_| ());
        assert_eq!(cached.is_ok(), !early && name == "Paint", "{cached:?}");
        if name == "Color" {
            assert_eq!(cached.as_ref().unwrap_err().decl, "Color.rec");
        }
        assert_eq!(cached, clean);
    }
}

#[test]
fn a_checked_library_does_not_cover_the_primitives_of_its_client_obligations_or_bodies() {
    use proverb_core::proof_kernel::{Inductive, Term};

    let mut fixture: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/primitive-operations-a-proved-addition-called-with-a-proof-over-its-operands.accept.json"
    )).unwrap();
    let mut st = c::new_store();
    let base = read(&mut st, fixture["program"].take());
    let mut base = base.complete_after(&mut st, c::prelude());
    c::check::check_program(&mut st, &base).unwrap();
    base.freeze();
    let library = c::kernel::LibraryKernel::admit(&mut st, &base).unwrap();
    let parent = std::sync::Arc::new(st);
    let mut client = c::Program::default();
    client.inductives.push(Inductive {
        level_params: 0,
        name: "ClientOnly".into(),
        params: 0,
        r#type: Term::Sort { level: 1.into() }.into(),
        ctors: vec![],
        after: None,
        group: vec![],
    });
    let mut other = client.clone();
    other.inductives.make_mut()[0].name = "Different".into();
    let mut client = client.after(&base);
    client.inductives.share_clients();
    let mut other = other.after(&base);
    other.inductives.share_clients();
    let work = |p: &c::Program| {
        let mut st = Store::over_sealed(parent.clone());
        let mut session = c::check::FillingSession::new(Intro, Some(&library));
        session.check_and_fill(&mut st, &mut p.clone(), 1).unwrap();
        session.admission_work().primitives
    };
    assert_eq!((work(&client), work(&other)), (0, 0));
    let mut sibling = Store::over_sealed(parent);
    let compare = |p: &c::Program, st: &mut Store| {
        let fresh = c::check::check_program(st, p).unwrap_err();
        let reused = c::check::check_program_over(st, p, None, &library).unwrap_err();
        assert_eq!(reused, fresh);
        assert_eq!(reused.rule.id(), "core.check.prim");
    };
    let mut wrong = client.clone();
    let mut sig = base
        .fns
        .iter()
        .find(|(name, _)| name == "op")
        .unwrap()
        .1
        .clone();
    sig.needs[0].ty = c::LogicalTy::Ty {
        r#type: c::terms::mk::c(&mut sibling, "True", &[]),
    };
    wrong.fns.push(("wrong".into(), sig));
    compare(&wrong, &mut sibling);
    let mut defined = client;
    defined
        .bodies
        .push(("op".into(), base.bodies.read(0).clone()));
    compare(&defined, &mut sibling);
}

/// A function of the random programs below.
#[derive(Clone, Copy)]
struct Random {
    name: usize,
    erased: bool,
    /// Whether it gives a `bool`, else the unit.
    flag: bool,
    /// The function it calls and returns the result of.
    calls: Option<usize>,
    value: bool,
    /// Whether it gives a proof, which the search finds.
    proves: bool,
    /// Whether it binds a name that the checker keeps for itself, in the
    /// body if it calls a function, else in the signature.
    reserved: bool,
}

impl Random {
    fn program(&self, st: &mut Store) -> c::Program {
        let mut p = two_bool_functions();
        let mut sig = p["fns"][0][1].take();
        let ty = if self.flag {
            json!("bool")
        } else {
            json!({"tuple":{"elems":[]}})
        };
        sig["ret"] = json!({"owned":{"ty":ty}});
        sig["erased"] = json!(self.erased);
        let local = if self.reserved { "field r" } else { "r" };
        if self.reserved && self.calls.is_none() {
            sig["result"] = json!("final r");
        }
        let mut gives = json!([]);
        if self.proves {
            sig["gives"] = json!([["ok", {"ty":{"type":{"const":{"name":"True","levels":[]}}}}]]);
            gives = json!([{"term":{"t":{"hole":{"id":0}}}}]);
        }
        let name = |i: usize| format!("f{i}");
        let ret = |o: Value| json!({"ret":{"o":o, "gives":gives}});
        let body = match self.calls {
            Some(g) => json!({"var":{"x":local, "ty":ty, "rest":{"assign":{
                "p":{"loc":{"x":local}},
                "r":{"call":{"apart":[], "args":[], "binds":[], "largs":[],
                    "f":{"callee":{"fn":{"g":name(g)}}, "indices":[], "types":[]}}},
                "rest":ret(json!({"copy":{"p":{"loc":{"x":local}}}}))}}}}),
            None if self.flag => ret(json!({"const":{"c":{"bool":{"value":self.value}}}})),
            None => ret(json!({"const":{"c":"unit"}})),
        };
        p["fns"] = json!([[name(self.name), sig]]);
        p["bodies"] = json!([[name(self.name), body]]);
        read(st, p)
    }
}

#[test]
fn functions_come_go_and_change_beside_kept_results() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut seed = 1_u64;
    let mut random = |n: usize| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (seed >> 33) as usize % n
    };
    let (mut sparse, mut accepted, mut rejected) = (0, 0, 0);
    for _ in 0..12 {
        let mut live = c::check::FillingSession::new(Intro, Some(&library));
        let first = Random {
            name: 0,
            erased: false,
            flag: true,
            calls: None,
            value: true,
            proves: true,
            reserved: false,
        };
        let mut given = first.program(&mut st).after(c::prelude());
        given.fns.share_clients();
        given.bodies.share_clients();
        let (fns, bodies) = (c::prelude().fns.len(), c::prelude().bodies.len());
        let mut table = vec![first];
        let mut next = 1;
        for _ in 0..40 {
            let (table_before, given_before) = (table.clone(), given.clone());
            // One edit can hold several changes.
            for _ in 0..1 + random(3) {
                let i = random(table.len() + 1);
                let pick = table.get(random(table.len() + 1)).map(|f| f.name);
                let edit = random(9);
                if edit == 0 && i < table.len() {
                    table.swap_remove(i);
                    given.fns.swap_remove(fns + i);
                    given.bodies.swap_remove(bodies + i);
                    continue;
                }
                if i == table.len() {
                    table.push(Random {
                        name: next,
                        calls: pick,
                        proves: random(2) == 0,
                        ..first
                    });
                    next += 1;
                }
                let f = &mut table[i];
                match edit {
                    1 => f.erased = !f.erased && !f.flag,
                    2 => f.flag = !f.flag && !f.erased,
                    3 => f.proves = !f.proves,
                    4 => f.calls = pick,
                    5 => f.calls = None,
                    8 => f.reserved = true,
                    _ => f.value = !f.value,
                }
                let one = f.program(&mut st);
                let (sig, body) = (one.fns[0].clone(), one.bodies.shared(0));
                if fns + i == given.fns.len() {
                    given.fns.push(sig);
                    given.bodies.push_shared(body);
                } else {
                    given.fns[fns + i] = sig;
                    given.bodies.set(bodies + i, body);
                }
            }
            let (mut fresh, mut filled) = (given.clone(), given.clone());
            let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
            let threads = 1 + random(2);
            let result = live.check_and_fill(&mut st, &mut filled, threads);
            let named = table.iter().any(|f| f.reserved);
            assert!(!named || whole.is_err());
            assert_eq!(result.map(drop), whole);
            assert_eq!(filled, fresh);
            if whole.is_ok() {
                accepted += 1;
                sparse += usize::from(live.sparse());
            } else {
                rejected += 1;
                (table, given) = (table_before, given_before);
            }
        }
    }
    // Each session starts with a whole check.
    assert_eq!(sparse, accepted - 12);
    assert!(accepted > 200 && rejected > 50, "{accepted} {rejected}");
}

/// A logical type admitted after a definition is reused only while that
/// definition stands (`core.syntax.decls`): neither an edit in a session
/// nor the logic elaboration leaves keeps a type whose constructor no
/// longer has a type.
#[test]
fn an_edit_before_a_logical_type_admits_the_type_again() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::{Ctor, Definition, Inductive, Term};

    let mut st = c::new_store();
    let local = read(&mut st, two_bool_functions());
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let define = |name: &str, r#type, value| Definition {
        level_params: 0,
        name: name.into(),
        r#type,
        value: term(value),
        opaque_body: false,
    };
    let sort = Term::Sort { level: 1.into() };
    let carrier = define("carrier", sort.clone().into(), "Bool");
    let no_type = define("carrier", term("Bool"), "Bool.true");
    let last = define("last", term("Bool"), "Bool.true");
    let other = define("last", term("Bool"), "Bool.false");
    let before = c::prelude().definitions.len() + 1;
    let program = |defs: [&Definition; 2]| {
        let mut p = local.clone();
        p.definitions.extend(defs.into_iter().cloned());
        // `struct Holder { x: carrier }`
        let named = |name: &str| Term::Constant {
            name: name.into(),
            levels: vec![],
        };
        p.inductives.push(Inductive {
            level_params: 0,
            group: vec![],
            after: Some("carrier".into()),
            name: "Holder".into(),
            params: 0,
            r#type: sort.clone().into(),
            ctors: vec![Ctor {
                name: "Holder.mk".into(),
                r#type: Term::Pi {
                    domain: Box::new(named("carrier")),
                    body: Box::new(named("Holder")),
                }
                .into(),
            }],
        });
        p.after(c::prelude())
    };
    let good = program([&carrier, &last]);
    let bad = program([&no_type, &last]);
    let expected = c::check::check_program(&mut st, &bad).unwrap_err();

    let mut session = c::check::Session::default();
    session.check(&mut st, &good, 2).unwrap();
    // an edit after the type reuses what is before it
    session
        .check(&mut st, &program([&carrier, &other]), 2)
        .unwrap();
    assert_eq!(session.definition_reuse(), (before, 1));
    assert_eq!(session.check(&mut st, &bad, 2).unwrap_err(), expected);

    let logic = c::kernel::Admission::new_after(&mut st, &good, c::prelude()).logic();
    let mut check = |p: &c::Program| {
        c::check::check_and_fill_library(&mut st, &mut p.clone(), &Intro, 1, Some(logic.fork()))
            .map(|_| ())
    };
    assert_eq!(check(&bad).unwrap_err(), expected);
    check(&good).unwrap();
}
