//! Where erasure locates an error: the path of the statement, as the
//! chapter 13 checker's `CoreError.path` gives it.

use super::*;
use std::path::PathBuf;

/// A program of the corpus with a case or a join in `main`'s chain.
pub(super) fn corpus_program(st: &mut proverb_store::terms::Store, name: &str) -> c::Program {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13");
    let read = |p: PathBuf| std::fs::read_to_string(&p).unwrap();
    let prelude: c::Program =
        c::terms::with_store(st, || serde_json::from_str(&read(dir.join("prelude.json")))).unwrap();
    let f: c::Fixture =
        c::terms::with_store(st, || serde_json::from_str(&read(dir.join(name)))).unwrap();
    f.program.complete_after(st, &prelude)
}

/// `main`'s body with the statement at `path` replaced by one erasure does
/// not support (a string constant as an operand), or `None` when `path`
/// names no statement.
fn break_at(s: &mut c::Stmt, path: &[u32]) -> Option<()> {
    let (n, rest) = path.split_first()?;
    let mut s = s;
    for _ in 0..*n {
        s = chain_rest(s)?;
    }
    match rest.split_first() {
        None => {
            *s = c::Stmt::Ret {
                o: c::Operand::Const {
                    c: c::Const::Str { value: "x".into() },
                },
                gives: vec![],
            };
            Some(())
        }
        Some((i, more)) => break_at(nested(s, *i)?, more),
    }
}

fn chain_rest(s: &mut c::Stmt) -> Option<&mut c::Stmt> {
    use c::Stmt as S;
    match s {
        S::Var { rest, .. }
        | S::Assign { rest, .. }
        | S::LetE { rest, .. }
        | S::Unpack { rest, .. }
        | S::Destruct { rest, .. }
        | S::Pack { rest, .. }
        | S::Select { rest, .. }
        | S::Address { rest, .. }
        | S::SelectVal { rest, .. }
        | S::Asm { rest, .. }
        | S::Branch { rest, .. }
        | S::EndAsm { rest, .. }
        | S::OpenAny { body: rest, .. }
        | S::EndE { rest, .. }
        | S::Clear { rest, .. }
        | S::Bind { rest, .. }
        | S::Hold { rest, .. }
        | S::HoldCall { rest, .. }
        | S::Release { rest, .. }
        | S::Enter { rest, .. } => Some(rest),
        S::Case { .. }
        | S::CasePlace { .. }
        | S::Join { .. }
        | S::Loop { .. }
        | S::Labels { .. }
        | S::Goto { .. }
        | S::Jump { .. }
        | S::Continue { .. }
        | S::Break { .. }
        | S::Ret { .. }
        | S::RetPlaces { .. }
        | S::Absurd { .. } => None,
    }
}

fn nested(s: &mut c::Stmt, i: u32) -> Option<&mut c::Stmt> {
    use c::Stmt as S;
    match s {
        S::Case { arms, .. } => arms.get_mut(i as usize).map(|a| &mut a.1.1),
        S::CasePlace { arms, .. } => arms.get_mut(i as usize).map(|a| &mut a.1),
        S::Join { body, rest, .. } | S::Loop { body, rest, .. } => match i {
            0 => Some(body),
            1 => Some(rest),
            _ => None,
        },
        S::Labels { points, rest } => match i {
            0 => Some(rest),
            _ => points.get_mut(i as usize - 1).map(|(_, body)| body),
        },
        S::Branch { taken, .. } | S::Goto { taken, .. } if i == 0 => Some(taken),
        _ => None,
    }
}

/// Every statement path of a chain: each statement, and those of its
/// nested chains.
fn paths(mut s: &mut c::Stmt, prefix: &[u32], out: &mut Vec<Vec<u32>>) {
    for n in 0.. {
        let mut here = prefix.to_vec();
        here.push(n);
        out.push(here.clone());
        for i in 0.. {
            let Some(b) = nested(s, i) else { break };
            here.push(i);
            paths(b, &here, out);
            here.pop();
        }
        match chain_rest(s) {
            Some(r) => s = r,
            None => return,
        }
    }
}

#[test]
fn an_error_is_located_at_its_statement_in_every_chain() {
    let mut checked_paths = 0;
    for (name, function, expected) in [
        (
            "generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json",
            "get_or",
            &[0, 0, 0][..],
        ),
        (
            "unions-a-union-s-payload-moved-out-by-a-select-by-value.accept.json",
            "main",
            &[1][..],
        ),
    ] {
        let st = &mut c::new_store();
        let program = corpus_program(st, name);
        let main = program.bodies.iter().position(|b| b.0 == function).unwrap();
        let mut all = vec![];
        paths(&mut program.bodies[main].1.clone(), &[], &mut all);
        assert!(all.iter().any(|p| p == expected), "{name}: {all:?}");
        // Both bodies have one type parameter. An all-roots link can
        // skip them entirely when the fixture has no concrete caller.
        let instance = Instance {
            name: function.into(),
            types: vec![c::Ty::Bool],
            key: InstanceKey::Function {
                name: function.into(),
                arguments: vec![ty::RTy::Bool],
            },
            evidence: vec![],
        };
        for path in all {
            let mut broken = program.clone();
            break_at(&mut broken.bodies[main].1, &path).unwrap();
            let cx = Cx::new(st, &broken, proverb_target::Target::LITTLE_64, None).unwrap();
            let Err(e) = link::lower_one(&cx, Specialization::AlwaysSpecialize, &instance) else {
                panic!("{name}: no error at {path:?}");
            };
            assert_eq!(e.path, path, "{name}: {e}");
            checked_paths += 1;
        }
    }
    assert!(checked_paths > 3);
}

#[test]
fn a_request_can_follow_a_generic_edge_without_collecting_the_program() {
    let st = &mut c::new_store();
    let program = corpus_program(
        st,
        "generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json",
    );
    let checked = Checked13::new(st, &program).unwrap();
    let plan = Erasure::new(
        &checked,
        proverb_target::Target::LITTLE_64,
        Specialization::AlwaysSpecialize,
    )
    .unwrap();
    assert!(plan.root("get_or").is_none());
    let main = plan.root("main").unwrap().lower().unwrap();
    let callee = main.callees().find(|r| matches!(r.identity(), InstanceKey::Function { name, arguments } if name == "get_or" && !arguments.is_empty())).unwrap();
    let single = callee.lower().unwrap();
    let projected = callee.collect(3).unwrap();
    assert_eq!(projected, callee.collect(1).unwrap());
    assert_eq!(projected.function_symbol(0), callee.identity().symbol());
    assert!(!projected.functions.iter().any(|f| f.name == "main"));
    let linked = plan.collect(2).unwrap();
    let f = linked
        .functions
        .iter()
        .enumerate()
        .find(|(id, _)| linked.function_symbol(*id) == callee.identity().symbol())
        .map(|(_, f)| f)
        .unwrap();
    assert_eq!(f.statements.len(), single.function().statements.len());
    assert_eq!(f.body, single.function().body);
}

#[test]
fn data_imports_can_be_requested_before_linking() {
    use crate::Operand;
    let mut st = c::new_store();
    let p = corpus_program(
        &mut st,
        "generic-runs-one-type-s-member-tables-of-one-trait-at-two-arguments-through-bounds.accept.json",
    );
    let checked = Checked13::new(&mut st, &p).unwrap();
    let plan = Erasure::new(
        &checked,
        proverb_target::Target::LITTLE_64,
        Specialization::AlwaysShare,
    )
    .unwrap();
    let main = plan.root("main").unwrap().lower().unwrap();
    let mut targets = Vec::new();
    let mut witnesses = std::collections::BTreeSet::new();
    let mut identities = std::collections::HashSet::new();
    let mut thunks = std::collections::HashSet::new();
    let mut records = 0;
    for request in main.callees().collect::<Vec<_>>().into_iter().rev() {
        let body = request.lower().unwrap();
        for data in body.data_requests() {
            let local = data.lower().unwrap();
            let item = local.initializer();
            assert!(item.ty.0 < local.types().len());
            let imports = local.imports().collect::<Vec<_>>();
            match data.reference() {
                DataRef::Record(_) => {
                    assert!(matches!(data.identity().unwrap(), DataKey::Record(_)));
                    records += 1;
                    assert_eq!(imports.len(), 1);
                }
                DataRef::Members(_, _, _) => {
                    identities.insert(data.identity().unwrap());
                    for import in &imports {
                        if let key @ InstanceKey::Thunk { .. } = import.identity() {
                            thunks.insert(key.clone());
                        }
                    }
                    witnesses.insert(item.name.clone());
                    assert!(!imports.is_empty());
                }
                DataRef::Static(_) => unreachable!(),
            }
            for (offset, value) in item.init.iter().enumerate() {
                match value {
                    Operand::Function(i) => {
                        let function = imports[*i].lower().unwrap();
                        targets.push((
                            item.name.clone(),
                            offset,
                            function.function().name.clone(),
                            imports[*i].identity().symbol(),
                        ));
                    }
                    Operand::SizeOf(t) | Operand::AlignOf(t) => assert!(t.0 < local.types().len()),
                    _ => {}
                }
            }
        }
    }
    assert_eq!(witnesses.len(), 2);
    assert_eq!(identities.len(), 2);
    assert!(thunks.len() >= 2);
    assert!(records > 0);
    let linked = plan.collect(3).unwrap();
    assert_eq!(linked, plan.collect(1).unwrap());
    let projected = plan.root("main").unwrap().collect(3).unwrap();
    // Pull a specific generated thunk by symbol before discovering its
    // table. The sibling bound of the same trait must stay independent.
    let queue = proverb_work::Requests::default();
    let schedule = c::check::BodySchedule {
        schedule: proverb_work::Schedule {
            threads: 1,
            requests: Some(&queue),
        },
        identity: &|_| None,
    };
    let mut thunks: Vec<_> = thunks.into_iter().map(|t| t.symbol()).collect();
    thunks.sort_unstable();
    let _ticket = queue.request(thunks[0], proverb_work::Priority::Blocking);
    assert_eq!(
        projected,
        plan.root("main").unwrap().collect(schedule).unwrap()
    );
    assert_eq!(queue.dispatched(), 1);
    for (name, offset, target, symbol) in targets {
        let slot = projected
            .statics
            .iter()
            .position(|s| s.name == name)
            .unwrap();
        let Operand::Function(j) = projected.statics[slot].init[offset] else {
            panic!("missing projected address")
        };
        assert_eq!(projected.function_symbol(j), symbol);
        let item = linked.statics.iter().find(|s| s.name == name).unwrap();
        let Operand::Function(i) = item.init[offset] else {
            panic!("missing function address")
        };
        assert_eq!(linked.functions[i].name, target);
        assert_eq!(linked.function_symbol(i), symbol);
    }
}

#[test]
fn a_named_static_can_be_requested_without_any_table() {
    let mut st = c::new_store();
    let mut p = corpus_program(
        &mut st,
        "statics-a-string-literal-s-static-held-shared.accept.json",
    );
    let mut other = p.statics[0].clone();
    other.name = "unrelated".into();
    p.statics.make_mut().insert(0, other);
    let checked = Checked13::new(&mut st, &p).unwrap();
    let plan = Erasure::new(
        &checked,
        proverb_target::Target::LITTLE_64,
        Specialization::AlwaysShare,
    )
    .unwrap();
    let main = plan.root("main").unwrap().lower().unwrap();
    let projected = plan.root("main").unwrap().collect(2).unwrap();
    assert_eq!(projected.statics.len(), 1);
    assert_eq!(projected.statics[0].name, "%str0");
    let request = main.data_requests().next().unwrap();
    assert_eq!(request.identity().unwrap(), DataKey::Static("%str0".into()));
    let data = request.lower().unwrap();
    let item = data.initializer();
    assert_eq!(item.name, "%str0");
    assert_eq!(item.init.len(), 5);
    assert_eq!(data.imports().len(), 0);
    let linked = plan.collect(1).unwrap();
    assert_eq!(
        linked
            .statics
            .iter()
            .find(|s| s.name == item.name)
            .unwrap()
            .init,
        item.init
    );
}

/// A shared body has member tables for its type parameters' bounds, not for
/// the bound an associated type of one declares, so a body that calls a
/// member at such a receiver is specialized (M1-606).
#[test]
fn a_member_call_at_a_projected_receiver_is_specialized() {
    let mut st = c::new_store();
    let p = corpus_program(
        &mut st,
        "drops-a-member-called-at-a-projected-type-carrying-its-bound.accept.json",
    );
    let checked = Checked13::new(&mut st, &p).unwrap();
    let cx = Erasure::new(
        &checked,
        proverb_target::Target::LITTLE_64,
        Specialization::AlwaysShare,
    )
    .unwrap()
    .cx;
    assert!(cx.forced("main"));
    let complete = super::body::Constraints::new(&cx);
    assert!(complete.contains("main"));
}

#[test]
fn concrete_abi_requirements_propagate_and_retract_across_dynamic_edges() {
    let mut st = c::new_store();
    let p = corpus_program(
        &mut st,
        "trait-values-a-closed-type-parameter-given-for-a-closed-parameter.accept.json",
    );
    let checked = Checked13::new(&mut st, &p).unwrap();
    let cx = Erasure::new(
        &checked,
        proverb_target::Target::LITTLE_64,
        Specialization::AlwaysShare,
    )
    .unwrap()
    .cx;
    let mut constraints = super::body::Constraints::new(&cx);
    for name in ["outer", "wrap", "id", "nest"] {
        assert_eq!(cx.forced(name), constraints.contains(name));
    }
    assert!(constraints.contains("wrap"));
    assert!(constraints.contains("outer"));
    assert!(!constraints.contains("id"));
    assert!(!constraints.contains("nest"));

    // nest<T> calls id<GPair<T>>. Keep the original caller summary
    // while removing and restoring the callee definition.
    let mut without = p.clone();
    without.bodies.retain(|(name, _)| name != "id");
    let missing = Cx::new(cx.st, &without, cx.target, None).unwrap();
    assert!(missing.body("id").is_none());
    assert_eq!(
        constraints.update(&missing, std::iter::once("id")),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(constraints.contains("id"));
    assert!(constraints.contains("nest"));
    assert!(!constraints.contains("mk"));
    assert!(
        constraints
            .update(&missing, std::iter::once("id"))
            .is_empty()
    );
    assert_eq!(
        constraints.update(&cx, std::iter::once("id")),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(!constraints.contains("id"));
    assert!(!constraints.contains("nest"));
    assert!(constraints.contains("wrap"));
}

#[test]
fn a_bodyless_generic_keeps_its_declared_abi_when_sharing() {
    let mut st = c::new_store();
    let p = corpus_program(
        &mut st,
        "trait-members-a-generic-implementation-s-witness-from-its-parameter-s-at-an-instance.accept.json",
    );
    let checked = Checked13::new(&mut st, &p).unwrap();
    let target = proverb_target::Target::LITTLE_64;
    let shared = erase_with(&checked, target, Specialization::AlwaysShare, 2).unwrap();
    assert!(
        shared
            .functions
            .iter()
            .any(|f| f.name.starts_with("dict_of") && f.body.is_none())
    );
    assert_eq!(shared, erase(&checked, target, 1).unwrap());
}

/// `fn keep<T: Phantom>(x: T) -> T { r := ghost<T>(move x); return move r }`
/// and `main` calling `keep<()>(())`: the call of the erased `ghost` is gone
/// from `keep` whether `keep` is shared or specialized (`erase.phantom`,
/// `fn.erase`).
#[test]
fn a_shared_function_drops_its_call_of_an_erased_function() {
    let st = &mut c::new_store();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13");
    let read = |p: PathBuf| std::fs::read_to_string(&p).unwrap();
    let prelude: c::Program =
        c::terms::with_store(st, || serde_json::from_str(&read(dir.join("prelude.json")))).unwrap();
    let mut f: serde_json::Value = serde_json::from_str(&read(
        dir.join("erased-phantom-values-a-phantom-bounded-parameter.accept.json"),
    ))
    .unwrap();
    let t = serde_json::json!({"param": {"name": "T"}});
    let unit = serde_json::json!({"tuple": {"elems": []}});
    let call = |g: &str, ty: &serde_json::Value, o: serde_json::Value| {
        serde_json::json!({"call": {"apart": [], "args": [{"val": {"o": o}}], "binds": [], "largs": [],
            "f": {"callee": {"fn": {"g": g}}, "indices": [], "types": [ty]}}})
    };
    let mv = |x: &str| serde_json::json!({"move": {"p": {"loc": {"x": x}}}});
    let program = f["program"].as_object_mut().unwrap();
    let fns = program["fns"].as_array_mut().unwrap();
    let mut keep = fns.iter().find(|e| e[0] == "ghost").unwrap()[1].clone();
    keep["erased"] = false.into();
    fns.push(serde_json::json!(["keep", keep]));
    let bodies = program["bodies"].as_array_mut().unwrap();
    bodies.retain(|e| e[0] != "main");
    bodies.push(
        serde_json::json!(["keep", {"var": {"x": "r", "ty": t, "rest": {"assign": {
        "p": {"loc": {"x": "r"}}, "r": call("ghost", &t, mv("x")),
        "rest": {"ret": {"gives": [], "o": mv("r")}}}}}}]),
    );
    bodies.push(serde_json::json!(["main", {"var": {"x": "r", "ty": unit, "rest": {"assign": {
        "p": {"loc": {"x": "r"}}, "r": call("keep", &unit, serde_json::json!({"const": {"c": "unit"}})),
        "rest": {"ret": {"gives": [], "o": {"const": {"c": "unit"}}}}}}}}]));
    let f: c::Fixture = c::terms::with_store(st, || serde_json::from_value(f)).unwrap();
    let program = f.program.complete_after(st, &prelude);
    let checked = Checked13::new(st, &program).unwrap();
    for spec in [
        Specialization::AlwaysShare,
        Specialization::AlwaysSpecialize,
    ] {
        let plan = Erasure::new(&checked, proverb_target::Target::LITTLE_64, spec).unwrap();
        let main = plan.root("main").unwrap().lower().unwrap();
        let keep = main
            .callees()
            .find(|r| matches!(r.identity(), InstanceKey::Function { name, .. } if name == "keep"))
            .unwrap_or_else(|| panic!("{spec:?}: main calls keep"));
        let body = keep.lower().unwrap();
        assert!(
            !body.callees().any(
                |r| matches!(r.identity(), InstanceKey::Function { name, .. } if name == "ghost")
            ),
            "{spec:?}: keep still calls ghost"
        );
    }
}

#[test]
fn shared_memory_uses_the_pointee_parameter_even_with_another_type_first() {
    let mut st = c::new_store();
    let mut p = corpus_program(
        &mut st,
        "memory-runs-a-value-swapped-in-by-a-generic-function.accept.json",
    );
    // As for a Corp operation the first argument is a pointer, but the
    // type of its contents need not be the first or only type parameter.
    let mut take = p.fns.iter().find(|(g, _)| g == "take").unwrap().1.clone();
    let mut extra = take.type_params[0].clone();
    extra.name = "Other".into();
    take.type_params.insert(0, extra);
    p.fns.push(("take_with".into(), take));
    let (_, body) = p.bodies.iter_mut().find(|(g, _)| g == "swap_in").unwrap();
    let c::Stmt::Var { rest, .. } = body else {
        panic!()
    };
    let c::Stmt::Assign {
        r: c::RVal::Call { f, .. },
        ..
    } = rest.as_mut()
    else {
        panic!()
    };
    f.callee = c::Callee::Fn {
        g: "take_with".into(),
    };
    f.types.insert(0, c::Ty::Bool);
    let checked = Checked13::new(&mut st, &p).unwrap();
    let target = proverb_target::Target::LITTLE_64;
    for policy in [
        Specialization::AlwaysShare,
        Specialization::AlwaysSpecialize,
    ] {
        erase_with(&checked, target, policy, 1).unwrap();
    }
}

/// Core accepts a struct that holds itself at larger arguments behind a
/// pointer. Each step of this one doubles its argument, so a limit on how
/// deep a type nests would be reached only after 2^64 types.
#[test]
fn a_struct_that_holds_itself_at_larger_arguments_is_refused() {
    let mut st = c::new_store();
    let mut p = corpus_program(
        &mut st,
        "trait-members-a-value-of-a-struct-that-holds-itself-through-a-pointer.accept.json",
    );
    let tree = |args| c::Ty::Named {
        name: "Tree".into(),
        args,
        indices: vec![],
        evidence: Default::default(),
    };
    let of = |p: &c::Program, name: &str| p.structs.iter().position(|d| d.name == name).unwrap();
    let parameter = p.structs[of(&p, "Held")].type_params[0].clone();
    let t = c::Ty::Param {
        name: parameter.name.clone(),
    };
    let at = of(&p, "Tree");
    let decl = &mut p.structs[at];
    decl.type_params = vec![parameter];
    for (_, field) in &mut decl.fields {
        if let c::Ty::Named { args, .. } = field {
            *args = vec![tree(vec![c::Ty::tuple(vec![t.clone(), t.clone()])])];
        }
    }
    let (_, main) = p.fns.iter_mut().find(|(name, _)| name == "main").unwrap();
    main.params[0].1.1 = tree(vec![c::Ty::Bool]);
    let checked = Checked13::new(&mut st, &p).unwrap();
    for policy in [
        Specialization::AlwaysShare,
        Specialization::AlwaysSpecialize,
    ] {
        let target = proverb_target::Target::LITTLE_64;
        let error = erase_with(&checked, target, policy, 1).unwrap_err();
        assert_eq!(
            error.message,
            "Held is used at ever larger types, so it cannot be compiled once per type"
        );
    }
}
