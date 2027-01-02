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
        let main = program.bodies.names().position(|n| n == function).unwrap();
        let mut all = vec![];
        paths(&mut program.bodies.read(main).clone(), &[], &mut all);
        assert!(all.iter().any(|p| p == expected), "{name}: {all:?}");
        // Both bodies have one type parameter. An all-roots link can
        // skip them entirely when the fixture has no concrete caller.
        let instance = Instance {
            name: function.into(),
            types: [c::Ty::Bool].into(),
            key: Key::from(InstanceKey::Function {
                name: function.into(),
                arguments: vec![ty::RTy::bool()],
                chosen: vec![],
            }),
            evidence: vec![].into(),
        };
        for path in all {
            let mut broken = program.clone();
            (broken.bodies).edit(main, |body| break_at(body, &path).unwrap());
            let cx = Cx::new(
                st,
                &broken,
                proverb_target::Target::LITTLE_64,
                c::Functions::new(&broken).into_positions(),
            )
            .unwrap();
            let Err(e) = link::lower_one(&cx, &instance) else {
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
    let callee = main.callees().find(|r| matches!(&*r.identity(), InstanceKey::Function { name, arguments, .. } if name == "get_or" && !arguments.is_empty())).unwrap();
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
    // `main` itself passes the shared functions what they need.
    let callees = main.callees().collect::<Vec<_>>().into_iter().rev();
    let callees = callees.map(|request| request.lower().unwrap());
    for body in callees.chain([plan.root("main").unwrap().lower().unwrap()]) {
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
                        let key = import.identity();
                        if let InstanceKey::Thunk { .. } = *key {
                            thunks.insert(key);
                        }
                    }
                    witnesses.insert(item.name.clone());
                    assert!(!imports.is_empty());
                }
                DataRef::Enum(_) => {
                    assert!(matches!(data.identity().unwrap(), DataKey::Enum(_)));
                    assert!(imports.is_empty());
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
    let whole = super::body::Constraints::new(&cx);
    for name in ["outer", "wrap", "id", "nest"] {
        assert_eq!(cx.forced(name), whole.contains(name));
    }
    let mut constraints = super::body::Constraints::new(&cx);
    assert!(constraints.contains("wrap"));
    assert!(constraints.contains("outer"));
    assert!(!constraints.contains("id"));
    assert!(!constraints.contains("nest"));

    // nest<T> calls id<GPair<T>>. Keep the original caller summary
    // while removing and restoring the callee definition.
    let mut without = p.clone();
    without.bodies.retain(|row| row.name() != "id");
    let missing = Cx::new(
        cx.st,
        &without,
        cx.target,
        c::Functions::new(&without).into_positions(),
    )
    .unwrap();
    assert!(missing.body("id").is_none());
    assert_eq!(
        constraints.update(&missing, std::iter::once("id"), std::iter::empty()),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(constraints.contains("id"));
    assert!(constraints.contains("nest"));
    assert!(!constraints.contains("mk"));
    assert!(
        constraints
            .update(&missing, std::iter::once("id"), std::iter::empty())
            .is_empty()
    );
    assert_eq!(
        constraints.update(&cx, std::iter::once("id"), std::iter::empty()),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(!constraints.contains("id"));
    assert!(!constraints.contains("nest"));
    assert!(constraints.contains("wrap"));

    // A graph that was asked about one caller only reads what the caller
    // leads to, and follows the same edits.
    let mut partial = super::body::Constraints::default();
    assert!(!partial.demand(&cx, "nest"));
    assert_eq!(
        partial.update(&missing, std::iter::once("id"), std::iter::empty()),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(partial.contains("nest"));
    assert_eq!(
        partial.update(&cx, std::iter::once("id"), std::iter::empty()),
        ["id".to_string(), "nest".to_string()].into()
    );
    assert!(!partial.contains("nest"));
    // one that nothing asked about is not read for an edit
    assert!(
        super::body::Constraints::default()
            .update(&missing, std::iter::once("id"), std::iter::empty())
            .is_empty()
    );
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
            .find(|r| match &*r.identity() {
                InstanceKey::Function { name, .. } => {
                    name == "keep" && spec == Specialization::AlwaysSpecialize
                }
                InstanceKey::Shared(name) => name == "keep" && spec == Specialization::AlwaysShare,
                _ => false,
            })
            .unwrap_or_else(|| panic!("{spec:?}: main calls keep"));
        let body = keep.lower().unwrap();
        assert!(
            !body.callees().any(
                |r| matches!(&*r.identity(), InstanceKey::Function { name, .. } if name == "ghost")
            ),
            "{spec:?}: keep still calls ghost"
        );
    }
}

#[test]
fn erasure_shares_current_checked_positions_across_rejection_and_reordering() {
    let mut st = c::new_store();
    let mut p = corpus_program(
        &mut st,
        "trait-values-a-closed-type-parameter-given-for-a-closed-parameter.accept.json",
    );
    let mut session = c::check::Session::default();
    let check = |st: &mut _, p: &c::Program, session: &mut _| {
        let (checked, _) = Checked13::in_session(st, p, session, 1).unwrap();
        let plan = Erasure::new(
            &checked,
            proverb_target::Target::LITTLE_64,
            Specialization::AlwaysShare,
        )
        .unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &checked.functions,
            &plan.cx.functions
        ));
        for (i, name) in p.fns.names().enumerate() {
            assert_eq!(plan.cx.fn_id(name), Some(i));
            assert_eq!(
                plan.cx.body_slot(name),
                p.bodies.names().position(|n| n == name)
            );
        }
        checked.functions
    };
    let first = check(&mut st, &p, &mut session);
    let mut broken = p.clone();
    broken.bodies.push_shared(p.bodies.shared(0));
    assert!(Checked13::in_session(&mut st, &broken, &mut session, 1).is_err());
    let name = p.bodies.name(0).to_owned();
    p.bodies.make_mut().swap(0, 1);
    let second = check(&mut st, &p, &mut session);
    assert_eq!(first.positions(&name).unwrap().1, Some(0));
    assert_eq!(second.positions(&name).unwrap().1, Some(1));
    let clean = Checked13::new(&mut st, &p).unwrap();
    assert_eq!(clean.functions.positions(&name), second.positions(&name));
}

/// A function with every index into the program replaced by zero, and what
/// each index named, in order.
fn named_references(p: &Program, f: &crate::ir::Function) -> (crate::ir::Function, Vec<Named>) {
    use crate::ir::GlobalRef;
    let mut f = f.clone();
    let mut names = vec![];
    let ty = |id: &mut crate::ir::TypeId, names: &mut Vec<Named>| {
        names.push(Named::Type(type_name(p, *id)));
        id.0 = 0;
    };
    ty(&mut f.result, &mut names);
    for local in &mut f.locals {
        ty(&mut local.ty, &mut names);
    }
    for s in &mut f.statements {
        let Ok(()) = s.try_for_each_global_mut(|r| {
            let (i, name): (&mut usize, _) = match r {
                GlobalRef::Type(t) => {
                    ty(t, &mut names);
                    return Ok::<_, std::convert::Infallible>(());
                }
                GlobalRef::Function(i) | GlobalRef::ForeignFn(i) => {
                    (i, Named::Function as fn(usize) -> Named)
                }
                GlobalRef::Static(i) => (i, Named::Static as fn(usize) -> Named),
                GlobalRef::Struct(i) => {
                    names.push(Named::Type(p.structs[*i].name.clone()));
                    *i = 0;
                    return Ok(());
                }
                GlobalRef::Enum(i) => {
                    names.push(Named::Type(p.enums[*i].name.clone()));
                    *i = 0;
                    return Ok(());
                }
            };
            names.push(name(std::mem::replace(i, 0)));
            Ok(())
        });
    }
    (f, names)
}

#[derive(Debug, PartialEq)]
enum Named {
    Function(usize),
    Static(usize),
    Type(String),
}

fn type_name(p: &Program, t: crate::ir::TypeId) -> String {
    use crate::ir::Type;
    match &p.types[t.0] {
        Type::Struct(i) => format!("struct {}", p.structs[*i].name),
        Type::Enum(i) => format!("enum {}", p.enums[*i].name),
        Type::Pointer(t) => format!("*{}", type_name(p, *t)),
        Type::Slice(t) => format!("[{}]", type_name(p, *t)),
        Type::Array(t, n) => format!("[{}; {n}]", type_name(p, *t)),
        Type::FnPtr(ps, r) => {
            let ps: Vec<_> = ps
                .iter()
                .map(|(m, t)| format!("{m:?} {}", type_name(p, *t)))
                .collect();
            format!("fn({}) -> {}", ps.join(", "), type_name(p, *r))
        }
        scalar => format!("{scalar:?}"),
    }
}

/// Walk both programs from their common roots. Every function and table the
/// smaller one can reach is the larger one's, except table entries that
/// stand for a member no body calls and words that nothing reads.
fn assert_same_but_for_uncalled(name: &str, all: &Program, called: &Program, roots: usize) {
    use crate::ir::Operand;
    let mut functions = std::collections::BTreeMap::new();
    let mut statics = std::collections::BTreeMap::new();
    let mut pending: Vec<_> = (0..roots)
        .map(Named::Function)
        .zip((0..roots).map(Named::Function))
        .collect();
    while let Some(pair) = pending.pop() {
        match pair {
            (Named::Function(a), Named::Function(b)) => {
                if let Some(old) = functions.insert(b, a) {
                    assert_eq!(old, a, "{name}");
                    continue;
                }
                let (f, fs) = named_references(all, &all.functions[a]);
                let (g, gs) = named_references(called, &called.functions[b]);
                assert_eq!(f, g, "{name}");
                assert_eq!(fs.len(), gs.len(), "{name}");
                pending.extend(fs.into_iter().zip(gs));
            }
            (Named::Static(a), Named::Static(b)) => {
                if let Some(old) = statics.insert(b, a) {
                    assert_eq!(old, a, "{name}");
                    continue;
                }
                let (s, t) = (&all.statics[a], &called.statics[b]);
                assert_eq!((&s.name, s.init.len()), (&t.name, t.init.len()), "{name}");
                assert_eq!(type_name(all, s.ty), type_name(called, t.ty), "{name}");
                for words in s.init.iter().zip(&t.init) {
                    match words {
                        (_, Operand::Function(b))
                            if called.functions[*b].name.ends_with("<uncalled>") => {}
                        (Operand::Function(a), Operand::Function(b)) => {
                            pending.push((Named::Function(*a), Named::Function(*b)));
                        }
                        // No entry of this table needs what it would lead to.
                        (Operand::Address(_), Operand::Address(itself)) if *itself == b => {}
                        (Operand::Address(a), Operand::Address(b)) => {
                            pending.push((Named::Static(*a), Named::Static(*b)));
                        }
                        (Operand::SizeOf(a), Operand::SizeOf(b))
                        | (Operand::AlignOf(a), Operand::AlignOf(b))
                        | (Operand::SpareOf(a, _), Operand::SpareOf(b, _))
                        | (Operand::EnumOf(a, _), Operand::EnumOf(b, _)) => {
                            assert_eq!(type_name(all, *a), type_name(called, *b), "{name}");
                        }
                        (a, b) => assert_eq!(a, b, "{name}"),
                    }
                }
            }
            (a, b) => assert_eq!(a, b, "{name}"),
        }
    }
    // What the walk did not reach stands only in tables.
    for (i, f) in called.functions.iter().enumerate() {
        assert!(
            functions.contains_key(&i) || f.name.ends_with("<uncalled>"),
            "{name}: {} is not in the full program",
            f.name
        );
    }
}

#[test]
fn leaving_out_uncalled_members_changes_nothing_else() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13");
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.ends_with(".accept.json"))
        .collect();
    names.sort();
    let (mut smaller, mut compared) = (0, 0);
    for name in names {
        let mut st = c::new_store();
        let program = corpus_program(&mut st, &name);
        if program.traits.iter().all(|t| t.members.is_empty()) {
            continue;
        }
        let checked = Checked13::new(&mut st, &program).unwrap();
        let mut target = proverb_target::Target::LITTLE_64;
        if let Some(bits) = program.pointer_width {
            target.pointer_width = proverb_target::PointerWidth::from_bits(bits).unwrap();
        }
        target.scalar_align = program.scalar_align;
        for specialization in [
            Specialization::AlwaysShare,
            Specialization::AlwaysSpecialize,
            Specialization::Threshold(3),
        ] {
            let erase = |entries, threads| {
                let policy = Policy {
                    specialization,
                    entries,
                };
                let plan = Erasure::new(&checked, target, policy)?;
                // foreign code calls a second function where the result has
                // another form in C
                let mut roots = 0;
                for (name, sig) in program.fns.iter() {
                    if plan.root(name).is_some() {
                        let body = plan.cx.body(name).is_some();
                        roots += 1 + usize::from(body && body::result::converts(&plan.cx, sig)?);
                    }
                }
                plan.collect(threads).map(|p| (p, roots))
            };
            let (all, roots) = match erase(Entries::All, 1) {
                // a type that has no layout at the arguments of one instance
                Err(e) if e.kind == ErrorKind::Refused => {
                    assert_eq!(erase(Entries::All, 8).unwrap_err(), e, "{name}");
                    continue;
                }
                erased => erased.unwrap_or_else(|e| panic!("{name}: {e:?}")),
            };
            let (called, _) = erase(Entries::Called, 1).unwrap();
            assert_same_but_for_uncalled(&name, &all, &called, roots);
            assert_eq!(called, erase(Entries::Called, 8).unwrap().0, "{name}");
            compared += 1;
            smaller += usize::from(called.functions.len() < all.functions.len());
        }
    }
    assert!(
        compared >= 100 && smaller >= 1,
        "{compared} compared, {smaller} smaller"
    );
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
    let swap = p.bodies.position("swap_in").unwrap();
    p.bodies.edit(swap, |body| {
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
        f.types = [c::Ty::Bool]
            .into_iter()
            .chain(f.types.iter().cloned())
            .collect();
    });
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
        indices: vec![].into(),
        evidence: Default::default(),
    };
    let of = |p: &c::Program, name: &str| p.structs.iter().position(|d| d.name == name).unwrap();
    let parameter = p.structs[of(&p, "Held")].type_params[0].clone();
    let t = c::Ty::Param {
        name: parameter.name,
    };
    let at = of(&p, "Tree");
    let decl = &mut p.structs[at];
    decl.type_params = vec![parameter];
    for (_, field) in &mut decl.fields {
        if let c::Ty::Named { args, .. } = field {
            *args = vec![tree(vec![c::Ty::tuple(vec![t.clone(), t.clone()])].into())].into();
        }
    }
    let (_, main) = p.fns.iter_mut().find(|(name, _)| name == "main").unwrap();
    main.params[0].1.1 = tree(vec![c::Ty::Bool].into());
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
