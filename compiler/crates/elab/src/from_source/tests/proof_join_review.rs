const PRELUDE: &str = r#"
logic fn model(n: Nat) -> Nat { n }
logic fn known(n: Nat) -> Prop { n === n }
fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) {
    let fact = prove!(model(n) === unfold!(model(n)));
    n
}
fn learn(n: u32) -> () gives(@(known(n))) {
    let fact: @(known(n)) = prove!(unfold!(known(n)));
}
"#;

#[test]
fn joined_proofs_keep_their_lexical_owner_and_captured_version() {
    for (body, accepted) in [
        (
            "let mut x = 0u32; { learn(n); let h: @(known(n)) = _; x = if b { 7 } else { 9 }; prove(known(n)) by h; }; x",
            true,
        ),
        (
            "let mut x = 0u32; { learn(n); let h: @(known(n)) = _; x = if b { 7 } else { 9 }; prove(known(n)) by h; }; prove(known(n)); x",
            false,
        ),
        (
            "let mut x = 0u32; { learn(n); prove(known(n)); x = if b { 7 } else { 9 }; }; prove(known(n)); x",
            false,
        ),
        (
            "let x = if b { learn(n); prove(known(n)); 7 } else { learn(n); prove(known(n)); 7 }; prove(known(n)); x",
            false,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let replacement = keep(13); prove(old === old) by h; replacement",
            true,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let replacement = keep(13); prove(replacement === old) by h; replacement",
            false,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let x = keep(13); prove(old === old) by h; x",
            true,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let x = keep(13); prove(x === old) by h; x",
            false,
        ),
        (
            "let x = if b { 7 } else { 9 }; let h: @(x === 7) = _; x",
            false,
        ),
    ] {
        let source = format!("{PRELUDE} fn f(n:u32,b:bool)->u32 {{ {body} }}");
        let result = super::check_example(&source);
        if let Err(error) = &result {
            use super::c::error::Rule;
            assert_eq!(error.decl, "example::f");
            assert!(
                matches!(error.rule, Rule::ElabHole | Rule::SyntaxTerms),
                "{body}: {error:?}"
            );
        }
        assert_eq!(result.is_ok(), accepted, "{body}: {result:?}");
    }
}

#[test]
fn unused_shared_proof_is_checked_at_the_join() {
    use super::c::{self, Stmt};
    let source = format!(
        "{PRELUDE} fn f(n:u32,b:bool)->u32 {{
        let x = if b {{ 7 }} else {{ 9 }};
        let unused: @(x === x) = _;
        x
    }}"
    );
    let (mut st, mut program) = super::checked_example(&source).unwrap();
    c::check::check_program(&mut st, &program).unwrap();
    // Both predecessors now share a single continuation. Corrupt the
    // otherwise unused proof there and check that the kernel rejects it.
    let at = program.bodies.position("example::f").unwrap();
    let mut body = program.bodies.read(at).into_owned();
    let mut stmt = &mut body;
    let mut joined = false;
    loop {
        match stmt {
            Stmt::Var { rest, .. } | Stmt::Assign { rest, .. } => stmt = rest,
            Stmt::Join { body, .. } => {
                joined = true;
                stmt = body;
            }
            Stmt::LetE { x, value, .. } if x == "unused" => {
                assert!(joined);
                *value = c::tree::id(&mut st, &c::tree::c("True.intro", &[]));
                break;
            }
            other => panic!("missing shared evidence in {other:?}"),
        }
    }
    program.bodies.replace(at, &body);
    assert!(c::check::check_program(&mut st, &program).is_err());
}

fn join_with_common_fact() -> (super::Store, super::c::Program) {
    let source = format!(
        "{PRELUDE}
        fn example(b: bool, n: u32) -> u32 {{
            let x = if b {{ keep(n) }} else {{ keep(n) }};
            prove(x === model(n)); x
        }}"
    );
    super::unfilled_example(&source)
}

#[test]
fn shared_placeholder_cannot_turn_a_jump_proof_into_a_proposition() {
    use super::c;
    use c::check::Passes;
    use c::terms::{Terms, View};
    let (mut st, mut program) = join_with_common_fact();
    let original = program.clone();
    let mut valid = program.clone();
    crate::from_typed::fill_holes(&mut st, &mut valid).unwrap();
    c::check::check_program(&mut st, &valid).unwrap();

    // Simulate an elaborator reusing the join parameter's ID for a jump.
    let mut param = None;
    let mut changed = false;
    let last = program.bodies.len() - 1;
    let mut body = program.bodies.read(last).into_owned();
    body.each_mut(&mut |stmt| match stmt {
        c::Stmt::Join { params, .. } => {
            param = params.iter().find_map(|(_, a)| match a {
                c::LogicalTy::Ty { r#type } if matches!(st.tm_view(*r#type), View::Hole { .. }) => {
                    Some(*r#type)
                }
                _ => None,
            });
        }
        c::Stmt::Jump { args, .. } if !changed => {
            for arg in args {
                if let c::LArg::Term { t } = arg
                    && matches!(st.tm_view(*t), View::Hole { .. })
                {
                    *t = param.unwrap();
                    changed = true;
                    break;
                }
            }
        }
        _ => {}
    });
    assert!(changed);
    program.bodies.replace(last, &body);
    let before = program.clone();
    let err = crate::from_typed::fill_holes(&mut st, &mut program).unwrap_err();
    assert_eq!(err.rule, c::error::Rule::CheckJoin);
    assert_eq!(before, program);

    // A failed parallel check must not publish a replayable solution.
    for passes in [Passes::One, Passes::Two] {
        let mut live =
            c::check::FillingSession::new(crate::from_typed::FactSearch, None).with_passes(passes);
        for workers in [3, 1] {
            let err = live
                .check_and_fill(&mut st, &mut program, workers)
                .unwrap_err();
            assert_eq!(err.rule, c::error::Rule::CheckJoin);
            assert_eq!(before, program);
        }
        let mut repaired = original.clone();
        live.check_and_fill(&mut st, &mut repaired, 3).unwrap();
        assert_eq!(repaired, valid);
        let mut replay = original.clone();
        assert!(live.check_and_fill(&mut st, &mut replay, 1).unwrap() > 0);
        assert_eq!(replay, valid);
    }
}

/// Two jumps that leave one hole for their proofs would share the proofs
/// of the last.
#[test]
fn two_jumps_cannot_leave_one_hole_for_their_proofs() {
    use super::c;
    use c::check::Passes;
    use c::terms::{Terms, View};
    let (mut st, mut program) = join_with_common_fact();
    let last = program.bodies.len() - 1;
    let mut first = None;
    program.bodies.edit(last, |body| {
        body.each_mut(&mut |stmt| {
            if let c::Stmt::Jump { args, .. } = stmt
                && let Some(c::LArg::Term { t }) = args.last_mut()
                && matches!(st.tm_view(*t), View::Hole { .. })
            {
                *t = *first.get_or_insert(*t);
            }
        })
    });
    let before = program.clone();
    for passes in [Passes::One, Passes::Two] {
        let search = &crate::from_typed::FactSearch;
        let err = c::check::check_and_fill_indexed(&mut st, &mut program, search, passes, None, 1)
            .map(drop)
            .unwrap_err();
        assert_eq!(err.rule, c::error::Rule::CheckJoin);
        assert_eq!(err.detail, "two jumps leave one hole for the common facts");
        assert_eq!(before, program);
    }
}

#[test]
fn a_search_cannot_supply_the_proposition_as_its_own_jump_proof() {
    use super::{Store, c};
    use crate::from_typed::FactSearch;
    use c::check::{Common, CommonJoin, Search, SearchContext};

    struct WrongProof;
    impl Search for WrongProof {
        fn solve(
            &self,
            context: SearchContext<'_, '_>,
            st: &mut Store,
            logic: &[(String, c::LogicalTy)],
            goal: &c::LogicalTy,
        ) -> Option<c::Tm> {
            FactSearch.solve(context, st, logic, goal)
        }

        fn complete(
            &self,
            context: SearchContext<'_, '_>,
            st: &mut Store,
            logic: &[(String, c::LogicalTy)],
            term: &c::Tm,
            goal: &c::LogicalTy,
        ) -> Result<Vec<(u32, c::Tm)>, Option<c::check::Why>> {
            FactSearch.complete(context, st, logic, term, goal)
        }

        fn stated(
            &self,
            context: SearchContext<'_, '_>,
            st: &mut Store,
            logic: &[(String, c::LogicalTy)],
            value: &c::Tm,
        ) -> Option<(c::Tm, Vec<(u32, c::Tm)>)> {
            FactSearch.stated(context, st, logic, value)
        }

        fn common(
            &self,
            context: SearchContext<'_, '_>,
            st: &mut Store,
            join: &CommonJoin<'_>,
        ) -> Common {
            let mut result = FactSearch.common(context, st, join);
            if let Some((prop, proofs)) = result.facts.first_mut() {
                proofs[0] = *prop;
            }
            result
        }
    }

    let (mut st, mut p) = join_with_common_fact();
    let mut one = p.clone();
    for passes in [c::check::Passes::One, c::check::Passes::Two] {
        let err = c::check::check_and_fill_indexed(&mut st, &mut p, &WrongProof, passes, None, 1)
            .map(drop)
            .unwrap_err();
        assert_eq!(err.rule, c::error::Rule::CheckJoin);
        assert_eq!(err.cause, Some(c::error::Cause::JoinProof));
    }
    crate::from_typed::fill_holes(&mut st, &mut p).unwrap();
    let passes = c::check::Passes::One;
    c::check::check_and_fill_indexed(&mut st, &mut one, &FactSearch, passes, None, 1).unwrap();
    assert_eq!(one, p);
}

#[test]
fn listed_place_reads_in_join_parameters_require_filling() {
    use super::c;
    let (mut st, mut p) = join_with_common_fact();
    crate::from_typed::fill_holes(&mut st, &mut p).unwrap();
    let valid = p.clone();
    let last = p.bodies.len() - 1;
    let mut body = p.bodies.read(last).into_owned();
    body.each_mut(&mut |stmt| {
        if let c::Stmt::Join { listed, params, .. } = stmt {
            for item in listed {
                let now = c::terms::mk::now(&mut st, 0, &item.place);
                for (_, ty) in &mut *params {
                    let changed = ty.subst(&mut st, &[(item.var.clone(), now)]);
                    if changed != *ty {
                        *ty = changed;
                        return;
                    }
                }
            }
        }
    });
    p.bodies.replace(last, &body);
    assert_ne!(p, valid);
    let err = c::check::check_program(&mut st, &p).unwrap_err();
    assert_eq!(err.rule, c::error::Rule::SyntaxTerms);
    crate::from_typed::fill_holes(&mut st, &mut p).unwrap();
    assert_eq!(p, valid);
    c::check::check_program(&mut st, &p).unwrap();
}

/// The parameters found for the exit of the one loop of `body`: how many
/// values and how many facts.
fn found_at_the_exit(body: &str) -> (usize, usize) {
    use super::c::{self, LogicalTy, Stmt};
    let source = format!(
        "fn small(x: u32) -> (r: bool) gives(@(r <==> x < 7)) {{ x < 7 }}
        fn settle(x: &mut u32) -> (r: bool)
            gives(@(r <==> final!(x) < 7), @(final!(x) <= x)) {{
            *x = 0; true
        }}
        fn lower(x: &mut u32) -> (r: bool) gives(@(r ==> final!(x) <= x)) {{ false }}
        fn f(n: u32) -> u32 {{ let mut v = n; {body} v }}"
    );
    let (mut st, program) = super::checked_example(&source).unwrap();
    c::check::check_program(&mut st, &program).unwrap();
    let mut body = program
        .bodies
        .find("example::f")
        .unwrap()
        .read()
        .into_owned();
    let mut exits = vec![];
    body.each_mut(&mut |stmt| {
        if let Stmt::Loop { exit_params, .. } = stmt {
            let values = exit_params
                .iter()
                .filter(|(_, a)| matches!(a, LogicalTy::Snap { .. }))
                .count();
            exits.push((values, exit_params.len() - values));
        }
    });
    assert_eq!(exits.len(), 1, "{body:?}");
    exits[0]
}

/// The one exit of a `while` goes on with the values its condition made that
/// say something of what is still in scope, and with no others: each fact
/// kept is one that every later search reads.
#[test]
fn a_loop_s_exit_takes_what_its_condition_made() {
    for (body, found) in [
        // the call's result, what the call gives of it, and what it came to
        ("while !small(v) { v = 0; }", (1, 2)),
        // what a place held before the condition wrote it is the loop's own
        ("while !settle(&mut v) { v = 0; }", (1, 2)),
        // and a result known only by that tells the code after it nothing
        ("while lower(&mut v) { v = 0; }", (0, 0)),
        ("while v >= 7 { v = 0; }", (0, 1)),
        // arrivals that made their own values share none
        ("while !small(v) { if v == 9 { break; } v = 0; }", (0, 0)),
    ] {
        assert_eq!(found_at_the_exit(body), found, "{body}");
    }
}
