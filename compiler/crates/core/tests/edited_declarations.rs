//! A session that follows edits of any declaration gives what a check of the
//! whole program gives.
mod random_edits;

use proverb_core::chapter13 as c;
use random_edits::{Edits, Intro, seeds};

#[test]
fn every_declaration_comes_goes_and_changes_beside_kept_results() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let (mut sparse, mut accepted, mut rejected) = (0, 0, 0);
    // six seeds have too few accepted programs: about 85% follow, and one
    // sample of 78 had 75%
    for seed in seeds(1..13) {
        println!("seed {seed}");
        let mut edits = Edits::new(seed);
        let mut live = c::check::FillingSession::new(Intro, Some(&library));
        for _ in 0..40 {
            edits.next(&mut st);
            let (mut fresh, mut filled) = (edits.all.clone(), edits.all.clone());
            let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
            let result = live.check_and_fill(&mut st, &mut filled, 1);
            assert_eq!(result.map(drop), whole);
            assert!(c::exactly(|| filled == fresh));
            edits.judged(whole.is_ok());
            if whole.is_ok() {
                accepted += 1;
                sparse += usize::from(live.sparse());
            } else {
                rejected += 1;
            }
        }
    }
    println!("{sparse} of {accepted} followed, {rejected} rejected");
    // The first check of a session is a whole one, and so is one after a
    // program with no functions.
    assert!(sparse * 10 > accepted * 8, "{sparse} of {accepted}");
    assert!(rejected > 50, "{rejected}");
}

/// Types that trade places say nothing else, and the next edit still finds
/// each where it stands.
#[test]
fn an_edit_follows_types_that_only_moved() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut live = c::check::FillingSession::new(Intro, Some(&library));
    let run: ((String, c::FnSig), (String, c::Stmt)) = c::terms::with_store(&mut st, || {
        let sig = serde_json::json!(["run", {
            "cAbi": false, "dropDef": false, "erased": false, "generic": [],
            "gives": [], "intrinsic": null, "needs": [], "params": [],
            "result": "result", "results": 0, "typeParams": [],
            "ret": { "owned": { "ty": "bool" } },
        }]);
        let body = serde_json::json!(["run", { "ret": {
            "gives": [], "o": { "const": { "c": { "bool": { "value": true } } } },
        } }]);
        let signature = serde_json::from_value(sig).unwrap();
        (signature, serde_json::from_value(body).unwrap())
    });
    let revisions: [&[(&str, &[&str])]; 4] = [
        &[("One", &["a"]), ("Two", &["a", "b"])],
        &[("Two", &["a", "b"]), ("One", &["a"])],
        &[("Two", &["a", "b", "c"]), ("One", &["a"])],
        &[("Two", &["a", "b", "c"])],
    ];
    for (i, types) in revisions.iter().enumerate() {
        let inductive = |(name, ctors): &(&str, &[&str])| {
            let ctor = |c: &&str| {
                let ty = serde_json::json!({ "constant": { "levels": [], "name": name } });
                serde_json::json!({ "name": format!("{name}.{c}"), "type": ty })
            };
            serde_json::json!({
                "name": name,
                "params": 0,
                "type": { "sort": { "level": 1 } },
                "ctors": ctors.iter().map(ctor).collect::<Vec<_>>(),
            })
        };
        let rows: Vec<_> = types.iter().map(inductive).collect();
        let mut program = c::terms::with_store(&mut st, || c::Program {
            inductives: serde_json::from_value(rows.into()).unwrap(),
            ..Default::default()
        });
        program.fns.push(run.0.clone());
        program.bodies.push(run.1.clone());
        let mut program = program.after(c::prelude());
        program.share_clients();
        let (mut fresh, mut filled) = (program.clone(), program);
        let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
        let result = live.check_and_fill(&mut st, &mut filled, 1);
        assert_eq!(whole, Ok(()));
        assert_eq!(result.map(drop), whole);
        assert!(c::exactly(|| filled == fresh));
        assert!(i == 0 || live.sparse(), "revision {i}");
    }
}
