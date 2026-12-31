//! The model's programs and verdicts (`CoreSpec.Instances`), which
//! `litmus-chapter13` holds.
use super::*;
use crate::chapter13::{Fixture, new_store, terms};
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

/// The walk computes with associated types, which ends for programs that
/// pass this rule. It runs after it.
fn endless(f: &Fixture) -> bool {
    let rule = Rule::CheckImplFoundedAssoc;
    f.error.as_ref().is_some_and(|e| e.rule == rule)
}

#[test]
fn the_check_agrees_with_the_model_on_every_program() {
    let read = |path: &std::path::Path| std::fs::read_to_string(path).unwrap();
    let mut wrong = vec![];
    let mut refused = 0;
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .filter(|p| !p.ends_with("prelude.json"))
        .collect();
    paths.sort();
    let mut st = new_store();
    let prelude = read(&corpus().join("prelude.json"));
    let prelude: Program = terms::with_store(&mut st, || terms::from_json(&prelude).unwrap());
    for path in paths {
        let text = read(&path);
        let fixture: Fixture = terms::with_store(&mut st, || terms::from_json(&text).unwrap());
        if endless(&fixture) {
            continue;
        }
        let whole = fixture.program.complete_after(&mut st, &prelude);
        let found = check(&whole).map(Rejected::error);
        // a program that the rest of Core refuses may be refused here too
        let model = fixture.error.filter(|e| RULES.contains(&e.rule));
        refused += u32::from(model.is_some());
        if found != model && (fixture.accept || model.is_some()) {
            wrong.push(format!("{}: model {model:?}, here {found:?}", fixture.name));
        }
    }
    assert!(wrong.is_empty(), "{refused} refused\n{}", wrong.join("\n"));
    assert!(refused > 0, "no program for this check");
}

#[test]
fn structural_class_depth_in_generic_instances() {
    let program = Program::default();
    for (leaf, copy) in [
        (c::Ty::Bool, true),
        (
            c::Ty::Slice {
                elem: Box::new(c::Ty::Bool),
            },
            false,
        ),
    ] {
        let nested = (0..100).fold(leaf, |part, _| c::Ty::Tuple {
            elems: vec![
                c::Ty::Array {
                    elem: Box::new(part),
                    len: c::Len::Lit { n: 1 },
                },
                c::Ty::Bool,
            ]
            .into(),
            proofs: vec![].into(),
        });
        let mut follow = Follow::empty(&program, Library::Checked, 0, 0);
        let ty = follow.over(&nested, &[]);
        assert_eq!(follow.class(ty, 0, FUEL, Class::Copy), copy);
        assert_eq!(follow.class(ty, 0, FUEL, Class::Plain), copy);
        assert!(follow.class(ty, 0, FUEL, Class::Discard));
    }
}

/// Every instance, as its function and its types.
fn instances(of: &Instances) -> std::collections::BTreeSet<(String, Vec<String>)> {
    let kept = of.0.as_ref().expect("an accepted program");
    let show = |i: &Instance| {
        let types = kept.types.parts(i.types).iter();
        let function = kept.functions[i.function as usize].name;
        (
            kept.types.name(function).to_string(),
            types.map(|&t| kept.types.show(t, 100)).collect(),
        )
    };
    kept.instances.iter().map(show).collect()
}

/// The programs that differ from `p` in one declaration of its own.
fn neighbours(p: &Program) -> Vec<Program> {
    let mut out = vec![];
    for i in p.structs.layers().0.len()..p.structs.len() {
        let mut without = p.clone();
        let name = p.structs[i].name.clone();
        without.structs.retain(|s| s.name != name);
        out.push(without);
        let mut other = p.clone();
        let mut row = p.structs[i].clone();
        row.fields.clear();
        other.structs.set(i, row);
        out.push(other);
    }
    for i in p.enums.layers().0.len()..p.enums.len() {
        let mut other = p.clone();
        let mut row = p.enums[i].clone();
        row.variants.reverse();
        row.variants.truncate(1);
        other.enums.set(i, row);
        out.push(other);
    }
    for i in p.impls.layers().0.len()..p.impls.len() {
        let mut without = p.clone();
        let name = p.impls[i].name.clone();
        without.impls.retain(|i| i.name != name);
        out.push(without);
        let mut other = p.clone();
        let mut row = p.impls[i].clone();
        row.assoc_tys.clear();
        row.members.pop();
        other.impls.set(i, row);
        out.push(other);
    }
    out
}

/// What is kept across edits of declarations has every instance that a check
/// from the start finds, there and back.
#[test]
fn an_edited_declaration_leaves_no_instance_out() {
    let read = |path: &std::path::Path| std::fs::read_to_string(path).unwrap();
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .filter(|p| !p.ends_with("prelude.json"))
        .collect();
    paths.sort();
    let mut st = new_store();
    let prelude = read(&corpus().join("prelude.json"));
    let prelude: Program = terms::with_store(&mut st, || terms::from_json(&prelude).unwrap());
    let (mut edits, mut followed) = (0, 0);
    for path in paths {
        let text = read(&path);
        let fixture: Fixture = terms::with_store(&mut st, || terms::from_json(&text).unwrap());
        if endless(&fixture) {
            continue;
        }
        let whole = fixture.program.complete_after(&mut st, &prelude);
        let mut kept = Instances::default();
        if kept.check(&whole, Library::Follow).rejected.is_some() {
            continue;
        }
        for edited in neighbours(&whole) {
            for p in [&edited, &whole] {
                let mut fresh = Instances::default();
                let expected = fresh.check(p, Library::Follow).rejected.is_some();
                let found = kept.check(p, Library::Follow);
                assert_eq!(found.rejected.is_some(), expected, "{}", fixture.name);
                edits += 1;
                followed += usize::from(found.kept);
                if !expected {
                    let (all, wanted) = (instances(&kept), instances(&fresh));
                    let missing: Vec<_> = wanted.difference(&all).collect();
                    assert!(missing.is_empty(), "{}: {missing:?}", fixture.name);
                }
            }
        }
    }
    assert!(followed * 2 > edits, "{followed} of {edits} followed");
}
