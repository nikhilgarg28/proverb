//! The model's programs and verdicts (`CoreSpec.Instances`), which
//! `litmus-chapter13` holds.
use super::*;
use crate::chapter13::{Fixture, new_store, terms};
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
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
    let prelude: Program = terms::with_store(&mut st, || serde_json::from_str(&prelude).unwrap());
    for path in paths {
        let text = read(&path);
        let fixture: Fixture = terms::with_store(&mut st, || serde_json::from_str(&text).unwrap());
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
            ],
            proofs: vec![],
        });
        let mut follow = Follow::empty(&program, Library::Checked, 0, 0);
        let ty = follow.over(&nested, &[]);
        assert_eq!(follow.class(ty, 0, FUEL, Class::Copy), copy);
        assert_eq!(follow.class(ty, 0, FUEL, Class::Plain), copy);
        assert!(follow.class(ty, 0, FUEL, Class::Discard));
    }
}
