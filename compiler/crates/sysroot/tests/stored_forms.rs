//! The forms of Core the library file holds read back as written: the file
//! is postcard, which does not describe itself, so a form that leaves empty
//! fields out of JSON must write them all there.
use proverb_core::chapter13 as c;
use std::sync::Arc;

fn round_trip<T>(st: &mut proverb_store::terms::Store, v: &T)
where
    T: serde::Serialize + serde::de::DeserializeOwned + std::fmt::Debug + PartialEq,
{
    let bytes = c::terms::with_ids(st, || postcard::to_allocvec(v)).unwrap();
    let back: T = c::terms::with_ids(st, || postcard::from_bytes(&bytes)).unwrap();
    assert_eq!(&back, v);
    // and as JSON, its terms as trees
    let json = c::terms::with_store(st, || serde_json::to_string(v)).unwrap();
    let back: T = c::terms::with_store(st, || serde_json::from_str(&json)).unwrap();
    assert_eq!(&back, v);
}

fn u32_ty() -> c::Ty {
    c::Ty::Int {
        width: 32,
        signed: false,
        size: false,
    }
}

#[test]
fn bounds_read_back_with_any_fields_present() {
    let st = &mut c::new_store();
    let key = c::tree::id(st, &c::TmTree::Var { x: "k".into() });
    let binding = vec![("Item".to_string(), u32_ty())];
    for (args, indices, bindings) in [
        (vec![], vec![], vec![]),
        (vec![u32_ty()], vec![], vec![]),
        (vec![], vec![key], vec![]),
        (vec![u32_ty()], vec![key], vec![]),
        (vec![], vec![], binding.clone()),
        (vec![u32_ty()], vec![key], binding.clone()),
    ] {
        round_trip(
            st,
            &c::Bound {
                r#trait: "T".into(),
                args: args.into(),
                indices: indices.into(),
                bindings: bindings
                    .iter()
                    .map(|(n, t)| (n.into(), t.clone()))
                    .collect(),
            },
        );
    }
}

#[test]
fn fields_left_out_of_json_read_back() {
    let st = &mut c::new_store();
    for size in [false, true] {
        round_trip(
            st,
            &c::Const::Int {
                value: "7".parse().unwrap(),
                width: 64,
                signed: false,
                size,
            },
        );
    }
    let sig = |closed: Vec<String>| c::FnSig {
        type_params: vec![],
        generic: vec![],
        params: vec![("x".into(), (c::Mode::Val, u32_ty()))],
        needs: vec![],
        ret: c::FnResult::Owned { ty: u32_ty() },
        result: "r".into(),
        gives: vec![],
        results: 0,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed,
        instruction: None,
        module: None,
    };
    round_trip(st, &sig(vec![]));
    for c_abi in [false, true] {
        round_trip(
            st,
            &c::StructDecl {
                fixed_layout: false,
                coerce_field: None,
                closed: vec![],
                foreign: false,
                c_abi,
                register: None,
                merged: false,
                name: "Wire".into(),
                type_params: vec![],
                indices: vec![],
                conditions: vec![],
                proof_indices: vec!["x".into()],
                fields: vec![("x".into(), u32_ty())],
                proofs: vec![],
                plain: true,
                linear: false,
                copy: true,
                drop: None,
                derived_drop: false,
                model: None,
                own: None,
                phantom: false,
                sealed: None,
                align: None,
                address: c_abi,
                order: None,
                cell: None,
            },
        );
    }
    round_trip(st, &sig(vec!["T".into()]));
}

#[test]
fn operands_of_instructions_read_back() {
    let st = &mut c::new_store();
    let h = c::tree::id(st, &c::TmTree::Var { x: "h".into() });
    let p = c::Place::Loc { x: "rax".into() };
    let sum = |index| c::AddrSum {
        base: c::Operand::Copy { p: p.clone() },
        index,
        disp: -8,
    };
    let scaled = Some((c::Operand::Copy { p: p.clone() }, 4));
    round_trip(st, &c::Arg::Addr { sum: sum(scaled) });
    round_trip(
        st,
        &c::Arg::MemAt {
            m: c::Mode::Shr,
            p: p.clone(),
            at: c::MemAddr {
                sum: sum(None),
                proof: h,
            },
        },
    );
    for proof in [None, Some(h)] {
        let (ty, p) = (u32_ty(), p.clone());
        round_trip(st, &c::Arg::Part { ty, p, proof });
    }
}

#[test]
fn a_static_reads_back_shared_or_not() {
    let st = &mut c::new_store();
    for shared in [false, true] {
        round_trip(
            st,
            &c::StaticDecl {
                name: "LIMIT".into(),
                ty: u32_ty(),
                init: c::Datum::Const {
                    c: c::Const::Int {
                        value: "7".parse().unwrap(),
                        width: 32,
                        signed: false,
                        size: false,
                    },
                },
                mutable: false,
                shared,
            },
        );
    }
}

#[test]
fn an_id_of_another_store_or_sort_is_refused() {
    let (st, other) = (&mut c::new_store(), &mut c::new_store());
    // A variable is its id, and a function has a node. `st` has neither.
    let x = c::tree::var("only there");
    for t in [c::tree::lam(x.clone(), x.clone()), x] {
        let there = c::tree::id(other, &t);
        let bytes = postcard::to_allocvec(&there.0.0).unwrap();
        let back: Result<c::Tm, _> = c::terms::with_ids(st, || postcard::from_bytes(&bytes));
        assert!(back.is_err(), "{t:?}");
        let back: c::Tm = c::terms::with_ids(other, || postcard::from_bytes(&bytes)).unwrap();
        assert_eq!(back, there);
    }
    let shape = c::tree::shape_id(
        st,
        &c::ShapeTree::Scalar {
            r#type: Arc::new(c::TmTree::Var { x: "t".into() }),
        },
    );
    let bytes = postcard::to_allocvec(&shape.0.0).unwrap();
    let back: Result<c::Tm, _> = c::terms::with_ids(st, || postcard::from_bytes(&bytes));
    assert!(back.is_err());
    let back: c::Shape = c::terms::with_ids(st, || postcard::from_bytes(&bytes)).unwrap();
    assert_eq!(back, shape);
}
