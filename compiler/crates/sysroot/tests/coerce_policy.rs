//! Compare the library strategy with the original table using the stored
//! library, as a downstream package does. Check the entire derivation,
//! including the side of a group and the literal or symbolic stride.
#[path = "coerce_policy/oracle.rs"]
mod oracle;
use oracle::compare;
use proverb_core::chapter13::{
    Len, StructDecl, Ty,
    coerce::{At, Side, Step, mismatch, propose},
    kernel::Admission,
};

fn fixed(t: Ty, n: u64) -> Ty {
    array(t, Len::Lit { n })
}

fn array(t: Ty, len: Len) -> Ty {
    Ty::Array {
        elem: Box::new(t),
        len,
    }
}

fn slice(t: Ty) -> Ty {
    Ty::Slice { elem: Box::new(t) }
}

fn named(name: &str) -> Ty {
    Ty::Named {
        name: name.into(),
        args: vec![].into(),
        indices: vec![].into(),
        evidence: Default::default(),
    }
}

fn wrapper(name: &str, payload: Ty, private: bool) -> StructDecl {
    StructDecl {
        cell: None,
        fixed_layout: true,
        coerce_field: Some(0),
        closed: vec![],
        c_abi: false,
        address: false,
        register: None,
        name: name.into(),
        type_params: vec![],
        indices: vec![],
        conditions: vec![],
        proof_indices: vec![],
        fields: vec![("field".into(), payload)],
        proofs: vec![],
        plain: true,
        linear: false,
        copy: false,
        drop: None,
        model: None,
        own: None,
        phantom: false,
        sealed: private.then(|| "vault".into()),
        align: None,
        derived_drop: false,
        foreign: false,
        merged: false,
        order: None,
    }
}

#[test]
fn foundation_matches_the_original_table() {
    let lib = proverb_sysroot::ensure(proverb_target::Target::host(), &mut |_| {}).unwrap();
    let mut store = lib.new_store();
    let mut program = lib.program.clone();
    let common = named("Common");
    let public = named("Public");
    let private = named("Private");
    program.structs.push(wrapper("Common", Ty::Bool, false));
    program
        .structs
        .push(wrapper("Public", common.clone(), false));
    program
        .structs
        .push(wrapper("Private", common.clone(), true));
    for i in 0..128 {
        program
            .structs
            .push(wrapper(&format!("Id{i}"), Ty::Bool, false));
    }
    for name in ["Local", "Wire"] {
        program.structs.push(StructDecl {
            coerce_field: None,
            closed: vec![],
            ..wrapper(name, Ty::Bool, false)
        });
    }
    let kernel =
        Admission::new_waiting(&mut store, &program, lib.base(), &Default::default()).finish();
    let a = Ty::Param { name: "A".into() };
    let b = Ty::Param { name: "B".into() };
    let n = Len::Param { name: "N".into() };
    let m = Len::Param { name: "M".into() };
    let left = fixed(fixed(a.clone(), 1), 3);
    let right = fixed(a.clone(), 3);
    let mut cx = At {
        store: &mut store,
        kernel: &kernel,
        equal: &[],
        known: &[],
        module: None,
    };
    // The automatic field builders justify a particular conversion.
    // Even two identical field lists do not establish canonical parts.
    let (local, wire) = (named("Local"), named("Wire"));
    assert_eq!(propose(&mut cx, &local, &wire), None);
    assert_eq!(propose(&mut cx, &slice(local), &slice(wire)), None);
    // All 128 names quote the same closed question. Use the same
    // evaluator across sibling stores, but replay against each actual
    // declaration. Neither an inaccessible field nor another target
    // gets the previous wrapper's result.
    let field = Step::Field(Side::Target, Box::new(Step::Identical));
    for i in 0..128 {
        let target = named(&format!("Id{i}"));
        let mut sibling = lib.new_store();
        let mut local = At {
            store: &mut sibling,
            ..cx
        };
        assert_eq!(propose(&mut local, &Ty::Bool, &target), Some(field.clone()));
        assert_eq!(propose(&mut local, &Ty::Char, &target), None);
    }
    assert_eq!(propose(&mut cx, &common, &private), None);
    cx.module = Some("vault");
    assert_eq!(propose(&mut cx, &common, &private), Some(field));
    cx.module = None;
    assert_eq!(propose(&mut cx, &common, &private), None);
    let join = Step::Group(Side::Source, Len::Lit { n: 1 }, Box::new(Step::Identical));
    assert_eq!(propose(&mut cx, &left, &right), Some(join));
    assert_eq!(propose(&mut cx, &public, &private), None);
    cx.module = Some("vault");
    assert_eq!(
        propose(&mut cx, &public, &private),
        Some(Step::Field(
            Side::Source,
            Box::new(Step::Field(Side::Target, Box::new(Step::Identical)))
        ))
    );
    // Omitting a literal can turn an impossible regroup into a
    // speculative join. When that join fails replay the caller's fact
    // must still be available, in either direction.
    for (inner, total) in [(2, 5), (0, 0)] {
        let nested = fixed(fixed(Ty::Bool, inner), 3);
        let flat = fixed(Ty::Bool, total);
        let known = [(nested.clone(), flat.clone())];
        let mut cx = At {
            known: &known,
            store: &mut *cx.store,
            ..cx
        };
        for (x, y) in [(&nested, &flat), (&flat, &nested)] {
            assert_eq!(compare(&mut cx, x, y), Ok(Step::Fact));
            assert_eq!(propose(&mut cx, x, y), Some(Step::Fact));
        }
    }

    // A thousand distinct outer counts create no new strategy terms
    // after the first Each. The independently computed control does not
    // use the strategy cache.
    let leaf = |n| fixed(Ty::Bool, n);
    let wrapped = |n| fixed(common.clone(), n);
    let expected = Step::Elements(Box::new(Step::Field(
        Side::Target,
        Box::new(Step::Identical),
    )));
    assert_eq!(
        propose(&mut cx, &leaf(1), &wrapped(1)),
        Some(expected.clone())
    );
    let initial = cx.store.len();
    for n in 2..=1001 {
        assert_eq!(
            propose(&mut cx, &leaf(n), &wrapped(n)),
            Some(expected.clone())
        );
    }
    assert_eq!(cx.store.len(), initial);
    assert_eq!(propose(&mut cx, &leaf(2), &wrapped(3)), None);
    assert_eq!(propose(&mut cx, &leaf(0), &wrapped(0)), Some(expected));
    // An inner type-id fact outranks the previously proposed field step.
    {
        let equal = [(Ty::Bool, common.clone())];
        let mut local = At {
            store: &mut *cx.store,
            equal: &equal,
            ..cx
        };
        assert_eq!(
            propose(&mut local, &leaf(2), &wrapped(2)),
            Some(Step::Elements(Box::new(Step::TypeId)))
        );
    }
    // [T; 2] repeated zero times can be flattened to [T; 0].
    // Length equality alone does not justify reusing this Join at 3.
    let pairs = |n| fixed(fixed(Ty::Bool, 2), n);
    assert!(matches!(
        propose(&mut cx, &pairs(0), &leaf(0)),
        Some(Step::Group(..))
    ));
    assert_eq!(propose(&mut cx, &pairs(3), &leaf(3)), None);
    cx.module = None;
    assert_eq!(propose(&mut cx, &public, &private), None);
    cx.module = Some("vault");

    let shapes = [
        common,
        public,
        private,
        Ty::Bool,
        a.clone(),
        b.clone(),
        left,
        right,
        slice(a.clone()),
        slice(b.clone()),
        fixed(a.clone(), 0),
        fixed(fixed(a.clone(), 0), 3),
        fixed(a.clone(), 6),
        fixed(fixed(a.clone(), 2), 3),
        slice(fixed(a.clone(), 0)),
        slice(fixed(a.clone(), 2)),
        slice(array(b.clone(), n.clone())),
        array(a.clone(), n.clone()),
        array(b.clone(), m.clone()),
        array(array(a.clone(), n.clone()), m),
        array(b.clone(), n),
        fixed(fixed(a.clone(), 2), 1 << 63),
        fixed(a.clone(), u64::MAX),
    ];
    let fact = [(b.clone(), a.clone())];
    for (equal, known) in [
        (&[][..], &[][..]),
        (&fact[..], &[][..]),
        (&[][..], &fact[..]),
    ] {
        cx.equal = equal;
        cx.known = known;
        for x in &shapes {
            for y in &shapes {
                let result = compare(&mut cx, x, y);
                if let Err(pair) = &result {
                    assert_eq!(
                        mismatch(&mut cx, x, y).as_ref(),
                        Some(pair.as_ref()),
                        "{x:?} -> {y:?}"
                    );
                }
                let expected = result.ok();
                assert_eq!(
                    propose(&mut cx, x, y),
                    expected,
                    "{x:?} -> {y:?} ({equal:?}, {known:?})"
                );
            }
        }
    }
    // The parallel checker forks a new store for each job. Only the
    // closed, term-free proposal can cross that boundary.
    let shared = store.seal();
    for n in [1024, 2048] {
        let mut local = proverb_store::terms::Store::over_sealed(shared.clone());
        let initial = local.len();
        let mut worker = At {
            kernel: &kernel,
            store: &mut local,
            module: Some("vault"),
            equal: &[],
            known: &[],
        };
        let x = fixed(Ty::Bool, n);
        let y = fixed(named("Common"), n);
        let proposed = propose(&mut worker, &x, &y);
        assert_eq!(
            worker.store.len(),
            initial,
            "re-evaluated a term-free route"
        );
        assert_eq!(proposed, Some(compare(&mut worker, &x, &y).unwrap()));
    }
}
