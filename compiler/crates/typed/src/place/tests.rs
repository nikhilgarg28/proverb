//! The ids below are deliberately different in the two declarations.
//! An argument has the caller's ids even when several locals share a name.
use super::*;

fn local(i: u32) -> LocalDecl {
    LocalDecl {
        name: "x".into(),
        ty: TyId(0),
        mutable: false,
        node: NodeId(i),
    }
}

fn function(paths: &[&str], body: Expr) -> TypedDecl {
    let boolean = TyId(0);
    TypedDecl {
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        strategies: vec![],
        path: PathId(0),
        paths: paths.iter().map(|s| s.to_string()).collect(),
        file: 0,
        module: "app".into(),
        node: NodeId(3),
        tys: vec![Ty::Bool, Ty::Tuple(vec![])],
        terms: vec![],
        type_impls: vec![],
        kind: DeclKind::Fn(FnDecl {
            passed_on: vec![],
            wheres: vec![],
            type_params: vec![],
            generic: vec![],
            params: vec![Param {
                local: LocalId(0),
                ty: TyId(0),
                mode: Mode::Val,
            }],
            needs: vec![],
            ret: boolean,
            ret_mode: Mode::Val,
            ret_places: Vec::new(),
            result: None,
            result_parts: Vec::new(),
            logical_results: Vec::new(),
            gives: vec![],
            decreases: None,
            decidable: None,
            attrs: FnAttrs::default(),
            locals: vec![local(1), local(2)],
            unwritten: vec![],
            body: Some(Block {
                node: NodeId(4),
                ty: boolean,
                stmts: vec![],
                tail: Some(Box::new(body)),
            }),
        }),
    }
}

fn expr(i: u32, kind: ExprKind) -> Expr {
    Expr {
        kind,
        node: NodeId(i),
        ty: TyId(0),
        role: Role::Runtime,
    }
}

fn read(i: u32, l: u32, mode: UseMode) -> Expr {
    expr(
        i,
        ExprKind::Use {
            place: Box::new(expr(i, ExprKind::Local(LocalId(l)))),
            mode,
        },
    )
}

fn call(i: u32, path: u32, args: Vec<Expr>) -> Expr {
    expr(
        i,
        ExprKind::Call {
            callee: Callee {
                item: PathId(path),
                outputs: vec![],
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: vec![],
            },
            args,
            needs: vec![],
        },
    )
}

fn block(i: u32, tail: Expr) -> Block {
    Block {
        node: NodeId(i),
        ty: TyId(0),
        stmts: vec![],
        tail: Some(Box::new(tail)),
    }
}

fn binding(i: u32, l: u32, init: Expr) -> Expr {
    let pat = Pat {
        node: NodeId(i),
        ty: TyId(0),
        kind: PatKind::Bind {
            local: LocalId(l),
            mode: BindMode::ByValue,
            sub: None,
        },
    };
    let mut b = block(i, read(i, l, UseMode::Copy));
    b.stmts.push(Stmt::Let {
        pat,
        init: Some(init),
        els: None,
        name: None,
    });
    expr(i, ExprKind::Block(b))
}

fn hole() -> Expr {
    read(2, 0, UseMode::Copy)
}
fn arg() -> Expr {
    read(11, 0, UseMode::Move)
}
fn invoke(a: Expr) -> Expr {
    call(42, 1, vec![a])
}

fn macro_decl(body: Expr) -> TypedDecl {
    function(&["dep::m", "dep::helper"], body)
}
fn user(body: Expr) -> TypedDecl {
    function(&["app::f", "dep::m", "app::helper"], body)
}
fn function_data(d: &mut TypedDecl) -> &mut FnDecl {
    let DeclKind::Fn(f) = &mut d.kind else {
        panic!("expected function")
    };
    f
}
fn placed(body: Expr, src: Expr, n: usize, expected: Expr, added: Option<LocalDecl>) {
    let m = macro_decl(body);
    let mut d = user(src);
    let used = place_macros(&mut d, 100, &|p| (p == "dep::m").then_some(&m)).unwrap();
    assert_eq!(used, n);
    let f = function_data(&mut d);
    assert_eq!(f.body.as_ref().unwrap().tail.as_deref(), Some(&expected));
    assert_eq!(
        f.locals,
        vec![local(1), local(2)]
            .into_iter()
            .chain(added)
            .collect::<Vec<_>>()
    );
}

#[test]
fn places_every_read_and_keeps_callers_moves() {
    let mut d = user(invoke(arg()));
    let m = macro_decl(call(2, 1, vec![hole(), hole()]));
    let used = place_macros(&mut d, 100, &|p| (p == "dep::m").then_some(&m)).unwrap();
    assert_eq!(used, 1);
    assert_eq!(d.paths, ["app::f", "dep::m", "app::helper", "dep::helper"]);
    assert_eq!(
        function_data(&mut d).body.as_ref().unwrap().tail.as_deref(),
        Some(&call(42, 3, vec![arg(), arg()]))
    );
    placed(hole(), invoke(invoke(arg())), 2, arg(), None);
    placed(
        call(2, 1, vec![]),
        invoke(arg()),
        1,
        call(42, 3, vec![]),
        None,
    );
}

#[test]
fn declares_fresh_locals_and_leaves_external_references_alone() {
    placed(
        binding(3, 1, hole()),
        invoke(arg()),
        1,
        binding(42, 2, arg()),
        Some(local(42)),
    );
    placed(
        call(2, 1, vec![hole(), hole()]),
        invoke(binding(2, 1, arg())),
        1,
        call(42, 3, vec![binding(2, 1, arg()), binding(2, 2, arg())]),
        Some(local(2)),
    );
}

#[test]
fn preserves_the_callers_control_targets() {
    for exit in [
        ExprKind::Return(Some(Box::new(arg()))),
        ExprKind::Break {
            label: None,
            value: None,
            entries: vec![],
        },
        ExprKind::Continue { label: None },
    ] {
        let jump = expr(5, exit);
        placed(hole(), invoke(jump.clone()), 1, jump, None);
    }
    let jump = expr(5, ExprKind::Continue { label: None });
    let m = macro_decl(expr(
        2,
        ExprKind::Loop {
            label: None,
            gives: vec![],
            body: block(2, hole()),
        },
    ));
    refused_unchanged(&m, invoke(jump), 100, "caller exit");
}

fn refused_unchanged(m: &TypedDecl, src: Expr, budget: usize, why: &str) {
    let mut d = user(src);
    let before = d.clone();
    let err = place_macros(&mut d, budget, &|p| (p == "dep::m").then_some(m)).unwrap_err();
    assert!(err.what.contains(why), "{err:?}");
    assert_eq!(d, before);
}

#[test]
fn refuses_cycles_budget_exhaustion_and_unmoved_evidence_atomically() {
    let mut m = macro_decl(binding(3, 1, call(2, 1, vec![hole(), hole()])));
    refused_unchanged(&m, invoke(arg()), 8, "budget exhausted");
    m.opened_bodies.push(PathId(1));
    refused_unchanged(&m, invoke(arg()), 100, "body dependencies");
    refused_unchanged(
        &macro_decl(call(2, 0, vec![hole()])),
        invoke(arg()),
        100,
        "uses the macro itself",
    );
}

#[test]
fn unrelated_body_requires_no_traversal() {
    let mut d = user(arg());
    let before = d.clone();
    assert_eq!(place_macros(&mut d, 0, &|_| None), Ok(0));
    assert_eq!(before, d);
}
