//! The ids below are deliberately different in the two declarations.
//! An argument has the caller's ids even when several locals share a name.
use super::*;

fn local(i: u32) -> LocalDecl {
    LocalDecl {
        opaque_linear: false,
        name: "x".into(),
        ty: TyId(0),
        mutable: false,
        node: NodeId(i),
    }
}

fn function(paths: &[&str], body: Expr) -> TypedDecl {
    let boolean = TyId(0);
    TypedDecl {
        drops: vec![],
        sized: vec![],
        undropped: vec![],
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        strategies: vec![],
        path: PathId(0),
        paths: paths.iter().map(|s| (*s).into()).collect(),
        file: 0,
        module: "app".into(),
        node: NodeId(3),
        tys: vec![Ty::Bool, Ty::Tuple(vec![])],
        terms: vec![],
        type_impls: vec![],
        kind: DeclKind::Fn(FnDecl {
            opaque: vec![],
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
fn repeated_local_types_and_their_proof_terms_share_the_new_binder() {
    let m = macro_decl(call(2, 1, vec![hole(), hole()]));
    let mut a = binding(10, 1, arg());
    let ExprKind::Block(b) = &mut a.kind else {
        unreachable!()
    };
    let mut proof = b.stmts[0].clone();
    let Stmt::Let { pat, init, .. } = &mut proof else {
        unreachable!()
    };
    pat.ty = TyId(2);
    let PatKind::Bind { local: slot, .. } = &mut pat.kind else {
        unreachable!()
    };
    *slot = LocalId(2);
    *init = None;
    b.stmts.push(proof);
    let mut d = user(invoke(a));
    d.terms.push(expr(10, ExprKind::Local(LocalId(1))));
    d.tys.push(Ty::Proof(TermId(0)));
    function_data(&mut d).locals.push(LocalDecl {
        ty: TyId(2),
        ..local(11)
    });
    assert_eq!(
        place_macros(&mut d, 100, &|p| (p == "dep::m").then_some(&m)),
        Ok(1)
    );
    let f = function_data(&mut d);
    let ExprKind::Call { args, .. } = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
        panic!()
    };
    let locals = f.locals.clone();
    let args = args.clone();
    assert_eq!(locals.len(), 5);
    for (a, i) in args.iter().zip([1, 3]) {
        let ExprKind::Block(b) = &a.kind else {
            panic!()
        };
        let Stmt::Let { pat, .. } = &b.stmts[1] else {
            panic!()
        };
        assert_eq!(pat.ty, locals[i + 1].ty);
        let Ty::Proof(term) = d.ty(pat.ty) else {
            panic!()
        };
        assert_eq!(d.term(*term).kind, ExprKind::Local(LocalId(i as u32)));
    }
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

fn looping(node: u32, label: Option<&str>, tail: Expr) -> Expr {
    expr(
        node,
        ExprKind::Loop {
            label: label.map(str::to_owned),
            gives: vec![],
            body: block(node, tail),
        },
    )
}

#[test]
fn try_and_loop_exits_keep_their_own_binders_across_splices() {
    let attempt = |node, label: &str, tail| {
        expr(
            node,
            ExprKind::TryBlock {
                label: label.to_owned(),
                body: block(node, tail),
            },
        )
    };
    let jump = |label: Option<&str>| {
        expr(
            17,
            ExprKind::Break {
                label: label.map(str::to_owned),
                value: None,
                entries: vec![],
            },
        )
    };
    for i in 0..64 {
        let name = format!("try {i}");
        placed(
            attempt(2, &name, hole()),
            attempt(4, &name, invoke(jump(Some(&name)))),
            1,
            attempt(
                4,
                "$macro_try_0",
                attempt(42, "$macro_try_1", jump(Some("$macro_try_0"))),
            ),
            None,
        );
        placed(
            hole(),
            looping(4, None, attempt(5, &name, invoke(jump(None)))),
            1,
            looping(
                4,
                Some("$macro_loop_0"),
                attempt(5, "$macro_try_1", jump(Some("$macro_loop_0"))),
            ),
            None,
        );
    }
}

#[test]
fn template_loops_cannot_capture_named_or_implicit_caller_exits() {
    let outer = Some("$macro_loop_0");
    let inner = Some("$macro_loop_1");
    for is_break in [true, false] {
        let jump = |name: Option<&str>| {
            let label = name.map(str::to_owned);
            expr(
                17,
                if is_break {
                    ExprKind::Break {
                        label,
                        value: None,
                        entries: vec![],
                    }
                } else {
                    ExprKind::Continue { label }
                },
            )
        };
        for name in [None, Some("same")] {
            placed(
                looping(2, name, hole()),
                looping(4, name, invoke(jump(name))),
                1,
                looping(4, outer, looping(42, inner, jump(outer))),
                None,
            );
        }
        placed(
            looping(2, None, hole()),
            invoke(looping(5, None, jump(None))),
            1,
            looping(42, outer, looping(5, inner, jump(inner))),
            None,
        );
        // A second splice in a second template crosses both binders.
        placed(
            looping(2, None, hole()),
            looping(4, None, invoke(invoke(jump(None)))),
            2,
            looping(
                4,
                outer,
                looping(42, inner, looping(42, Some("$macro_loop_2"), jump(outer))),
            ),
            None,
        );
    }
}

fn signature() -> TypedDecl {
    let mut sig = macro_decl(hole());
    function_data(&mut sig).body = None;
    sig
}

#[test]
fn variable_writes_require_the_active_declarations_permission() {
    let mut body = binding(6, 0, expr(7, ExprKind::Lit(Lit::Bool(false))));
    let ExprKind::Block(b) = &mut body.kind else {
        panic!()
    };
    b.stmts.push(Stmt::Expr(Expr {
        node: NodeId(8),
        ty: TyId(1),
        role: Role::Runtime,
        kind: ExprKind::Assign {
            place: Box::new(expr(8, ExprKind::Local(LocalId(1)))),
            value: Box::new(expr(9, ExprKind::Lit(Lit::Bool(true)))),
        },
    }));
    b.tail = Some(Box::new(read(10, 1, UseMode::Copy)));
    let mut template = macro_decl(body);
    function_data(&mut template).params.push(Param {
        local: LocalId(1),
        ty: TyId(0),
        mode: Mode::Val,
    });
    let place = |template: &TypedDecl, label: &str| {
        compose_expression(
            signature(),
            &[
                Application::Variable(label),
                Application::Quote {
                    template,
                    splices: &[1, 1],
                },
            ],
            2,
            100,
        )
    };
    let diag = place(&template, "_").unwrap_err().what;
    assert!(diag.contains("variable _ is declared without `mut`"));
    function_data(&mut template).locals[0].mutable = true;
    let mut placed = place(&template, "flag").unwrap();
    for label in ["_", "self", "flag'1", "$rewrite", ""] {
        assert_eq!(place(&template, label).unwrap(), placed);
    }
    let f = function_data(&mut placed);
    let ExprKind::Block(block) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
        panic!()
    };
    let Stmt::Expr(Expr {
        kind: ExprKind::Assign { place, .. },
        ..
    }) = &block.stmts[1]
    else {
        panic!()
    };
    assert!(matches!(place.kind, ExprKind::Local(LocalId(2))));
    assert!(f.locals[2].mutable);
    assert_eq!(block.tail.as_deref(), Some(&read(3, 2, UseMode::Copy)));
}

fn statement_templates() -> (TypedDecl, TypedDecl) {
    let unit = TyId(1);
    let mut item = binding(6, 0, expr(7, ExprKind::Lit(Lit::Bool(true))));
    item.ty = unit;
    let ExprKind::Block(b) = &mut item.kind else {
        unreachable!()
    };
    b.ty = unit;
    b.tail = None;
    let mut fragment = macro_decl(item);
    let f = function_data(&mut fragment);
    f.ret = unit;
    f.body.as_mut().unwrap().ty = unit;

    let mut outer = macro_decl(read(9, 1, UseMode::Copy));
    let f = function_data(&mut outer);
    f.params[0].ty = unit;
    f.locals[0].ty = unit;
    f.params.push(Param {
        local: LocalId(1),
        ty: TyId(0),
        mode: Mode::Val,
    });
    let mut splice = hole();
    splice.ty = unit;
    let ExprKind::Use { place, .. } = &mut splice.kind else {
        panic!()
    };
    place.ty = unit;
    f.body.as_mut().unwrap().stmts.push(Stmt::Expr(splice));

    (fragment, outer)
}

#[test]
fn statement_fragments_continue_the_block_but_fill_bodies_end_the_binding() {
    let (fragment, outer) = statement_templates();
    let build = |index: u32| {
        compose_expression(
            signature(),
            &[
                Application::Variable("x"),
                Application::Fragment {
                    template: &fragment,
                    arguments: &[],
                    splices: &[1],
                },
                Application::Quote {
                    template: &fragment,
                    splices: &[1],
                },
                Application::Statements(&[2, 3]),
                Application::Statements(&[2, 2]),
                Application::Quote {
                    template: &outer,
                    splices: &[index, 1],
                },
            ],
            6,
            100,
        )
    };
    // Ordinary statements are siblings in the same block. A fill
    // creates its own local and restores the enclosing one afterwards.
    for (index, count, final_local) in [(2, 1, 2), (4, 2, 2), (5, 2, 3)] {
        let mut placed = build(index).unwrap();
        let f = function_data(&mut placed);
        let ExprKind::Block(b) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
            panic!()
        };
        assert_eq!(b.stmts.len(), count);
        assert!(matches!(&b.stmts[0], Stmt::Let { .. }));
        assert_eq!(
            b.tail.as_deref(),
            Some(&read(3, final_local, UseMode::Copy))
        );
    }
    assert!(build(3).unwrap_err().what.contains("outside"));
}

#[test]
fn repeated_method_steps_read_the_previous_binding_before_replacing_it() {
    let (mut fragment, mut outer) = statement_templates();
    // Repeat "let $x = $x" in a method. Each initializer must read
    // the preceding binding, starting with the method's parameter.
    let step = function_data(&mut fragment).body.as_mut().unwrap();
    let ExprKind::Block(step) = &mut step.tail.as_mut().unwrap().kind else {
        panic!()
    };
    let Stmt::Let { init, .. } = &mut step.stmts[0] else {
        panic!()
    };
    *init = Some(hole());
    let method = function_data(&mut outer).body.take().unwrap();
    function_data(&mut outer).body = Some(block(4, expr(5, ExprKind::Block(method))));
    let mut placed = compose_method(
        signature(),
        1,
        &[1],
        &[
            Application::Variable("x"),
            Application::Fragment {
                template: &fragment,
                arguments: &[],
                splices: &[1],
            },
            Application::Statements(&[2, 2]),
            Application::Quote {
                template: &outer,
                splices: &[3, 1],
            },
        ],
        4,
        100,
    )
    .unwrap();
    let f = function_data(&mut placed);
    let b = f.body.as_ref().unwrap();
    assert_eq!(b.stmts.len(), 2);
    for (stmt, prior) in b.stmts.iter().zip([0, 2]) {
        let Stmt::Let { init, .. } = stmt else {
            panic!()
        };
        assert_eq!(*init, Some(read(3, prior, UseMode::Copy)));
    }
    assert_eq!(b.tail.as_deref(), Some(&read(9, 3, UseMode::Copy)));
}

#[test]
fn variable_splices_share_a_binding_only_in_its_scope() {
    let mut body = binding(6, 0, expr(7, ExprKind::Lit(Lit::Bool(true))));
    let ExprKind::Block(b) = &mut body.kind else {
        unreachable!()
    };
    // Param 0 is a variable splice in binding position. Param 1
    // places an independently constructed read of the variable.
    b.tail = Some(Box::new(read(8, 1, UseMode::Copy)));
    let mut outer = macro_decl(body);
    function_data(&mut outer).params.push(Param {
        local: LocalId(1),
        ty: TyId(0),
        mode: Mode::Val,
    });
    let inner = macro_decl(hole());
    let mut twice = macro_decl(hole());
    function_data(&mut twice)
        .body
        .as_mut()
        .unwrap()
        .stmts
        .push(Stmt::Expr(hole()));
    let compose = |quote: &TypedDecl, target: u32, result| {
        compose_expression(
            signature(),
            &[
                Application::Variable("x"),
                Application::Variable("x"),
                Application::Quote {
                    template: &inner,
                    splices: &[target],
                },
                Application::Quote {
                    template: quote,
                    splices: &[1, 3],
                },
                Application::Quote {
                    template: &twice,
                    splices: &[4],
                },
            ],
            result,
            100,
        )
    };
    let mut placed = compose(&outer, 1, 5).unwrap();
    let f = function_data(&mut placed);
    assert_eq!(f.locals.len(), 4);
    let ExprKind::Block(b) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
        panic!()
    };
    let [Stmt::Expr(first)] = b.stmts.as_slice() else {
        panic!()
    };
    for (entry, dest) in [(first, 2), (b.tail.as_deref().unwrap(), 3)] {
        let ExprKind::Block(part) = &entry.kind else {
            panic!()
        };
        let [Stmt::Let { pat, .. }] = part.stmts.as_slice() else {
            panic!()
        };
        assert!(matches!(&pat.kind, PatKind::Bind { local, .. } if local.0 == dest));
        assert_eq!(part.tail.as_deref(), Some(&read(3, dest, UseMode::Copy)));
    }
    for (key, result) in [(2, 4), (1, 3)] {
        assert!(
            compose(&outer, key, result)
                .unwrap_err()
                .what
                .contains("outside")
        );
    }
    assert!(compose(&outer, 1, 1).is_err());
    let mut bad = outer.clone();
    let tail = function_data(&mut bad)
        .body
        .as_mut()
        .unwrap()
        .tail
        .as_mut()
        .unwrap();
    let ExprKind::Block(body) = &mut tail.kind else {
        panic!()
    };
    let Stmt::Let { pat, .. } = &mut body.stmts[0] else {
        panic!()
    };
    pat.ty = TyId(1);
    assert!(
        compose(&bad, 1, 4)
            .unwrap_err()
            .what
            .contains("binding type")
    );
}

#[test]
fn a_fill_reuses_only_the_identified_enclosing_local() {
    // The quote binds local 1. The fill reads it through local 0.
    let mut body = binding(9, 1, expr(11, ExprKind::Lit(Lit::Bool(true))));
    let ExprKind::Block(b) = &mut body.kind else {
        unreachable!()
    };
    b.tail = Some(Box::new(hole()));
    let outer = macro_decl(body);
    let mut branch = macro_decl(read(14, 0, UseMode::Copy));
    branch.node = NodeId(12);
    let function = function_data(&mut branch);
    function.params.clear();
    function.locals = vec![local(2)];
    let compose = |at, result, links: &[(LocalId, LocalId)]| {
        compose_expression(
            signature(),
            &[
                Application::Branch {
                    template: &branch,
                    arguments: &[],
                    splices: &[],
                    outer: at,
                    bindings: links,
                },
                Application::Quote {
                    template: &outer,
                    splices: &[1],
                },
            ],
            result,
            64,
        )
    };
    let links = [(LocalId(0), LocalId(1))];
    let mut placed = compose(outer.node, 2, &links).unwrap();
    let f = function_data(&mut placed);
    assert_eq!(f.locals.len(), 3);
    let ExprKind::Block(block) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
        unreachable!()
    };
    let ExprKind::Use { place, .. } = &block.tail.as_ref().unwrap().kind else {
        unreachable!()
    };
    assert_eq!(place.kind, ExprKind::Local(LocalId(2)));
    assert!(compose(outer.node, 1, &links).is_err());
    assert!(compose(branch.node, 2, &links).is_err());
    assert!(compose(outer.node, 2, &[(LocalId(0), LocalId(0))]).is_err());
    assert!(compose(outer.node, 2, &[links[0], links[0]]).is_err());
}

#[test]
fn repetitions_are_bounded_by_size_and_keep_fresh_locals_in_source_order() {
    let mut sig = signature();
    function_data(&mut sig).ret = TyId(1);
    let mut quote = macro_decl(binding(9, 1, expr(8, ExprKind::Lit(Lit::Bool(true)))));
    let f = function_data(&mut quote);
    f.params.clear();
    f.ret = TyId(1);
    let b = f.body.as_mut().unwrap();
    b.ty = TyId(1);
    let mut tail = b.tail.take().unwrap();
    let ExprKind::Block(body) = &mut tail.kind else {
        unreachable!()
    };
    body.ty = TyId(1);
    body.tail = None;
    tail.ty = TyId(1);
    b.tail = Some(tail);
    let links = (0..100).map(|i| [i + 2, 1]).collect::<Vec<_>>();
    let mut steps = vec![
        Application::Quote {
            template: &quote,
            splices: &[],
        },
        Application::Statements(&[]),
    ];
    steps.extend(links.iter().map(|p| Application::Statements(p)));
    for count in [0, 1, 100] {
        let mut tree = compose_expression(sig.clone(), &steps, 2 + count, 10000).unwrap();
        let f = function_data(&mut tree);
        assert_eq!(f.locals.len(), count as usize + 2);
        let ExprKind::Block(out) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
            unreachable!()
        };
        assert_eq!(out.stmts.len(), count as usize);
        for (i, stmt) in out.stmts.iter().enumerate() {
            let Stmt::Expr(Expr {
                kind: ExprKind::Block(inner),
                ..
            }) = stmt
            else {
                unreachable!()
            };
            let Stmt::Let { pat, .. } = &inner.stmts[0] else {
                unreachable!()
            };
            assert!(matches!(&pat.kind, PatKind::Bind {local, ..} if local.0 as usize == i + 2));
        }
    }
    assert!(compose_expression(sig.clone(), &steps, 102, 99).is_err());
    // Start at the singleton in slot 3 and prepend a singleton each
    // time. The old append spine failed at 64 right-nested joins.
    steps.truncate(3);
    let joins = (3..102).map(|i| [3, i]).collect::<Vec<_>>();
    steps.extend(joins.iter().map(|p| Application::Statements(p)));
    let mut tree = compose_expression(sig.clone(), &steps, 102, 10000).unwrap();
    let f = function_data(&mut tree);
    assert_eq!(f.locals.len(), 102);
    let ExprKind::Block(out) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind else {
        unreachable!()
    };
    assert_eq!(out.stmts.len(), 100);
    // Two singletons need no empty prefix. They are checked quotes
    // on either side, never raw input handles or a recursive link.
    let pair = [
        Application::Quote {
            template: &quote,
            splices: &[],
        },
        Application::Statements(&[1, 1]),
    ];
    let mut both = compose_expression(sig.clone(), &pair, 2, 1000).unwrap();
    assert_eq!(function_data(&mut both).locals.len(), 4);
    // A tiny DAG can describe a very large amount of empty work.
    steps.truncate(2);
    let double = (2..32).map(|i| [i, i]).collect::<Vec<_>>();
    steps.extend(double.iter().map(|p| Application::Statements(p)));
    assert!(compose_expression(sig.clone(), &steps, 32, 1000).is_err());
    assert!(compose_expression(signature(), &steps, 2, 99).is_err());
    for invalid in [&[1, 1][..], &[0, 0], &[0], &[2, 0]] {
        assert!(
            compose_expression(sig.clone(), &[Application::Statements(invalid)], 1, 99).is_err()
        );
    }
}

#[test]
fn a_generic_computation_keeps_its_index_until_placement() {
    let generic = |mut d: TypedDecl, name: &str| {
        d.tys[0] = Ty::Param(name.into());
        function_data(&mut d).type_params.push(TyParam {
            closed: false,
            maybe_local: false,
            maybe_foreign: false,
            name: name.into(),
            bounds: vec![],
            default: None,
            maybe_linear: false,
            copy: false,
            logical: false,
            r#const: false,
        });
        d
    };
    let sig = generic(signature(), "T");
    let quote = generic(macro_decl(hole()), "T");
    let step = Application::Quote {
        template: &quote,
        splices: &[0],
    };
    let result = compose_expression(sig, &[step], 1, 64).unwrap();
    assert_eq!(result.ty(TyId(0)), &Ty::Param("T".into()));
    let mut call = invoke(arg());
    let ExprKind::Call { callee, .. } = &mut call.kind else {
        unreachable!()
    };
    callee.types.push(TyId(0));
    // Only reads in the template may depend on the substitution. Keep
    // the caller's move intact, even when the hole becomes a Copy type.
    let bind = |i, l, init, mode| {
        let mut e = binding(i, l, init);
        let ExprKind::Block(b) = &mut e.kind else {
            unreachable!()
        };
        b.tail = Some(Box::new(read(i, l, mode)));
        e
    };
    let binder = generic(macro_decl(bind(2, 1, hole(), UseMode::Move)), "T");
    let mut test = user(call.clone());
    place_macros(&mut test, 64, &|p| (p == "dep::m").then_some(&binder)).unwrap();
    assert_eq!(
        function_data(&mut test)
            .body
            .as_ref()
            .unwrap()
            .tail
            .as_deref(),
        Some(&bind(42, 2, arg(), UseMode::Placed))
    );
    let mut caller = user(call);
    let used = place_macros(&mut caller, 64, &|p| (p == "dep::m").then_some(&result)).unwrap();
    assert_eq!(used, 1);
    assert!(!caller.tys.iter().any(|ty| matches!(ty, Ty::Param(_))));
    let different = generic(signature(), "Other");
    let step = Application::Quote {
        template: &quote,
        splices: &[0],
    };
    assert!(compose_expression(different, &[step], 1, 64).is_err());

    // Path IDs are local to each declaration. Equivalent bounds can have
    // different IDs and equal IDs can stand for unrelated interfaces.
    let bounded = |mut d: TypedDecl, extra: bool, name: &str| {
        if extra {
            d.paths.push("dep::unrelated".into());
        }
        let id = PathId(d.paths.len() as u32);
        d.paths.push(name.into());
        function_data(&mut d).type_params[0].bounds.push(TraitRef {
            r#trait: id,
            args: vec![],
            indices: vec![],
            bindings: vec![],
        });
        d
    };
    let entry_sig = bounded(generic(signature(), "T"), false, "dep::Parent");
    for (extra, name, ok) in [(true, "dep::Parent", true), (false, "dep::Other", false)] {
        let body = bounded(quote.clone(), extra, name);
        let step = Application::Quote {
            template: &body,
            splices: &[0],
        };
        assert_eq!(
            compose_expression(entry_sig.clone(), &[step], 1, 64).is_ok(),
            ok
        );
    }

    // A witness is both an opaque expression argument and the type
    // argument of the quotation that opens it. Compare resolved bounds,
    // not the numeric positions they occupy in the two path tables.
    let mut witnessed = entry_sig.clone();
    let parameter = function_data(&mut witnessed).type_params.pop().unwrap();
    for (argument, extra, name, ok) in [
        (0, true, "dep::Parent", true),
        (0, false, "dep::Other", false),
        (1, true, "dep::Parent", false),
    ] {
        let body = bounded(quote.clone(), extra, name);
        let steps = [
            Application::Witness {
                argument,
                parameter: &parameter,
            },
            Application::Instantiated {
                template: &body,
                arguments: &[1],
                splices: &[1],
            },
        ];
        assert_eq!(
            compose_expression(witnessed.clone(), &steps, 2, 64).is_ok(),
            ok
        );
    }

    // The entry passes T to a helper, which passes (U,) to another
    // helper. Each of the three functions uses different local names.
    let shape = |name: &str| {
        let mut d = generic(signature(), name);
        let f = function_data(&mut d);
        f.params.clear();
        f.locals.clear();
        d
    };
    let mut sig = generic(signature(), "T");
    sig.tys.push(Ty::Param("T".into()));
    let p = TyId((sig.tys.len() - 1) as u32);
    sig.tys[0] = Ty::Tuple(vec![p]);
    let entry = shape("T");
    let mut nested = shape("U");
    nested.tys.push(Ty::Tuple(vec![TyId(0)]));
    let pair = TyId((nested.tys.len() - 1) as u32);
    function_data(&mut nested).ret = pair;
    let helper = generic(macro_decl(hole()), "V");
    let make = |arguments: &'static [u32]| {
        [
            Application::Index {
                evidence: &[],
                shape: &entry,
                arguments: &[],
            },
            Application::Index {
                evidence: &[],
                shape: &nested,
                arguments: &[1],
            },
            Application::Instantiated {
                template: &helper,
                arguments,
                splices: &[0],
            },
        ]
    };
    let mut missing = helper.clone();
    function_data(&mut missing).type_params[0]
        .bounds
        .push(TraitRef {
            r#trait: PathId(0),
            args: vec![],
            indices: vec![],
            bindings: vec![],
        });
    let mut invalid = make(&[2]);
    invalid[2] = Application::Instantiated {
        template: &missing,
        arguments: &[2],
        splices: &[0],
    };
    assert!(
        compose_expression(sig.clone(), &invalid, 3, 64)
            .unwrap_err()
            .what
            .contains("bound witnesses")
    );
    let placed = compose_expression(sig.clone(), &make(&[2]), 3, 64).unwrap();
    assert_eq!(placed.ty(TyId(0)), &Ty::Tuple(vec![p]));
    assert!(
        !placed
            .tys
            .iter()
            .any(|t| matches!(t, Ty::Param(name) if name != "T"))
    );
    for bad in [&[][..], &[0], &[1], &[3], &[2, 2]] {
        assert!(compose_expression(sig.clone(), &make(bad), 3, 64).is_err());
    }
    assert!(compose_expression(sig.clone(), &make(&[2]), 3, 1).is_err());
    assert!(compose_expression(sig, &make(&[2]), 2, 64).is_err());
}

#[test]
fn text_holes_accept_only_string_places_and_charge_unicode_scalars() {
    let mut sig = signature();
    sig.tys.push(Ty::Str);
    function_data(&mut sig).ret = TyId(2);
    for text in ["", "name", "quote \"", "aé中", "x?.\n", "\0"] {
        let apps = [Application::Text(text)];
        let cost = text.chars().count();
        let mut expanded = compose_expression(sig.clone(), &apps, 1, cost).unwrap();
        let body = function_data(&mut expanded).body.as_ref().unwrap();
        assert_eq!(
            body.tail.as_ref().unwrap().kind,
            ExprKind::Lit(Lit::Str(text.to_owned()))
        );
        assert!(compose_expression(signature(), &apps, 1, 64).is_err());
        if cost > 0 {
            assert!(compose_expression(sig.clone(), &apps, 1, cost - 1).is_err());
        }
    }
}

#[test]
fn integer_splices_preserve_all_the_bits_and_use_the_declared_sign() {
    for (value, expected, unsigned) in [
        ("-1".to_string(), u128::MAX, false),
        (i128::MIN.to_string(), 1 << 127, false),
        (u128::MAX.to_string(), u128::MAX, true),
    ] {
        let lit = Lit::Int(value);
        let val = Scalar::from_literal(&lit).unwrap();
        assert_eq!(val, Scalar::Int(expected));
        let mut sig = signature();
        let ty = if unsigned { IntTy::U128 } else { IntTy::I128 };
        sig.tys.push(Ty::Int(ty));
        let ret = TyId((sig.tys.len() - 1) as u32);
        function_data(&mut sig).ret = ret;
        let mut expanded = compose_expression(sig, &[Application::Literal(val)], 1, 64).unwrap();
        let body = function_data(&mut expanded).body.as_ref().unwrap();
        assert_eq!(body.tail.as_ref().unwrap().kind, ExprKind::Lit(lit));
    }
}

#[test]
fn aggregate_literals_take_their_types_from_the_hole() {
    let mut sig = signature();
    sig.tys.push(Ty::Array {
        elem: TyId(0),
        len: LenKey::Lit(2),
    });
    sig.tys.push(Ty::Tuple(vec![TyId(2), TyId(0)]));
    function_data(&mut sig).ret = TyId(3);
    let declarations = HashMap::new();
    let parts = |fields| Application::Aggregate {
        tag: None,
        fields,
        declarations: &declarations,
    };
    let mut steps = [
        Application::Literal(Scalar::Bool(false)),
        Application::Literal(Scalar::Bool(true)),
        parts(&[1, 2]),
        parts(&[3, 1]),
    ];
    let mut placed = compose_expression(sig.clone(), &steps, 4, 4).unwrap();
    let tail = function_data(&mut placed)
        .body
        .as_ref()
        .unwrap()
        .tail
        .as_ref()
        .unwrap();
    let ExprKind::Tuple(pair) = &tail.kind else {
        panic!()
    };
    assert_eq!(pair[0].ty, TyId(2));
    let ExprKind::Array(items) = &pair[0].kind else {
        panic!()
    };
    assert_eq!(items[0].kind, ExprKind::Lit(Lit::Bool(false)));
    assert_eq!(items[1].kind, ExprKind::Lit(Lit::Bool(true)));
    assert_eq!(pair[1].kind, items[0].kind);
    assert!(compose_expression(sig.clone(), &steps, 4, 3).is_err());
    for invalid in [
        parts(&[1]),
        parts(&[3, 1]),
        parts(&[2, 4]),
        Application::Aggregate {
            tag: Some(0),
            fields: &[1, 2],
            declarations: &declarations,
        },
    ] {
        steps[2] = invalid;
        assert!(compose_expression(sig.clone(), &steps, 4, 64).is_err());
    }
}

#[test]
fn a_computed_boolean_is_a_literal_of_the_expected_type() {
    let quote = macro_decl(hole());
    let steps = [
        Application::Literal(Scalar::Bool(false)),
        Application::Quote {
            template: &quote,
            splices: &[1],
        },
    ];
    let mut expanded = compose_expression(signature(), &steps, 2, 64).unwrap();
    let body = function_data(&mut expanded).body.as_ref().unwrap();
    assert!(matches!(
        body.tail.as_ref().unwrap().kind,
        ExprKind::Lit(Lit::Bool(false))
    ));
    let mut wrong = signature();
    function_data(&mut wrong).ret = TyId(1);
    assert!(compose_expression(wrong, &steps, 1, 64).is_err());
}

#[test]
fn compose_once_place_twice_freshening_every_binding_and_preserving_moves() {
    let inner = macro_decl(binding(4, 1, hole()));
    let twice = macro_decl(call(2, 1, vec![hole(), hole()]));
    let applications = [
        Application::Quote {
            template: &inner,
            splices: &[0],
        },
        Application::Quote {
            template: &twice,
            splices: &[1],
        },
    ];
    let m = compose_expression(signature(), &applications, 2, 100).unwrap();
    for _ in 0..2 {
        let mut d = user(invoke(arg()));
        let used = place_macros(&mut d, 100, &|p| (p == "dep::m").then_some(&m)).unwrap();
        assert_eq!(used, 1);
        assert_eq!(d.paths, ["app::f", "dep::m", "app::helper", "dep::helper"]);
        let f = function_data(&mut d);
        assert_eq!(f.locals, vec![local(1), local(2), local(42), local(42)]);
        assert_eq!(
            f.body.as_ref().unwrap().tail.as_deref(),
            Some(&call(
                42,
                3,
                vec![binding(42, 2, arg()), binding(42, 3, arg())]
            ))
        );
    }
    let identity = compose_expression(signature(), &applications, 0, 0).unwrap();
    let mut d = user(invoke(arg()));
    place_macros(&mut d, 100, &|p| (p == "dep::m").then_some(&identity)).unwrap();
    let f = function_data(&mut d);
    assert_eq!(f.locals.len(), 2);
    assert_eq!(f.body.as_ref().unwrap().tail.as_deref(), Some(&arg()));
}

#[test]
fn refuse_invalid_results_splices_and_growth_before_placing_a_call() {
    let twice = macro_decl(call(2, 1, vec![hole(), hole()]));
    let bad = |q, splices| {
        compose_expression(
            signature(),
            &[Application::Quote {
                template: q,
                splices,
            }],
            1,
            10,
        )
        .unwrap_err()
        .what
    };
    assert!(bad(&twice, &[1]).contains("splice"));
    assert!(bad(&twice, &[]).contains("splice"));
    assert!(
        compose_expression(signature(), &[], 1, 10)
            .unwrap_err()
            .what
            .contains("missing")
    );
    let mut wrong = twice.clone();
    function_data(&mut wrong).ret = TyId(1);
    assert!(bad(&wrong, &[0]).contains("match"));
    let mut wrong = signature();
    function_data(&mut wrong).params[0].ty = TyId(1);
    assert!(
        compose_expression(
            wrong,
            &[Application::Quote {
                template: &twice,
                splices: &[0]
            }],
            1,
            10
        )
        .unwrap_err()
        .what
        .contains("input")
    );
    let indices = (0..20).map(|i| [i]).collect::<Vec<_>>();
    let many = indices
        .iter()
        .map(|splices| Application::Quote {
            template: &twice,
            splices,
        })
        .collect::<Vec<_>>();
    assert!(
        compose_expression(signature(), &many, 20, 100)
            .unwrap_err()
            .what
            .contains("work budget")
    );
}

#[test]
fn method_parameters_are_bound_by_identity_without_exposing_private_inputs() {
    let mut sig = signature();
    let f = function_data(&mut sig);
    f.params[0].mode = Mode::Shr;
    f.params.push(Param {
        local: LocalId(1),
        ty: TyId(0),
        mode: Mode::Shr,
    });
    f.locals.push(local(3));
    f.result = Some(LocalId(2));
    f.locals.push(local(4));
    f.gives.push(Give {
        local: LocalId(3),
        ty: TyId(0),
        at_release: false,
    });
    let template = macro_decl(expr(60, ExprKind::Block(block(61, hole()))));
    let run = |sig: &TypedDecl, parameters: &[u32], input: u32| {
        compose_method(
            sig.clone(),
            2,
            parameters,
            &[
                Application::Variable("x"),
                Application::Variable("x"),
                Application::Declaration,
                Application::Quote {
                    template: &template,
                    splices: &[input],
                },
                Application::Variable("x"),
            ],
            5,
            128,
        )
    };
    for (input, local) in [(2, 1), (3, 0)] {
        let mut placed = run(&sig, &[3, 2], input).unwrap();
        let body = function_data(&mut placed).body.take().unwrap();
        assert_eq!(body.tail.unwrap().as_ref(), &read(2, local, UseMode::Copy));
        assert_eq!(placed, sig);
    }
    for invalid in [&[2][..], &[2, 2], &[2, 4], &[2, 6], &[0, 3]] {
        assert!(run(&sig, invalid, 2).is_err());
    }
    for private in [0, 1] {
        assert!(run(&sig, &[3, 2], private).is_err());
    }
    function_data(&mut sig).locals[1].ty = TyId(1);
    assert!(run(&sig, &[3, 2], 3).is_err());
}

#[test]
fn method_uses_selected_block_and_excludes_private_handles() {
    let mut sig = signature();
    function_data(&mut sig).params.clear();
    function_data(&mut sig).locals.clear();
    let mut template = macro_decl(expr(60, ExprKind::Block(block(61, hole()))));
    template.node = NodeId(56);
    let run = |template: &TypedDecl, steps: &[u32]| {
        compose_method(
            sig.clone(),
            3,
            &[],
            &[
                Application::Declaration,
                Application::Literal(Scalar::Bool(true)),
                Application::Literal(Scalar::Bool(false)),
                Application::Quote {
                    template,
                    splices: steps,
                },
            ],
            6,
            128,
        )
    };
    for (input, expected) in [(4, true), (5, false)] {
        let mut answer = run(&template, &[input]).unwrap();
        assert_eq!(answer.node, sig.node);
        let body = function_data(&mut answer).body.as_ref().unwrap();
        assert_eq!(body.node, NodeId(61));
        assert_eq!(
            body.tail.as_ref().unwrap().kind,
            ExprKind::Lit(Lit::Bool(expected))
        );
    }
    for bad in [&[][..], &[0], &[2], &[3], &[6], &[7], &[4, 5]] {
        assert!(run(&template, bad).is_err());
    }
    let unbound = compose_method(
        sig.clone(),
        3,
        &[],
        &[
            Application::Variable("free"),
            Application::Quote {
                template: &template,
                splices: &[3],
            },
        ],
        4,
        128,
    )
    .unwrap_err();
    assert_eq!(unbound.node, hole().node);
    assert!(unbound.what.contains("variable free"), "{unbound:?}");
    template.file = 3;
    assert!(run(&template, &[4]).is_err());
}

#[test]
fn placement_charges_each_use_for_only_its_expansion() {
    let identity = macro_decl(hole());
    for n in [0, 1, 8, 64] {
        let mut args = vec![arg(); n];
        args.extend(vec![invoke(arg()); n + 1]);
        let mut d = user(call(7, 2, args));
        assert_eq!(
            place_macros(&mut d, 3, &|p| (p == "dep::m").then_some(&identity)),
            Ok(n + 1)
        );
        assert_eq!(d, user(call(7, 2, vec![arg(); 2 * n + 1])));
    }
    refused_unchanged(&identity, invoke(arg()), 2, "budget exhausted");
    let twice = macro_decl(call(3, 1, vec![hole(), hole()]));
    refused_unchanged(&twice, invoke(arg()), 3, "budget exhausted");
}

#[test]
fn nested_template_uses_share_the_outer_placement_limit() {
    let outer = macro_decl(call(2, 1, vec![hole()]));
    let inner = function(&["dep::helper"], hole());
    let lookup = |p: &str| match p {
        "dep::m" => Some(&outer),
        "dep::helper" => Some(&inner),
        _ => None,
    };
    let mut d = user(invoke(arg()));
    let original = d.clone();
    let err = place_macros(&mut d, 6, &lookup).unwrap_err();
    assert_eq!(err.node, NodeId(42));
    assert!(err.what.contains("budget exhausted"));
    assert_eq!(d, original);
    assert_eq!(place_macros(&mut d, 7, &lookup), Ok(2));
    assert_eq!(
        function_data(&mut d).body.as_ref().unwrap().tail.as_deref(),
        Some(&arg())
    );
}
#[test]
fn receiver_type_input_cannot_supply_values_or_trait_evidence() {
    let mut sig = signature();
    function_data(&mut sig).params[0].mode = Mode::Shr;
    let mut template = macro_decl(expr(8, ExprKind::Block(block(9, hole()))));
    template.tys[0] = Ty::Param("S".into());
    function_data(&mut template).type_params.push(TyParam {
        closed: false,
        maybe_local: false,
        maybe_foreign: false,
        name: "S".into(),
        bounds: vec![],
        default: None,
        maybe_linear: true,
        copy: false,
        logical: false,
        r#const: false,
    });
    let run = |template: &TypedDecl, slot, argument, operand| {
        compose_method(
            sig.clone(),
            3,
            &[3],
            &[
                Application::Receiver(slot),
                Application::Instantiated {
                    template,
                    arguments: &[argument],
                    splices: &[operand],
                },
            ],
            4,
            64,
        )
    };
    let mut placed = run(&template, 1, 1, 3).unwrap();
    assert_eq!(placed.tys, sig.tys);
    let body = function_data(&mut placed).body.as_ref().unwrap();
    assert_eq!(body.tail.as_deref(), Some(&hole()));
    assert!(run(&template, 1, 1, 1).is_err());
    assert!(run(&template, 1, 2, 3).is_err());
    assert!(run(&template, 3, 3, 3).is_err());
    function_data(&mut template).type_params[0].copy = true;
    assert!(run(&template, 1, 1, 3).is_err());
}

#[test]
fn field_selectors_need_the_current_subject_and_matching_trait() {
    let mut sig = signature();
    sig.tys.push(Ty::Adt {
        path: PathId(0),
        args: vec![],
        indices: vec![],
    });
    sig.paths.push("dep::Check".into());
    let f = function_data(&mut sig);
    f.params[0].mode = Mode::Shr;
    f.params[0].ty = TyId(2);
    f.locals[0].ty = TyId(2);
    let projection = Expr {
        ty: TyId(2),
        ..expr(
            7,
            ExprKind::Field {
                base: Box::new(expr(6, ExprKind::Local(LocalId(0)))),
                field: String::new(),
            },
        )
    };
    let mut template = macro_decl(expr(8, ExprKind::Block(block(9, projection))));
    template.paths[1] = "dep::Check".into();
    template.tys[0] = Ty::Param("S".into());
    template.tys.push(Ty::Param("T".into()));
    template.tys.push(Ty::Bool);
    let f = function_data(&mut template);
    f.ret = TyId(3);
    let body = f.body.as_mut().unwrap();
    body.ty = TyId(3);
    let tail = body.tail.as_mut().unwrap();
    tail.ty = TyId(3);
    let ExprKind::Block(b) = &mut tail.kind else {
        panic!()
    };
    b.ty = TyId(3);
    let bound = |i| TraitRef {
        r#trait: PathId(i),
        args: vec![],
        indices: vec![],
        bindings: vec![],
    };
    for name in ["S", "T"] {
        f.type_params.push(TyParam {
            closed: false,
            maybe_local: false,
            maybe_foreign: false,
            name: name.into(),
            bounds: if name == "S" { vec![] } else { vec![bound(1)] },
            default: None,
            maybe_linear: false,
            copy: false,
            logical: false,
            r#const: false,
        });
    }
    let place = |field: &FieldInput, template: &TypedDecl| {
        compose_method(
            sig.clone(),
            2,
            &[2],
            &[
                Application::Receiver(1),
                Application::Field(field),
                Application::Instantiated {
                    template,
                    arguments: &[1, 3],
                    splices: &[2],
                },
            ],
            4,
            64,
        )
    };
    let run = |field: &FieldInput| place(field, &template);
    let mut field = FieldInput {
        payload: None,
        projections: vec![],
        name: "enabled".into(),
        copy: false,
        subject: TyId(2),
        ty: TyId(0),
        discard: true,
        evidence: vec![(bound(2), ImplRef::Bound(bound(2), TyId(0)))],
    };
    let mut placed = run(&field).unwrap();
    let tail = function_data(&mut placed)
        .body
        .as_ref()
        .unwrap()
        .tail
        .as_ref()
        .unwrap();
    assert_eq!(tail.ty, TyId(0));
    assert!(matches!(&tail.kind, ExprKind::Field { field, .. } if field == "enabled"));
    let mut needs_copy = template.clone();
    function_data(&mut needs_copy).type_params[1].copy = true;
    assert!(place(&field, &needs_copy).is_err());
    field.copy = true;
    assert!(place(&field, &needs_copy).is_ok());
    field.copy = false;
    field.subject = TyId(0);
    assert!(run(&field).is_err());
    field.subject = TyId(2);
    field.discard = false;
    assert!(run(&field).is_err());
    field.discard = true;
    field.evidence[0].0 = bound(1);
    assert!(run(&field).is_err());
    field.evidence.clear();
    assert!(run(&field).is_err());
}
#[test]
fn shared_borrow_takes_the_placed_location_without_moving_it() {
    let lend = |at, value| {
        expr(
            at,
            ExprKind::Borrow {
                mode: Mode::Shr,
                place: Box::new(value),
            },
        )
    };
    let local = expr(11, ExprKind::Local(LocalId(0)));
    for mode in [UseMode::Move, UseMode::Copy] {
        let a = read(11, 0, mode);
        // A quote borrows a splice. The sibling value read still uses
        // the caller's original mode.
        placed(
            call(2, 1, vec![lend(3, hole()), hole()]),
            invoke(a.clone()),
            1,
            call(42, 3, vec![lend(42, local.clone()), a.clone()]),
            None,
        );
        // A caller borrows a macro result which is itself a place.
        placed(hole(), lend(7, invoke(a)), 1, lend(7, local.clone()), None);
    }
    // A block computes a value. Its tail must still move.
    let value = expr(6, ExprKind::Block(block(6, arg())));
    placed(
        lend(3, hole()),
        invoke(value.clone()),
        1,
        lend(42, value),
        None,
    );
}

#[test]
fn subject_bound_uses_destination_evidence_and_checks_the_receiver() {
    let mut sig = signature();
    function_data(&mut sig).params[0].mode = Mode::Shr;
    sig.paths.push("dep::Named".into());
    let bound = |i| TraitRef {
        r#trait: PathId(i),
        args: vec![],
        indices: vec![],
        bindings: vec![],
    };
    let mut template = macro_decl(expr(8, ExprKind::Block(block(9, hole()))));
    template.paths[1] = "dep::Named".into();
    template.tys[0] = Ty::Param("S".into());
    function_data(&mut template).type_params.push(TyParam {
        closed: false,
        maybe_local: false,
        maybe_foreign: false,
        name: "S".into(),
        bounds: vec![bound(1)],
        default: None,
        maybe_linear: false,
        copy: false,
        logical: false,
        r#const: false,
    });
    let run = |input: &SubjectInput| {
        compose_method_with_subject(
            sig.clone(),
            3,
            &[3],
            Some((1, input)),
            &[
                Application::Receiver(1),
                Application::Instantiated {
                    template: &template,
                    arguments: &[1],
                    splices: &[3],
                },
            ],
            4,
            64,
        )
    };
    let mut input = SubjectInput {
        derived_model: None,
        openable: vec![],
        projections: vec![],
        fields: None,
        variants: None,
        ty: TyId(0),
        evidence: vec![],
    };
    assert!(run(&input).is_err());
    input
        .evidence
        .push((bound(1), ImplRef::Bound(bound(1), TyId(0))));
    assert!(run(&input).is_err());
    input.evidence[0] = (bound(2), ImplRef::Bound(bound(2), TyId(0)));
    run(&input).unwrap();
    input.ty = TyId(1);
    assert!(run(&input).is_err());
}

#[test]
fn logical_variable_bindings_end_at_the_body_and_use_handle_identity() {
    for binder in [
        ExprKind::Lambda {
            params: vec![(LocalId(0), TyId(0))],
            body: Box::new(read(7, 1, UseMode::Copy)),
        },
        ExprKind::Quant {
            quantifier: Quantifier::Forall,
            binders: vec![LocalId(0)],
            body: Box::new(read(7, 1, UseMode::Copy)),
        },
    ] {
        let mut template = macro_decl(expr(6, binder));
        function_data(&mut template).params.push(Param {
            local: LocalId(1),
            ty: TyId(0),
            mode: Mode::Val,
        });
        let place = |template: &TypedDecl, key| {
            compose_expression(
                signature(),
                &[
                    Application::Variable("x"),
                    Application::Variable("x"),
                    Application::Quote {
                        template,
                        splices: &[1, key],
                    },
                ],
                3,
                100,
            )
        };
        let mut placed = place(&template, 1).unwrap();
        let f = function_data(&mut placed);
        let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        let (local, body) = match &tail.kind {
            ExprKind::Lambda { params, body } => (params[0].0, body),
            ExprKind::Quant { binders, body, .. } => (binders[0], body),
            _ => panic!(),
        };
        assert_eq!(body.as_ref(), &read(3, local.0, UseMode::Copy));
        assert!(place(&template, 2).unwrap_err().what.contains("outside"));
        let block = function_data(&mut template).body.as_mut().unwrap();
        block.stmts.push(Stmt::Expr(*block.tail.take().unwrap()));
        block.tail = Some(Box::new(read(8, 1, UseMode::Copy)));
        assert!(place(&template, 1).unwrap_err().what.contains("outside"));
    }
}
