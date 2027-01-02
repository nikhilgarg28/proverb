//! Typed trees written by hand, elaborated, and checked by the chapter 13
//! checker: each program the checker accepts shows the elaborated Core is
//! well formed; the statement shapes are asserted where they are the point.

use super::*;
use proverb_core::chapter13::error::Rule;
use t::{Expr, ExprKind as K, LocalId, NodeId, PathId, Role, TyId};

/// Builds the tables of one typed declaration.
#[derive(Default)]
struct B {
    paths: Vec<t::Name>,
    tys: Vec<t::Ty>,
    locals: Vec<t::LocalDecl>,
    terms: Vec<Expr>,
    node: u32,
}

impl B {
    fn path(&mut self, p: &str) -> PathId {
        match self.paths.iter().position(|q| q == p) {
            Some(i) => PathId(i as u32),
            None => {
                self.paths.push(p.into());
                PathId(self.paths.len() as u32 - 1)
            }
        }
    }

    fn ty(&mut self, ty: t::Ty) -> TyId {
        match self.tys.iter().position(|u| *u == ty) {
            Some(i) => TyId(i as u32),
            None => {
                self.tys.push(ty);
                TyId(self.tys.len() as u32 - 1)
            }
        }
    }

    fn i32(&mut self) -> TyId {
        self.ty(t::Ty::Int(t::IntTy::I32))
    }

    fn bool(&mut self) -> TyId {
        self.ty(t::Ty::Bool)
    }

    fn unit(&mut self) -> TyId {
        self.ty(t::Ty::Tuple(vec![]))
    }

    fn adt(&mut self, p: &str) -> TyId {
        let path = self.path(p);
        self.ty(t::Ty::Adt {
            path,
            args: vec![],
            indices: vec![],
        })
    }

    fn node(&mut self) -> NodeId {
        self.node += 1;
        NodeId(self.node)
    }

    fn local(&mut self, name: &str, ty: TyId) -> LocalId {
        let node = self.node();
        self.locals.push(t::LocalDecl {
            opaque_linear: false,
            name: name.into(),
            ty,
            mutable: false,
            node,
        });
        LocalId(self.locals.len() as u32 - 1)
    }

    fn e(&mut self, ty: TyId, kind: K) -> Expr {
        Expr {
            node: self.node(),
            ty,
            role: Role::Runtime,
            kind,
        }
    }

    fn int(&mut self, n: i64) -> Expr {
        let ty = self.i32();
        self.e(ty, K::Lit(t::Lit::Int(n.to_string())))
    }

    fn place(&mut self, x: LocalId) -> Expr {
        let ty = self.locals[x.0 as usize].ty;
        self.e(ty, K::Local(x))
    }

    fn copy(&mut self, x: LocalId) -> Expr {
        let ty = self.locals[x.0 as usize].ty;
        let place = Box::new(self.place(x));
        self.e(
            ty,
            K::Use {
                mode: t::UseMode::Copy,
                place,
            },
        )
    }

    /// `copy x.f`, of type `ty`.
    fn field_copy(&mut self, x: LocalId, f: &str, ty: TyId) -> Expr {
        let base = Box::new(self.place(x));
        let place = Box::new(self.e(
            ty,
            K::Field {
                base,
                field: f.into(),
            },
        ));
        self.e(
            ty,
            K::Use {
                mode: t::UseMode::Copy,
                place,
            },
        )
    }

    /// `move x.f.g..`, where `tys` are the types of `x.f`, `x.f.g`, ...
    fn field_move(&mut self, x: LocalId, fs: &[&str], tys: &[TyId]) -> Expr {
        let mut place = self.place(x);
        for (f, ty) in fs.iter().zip(tys) {
            place = self.e(
                *ty,
                K::Field {
                    base: Box::new(place),
                    field: (*f).into(),
                },
            );
        }
        let ty = *tys.last().expect("a field");
        self.e(
            ty,
            K::Use {
                mode: t::UseMode::Move,
                place: Box::new(place),
            },
        )
    }

    fn mov(&mut self, x: LocalId) -> Expr {
        let ty = self.locals[x.0 as usize].ty;
        let place = Box::new(self.place(x));
        self.e(
            ty,
            K::Use {
                mode: t::UseMode::Move,
                place,
            },
        )
    }

    fn call(&mut self, f: &str, ret: TyId, args: Vec<Expr>) -> Expr {
        let item = self.path(f);
        self.e(
            ret,
            K::Call {
                callee: t::Callee {
                    outputs: vec![],
                    item,
                    types: vec![],
                    logical: vec![],
                    impls: vec![],
                    agree: Vec::new(),
                },
                args,
                needs: vec![],
            },
        )
    }

    fn block(&mut self, ty: TyId, stmts: Vec<t::Stmt>, tail: Option<Expr>) -> t::Block {
        t::Block {
            node: self.node(),
            ty,
            stmts,
            tail: tail.map(Box::new),
        }
    }

    fn block_e(&mut self, ty: TyId, stmts: Vec<t::Stmt>, tail: Option<Expr>) -> Expr {
        let b = self.block(ty, stmts, tail);
        self.e(ty, K::Block(b))
    }

    fn let_(&mut self, x: LocalId, init: Option<Expr>) -> t::Stmt {
        let ty = self.locals[x.0 as usize].ty;
        t::Stmt::Let {
            pat: t::Pat {
                node: self.node(),
                ty,
                kind: t::PatKind::Bind {
                    local: x,
                    mode: t::BindMode::ByValue,
                    sub: None,
                },
            },
            init,
            els: None,
            name: None,
        }
    }

    fn if_(&mut self, ty: TyId, cond: Expr, then: t::Block, els: Option<Expr>) -> Expr {
        self.e(
            ty,
            K::If {
                cond: Box::new(cond),
                then,
                els: els.map(Box::new),
                name: None,
            },
        )
    }

    /// A function `path(params) -> ret { body }`.
    fn func(
        self,
        path: &str,
        params: Vec<(LocalId, t::Mode)>,
        ret: TyId,
        body: t::Block,
    ) -> t::TypedDecl {
        let mut b = self;
        let me = b.path(path);
        let params = params
            .into_iter()
            .map(|(local, mode)| t::Param {
                local,
                mode,
                ty: b.locals[local.0 as usize].ty,
            })
            .collect();
        t::TypedDecl {
            type_impls: Vec::new(),
            drops: Vec::new(),
            undropped: Vec::new(),
            lang: None,
            langs: vec![],
            opened_bodies: vec![],
            sized: vec![],
            strategies: vec![],
            path: me,
            paths: b.paths,
            file: 0,
            module: String::new(),
            node: NodeId(0),
            tys: b.tys,
            terms: b.terms,
            kind: t::DeclKind::Fn(t::FnDecl {
                pointers: vec![],
                forms: vec![],
                opaque: vec![],
                passed_on: vec![],
                type_params: vec![],
                wheres: vec![],
                generic: vec![],
                params,
                needs: vec![],
                ret,
                ret_mode: t::Mode::Val,
                ret_places: Vec::new(),
                result: None,
                result_parts: Vec::new(),
                logical_results: Vec::new(),
                gives: vec![],
                decreases: None,
                decidable: None,
                attrs: t::FnAttrs::default(),
                locals: b.locals,
                unwritten: vec![],
                body: Some(body),
            }),
        }
    }
}

thread_local! {
    /// The store of a test's terms: each test runs on a thread of its own.
    static STORE: std::cell::RefCell<Store> = std::cell::RefCell::new(c::new_store());
}

/// `f` with the test's store.
fn st<R>(f: impl FnOnce(&mut Store) -> R) -> R {
    STORE.with(|s| f(&mut s.borrow_mut()))
}

/// `t` interned in the test's store.
fn id(t: &c::TmTree) -> c::Tm {
    st(|st| c::tree::id(st, t))
}

/// The term `t` as a tree.
fn tree(t: c::Tm) -> c::TmTree {
    st(|st| c::tree::tree(st, t))
}

/// The proposition or type `t`, interned.
fn lt(t: c::TmTree) -> c::LogicalTy {
    c::LogicalTy::Ty { r#type: id(&t) }
}

fn show(s: &c::Stmt) -> String {
    st(|st| c::print::body_text(st, s))
}

fn show_p(p: &c::Program) -> String {
    st(|st| c::print::program(st, p))
}

fn elab_one(env: &Env, d: &t::TypedDecl) -> R<Elaborated> {
    st(|st| elaborate(st, env, d))
}

fn elab_program(env: &Env, decls: &[t::TypedDecl]) -> R<c::Program> {
    st(|st| elaborate_program(st, env, decls))
}

fn elab_with_origins(env: &Env, decls: &[t::TypedDecl]) -> R<(c::Program, Vec<FnOrigins>)> {
    st(|st| elaborate_program_with_origins(st, env, decls))
}

fn check(p: &c::Program) -> Result<(), c::error::CoreError> {
    st(|st| c::check::check_program(st, p))
}

fn fill(p: &mut c::Program) -> Result<(), c::error::CoreError> {
    st(|st| fill_holes(st, p))
}

/// Filling, which finds each join's common facts (`elab.join.common`),
/// then the check of what it wrote.
fn fill_check(p: &c::Program) -> Result<(), c::error::CoreError> {
    let mut p = p.clone();
    fill(&mut p)?;
    check(&p)
}

/// The view of the program that is elaborated, not of a finished library
/// (`Env::of`): its models are this program's own.
fn env(decls: &[t::TypedDecl]) -> Env {
    st(|st| Env::empty(64).with(st, decls))
}

fn elaborated(decls: &[t::TypedDecl]) -> c::Program {
    elab_program(&env(decls), decls).expect("the declarations elaborate")
}

/// The program elaborated from `decls`, after the prelude,
/// filled and checked.
fn checks(decls: &[t::TypedDecl]) -> c::Program {
    let mut p = elaborated(decls).after(c::prelude());
    if let Err(e) = fill(&mut p) {
        panic!("{e}\n{}", show_p(&p));
    }
    if let Err(e) = check(&p) {
        panic!("{e}\n{}", show_p(&p));
    }
    p
}

fn body_of<'p>(p: &'p c::Program, name: &str) -> c::Reading<'p> {
    p.bodies.find(name).expect("a body").read()
}

/// `fn id(x: i32) -> i32 { x }`
fn id_fn() -> t::TypedDecl {
    let mut b = B::default();
    let i32 = b.i32();
    let x = b.local("x", i32);
    let tail = b.copy(x);
    let body = b.block(i32, vec![], Some(tail));
    b.func("app::id", vec![(x, t::Mode::Val)], i32, body)
}

#[test]
fn a_parameter_is_returned() {
    let p = checks(&[id_fn()]);
    assert_eq!(
        *body_of(&p, "app::id"),
        c::Stmt::Ret {
            o: c::Operand::Copy {
                p: c::Place::Loc { x: "x".into() }
            },
            gives: vec![]
        }
    );
    assert_eq!(
        p.fns.iter().find(|f| f.0 == "app::id").unwrap().1.params,
        vec![(
            "x".to_string(),
            (
                c::Mode::Val,
                c::Ty::Int {
                    width: 32,
                    signed: true,
                    size: false
                }
            )
        )]
    );
}

/// `fn two() -> i32 { id(2) }`
#[test]
fn a_call_takes_a_temporary() {
    let mut b = B::default();
    let i32 = b.i32();
    let two = b.int(2);
    let call = b.call("app::id", i32, vec![two]);
    let body = b.block(i32, vec![], Some(call));
    let two = b.func("app::two", vec![], i32, body);
    let p = checks(&[id_fn(), two]);
    let c::Stmt::Var { x, rest, .. } = &*body_of(&p, "app::two") else {
        panic!("a temporary for the call")
    };
    assert!(x.starts_with('$'));
    assert!(matches!(
        &**rest,
        c::Stmt::Assign {
            r: c::RVal::Call { .. },
            ..
        }
    ));
}

/// `fn pick(c: bool, a: i32, b: i32) -> i32 { let m = if c { a } else { b }; m }`
#[test]
fn an_if_value_is_listed_at_its_join_point() {
    let mut b = B::default();
    let (i32, bool) = (b.i32(), b.bool());
    let cond = b.local("c", bool);
    let x = b.local("a", i32);
    let y = b.local("b", i32);
    let m = b.local("m", i32);
    let c0 = b.copy(cond);
    let a0 = b.copy(x);
    let then = b.block(i32, vec![], Some(a0));
    let b0 = b.copy(y);
    let els = b.block_e(i32, vec![], Some(b0));
    let iff = b.if_(i32, c0, then, Some(els));
    let let_m = b.let_(m, Some(iff));
    let tail = b.copy(m);
    let body = b.block(i32, vec![let_m], Some(tail));
    let f = b.func(
        "app::pick",
        vec![(cond, t::Mode::Val), (x, t::Mode::Val), (y, t::Mode::Val)],
        i32,
        body,
    );
    let p = checks(&[f]);
    let c::Stmt::Var { rest, .. } = &*body_of(&p, "app::pick") else {
        panic!("m is declared")
    };
    let c::Stmt::Join { listed, .. } = &**rest else {
        panic!("a join point")
    };
    assert_eq!(listed.len(), 1);
    assert_eq!(listed[0].place, "m");
}

/// `fn r(c: bool) -> i32 { if c { return 1; } 2 }`
#[test]
fn an_arm_may_return_early() {
    let mut b = B::default();
    let (i32, bool, unit) = (b.i32(), b.bool(), b.unit());
    let never = b.ty(t::Ty::Never);
    let cond = b.local("c", bool);
    let c0 = b.copy(cond);
    let one = b.int(1);
    let ret = b.e(never, K::Return(Some(Box::new(one))));
    let then = b.block(unit, vec![t::Stmt::Expr(ret)], None);
    let iff = b.if_(unit, c0, then, None);
    let two = b.int(2);
    let body = b.block(i32, vec![t::Stmt::Expr(iff)], Some(two));
    let f = b.func("app::r", vec![(cond, t::Mode::Val)], i32, body);
    checks(&[f]);
}

/// `fn both(c: bool) -> i32 { if c { return 1 } else { return 2 } }`:
/// no join point when no arm reaches the end.
#[test]
fn arms_that_all_return_need_no_join_point() {
    let mut b = B::default();
    let (i32, bool) = (b.i32(), b.bool());
    let never = b.ty(t::Ty::Never);
    let cond = b.local("c", bool);
    let c0 = b.copy(cond);
    let one = b.int(1);
    let r1 = b.e(never, K::Return(Some(Box::new(one))));
    let then = b.block(never, vec![], Some(r1));
    let two = b.int(2);
    let r2 = b.e(never, K::Return(Some(Box::new(two))));
    let els = b.block_e(never, vec![], Some(r2));
    let iff = b.if_(never, c0, then, Some(els));
    let body = b.block(i32, vec![], Some(iff));
    let f = b.func("app::both", vec![(cond, t::Mode::Val)], i32, body);
    let p = checks(&[f]);
    let mut s = &*body_of(&p, "app::both");
    while let c::Stmt::Var { rest, .. } = s {
        s = rest;
    }
    assert!(matches!(s, c::Stmt::Case { .. }), "{s:?}");
}

/// `fn first() -> i32 { let x: i32; loop { x = 1; break; } x }`: a local
/// first written in a loop is listed at its exit.
#[test]
fn a_local_written_in_a_loop_is_listed_at_its_exit() {
    let mut b = B::default();
    let (i32, unit) = (b.i32(), b.unit());
    let never = b.ty(t::Ty::Never);
    let x = b.local("x", i32);
    let let_x = b.let_(x, None);
    let px = b.place(x);
    let one = b.int(1);
    let assign = b.e(
        unit,
        K::Assign {
            place: Box::new(px),
            value: Box::new(one),
        },
    );
    let brk = b.e(
        never,
        K::Break {
            label: None,
            value: None,
            entries: vec![],
        },
    );
    let lbody = b.block(unit, vec![t::Stmt::Expr(assign), t::Stmt::Expr(brk)], None);
    let lp = b.e(
        unit,
        K::Loop {
            label: None,
            body: lbody,
            gives: vec![],
        },
    );
    let tail = b.copy(x);
    let body = b.block(i32, vec![let_x, t::Stmt::Expr(lp)], Some(tail));
    let f = b.func("app::first", vec![], i32, body);
    let p = checks(&[f]);
    let c::Stmt::Var { rest, .. } = &*body_of(&p, "app::first") else {
        panic!("x is declared")
    };
    let c::Stmt::Loop {
        listed,
        exit_listed,
        ..
    } = &**rest
    else {
        panic!("a loop")
    };
    assert!(listed.is_empty());
    assert_eq!(exit_listed.len(), 1);
}

/// `fn spin(c: bool) { while c {} }`
#[test]
fn a_while_loop_breaks_when_its_condition_fails() {
    let mut b = B::default();
    let (bool, unit) = (b.bool(), b.unit());
    let cond = b.local("c", bool);
    let c0 = b.copy(cond);
    let lbody = b.block(unit, vec![], None);
    let w = b.e(
        unit,
        K::While {
            label: None,
            cond: Box::new(c0),
            body: lbody,
            name: None,
            gives: vec![],
            els: None,
            else_entries: vec![],
        },
    );
    let body = b.block(unit, vec![t::Stmt::Expr(w)], None);
    let f = b.func("app::spin", vec![(cond, t::Mode::Val)], unit, body);
    checks(&[f]);
}

/// `fn ever() -> i32 { loop {} }`: what follows a loop with no `break`
/// is never reached.
#[test]
fn a_loop_without_break_does_not_exit() {
    let mut b = B::default();
    let (i32, unit) = (b.i32(), b.unit());
    let never = b.ty(t::Ty::Never);
    let lbody = b.block(unit, vec![], None);
    let lp = b.e(
        never,
        K::Loop {
            label: None,
            body: lbody,
            gives: vec![],
        },
    );
    let body = b.block(i32, vec![], Some(lp));
    let f = b.func("app::ever", vec![], i32, body);
    let p = checks(&[f]);
    let c::Stmt::Loop { rest, .. } = &*body_of(&p, "app::ever") else {
        panic!("a loop")
    };
    assert!(matches!(**rest, c::Stmt::Absurd { .. }), "{rest:?}");
}

#[test]
fn signature_names_stop_at_the_last_binder_and_keep_shadowing() {
    let mut b = B::default();
    let ty = b.i32();
    b.local("x", ty);
    let result = b.local("x", ty);
    b.local("x", ty);
    let body = b.block(ty, vec![], None);
    let d = b.func("app::shadow", vec![], ty, body);
    let t::DeclKind::Fn(mut f) = d.kind else {
        panic!()
    };
    assert!(signature_names(&f).is_empty());
    f.result_parts.push(result);
    assert_eq!(signature_names(&f), ["x", "x'1"]);
    assert_eq!(local_names(&f), ["x", "x'1", "x'2"]);
}

/// `let x = 1; let x = x; x`: the shadowing local gets a name of its own.
#[test]
fn a_shadowing_local_is_named_apart() {
    let mut b = B::default();
    let i32 = b.i32();
    let x0 = b.local("x", i32);
    let x1 = b.local("x", i32);
    let one = b.int(1);
    let l0 = b.let_(x0, Some(one));
    let r0 = b.copy(x0);
    let l1 = b.let_(x1, Some(r0));
    let tail = b.copy(x1);
    let body = b.block(i32, vec![l0, l1], Some(tail));
    let f = b.func("app::shadow", vec![], i32, body);
    let p = checks(&[f]);
    let c::Stmt::Var { x, rest, .. } = &*body_of(&p, "app::shadow") else {
        panic!()
    };
    assert_eq!(x, "x");
    let c::Stmt::Assign { rest, .. } = &**rest else {
        panic!()
    };
    let c::Stmt::Var { x, .. } = &**rest else {
        panic!()
    };
    assert_eq!(x, "x'1");
}

/// The struct and enum declarations of the next tests.
fn point_and_shape() -> Vec<t::TypedDecl> {
    let mut b = B::default();
    let i32 = b.i32();
    let point = b.path("app::Point");
    let field = |name: &str| t::FieldDecl {
        name: name.into(),
        ty: i32,
        public: true,
    };
    let p = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: point,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Struct(t::StructDecl {
            fixed_layout: false,
            coerce_field: None,
            address: false,
            register: None,
            foreign_object: false,
            cell: None,
            ambient: false,
            merged: false,
            c_abi: false,
            type_params: vec![],
            indices: vec![],
            fields: vec![field("x"), field("y")],
            at_integers: vec![],
            tuple: false,
            locals: vec![],
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            phantom: false,
            sealed: None,
            align: None,
        }),
    };
    let mut b = B::default();
    let i32 = b.i32();
    let shape = b.path("app::Shape");
    let e = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: shape,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Enum(t::EnumDecl {
            byte_writers: vec![],
            byte_fields: vec![],
            fixed_layout: false,
            in_register: false,
            in_memory: false,
            tag: None,
            tag_values: vec![],
            type_params: vec![],
            variants: vec![
                (
                    "Dot".into(),
                    vec![t::FieldDecl {
                        name: "0".into(),
                        ty: i32,
                        public: true,
                    }],
                ),
                ("Empty".into(), vec![]),
            ],
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            union: false,
            phantom: false,
        }),
    };
    vec![p, e]
}

/// `fn mk(a: i32) -> Point { Point { y: a, x: 0 } }`: fields are given in
/// declaration order whatever the source order.
#[test]
fn a_struct_value_lists_its_fields_in_declaration_order() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let i32 = b.i32();
    let point = b.adt("app::Point");
    let a = b.local("a", i32);
    let ya = b.copy(a);
    let zero = b.int(0);
    let lit = b.e(
        point,
        K::Struct {
            fields: vec![("y".into(), ya), ("x".into(), zero)],
            base: None,
        },
    );
    let body = b.block(point, vec![], Some(lit));
    decls.push(b.func("app::mk", vec![(a, t::Mode::Val)], point, body));
    let p = checks(&decls);
    assert!(p.structs[0].plain);
}

/// `fn dot() -> Shape { Shape::Dot(1) }`
#[test]
fn an_enum_value_names_its_variant() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let shape = b.adt("app::Shape");
    let one = b.int(1);
    let v = b.e(
        shape,
        K::Variant {
            variant: "Dot".into(),
            fields: vec![one],
        },
    );
    let body = b.block(shape, vec![], Some(v));
    decls.push(b.func("app::dot", vec![], shape, body));
    checks(&decls);
}

/// `fn keep(x: &mut i32) {}` and `fn user() -> i32 { let v = 1; keep(&mut v); v }`
#[test]
fn a_local_lent_by_mut_is_read_after_the_call() {
    let mut b = B::default();
    let (i32, unit) = (b.i32(), b.unit());
    let x = b.local("x", i32);
    let body = b.block(unit, vec![], None);
    let keep = b.func("app::keep", vec![(x, t::Mode::Mut)], unit, body);
    let mut b = B::default();
    let (i32, unit) = (b.i32(), b.unit());
    let v = b.local("v", i32);
    let one = b.int(1);
    let let_v = b.let_(v, Some(one));
    let pv = b.place(v);
    let lend = b.e(
        i32,
        K::Borrow {
            mode: t::Mode::Mut,
            place: Box::new(pv),
        },
    );
    let call = b.call("app::keep", unit, vec![lend]);
    let tail = b.copy(v);
    let body = b.block(i32, vec![let_v, t::Stmt::Expr(call)], Some(tail));
    let user = b.func("app::user", vec![], i32, body);
    checks(&[keep, user]);
}

/// `fn give(p: Point) -> Point { let q = p; q }`: a move leaves its source
/// moved-out.
#[test]
fn a_move_passes_a_value_on() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let point = b.adt("app::Point");
    let p0 = b.local("p", point);
    let q = b.local("q", point);
    let mp = b.mov(p0);
    let let_q = b.let_(q, Some(mp));
    let tail = b.mov(q);
    let body = b.block(point, vec![let_q], Some(tail));
    decls.push(b.func("app::give", vec![(p0, t::Mode::Val)], point, body));
    checks(&decls);
}

fn overwrite_fn(value: impl FnOnce(&mut B, LocalId) -> Expr) -> t::TypedDecl {
    let mut b = B::default();
    let (i32, unit) = (b.i32(), b.unit());
    let x = b.local("x", i32);
    let one = b.int(1);
    let let_x = b.let_(x, Some(one));
    let px = b.place(x);
    let v = value(&mut b, x);
    let assign = b.e(
        unit,
        K::Assign {
            place: Box::new(px),
            value: Box::new(v),
        },
    );
    let tail = b.copy(x);
    let body = b.block(i32, vec![let_x, t::Stmt::Expr(assign)], Some(tail));
    b.func("app::again", vec![], i32, body)
}

/// `let x = 1; x = 2;` is `clear x; x := 2` (`elab.overwrite`, RFC 0032).
#[test]
fn overwriting_a_plain_local_clears_it_first() {
    let p = checks(&[overwrite_fn(|b, _| b.int(2))]);
    let text = serde_json::to_string(&*body_of(&p, "app::again")).unwrap();
    assert!(text.contains("\"clear\""), "{text}");
}

/// `x = x;` reads the old value before it ends: the read goes to a
/// temporary first.
#[test]
fn an_overwrite_reading_its_own_place_reads_first() {
    checks(&[overwrite_fn(|b, x| b.copy(x))]);
}

/// The same declarations elaborate to the same Core, one by one or all
/// together.
#[test]
fn elaboration_depends_only_on_the_declaration_and_the_env() {
    let mut decls = point_and_shape();
    decls.push(id_fn());
    let env = env(&decls);
    let alone: Vec<_> = decls.iter().map(|d| elab_one(&env, d).unwrap()).collect();
    let again: Vec<_> = decls
        .iter()
        .rev()
        .map(|d| elab_one(&env, d).unwrap())
        .collect();
    assert!(alone.iter().eq(again.iter().rev()));
}

/// A core error's path leads back to the source form it comes from.
#[test]
fn a_core_error_maps_back_to_its_source_node() {
    let mut b = B::default();
    let (i32, unit, bool) = (b.i32(), b.unit(), b.bool());
    let cond = b.local("c", bool);
    let x = b.local("x", i32);
    let one = b.int(1);
    let let_x = b.let_(x, Some(one));
    // A call of a function the program does not declare.
    let call = b.call("app::missing", unit, vec![]);
    let at = call.node;
    let then = b.block(unit, vec![t::Stmt::Expr(call)], None);
    let c0 = b.copy(cond);
    let iff = b.if_(unit, c0, then, None);
    let tail = b.copy(x);
    let body = b.block(i32, vec![let_x, t::Stmt::Expr(iff)], Some(tail));
    let f = b.func("app::again", vec![(cond, t::Mode::Val)], i32, body);
    let decls = [f];
    let p = elaborated(&decls);
    let e = fill_check(&p).expect_err("rejected");
    assert_eq!(e.rule, Rule::CheckCall);
    assert!(e.path.len() > 1, "inside an arm: {:?}", e.path);
    let Elaborated::Fn(f) = elab_one(&env(&decls), &decls[0]).unwrap() else {
        panic!("a function")
    };
    assert_eq!(f.origins.node_at(&e.path), Some(at));
    let (_, all) = elab_with_origins(&env(&decls), &decls).unwrap();
    let o = all
        .iter()
        .find(|o| o.name == e.decl)
        .expect("the function's origins");
    assert_eq!(o.origins.node_at(&e.path), Some(at));
}

impl B {
    fn pat(&mut self, ty: TyId, kind: t::PatKind) -> t::Pat {
        t::Pat {
            node: self.node(),
            ty,
            kind,
        }
    }

    fn bind(&mut self, x: LocalId) -> t::Pat {
        let ty = self.locals[x.0 as usize].ty;
        self.pat(
            ty,
            t::PatKind::Bind {
                local: x,
                mode: t::BindMode::ByValue,
                sub: None,
            },
        )
    }

    fn arm(&mut self, pat: t::Pat, guard: Option<Expr>, body: Expr) -> t::Arm {
        t::Arm {
            pat,
            guard,
            body,
            name: None,
        }
    }

    fn match_(&mut self, ty: TyId, scrutinee: Expr, arms: Vec<t::Arm>) -> Expr {
        self.e(
            ty,
            K::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
        )
    }
}

/// `fn get(s: Shape) -> i32 { match s { Shape::Dot(n) => n, Shape::Empty => 0 } }`,
/// the scrutinee moved: a `case` by value binds the payload.
#[test]
fn a_match_by_value_moves_the_scrutinee_where_it_binds() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let (i32, shape) = (b.i32(), b.adt("app::Shape"));
    let s = b.local("s", shape);
    let n = b.local("n", i32);
    let scrut = b.mov(s);
    let pn = b.bind(n);
    let dot = b.pat(
        shape,
        t::PatKind::Variant {
            variant: "Dot".into(),
            fields: vec![pn],
        },
    );
    let rn = b.copy(n);
    let a1 = b.arm(dot, None, rn);
    let empty = b.pat(
        shape,
        t::PatKind::Variant {
            variant: "Empty".into(),
            fields: vec![],
        },
    );
    let zero = b.int(0);
    let a2 = b.arm(empty, None, zero);
    let m = b.match_(i32, scrut, vec![a1, a2]);
    let body = b.block(i32, vec![], Some(m));
    decls.push(b.func("app::get", vec![(s, t::Mode::Val)], i32, body));
    let p = elaborated(&decls);
    let mut st = &*body_of(&p, "app::get");
    while let c::Stmt::Var { rest, .. } = st {
        st = rest;
    }
    let c::Stmt::Join { rest, .. } = st else {
        panic!("the end of the match: {st:?}")
    };
    let c::Stmt::Case { arms, .. } = &**rest else {
        panic!("a case by value: {rest:?}")
    };
    assert_eq!(
        arms[0].1.0.as_ref().map(Vec::len),
        Some(1),
        "Dot binds its payload"
    );
    assert!(arms[1].1.0.is_none(), "Empty binds nothing");
    // `s` is moved in the `Dot` arm only; its enum is plain, so the join
    // after the match takes it as unavailable (`values.open.join`).
    fill_check(&p.after(c::prelude())).expect("a plain scrutinee merges at the join");
}

/// The same match on a place: `case` on the place, the payload copied.
#[test]
fn a_match_in_place_copies_from_the_payload() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let (i32, shape) = (b.i32(), b.adt("app::Shape"));
    let s = b.local("s", shape);
    let n = b.local("n", i32);
    let scrut = b.place(s);
    let pn = b.bind(n);
    let dot = b.pat(
        shape,
        t::PatKind::Variant {
            variant: "Dot".into(),
            fields: vec![pn],
        },
    );
    let rn = b.copy(n);
    let a1 = b.arm(dot, None, rn);
    let wild = b.pat(shape, t::PatKind::Wild);
    let zero = b.int(0);
    let a2 = b.arm(wild, None, zero);
    let m = b.match_(i32, scrut, vec![a1, a2]);
    let body = b.block(i32, vec![], Some(m));
    decls.push(b.func("app::peek", vec![(s, t::Mode::Shr)], i32, body));
    let p = checks(&decls);
    let text = serde_json::to_string(&*body_of(&p, "app::peek")).unwrap();
    assert!(text.contains("casePlace"), "{text}");
}

/// `match c { true if g => 1, _ => if g { 2 } else { 3 } }`: the wildcard
/// arm is reached when `c` is false and when the guard fails, so it is a
/// join point.
#[test]
fn an_arm_reached_twice_is_a_join_point() {
    // the match's end, the arm's join point and the `if`'s end
    assert_eq!(arm_reached_twice(false).matches("\"join\"").count(), 3);
}

/// `match c { true if g => 1, _ => 2 }`: an arm reached twice whose code is
/// a literal is copied at each path instead, so each copy keeps that
/// path's facts.
#[test]
fn an_arm_of_a_literal_reached_twice_is_copied() {
    assert_eq!(arm_reached_twice(true).matches("\"join\"").count(), 1);
}

/// The body of `pick` with the wildcard arm's code a literal (`plain`)
/// or an `if`, as JSON.
fn arm_reached_twice(plain: bool) -> String {
    let mut b = B::default();
    let (i32, bool) = (b.i32(), b.bool());
    let c0 = b.local("c", bool);
    let g = b.local("g", bool);
    let scrut = b.place(c0);
    let t_ = b.pat(bool, t::PatKind::Lit(t::Lit::Bool(true)));
    let guard = b.copy(g);
    let one = b.int(1);
    let a1 = b.arm(t_, Some(guard), one);
    let wild = b.pat(bool, t::PatKind::Wild);
    let two = b.int(2);
    let code = if plain {
        two
    } else {
        let cond = b.copy(g);
        let three = b.int(3);
        let then = b.block(i32, vec![], Some(two));
        b.if_(i32, cond, then, Some(three))
    };
    let a2 = b.arm(wild, None, code);
    let m = b.match_(i32, scrut, vec![a1, a2]);
    let body = b.block(i32, vec![], Some(m));
    let f = b.func(
        "app::pick",
        vec![(c0, t::Mode::Val), (g, t::Mode::Val)],
        i32,
        body,
    );
    let p = checks(&[f]);
    serde_json::to_string(&*body_of(&p, "app::pick")).unwrap()
}

/// `match s { Shape::Dot(_) | Shape::Empty => 1 }`
#[test]
fn an_or_pattern_covers_its_alternatives() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let (i32, shape) = (b.i32(), b.adt("app::Shape"));
    let s = b.local("s", shape);
    let scrut = b.place(s);
    let w = b.pat(i32, t::PatKind::Wild);
    let dot = b.pat(
        shape,
        t::PatKind::Variant {
            variant: "Dot".into(),
            fields: vec![w],
        },
    );
    let empty = b.pat(
        shape,
        t::PatKind::Variant {
            variant: "Empty".into(),
            fields: vec![],
        },
    );
    let or = b.pat(shape, t::PatKind::Or(vec![dot, empty]));
    let one = b.int(1);
    let a1 = b.arm(or, None, one);
    let m = b.match_(i32, scrut, vec![a1]);
    let body = b.block(i32, vec![], Some(m));
    decls.push(b.func("app::any", vec![(s, t::Mode::Shr)], i32, body));
    checks(&decls);
}

/// `match p { Point { x, y: _ } => x }` on a place: fields are places.
#[test]
fn a_struct_pattern_reads_fields_in_place() {
    let mut decls = point_and_shape();
    let mut b = B::default();
    let (i32, point) = (b.i32(), b.adt("app::Point"));
    let p0 = b.local("p", point);
    let x = b.local("x", i32);
    let scrut = b.place(p0);
    let px = b.bind(x);
    let wy = b.pat(i32, t::PatKind::Wild);
    let sp = b.pat(
        point,
        t::PatKind::Struct {
            fields: vec![("x".into(), px), ("y".into(), wy)],
            rest: false,
        },
    );
    let rx = b.copy(x);
    let a1 = b.arm(sp, None, rx);
    let m = b.match_(i32, scrut, vec![a1]);
    let body = b.block(i32, vec![], Some(m));
    decls.push(b.func("app::px", vec![(p0, t::Mode::Shr)], i32, body));
    checks(&decls);
}

/// `fn ignore<T>(x: T, y: (T, i32)) {}`: each value of a type parameter is
/// ended by the drop its class provides; the tuple is opened and its part
/// dropped (`elab.table`, `core.ctx.drop`).
#[test]
fn values_of_a_type_parameter_are_dropped_at_the_return() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let i32 = b.i32();
    let pair = b.ty(t::Ty::Tuple(vec![tp, i32]));
    let unit = b.unit();
    let x = b.local("x", tp);
    let y = b.local("y", pair);
    let body = b.block(unit, vec![], None);
    let mut d = b.func(
        "app::ignore",
        vec![(x, t::Mode::Val), (y, t::Mode::Val)],
        unit,
        body,
    );
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params = vec![t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    }];
    let p = checks(&[d]);
    let text = serde_json::to_string(&*body_of(&p, "app::ignore")).unwrap();
    assert_eq!(text.matches(DROP).count(), 2, "{text}");
    assert!(text.contains("unpack"), "{text}");
}

/// `enum Opt<T> { None, Some(T) }`.
fn generic_opt() -> t::TypedDecl {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let opt = b.path("app::Opt");
    t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: opt,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Enum(t::EnumDecl {
            byte_writers: vec![],
            byte_fields: vec![],
            fixed_layout: false,
            in_register: false,
            in_memory: false,
            tag: None,
            tag_values: vec![],
            type_params: vec![t::TyParam {
                name: "T".into(),
                closed: false,
                r#const: false,
                bounds: vec![],
                default: None,
                maybe_linear: false,
                maybe_local: false,
                copy: false,
                logical: false,
                maybe_foreign: false,
            }],
            variants: vec![
                ("None".into(), vec![]),
                (
                    "Some".into(),
                    vec![t::FieldDecl {
                        name: "0".into(),
                        ty: tp,
                        public: true,
                    }],
                ),
            ],
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            union: false,
            phantom: false,
        }),
    }
}

/// `enum Opt<T> { None, Some(T) }` and `fn ignore<T>(o: Opt<T>) {}`: the
/// enum is not plain, so `o` is dropped at the return by a `case` whose
/// `Some` arm drops the payload.
#[test]
fn a_value_of_a_generic_enum_is_dropped_by_cases() {
    let e = generic_opt();
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let path = b.path("app::Opt");
    let opt_t = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let unit = b.unit();
    let o = b.local("o", opt_t);
    let body = b.block(unit, vec![], None);
    let mut d = b.func("app::ignore", vec![(o, t::Mode::Val)], unit, body);
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params = vec![t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    }];
    let p = checks(&[e, d]);
    let text = show(&body_of(&p, "app::ignore"));
    assert!(text.contains("case move o as"), "{text}");
    assert!(text.contains("None() =>"), "{text}");
    assert_eq!(text.matches(DROP).count(), 1, "{text}");
}

/// `struct Slot<T> { id: u32, item: Opt<T> }` and
/// `fn id<T>(s: Slot<T>) -> u32 { s.id }`: `s` is opened, its `id` read,
/// and its `item` moved to a local, which a `case` drops.
#[test]
fn a_field_of_a_generic_enum_type_is_dropped_with_its_struct() {
    let e = generic_opt();
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let u32_ = b.ty(t::Ty::Int(t::IntTy::U32));
    let path = b.path("app::Opt");
    let opt_t = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let slot = b.path("app::Slot");
    let param = t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    };
    let st = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: slot,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Struct(t::StructDecl {
            fixed_layout: false,
            coerce_field: None,
            address: false,
            register: None,
            foreign_object: false,
            cell: None,
            ambient: false,
            merged: false,
            c_abi: false,
            type_params: vec![param.clone()],
            indices: vec![],
            fields: vec![
                t::FieldDecl {
                    name: "id".into(),
                    ty: u32_,
                    public: true,
                },
                t::FieldDecl {
                    name: "item".into(),
                    ty: opt_t,
                    public: true,
                },
            ],
            at_integers: vec![],
            tuple: false,
            locals: vec![],
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            phantom: false,
            sealed: None,
            align: None,
        }),
    };
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let u32_ = b.ty(t::Ty::Int(t::IntTy::U32));
    let path = b.path("app::Slot");
    let slot_t = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let s_ = b.local("s", slot_t);
    let read = b.field_copy(s_, "id", u32_);
    let body = b.block(u32_, vec![], Some(read));
    let mut d = b.func("app::id", vec![(s_, t::Mode::Val)], u32_, body);
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params = vec![param];
    let p = checks(&[e, st, d]);
    let text = show(&body_of(&p, "app::id"));
    assert!(text.contains(":= move s.item;"), "{text}");
    assert!(text.contains("None() =>"), "{text}");
    assert_eq!(text.matches(DROP).count(), 1, "{text}");
}

/// The same parameter returned is moved, not dropped.
#[test]
fn a_value_of_a_type_parameter_returned_is_not_dropped() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let x = b.local("x", tp);
    let tail = b.mov(x);
    let body = b.block(tp, vec![], Some(tail));
    let mut d = b.func("app::id", vec![(x, t::Mode::Val)], tp, body);
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params = vec![t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    }];
    let p = checks(&[d]);
    let text = serde_json::to_string(&*body_of(&p, "app::id")).unwrap();
    assert!(!text.contains(DROP), "{text}");
}

fn generic(mut d: t::TypedDecl) -> t::TypedDecl {
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params = vec![t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    }];
    d
}

/// `fn second<T>(t: (T, T)) -> T { t.1 }`: `t` is opened, its second
/// field moved out, and its first dropped at the return
/// (`values.open.move`, `values.open.owned`).
#[test]
fn moving_a_field_out_drops_the_others_at_the_return() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let pair = b.ty(t::Ty::Tuple(vec![tp, tp]));
    let x = b.local("t", pair);
    let tail = b.field_move(x, &["1"], &[tp]);
    let body = b.block(tp, vec![], Some(tail));
    let d = generic(b.func("app::second", vec![(x, t::Mode::Val)], tp, body));
    let p = checks(&[d]);
    let text = show(&body_of(&p, "app::second"));
    assert_eq!(text.matches("unpack t;").count(), 1, "{text}");
    assert!(text.contains("move t.0"), "{text}");
    assert!(text.contains("move t.1"), "{text}");
    assert_eq!(text.matches(DROP).count(), 1, "{text}");
}

/// `fn inner<T>(t: ((T, T), T)) -> T { t.0.1 }`: both levels are opened,
/// and the two fields left are dropped.
#[test]
fn moving_a_nested_field_out_opens_each_level() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let pair = b.ty(t::Ty::Tuple(vec![tp, tp]));
    let outer = b.ty(t::Ty::Tuple(vec![pair, tp]));
    let x = b.local("t", outer);
    let tail = b.field_move(x, &["0", "1"], &[pair, tp]);
    let body = b.block(tp, vec![], Some(tail));
    let d = generic(b.func("app::inner", vec![(x, t::Mode::Val)], tp, body));
    let p = checks(&[d]);
    let text = show(&body_of(&p, "app::inner"));
    assert!(text.contains("unpack t;"), "{text}");
    assert!(text.contains("unpack t.0;"), "{text}");
    assert_eq!(text.matches(DROP).count(), 2, "{text}");
}

/// `fn both<T>(t: (T, T)) -> (T, T) { let a = t.0; let b = t.1; (b, a) }`:
/// once every field is moved out, nothing is left to drop.
#[test]
fn a_place_with_every_field_moved_out_drops_nothing() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let pair = b.ty(t::Ty::Tuple(vec![tp, tp]));
    let x = b.local("t", pair);
    let l = b.local("a", tp);
    let r = b.local("b", tp);
    let m0 = b.field_move(x, &["0"], &[tp]);
    let m1 = b.field_move(x, &["1"], &[tp]);
    let let_a = b.let_(l, Some(m0));
    let let_b = b.let_(r, Some(m1));
    let ma = b.mov(l);
    let mb = b.mov(r);
    let tail = b.e(pair, K::Tuple(vec![mb, ma]));
    let body = b.block(pair, vec![let_a, let_b], Some(tail));
    let d = generic(b.func("app::both", vec![(x, t::Mode::Val)], pair, body));
    let p = checks(&[d]);
    let text = show(&body_of(&p, "app::both"));
    assert_eq!(text.matches("unpack t;").count(), 1, "{text}");
    assert!(!text.contains(DROP), "{text}");
}

/// `fn pick<T>(c: bool, t: (T, T)) -> T { if c { t.0 } else { t.1 } }`:
/// each branch moves one field and leaves the other for the join.
fn pick_tuple_field() -> t::TypedDecl {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let bool_ = b.bool();
    let pair = b.ty(t::Ty::Tuple(vec![tp, tp]));
    let c_ = b.local("c", bool_);
    let x = b.local("t", pair);
    let m0 = b.field_move(x, &["0"], &[tp]);
    let m1 = b.field_move(x, &["1"], &[tp]);
    let then = b.block(tp, vec![], Some(m0));
    let els = b.block_e(tp, vec![], Some(m1));
    let cond = b.copy(c_);
    let iff = b.if_(tp, cond, then, Some(els));
    let body = b.block(tp, vec![], Some(iff));
    generic(b.func(
        "app::pick",
        vec![(c_, t::Mode::Val), (x, t::Mode::Val)],
        tp,
        body,
    ))
}

/// Each branch drops its remaining field before joining (values.open.join).
#[test]
fn different_tuple_fields_join_after_dropping_the_other_field() {
    let p = checks(&[pick_tuple_field()]);
    let text = show(&body_of(&p, "app::pick"));
    assert_eq!(text.matches(DROP).count(), 2, "{text}");
}

/// With T: ?Discard neither branch may drop its remaining field.
#[test]
fn different_tuple_fields_do_not_join_for_a_possibly_linear_type() {
    let mut d = pick_tuple_field();
    let t::DeclKind::Fn(f) = &mut d.kind else {
        unreachable!()
    };
    f.type_params[0].maybe_linear = true;
    let p = elaborated(&[d]).after(c::prelude());
    let e = fill_check(&p).expect_err("T may have no drop");
    assert_eq!(e.rule, Rule::CtxDrop, "{e}");
}

/// `struct Two<T> { first: T, second: T }` and
/// `fn second<T>(t: Two<T>) -> T { t.second }`.
#[test]
fn moving_a_struct_field_out_drops_the_others() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let two = b.path("app::Two");
    let param = t::TyParam {
        name: "T".into(),
        closed: false,
        r#const: false,
        bounds: vec![],
        default: None,
        maybe_linear: false,
        maybe_local: false,
        copy: false,
        logical: false,
        maybe_foreign: false,
    };
    let st = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: two,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Struct(t::StructDecl {
            fixed_layout: false,
            coerce_field: None,
            address: false,
            register: None,
            foreign_object: false,
            cell: None,
            ambient: false,
            merged: false,
            c_abi: false,
            type_params: vec![param],
            indices: vec![],
            fields: ["first", "second"]
                .map(|f| t::FieldDecl {
                    name: f.into(),
                    ty: tp,
                    public: true,
                })
                .to_vec(),
            at_integers: vec![],
            tuple: false,
            locals: vec![],
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            phantom: false,
            sealed: None,
            align: None,
        }),
    };
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let path = b.path("app::Two");
    let two_t = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let x = b.local("t", two_t);
    let tail = b.field_move(x, &["second"], &[tp]);
    let body = b.block(tp, vec![], Some(tail));
    let d = generic(b.func("app::second", vec![(x, t::Mode::Val)], tp, body));
    let p = checks(&[st, d]);
    let text = show(&body_of(&p, "app::second"));
    assert!(text.contains("move t.first"), "{text}");
    assert_eq!(text.matches(DROP).count(), 1, "{text}");
}

/// `enum Choice<T> { Take(T), Skip(T), Neither }`.
fn generic_choice() -> t::TypedDecl {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let path = b.path("app::Choice");
    let one = |b: &mut B| {
        let _ = b;
        vec![t::FieldDecl {
            name: "0".into(),
            ty: tp,
            public: true,
        }]
    };
    let variants = vec![
        ("Take".into(), one(&mut b)),
        ("Skip".into(), one(&mut b)),
        ("Neither".into(), vec![]),
    ];
    t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Enum(t::EnumDecl {
            byte_writers: vec![],
            byte_fields: vec![],
            fixed_layout: false,
            in_register: false,
            in_memory: false,
            tag: None,
            tag_values: vec![],
            type_params: vec![t::TyParam {
                name: "T".into(),
                closed: false,
                r#const: false,
                bounds: vec![],
                default: None,
                maybe_linear: false,
                maybe_local: false,
                copy: false,
                logical: false,
                maybe_foreign: false,
            }],
            variants,
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            union: false,
            phantom: false,
        }),
    }
}

/// `fn tag<T>(m: Choice<T>) -> i32 { match m { Choice::Take(x) => 1,
/// Choice::Skip(_) => 2, Choice::Neither => 3 } }`: one arm moves `m`, so
/// every arm does (`values.match.move`); `Take` drops `x` and `Skip` the
/// payload it does not bind, each as the arm ends.
#[test]
fn a_match_that_moves_in_one_arm_moves_in_every_arm() {
    let e = generic_choice();
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let u32_ = b.i32();
    let path = b.path("app::Choice");
    let choice = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let m = b.local("m", choice);
    let x = b.local("x", tp);
    let scrut = b.mov(m);
    let px = b.bind(x);
    let take = b.pat(
        choice,
        t::PatKind::Variant {
            variant: "Take".into(),
            fields: vec![px],
        },
    );
    let one = b.int(1);
    let a1 = b.arm(take, None, one);
    let wild = b.pat(tp, t::PatKind::Wild);
    let skip = b.pat(
        choice,
        t::PatKind::Variant {
            variant: "Skip".into(),
            fields: vec![wild],
        },
    );
    let two = b.int(2);
    let a2 = b.arm(skip, None, two);
    let neither = b.pat(
        choice,
        t::PatKind::Variant {
            variant: "Neither".into(),
            fields: vec![],
        },
    );
    let three = b.int(3);
    let a3 = b.arm(neither, None, three);
    let mt = b.match_(u32_, scrut, vec![a1, a2, a3]);
    let body = b.block(u32_, vec![], Some(mt));
    let f = generic(b.func("app::tag", vec![(m, t::Mode::Val)], u32_, body));
    let p = checks(&[e, f]);
    let text = show(&body_of(&p, "app::tag"));
    assert!(text.contains("Neither() =>"), "{text}");
    assert!(!text.contains("Skip =>"), "{text}");
    assert_eq!(text.matches(DROP).count(), 2, "{text}");
}

/// `fn or_else<T>(m: Opt<T>, d: T) -> T { match m { Opt::None => d,
/// Opt::Some(x) => x } }`: `m` is moved in every arm, and `d`, moved in
/// `None` only, is dropped as `Some` ends (owner decision 2026-12-09).
#[test]
fn a_local_moved_in_one_arm_is_dropped_at_the_end_of_the_others() {
    let e = generic_opt();
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let path = b.path("app::Opt");
    let opt_t = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let m = b.local("m", opt_t);
    let d = b.local("d", tp);
    let x = b.local("x", tp);
    let scrut = b.mov(m);
    let none = b.pat(
        opt_t,
        t::PatKind::Variant {
            variant: "None".into(),
            fields: vec![],
        },
    );
    let rd = b.mov(d);
    let a1 = b.arm(none, None, rd);
    let px = b.bind(x);
    let some = b.pat(
        opt_t,
        t::PatKind::Variant {
            variant: "Some".into(),
            fields: vec![px],
        },
    );
    let rx = b.mov(x);
    let a2 = b.arm(some, None, rx);
    let mt = b.match_(tp, scrut, vec![a1, a2]);
    let body = b.block(tp, vec![], Some(mt));
    let f = generic(b.func(
        "app::or_else",
        vec![(m, t::Mode::Val), (d, t::Mode::Val)],
        tp,
        body,
    ));
    let p = checks(&[e, f]);
    let text = show(&body_of(&p, "app::or_else"));
    assert!(text.contains("None() =>"), "{text}");
    assert!(text.contains(":= move d;"), "{text}");
    assert_eq!(text.matches(DROP).count(), 1, "{text}");
}

/// `fn keep<T>(c: bool, d: T, f: T) -> T { if c { d } else { f } }`: each
/// branch drops the parameter the other returns.
#[test]
fn a_local_moved_in_one_branch_of_an_if_is_dropped_in_the_other() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let bool_ = b.bool();
    let c_ = b.local("c", bool_);
    let d = b.local("d", tp);
    let f_ = b.local("f", tp);
    let md = b.mov(d);
    let mf = b.mov(f_);
    let then = b.block(tp, vec![], Some(md));
    let els = b.block_e(tp, vec![], Some(mf));
    let cond = b.copy(c_);
    let iff = b.if_(tp, cond, then, Some(els));
    let body = b.block(tp, vec![], Some(iff));
    let f = generic(b.func(
        "app::keep",
        vec![(c_, t::Mode::Val), (d, t::Mode::Val), (f_, t::Mode::Val)],
        tp,
        body,
    ));
    let p = checks(&[f]);
    let text = show(&body_of(&p, "app::keep"));
    assert_eq!(text.matches(DROP).count(), 2, "{text}");
}

/// `fn mask(w: u32, h: u32) -> bool { w & h < w | h }`: each operator on
/// primitives that cannot fail is a call of a primitive operation,
/// declared once.
#[test]
fn an_operator_on_primitives_is_a_primitive_operation() {
    let mut b = B::default();
    let u32_ = b.ty(t::Ty::Int(t::IntTy::U32));
    let bool_ = b.bool();
    let w = b.local("w", u32_);
    let h = b.local("h", u32_);
    let prim = |b: &mut B, ty, op, args| {
        b.e(
            ty,
            K::Prim {
                op,
                args,
                proof: None,
            },
        )
    };
    let (w1, h1, w2, h2) = (b.copy(w), b.copy(h), b.copy(w), b.copy(h));
    let mul = prim(&mut b, u32_, t::PrimOp::BitAnd, vec![w1, h1]);
    let add = prim(&mut b, u32_, t::PrimOp::BitOr, vec![w2, h2]);
    let lt = prim(&mut b, bool_, t::PrimOp::Lt, vec![mul, add]);
    let body = b.block(bool_, vec![], Some(lt));
    let f = b.func(
        "app::area",
        vec![(w, t::Mode::Val), (h, t::Mode::Val)],
        bool_,
        body,
    );
    let p = checks(&[f]);
    let names: Vec<&str> = p.fns.iter().map(|f| f.0.as_str()).collect();
    assert_eq!(
        names,
        [
            "$drop",
            "$and.u32.u32",
            "$lt.u32.u32",
            "$or.u32.u32",
            "app::area"
        ]
    );
    let text = show(&body_of(&p, "app::area"));
    assert!(text.contains("$and.u32.u32(copy w, copy h)"), "{text}");
}

/// `fn half(w: u32, d: u32) -> u32 needs h: @(d != 0) { w / d }`: `/` is
/// proved (RFC 0003), its proof a hole the checker fills with `h`, over the
/// operands at the operation.
#[test]
fn a_proved_operator_takes_its_proof_from_scope() {
    let mut b = B::default();
    let u32_ = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let w = b.local("w", u32_);
    let d = b.local("d", u32_);
    let md = b.model(d, nat);
    let zero = b.nat_lit(0);
    let ne = b.op(prop, t::LogicOp::Ne, vec![md, zero]);
    let h_ty = b.proof_of(ne);
    let h = b.local("h", h_ty);
    let (w1, d1) = (b.copy(w), b.copy(d));
    let div = b.e(
        u32_,
        K::Prim {
            op: t::PrimOp::Div,
            args: vec![w1, d1],
            proof: None,
        },
    );
    let body = b.block(u32_, vec![], Some(div));
    let mut f = b.func(
        "app::half",
        vec![(w, t::Mode::Val), (d, t::Mode::Val)],
        u32_,
        body,
    );
    fn_decl(&mut f).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[f]);
    let text = show(&body_of(&p, "app::half"));
    assert!(
        text.contains("$div.proved.u32.u32(copy w, copy d; h)"),
        "{text}"
    );
}

/// `trait Size { fn size(&self) -> i32; }`, `impl Size for Point { fn
/// size(&self) -> i32 { 0 } }` and `fn use_it(p: Point) -> i32 { p.size() }`:
/// the trait and the implementation reach Core, and the call is a member
/// call that Core resolves to the implementation.
#[test]
fn a_trait_and_its_implementation_reach_core() {
    let mut decls = vec![point_and_shape().remove(0)];
    // The trait.
    let mut b = B::default();
    let me = b.path("app::Size");
    let member = b.path("app::Size::size");
    decls.push(t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: me,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Trait(t::TraitDecl {
            logical: false,
            maybe_local: false,
            indices: vec![],
            locals: vec![],
            type_params: vec![],
            wheres: vec![],
            supertraits: vec![],
            assocs: vec![],
            members: vec![("size".into(), member)],
            assoc_decls: vec![],
        }),
    });
    // Its member's declaration, with no body.
    let mut b = B::default();
    let size_trait = b.path("app::Size");
    let me = b.path("app::Size::size");
    let self_ty = b.ty(t::Ty::Param("Self".into()));
    let i32 = b.i32();
    let s = b.local("self", self_ty);
    decls.push(t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: me,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Fn(t::FnDecl {
            pointers: vec![],
            forms: vec![],
            opaque: vec![],
            passed_on: vec![],
            wheres: vec![],
            type_params: vec![t::TyParam {
                name: "Self".into(),
                closed: false,
                r#const: false,
                bounds: vec![t::TraitRef {
                    indices: vec![],
                    r#trait: size_trait,
                    args: vec![],
                    bindings: vec![],
                }],
                default: None,
                maybe_linear: false,
                maybe_local: false,
                copy: false,
                logical: false,
                maybe_foreign: false,
            }],
            generic: vec![],
            params: vec![t::Param {
                local: s,
                mode: t::Mode::Shr,
                ty: self_ty,
            }],
            needs: vec![],
            ret: i32,
            ret_mode: t::Mode::Val,
            ret_places: Vec::new(),
            result: None,
            result_parts: Vec::new(),
            logical_results: Vec::new(),
            gives: vec![],
            decreases: None,
            decidable: None,
            attrs: t::FnAttrs::default(),
            locals: b.locals,
            unwritten: vec![],
            body: None,
        }),
    });
    // The implementation and its member's function.
    let mut b = B::default();
    let me = b.path("app::impl#1");
    let size_trait = b.path("app::Size");
    let point = b.adt("app::Point");
    let f = b.path("app::impl#1::size");
    decls.push(t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: me,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Impl(t::ImplDecl {
            byte_tail: None,
            indices: vec![],
            locals: vec![],
            type_params: vec![],
            wheres: vec![],
            where_impls: vec![],
            super_impls: vec![],
            super_types: vec![],
            argument_impls: vec![],
            assoc_impls: vec![],
            member_impls: vec![],
            r#trait: Some(t::TraitRef {
                indices: vec![],
                r#trait: size_trait,
                args: vec![],
                bindings: vec![],
            }),
            self_ty: point,
            assoc_tys: vec![],
            members: vec![("size".into(), f)],
            assoc_values: vec![],
        }),
    });
    let mut b = B::default();
    let i32 = b.i32();
    let point = b.adt("app::Point");
    let s = b.local("self", point);
    let zero = b.int(0);
    let body = b.block(i32, vec![], Some(zero));
    decls.push(b.func("app::impl#1::size", vec![(s, t::Mode::Shr)], i32, body));
    // The caller.
    let mut b = B::default();
    let i32 = b.i32();
    let point = b.adt("app::Point");
    let p = b.local("p", point);
    let place = b.place(p);
    let arg = b.e(
        point,
        K::Borrow {
            mode: t::Mode::Shr,
            place: Box::new(place),
        },
    );
    let me = b.path("app::impl#1");
    let mut call = b.call("app::Size::size", i32, vec![arg]);
    if let K::Call { callee, .. } = &mut call.kind {
        callee.types = vec![point];
        // the type checker's choice, which elaboration writes as evidence
        // (`elab.evidence`)
        callee.impls = vec![t::ImplRef::Impl {
            path: me,
            args: vec![],
            indices: vec![],
            impls: vec![],
        }];
    }
    let body = b.block(i32, vec![], Some(call));
    decls.push(b.func("app::use_it", vec![(p, t::Mode::Val)], i32, body));
    let prog = checks(&decls);
    let size = prog.traits.iter().filter(|t| t.name.starts_with("app::"));
    let size: Vec<_> = size.collect();
    assert_eq!(size.len(), 1);
    assert_eq!(size[0].members[0].0, "size");
    assert!(size[0].members[0].1.type_params.is_empty());
    assert_eq!(
        prog.impls[0].members,
        vec![("size".into(), "app::impl#1::size".into())]
    );
    assert!(!prog.fns.iter().any(|f| f.0 == "app::Size::size"));
}

// ---------------------------------------------------------------------------
// Logic in signatures

impl B {
    fn u32(&mut self) -> TyId {
        self.ty(t::Ty::Int(t::IntTy::U32))
    }

    fn nat(&mut self) -> TyId {
        self.ty(t::Ty::Nat)
    }

    fn prop(&mut self) -> TyId {
        self.ty(t::Ty::Prop)
    }

    fn logic(&mut self, ty: TyId, role: Role, kind: K) -> Expr {
        Expr {
            node: self.node(),
            ty,
            role,
            kind,
        }
    }

    /// `x` of a logical local.
    fn lvar(&mut self, x: LocalId) -> Expr {
        let ty = self.locals[x.0 as usize].ty;
        self.logic(ty, Role::Term, K::Local(x))
    }

    fn nat_lit(&mut self, n: u64) -> Expr {
        let ty = self.nat();
        self.logic(ty, Role::Term, K::Lit(t::Lit::Int(n.to_string())))
    }

    /// The model of a run-time local, at `ty` (`Nat` for an unsigned
    /// integer, `Int` for a signed one, `bool` for a `bool`).
    fn model(&mut self, x: LocalId, ty: TyId) -> Expr {
        let inner = Box::new(self.copy(x));
        self.logic(ty, Role::Term, K::Model(inner))
    }

    fn op(&mut self, ty: TyId, op: t::LogicOp, args: Vec<Expr>) -> Expr {
        let role = if self.tys[ty.0 as usize] == t::Ty::Prop {
            Role::Prop
        } else {
            Role::Term
        };
        self.logic(ty, role, K::LogicOp { op, args })
    }

    /// `@p`, the type of a proof of `p`.
    fn proof_of(&mut self, p: Expr) -> TyId {
        self.terms.push(p);
        let id = t::TermId(self.terms.len() as u32 - 1);
        self.ty(t::Ty::Proof(id))
    }
}

fn fn_decl(d: &mut t::TypedDecl) -> &mut t::FnDecl {
    match &mut d.kind {
        t::DeclKind::Fn(f) => f,
        _ => panic!("a function"),
    }
}

/// `fn below<n: Nat>(x: u32) -> u32 needs h: @(n <= x && x < 100) { x }`
fn below() -> t::TypedDecl {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let n = b.local("n", nat);
    let nv = b.lvar(n);
    let mx = b.model(x, nat);
    let le = b.op(prop, t::LogicOp::Le, vec![nv, mx]);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let both = b.op(prop, t::LogicOp::And, vec![le, lt]);
    let h_ty = b.proof_of(both);
    let h = b.local("h", h_ty);
    let tail = b.copy(x);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func("app::below", vec![(x, t::Mode::Val)], u32, body);
    let f = fn_decl(&mut d);
    f.generic = vec![(n, None)];
    f.needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    d
}

#[test]
fn a_needs_proposition_is_a_core_term_over_the_parameters() {
    use c::tree as k;
    let p = checks(&[below()]);
    let sig = &p.fns.iter().find(|f| f.0 == "app::below").unwrap().1;
    assert_eq!(sig.generic, vec![("n".to_string(), lt(k::c("Nat", &[])))]);
    let x = k::int_model(32, false, "x");
    let expected = k::and_prop(
        k::nat_le(c::TmTree::Var { x: "n".into() }, x.clone()),
        k::nat_lt(x, k::nat(100)),
    );
    assert_eq!(sig.needs.len(), 1);
    assert_eq!(sig.needs[0].name, "h");
    assert_eq!(sig.needs[0].ty, lt(expected));
}

/// `fn f(x: u32) -> u32 needs h: @(forall k: Nat. k < x ==> k < 100) { x }`
#[test]
fn a_quantifier_binds_by_position_across_an_implication() {
    use c::tree as k;
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let kk = b.local("k", nat);
    let kv = b.lvar(kk);
    let mx = b.model(x, nat);
    let lhs = b.op(prop, t::LogicOp::Lt, vec![kv, mx]);
    let kv = b.lvar(kk);
    let hundred = b.nat_lit(100);
    let rhs = b.op(prop, t::LogicOp::Lt, vec![kv, hundred]);
    let imp = b.op(prop, t::LogicOp::Implies, vec![lhs, rhs]);
    let all = b.logic(
        prop,
        Role::Prop,
        K::Quant {
            quantifier: t::Quantifier::Forall,
            binders: vec![kk],
            body: Box::new(imp),
        },
    );
    let h_ty = b.proof_of(all);
    let h = b.local("h", h_ty);
    let tail = b.copy(x);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func("app::f", vec![(x, t::Mode::Val)], u32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[d]);
    let sig = &p.fns.iter().find(|f| f.0 == "app::f").unwrap().1;
    let pi = |d: c::TmTree, b: c::TmTree| c::TmTree::Pi {
        domain: Arc::new(d),
        body: Arc::new(b),
    };
    // Under the implication's own binder, `k` is one further out.
    let expected = pi(
        k::c("Nat", &[]),
        pi(
            k::nat_lt(c::TmTree::Bound { i: 0 }, k::int_model(32, false, "x")),
            k::nat_lt(c::TmTree::Bound { i: 1 }, k::nat(100)),
        ),
    );
    assert_eq!(sig.needs[0].ty, lt(expected));
}

/// `fn g(a: u32, b: i32, c: bool) -> u32 needs h: @((a - a <= b) <==> c) { a }`:
/// `Nat - Nat` is an `Int`, a `Nat` meets an `Int` through `Int.ofNat`, and
/// a `bool` in a proposition is `c === true`.
#[test]
fn mixed_operands_meet_at_int_and_a_bool_is_compared_to_true() {
    use c::tree as k;
    let mut b = B::default();
    let u32 = b.u32();
    let i32 = b.i32();
    let boolean = b.bool();
    let nat = b.nat();
    let int = b.ty(t::Ty::IntLogic);
    let prop = b.prop();
    let a = b.local("a", u32);
    let bb = b.local("b", i32);
    let cc = b.local("c", boolean);
    let ma = b.model(a, nat);
    let ma2 = b.model(a, nat);
    let diff = b.op(int, t::LogicOp::Sub, vec![ma, ma2]);
    let mb = b.model(bb, int);
    let le = b.op(prop, t::LogicOp::Le, vec![diff, mb]);
    let mc = b.model(cc, boolean);
    let yes = b.logic(boolean, Role::Term, K::Lit(t::Lit::Bool(true)));
    let is = b.op(prop, t::LogicOp::StrictEq, vec![mc, yes]);
    let iff = b.op(prop, t::LogicOp::Iff, vec![le, is]);
    let h_ty = b.proof_of(iff);
    let h = b.local("h", h_ty);
    let tail = b.copy(a);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func(
        "app::g",
        vec![(a, t::Mode::Val), (bb, t::Mode::Val), (cc, t::Mode::Val)],
        u32,
        body,
    );
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[d]);
    let ma = k::int_model(32, false, "a");
    let le = k::nat_op(
        "Int.le",
        k::nat_op("Int.subNatNat", ma.clone(), ma),
        k::int_model(32, true, "b"),
    );
    let is = k::eq(
        k::c("Bool", &[]),
        c::TmTree::Var { x: "c".into() },
        k::c("Bool.true", &[]),
    );
    let pi = |d: c::TmTree, b: c::TmTree| c::TmTree::Pi {
        domain: Arc::new(d),
        body: Arc::new(b),
    };
    let expected = k::and_prop(pi(le.clone(), is.clone()), pi(is, le));
    let sig = &p.fns.iter().find(|f| f.0 == "app::g").unwrap().1;
    assert_eq!(sig.needs[0].ty, lt(expected));
}

/// `fn g(a: u32, b: i32) -> u32 needs h: @(a / a === a % a && b / b === b % b) { a }`:
/// `Nat` division is the kernel's `Nat.div` and `Nat.mod`, `Int` division
/// the prelude's truncating `Int.tdiv` and `Int.tmod` (`ops.int.div`).
#[test]
fn logic_division_is_the_kernels_on_nat_and_truncating_on_int() {
    use c::tree as k;
    let mut b = B::default();
    let u32 = b.u32();
    let i32 = b.i32();
    let nat = b.nat();
    let int = b.ty(t::Ty::IntLogic);
    let prop = b.prop();
    let a = b.local("a", u32);
    let bb = b.local("b", i32);
    let side = |b: &mut B, x, sort, div, rem| {
        let (m1, m2, m3, m4) = (
            b.model(x, sort),
            b.model(x, sort),
            b.model(x, sort),
            b.model(x, sort),
        );
        let q = b.op(sort, div, vec![m1, m2]);
        let r = b.op(sort, rem, vec![m3, m4]);
        b.op(prop, t::LogicOp::StrictEq, vec![q, r])
    };
    let left = side(&mut b, a, nat, t::LogicOp::Div, t::LogicOp::Rem);
    let right = side(&mut b, bb, int, t::LogicOp::Div, t::LogicOp::Rem);
    let both = b.op(prop, t::LogicOp::And, vec![left, right]);
    let h_ty = b.proof_of(both);
    let h = b.local("h", h_ty);
    let tail = b.copy(a);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func(
        "app::g",
        vec![(a, t::Mode::Val), (bb, t::Mode::Val)],
        u32,
        body,
    );
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[d]);
    let ma = k::int_model(32, false, "a");
    let mb = k::int_model(32, true, "b");
    let eq_of = |ty: &str, x: &c::TmTree, div: &str, rem: &str| {
        k::eq(
            k::c(ty, &[]),
            k::nat_op(div, x.clone(), x.clone()),
            k::nat_op(rem, x.clone(), x.clone()),
        )
    };
    let expected = k::and_prop(
        eq_of("Nat", &ma, "Nat.div", "Nat.mod"),
        eq_of("Int", &mb, "Int.tdiv", "Int.tmod"),
    );
    let sig = &p.fns.iter().find(|f| f.0 == "app::g").unwrap().1;
    assert_eq!(sig.needs[0].ty, lt(expected));
}

/// `fn pass<n: Nat>(x: u32) -> u32 { x }` called as `pass::<3>(y)`.
#[test]
fn a_generic_logical_argument_is_the_calls_index() {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let x = b.local("x", u32);
    let n = b.local("n", nat);
    let tail = b.copy(x);
    let body = b.block(u32, vec![], Some(tail));
    let mut pass = b.func("app::pass", vec![(x, t::Mode::Val)], u32, body);
    fn_decl(&mut pass).generic = vec![(n, None)];
    let mut b = B::default();
    let u32 = b.u32();
    let y = b.local("y", u32);
    let arg = b.copy(y);
    let three = b.nat_lit(3);
    let mut call = b.call("app::pass", u32, vec![arg]);
    if let K::Call { callee, .. } = &mut call.kind {
        callee.logical = vec![three];
    }
    let body = b.block(u32, vec![], Some(call));
    let use_it = b.func("app::use_it", vec![(y, t::Mode::Val)], u32, body);
    let p = checks(&[pass, use_it]);
    let c::Stmt::Var { rest, .. } = &*body_of(&p, "app::use_it") else {
        panic!("a temporary for the call")
    };
    let c::Stmt::Assign {
        r: c::RVal::Call { f, .. },
        ..
    } = &**rest
    else {
        panic!("the call")
    };
    assert_eq!(f.indices, vec![id(&c::tree::nat(3))]);
}

/// `fn outer(x: u32) -> u32 needs h: @(3 <= x && x < 100)
/// { let y = below::<3>(x) # h; stop(x) }`: Core accepts the caller's
/// proof for the callee's proposition at the call's arguments.
#[test]
fn a_written_proof_passes_to_the_callee() {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let three = b.nat_lit(3);
    let mx = b.model(x, nat);
    let le = b.op(prop, t::LogicOp::Le, vec![three, mx]);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let both = b.op(prop, t::LogicOp::And, vec![le, lt]);
    let h_ty = b.proof_of(both);
    let h = b.local("h", h_ty);
    let arg = b.copy(x);
    let three = b.nat_lit(3);
    let proof = b.logic(h_ty, Role::Proof, K::Local(h));
    let mut call = b.call("app::below", u32, vec![arg]);
    if let K::Call { callee, needs, .. } = &mut call.kind {
        callee.logical = vec![three];
        *needs = vec![t::Entry::Given(Box::new(proof))];
    }
    let tail = b.copy(x);
    let stop = b.call("app::stop", u32, vec![tail]);
    let y = b.local("y", u32);
    let first = b.let_(y, Some(call));
    let body = b.block(u32, vec![first], Some(stop));
    let mut d = b.func("app::outer", vec![(x, t::Mode::Val)], u32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    // `fn stop(x: u32) -> u32 { x }`
    let mut b = B::default();
    let u32 = b.u32();
    let x2 = b.local("x", u32);
    let tail = b.copy(x2);
    let body = b.block(u32, vec![], Some(tail));
    let stop = b.func("app::stop", vec![(x2, t::Mode::Val)], u32, body);
    let p = checks(&[below(), stop, d]);
    let largs = |s: &c::Stmt| -> Vec<Vec<c::LArg>> {
        let mut out = vec![];
        let mut s = s;
        loop {
            match s {
                c::Stmt::Assign { r, rest, .. } => {
                    if let c::RVal::Call { largs, .. } = r {
                        out.push(largs.clone());
                    }
                    s = rest;
                }
                c::Stmt::Var { rest, .. } => s = rest,
                _ => return out,
            }
        }
    };
    assert_eq!(
        largs(&body_of(&p, "app::outer")),
        vec![
            vec![c::LArg::Term {
                t: id(&c::TmTree::Var { x: "h".into() }),
            }],
            vec![],
        ]
    );
}

/// `trait Eqish: Model {}` and `impl Eqish for Point {}`: every
/// type has a model, so neither the supertrait nor the bound asks for an
/// implementation of `Model`.
#[test]
fn a_model_supertrait_or_bound_asks_nothing() {
    let mut decls = vec![point_and_shape().remove(0)];
    let mut b = B::default();
    let me = b.path("app::Eqish");
    let model = b.path(MODEL);
    decls.push(t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: me,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Trait(t::TraitDecl {
            logical: false,
            maybe_local: false,
            indices: vec![],
            locals: vec![],
            type_params: vec![],
            wheres: vec![],
            supertraits: vec![t::TraitRef {
                indices: vec![],
                r#trait: model,
                args: vec![],
                bindings: vec![],
            }],
            assocs: vec![],
            members: vec![],
            assoc_decls: vec![],
        }),
    });
    let mut b = B::default();
    let me = b.path("app::impl#2");
    let eqish = b.path("app::Eqish");
    let point = b.adt("app::Point");
    decls.push(t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path: me,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Impl(t::ImplDecl {
            byte_tail: None,
            indices: vec![],
            locals: vec![],
            type_params: vec![],
            wheres: vec![],
            where_impls: vec![],
            super_impls: vec![],
            super_types: vec![],
            argument_impls: vec![],
            assoc_impls: vec![],
            member_impls: vec![],
            r#trait: Some(t::TraitRef {
                indices: vec![],
                r#trait: eqish,
                args: vec![],
                bindings: vec![],
            }),
            self_ty: point,
            assoc_tys: vec![],
            members: vec![],
            assoc_values: vec![],
        }),
    });
    let p = checks(&decls);
    assert!(p.traits.iter().all(|t| t.supers.is_empty()));
    assert_eq!(p.impls.len(), 1);
}

/// `fn g(x: u32) -> u32 needs h: @(x < 100) { prove!(x < 100); <tail> }`
fn proving(b: &mut B, tail: impl FnOnce(&mut B, LocalId) -> Expr) -> t::TypedDecl {
    let mut b = std::mem::take(b);
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let h_ty = b.proof_of(lt.clone());
    let h = b.local("h", h_ty);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let goal = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let prove = b.logic(h_ty, Role::Proof, K::Prove(Box::new(goal)));
    let tail = tail(&mut b, x);
    let body = b.block(u32, vec![t::Stmt::Expr(prove)], Some(tail));
    let mut d = b.func("app::g", vec![(x, t::Mode::Val)], u32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    d
}

/// The proposition of `prove!` names `x` where it stands, and the hole is
/// the fact the function needs.
#[test]
fn a_prove_in_a_body_is_a_fact_found_in_scope() {
    let d = proving(&mut B::default(), |b, x| b.copy(x));
    let p = checks(&[d]);
    let c::Stmt::LetE { ty, value, .. } = &*body_of(&p, "app::g") else {
        panic!("a fact")
    };
    assert_eq!(value, &id(&c::TmTree::Var { x: "h".into() }));
    assert_eq!(
        ty,
        &lt(c::tree::nat_lt(
            c::tree::int_model(32, false, "x"),
            c::tree::nat(100)
        ))
    );
}

/// `below::<3>(x)` with its proof left to find, in a function that needs
/// the same proposition.
#[test]
fn a_hole_at_a_call_is_the_callers_fact() {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let three = b.nat_lit(3);
    let mx = b.model(x, nat);
    let le = b.op(prop, t::LogicOp::Le, vec![three, mx]);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let both = b.op(prop, t::LogicOp::And, vec![le, lt]);
    let h_ty = b.proof_of(both);
    let h = b.local("h", h_ty);
    let arg = b.copy(x);
    let three = b.nat_lit(3);
    let mut call = b.call("app::below", u32, vec![arg]);
    if let K::Call { callee, needs, .. } = &mut call.kind {
        callee.logical = vec![three];
        *needs = vec![t::Entry::Hole];
    }
    let body = b.block(u32, vec![], Some(call));
    let mut d = b.func("app::outer", vec![(x, t::Mode::Val)], u32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[below(), d]);
    let c::Stmt::Var { rest, .. } = &*body_of(&p, "app::outer") else {
        panic!("a temporary for the call")
    };
    let c::Stmt::Assign {
        r: c::RVal::Call { largs, .. },
        ..
    } = &**rest
    else {
        panic!("the call")
    };
    assert_eq!(
        largs,
        &vec![c::LArg::Term {
            t: id(&c::TmTree::Var { x: "h".into() }),
        }]
    );
}

/// With no fact for it, the hole is reported.
#[test]
fn a_hole_with_no_fact_is_reported() {
    let mut d = proving(&mut B::default(), |b, x| b.copy(x));
    fn_decl(&mut d).needs.clear();
    let decls = [d];
    let mut p = elaborated(&decls);
    let e = fill(&mut p).expect_err("no fact");
    assert_eq!(e.rule, c::error::Rule::ElabHole);
}

/// `fn keep(x: u32) -> (result: u32) needs h: @(x < 100)
/// gives r: @(result < 100) { x }`: the return's proof is a hole the
/// checker fills with `h`, at the value returned.
#[test]
fn a_gives_proof_at_return_is_found_in_scope() {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let result = b.local("result", u32);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let h_ty = b.proof_of(lt);
    let h = b.local("h", h_ty);
    let mr = b.model(result, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mr, hundred]);
    let r_ty = b.proof_of(lt);
    let r = b.local("r", r_ty);
    let tail = b.copy(x);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func("app::keep", vec![(x, t::Mode::Val)], u32, body);
    let f = fn_decl(&mut d);
    f.result = Some(result);
    f.needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    f.gives = vec![t::Give {
        local: r,
        ty: r_ty,
        at_release: false,
    }];
    let p = checks(&[d]);
    let c::Stmt::Ret { gives, .. } = &*body_of(&p, "app::keep") else {
        panic!("a return")
    };
    assert_eq!(
        gives,
        &vec![c::LArg::Term {
            t: id(&c::TmTree::Var { x: "h".into() }),
        }]
    );
}

/// `fn split(x: u32) -> (q: u32, o: bool) needs h: @(x < 100)
/// gives r: @(q < 100) { (x, true) }`: a named part of the result is that
/// component of the result's snapshot.
#[test]
fn a_named_part_of_the_result_is_its_component() {
    let mut b = B::default();
    let u32 = b.u32();
    let bool = b.bool();
    let pair = b.ty(t::Ty::Tuple(vec![u32, bool]));
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", u32);
    let q = b.local("q", u32);
    let o = b.local("o", bool);
    let mx = b.model(x, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mx, hundred]);
    let h_ty = b.proof_of(lt);
    let h = b.local("h", h_ty);
    let mq = b.model(q, nat);
    let hundred = b.nat_lit(100);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mq, hundred]);
    let r_ty = b.proof_of(lt);
    let r = b.local("r", r_ty);
    let first = b.copy(x);
    let yes = b.e(bool, K::Lit(t::Lit::Bool(true)));
    let tail = b.e(pair, K::Tuple(vec![first, yes]));
    let body = b.block(pair, vec![], Some(tail));
    let mut d = b.func("app::split", vec![(x, t::Mode::Val)], pair, body);
    let f = fn_decl(&mut d);
    f.result_parts = vec![q, o];
    f.needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    f.gives = vec![t::Give {
        local: r,
        ty: r_ty,
        at_release: false,
    }];
    let p = checks(&[d]);
    let sig = &p.fns.iter().find(|f| f.0 == "app::split").unwrap().1;
    let gives: Vec<_> = sig
        .gives
        .iter()
        .map(|(x, a)| match a {
            c::LogicalTy::Ty { r#type } => (x, Some(tree(*r#type))),
            _ => (x, None),
        })
        .collect();
    let text = format!("{gives:?}");
    assert!(text.contains("Field") && text.contains("\"0\""), "{text}");
}

/// `logic fn double(n: Nat) -> Nat { n + n }`, or with `lang` and no body,
/// the logic fn of a language item.
fn logic_fn(path: &str, lang: Option<&str>) -> t::TypedDecl {
    let mut b = B::default();
    let nat = b.nat();
    let n = b.local("n", nat);
    let (l, r) = (b.lvar(n), b.lvar(n));
    let sum = b.op(nat, t::LogicOp::Add, vec![l, r]);
    let body = b.block(nat, vec![], Some(sum));
    let mut d = b.func(path, vec![(n, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(mut f) = d.kind else {
        unreachable!()
    };
    if let Some(item) = lang {
        f.body = None;
        f.attrs.lang = Some(item.into());
    }
    d.kind = t::DeclKind::LogicFn(f);
    d
}

/// `logic fn double(n: Nat) -> Nat { if decide!(n === 0) { 8 } else { n + n } }`:
/// `decide!` lowers the proposition to its decider, `Nat.beq n 0`, which
/// `Bool.rec` takes (`logic.decide`, `logic.if`).
#[test]
fn a_logic_if_on_a_decided_proposition_tests_its_decider() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let prop = b.prop();
    let n = b.local("n", nat);
    let (l, zero) = (b.lvar(n), b.nat_lit(0));
    let prop_cond = b.op(prop, t::LogicOp::StrictEq, vec![l, zero]);
    let boolean = b.bool();
    let cond = b.logic(boolean, Role::Term, K::Decide(Box::new(prop_cond)));
    let eight = b.nat_lit(8);
    let then = b.block(nat, vec![], Some(eight));
    let (l, r) = (b.lvar(n), b.lvar(n));
    let sum = b.op(nat, t::LogicOp::Add, vec![l, r]);
    let iff = b.logic(
        nat,
        Role::Term,
        K::If {
            cond: Box::new(cond),
            then,
            els: Some(Box::new(sum)),
            name: None,
        },
    );
    let body = b.block(nat, vec![], Some(iff));
    let mut d = b.func("app::double", vec![(n, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(f) = d.kind else {
        unreachable!()
    };
    d.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[calls_in_contract("app::double"), d]);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::double")
        .expect("defined");
    // Each branch under the fact of what the decider returned.
    let x = |i| c::TmTree::Bound { i };
    let decided = |i| k::nat_op("Nat.beq", x(i), k::nat(0));
    let bool_ty = || k::c("Bool", &[]);
    let motive = c::TmTree::Lam {
        domain: Arc::new(bool_ty()),
        body: Arc::new(c::TmTree::Pi {
            domain: Arc::new(k::eq(bool_ty(), decided(1), x(0))),
            body: Arc::new(k::c("Nat", &[])),
        }),
    };
    let arm = |value, body| c::TmTree::Lam {
        domain: Arc::new(c::TmTree::IsBool {
            t: Arc::new(decided(0)),
            value,
        }),
        body: Arc::new(body),
    };
    let value = c::TmTree::Lam {
        domain: Arc::new(k::c("Nat", &[])),
        body: Arc::new(k::apps(
            k::c("Bool.rec", &[1]),
            [
                motive,
                arm(false, k::nat_op("Nat.add", x(1), x(1))),
                arm(true, k::nat(8)),
                decided(0),
                k::apps(k::c("Eq.refl", &[1]), [bool_ty(), decided(0)]),
            ],
        )),
    };
    assert_eq!(d.value, k::lower_closed(&value).unwrap());
}

/// `fn g(a: u32) -> u32 needs h: @(f(4) === 8) { a }`, calling the logic
/// fn `f` in its contract.
fn calls_in_contract(f: &str) -> t::TypedDecl {
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let a = b.local("a", u32);
    let four = b.nat_lit(4);
    let item = b.path(f);
    let call = b.logic(
        nat,
        Role::Term,
        K::Call {
            callee: t::Callee {
                outputs: vec![],
                item,
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: Vec::new(),
            },
            args: vec![four],
            needs: vec![],
        },
    );
    let eight = b.nat_lit(8);
    let is = b.op(prop, t::LogicOp::StrictEq, vec![call, eight]);
    let h_ty = b.proof_of(is);
    let h = b.local("h", h_ty);
    let tail = b.copy(a);
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func("app::g", vec![(a, t::Mode::Val)], u32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    d
}

/// A logic fn is a definition of the kernel, and a call of it in a
/// contract is its application (`logic.fn`).
#[test]
fn a_logic_fn_is_a_definition_and_a_call_its_application() {
    use c::tree as k;
    let decls = [
        calls_in_contract("app::double"),
        logic_fn("app::double", None),
    ];
    let p = checks(&decls);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::double")
        .expect("defined");
    assert_eq!(
        d.value,
        k::lower_closed(&c::TmTree::Lam {
            domain: Arc::new(k::c("Nat", &[])),
            body: Arc::new(k::nat_op(
                "Nat.add",
                c::TmTree::Bound { i: 0 },
                c::TmTree::Bound { i: 0 }
            )),
        })
        .unwrap()
    );
    let sig = &p.fns.iter().find(|f| f.0 == "app::g").unwrap().1;
    let want = k::eq(
        k::c("Nat", &[]),
        k::app(k::c("app::double", &[]), k::nat(4)),
        k::nat(8),
    );
    assert_eq!(sig.needs[0].ty, lt(want));
}

/// A logic fn with its body elided is the prelude's definition of the
/// language item it declares.
#[test]
fn an_elided_logic_fn_is_its_language_items_definition() {
    let decls = [
        calls_in_contract("foundation::logical::pow2"),
        logic_fn("foundation::logical::pow2", Some("pow2")),
    ];
    let p = checks(&decls);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "foundation::logical::pow2")
        .expect("defined");
    assert_eq!(
        d.value,
        c::tree::lower_closed(&c::tree::c("pow2", &[])).unwrap()
    );
    let unknown = [logic_fn("app::mystery", Some("mystery"))];
    let e = elab_program(&env(&unknown), &unknown).unwrap_err();
    assert!(e.to_string().contains("language item"), "{e}");
}

/// The type of a lemma names the prelude's definition too, though every
/// type is lowered before the definitions of its round. The search compares
/// terms as they are written, so it would not match the two names.
#[test]
fn a_lemmas_type_names_an_elided_logic_fns_language_item() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let prop = b.prop();
    let n = b.local("n", nat);
    let call = |b: &mut B| {
        let arg = b.lvar(n);
        let item = b.path("std::logical::pow2");
        b.logic(
            nat,
            Role::Term,
            K::Call {
                callee: t::Callee {
                    outputs: vec![],
                    item,
                    types: vec![],
                    logical: vec![],
                    impls: vec![],
                    agree: Vec::new(),
                },
                args: vec![arg],
                needs: vec![],
            },
        )
    };
    let (l, r) = (call(&mut b), call(&mut b));
    let same = b.op(prop, t::LogicOp::StrictEq, vec![l, r]);
    let ty = b.proof_of(same);
    let h = b.local("h", ty);
    let given = b.lvar(h);
    let body = b.block(ty, vec![], Some(given));
    let mut lemma = b.func(
        "app::lemma",
        vec![(n, t::Mode::Val), (h, t::Mode::Val)],
        ty,
        body,
    );
    let t::DeclKind::Fn(f) = lemma.kind else {
        unreachable!()
    };
    lemma.kind = t::DeclKind::LogicFn(f);
    let decls = [lemma, logic_fn("std::logical::pow2", Some("pow2"))];
    let env = env(&decls);
    let same = |n| {
        let call = k::app(k::c("pow2", &[]), k::bound(n));
        k::eq(k::c("Nat", &[]), call.clone(), call)
    };
    let pi = |domain, body| c::TmTree::Pi {
        domain: Arc::new(domain),
        body: Arc::new(body),
    };
    assert_eq!(
        env.logic_types.get("app::lemma").expect("lowered").concrete,
        pi(k::c("Nat", &[]), pi(same(0), same(1)))
    );
}

/// `fn get(a: [u32; 4], i: usize) -> u32 needs h: @(i < bound) { a[i] }`.
fn get_elem(bound: u64) -> t::TypedDecl {
    let mut b = B::default();
    let u32 = b.u32();
    let usize = b.ty(t::Ty::Int(t::IntTy::Usize));
    let arr = b.ty(t::Ty::Array {
        elem: u32,
        len: t::LenKey::Lit(4),
    });
    let nat = b.nat();
    let prop = b.prop();
    let a = b.local("a", arr);
    let i = b.local("i", usize);
    let mi = b.model(i, nat);
    let n = b.nat_lit(bound);
    let lt = b.op(prop, t::LogicOp::Lt, vec![mi, n]);
    let h_ty = b.proof_of(lt);
    let h = b.local("h", h_ty);
    let base = Box::new(b.place(a));
    let index = Box::new(b.copy(i));
    let elem = b.e(
        u32,
        K::Index {
            base,
            index,
            via: None,
            proof: None,
        },
    );
    let tail = b.e(
        u32,
        K::Use {
            mode: t::UseMode::Copy,
            place: Box::new(elem),
        },
    );
    let body = b.block(u32, vec![], Some(tail));
    let mut d = b.func(
        "app::get",
        vec![(a, t::Mode::Val), (i, t::Mode::Val)],
        u32,
        body,
    );
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    d
}

/// An element of an array is an element place, its bound filled from the
/// fact in scope (`core.check.element`).
#[test]
fn an_array_element_is_bounded_by_the_fact_in_scope() {
    checks(&[get_elem(4)]);
    let decls = [get_elem(5)];
    let mut p = elaborated(&decls);
    let e = fill(&mut p).unwrap_err();
    assert_eq!(e.rule, c::error::Rule::ElabHole, "{e}");
}

/// `fn cast(x: from) -> to needs h: @(x < bound) { x as to }`, with no
/// `needs` when `bound` is `None`.
fn cast_fn(from: t::IntTy, to: t::IntTy, bound: Option<u64>) -> t::TypedDecl {
    let mut b = B::default();
    let from = b.ty(t::Ty::Int(from));
    let to = b.ty(t::Ty::Int(to));
    let nat = b.nat();
    let prop = b.prop();
    let x = b.local("x", from);
    let need = bound.map(|n| {
        let mx = b.model(x, nat);
        let n = b.nat_lit(n);
        let lt = b.op(prop, t::LogicOp::Lt, vec![mx, n]);
        let h_ty = b.proof_of(lt);
        (b.local("h", h_ty), h_ty)
    });
    let value = Box::new(b.copy(x));
    let tail = b.e(to, K::Cast { value, proof: None });
    let body = b.block(to, vec![], Some(tail));
    let mut d = b.func("app::cast", vec![(x, t::Mode::Val)], to, body);
    if let Some((h, h_ty)) = need {
        fn_decl(&mut d).needs = vec![t::Need {
            local: h,
            mode: t::Mode::Val,
            ty: h_ty,
            after: None,
        }];
    }
    d
}

/// A widening `as` is exact; a narrowing one is proved, its proof found
/// in scope (`ops.int.convert`, RFC 0003).
#[test]
fn a_narrowing_cast_is_proved_and_a_widening_one_exact() {
    let p = checks(&[cast_fn(t::IntTy::U8, t::IntTy::U32, None)]);
    assert!(
        p.fns.iter().any(|f| f.0 == "$convert.u8.to.u32"),
        "{}",
        show_p(&p)
    );
    let p = checks(&[cast_fn(t::IntTy::U32, t::IntTy::U8, Some(256))]);
    assert!(
        p.fns.iter().any(|f| f.0 == "$convert.proved.u32.to.u8"),
        "{}",
        show_p(&p)
    );
    let decls = [cast_fn(t::IntTy::U32, t::IntTy::U8, None)];
    let mut p = elaborated(&decls).after(c::prelude());
    let e = fill(&mut p).unwrap_err();
    assert_eq!(e.rule, c::error::Rule::ElabHole, "{e}");
}

/// A form this stage does not cover is reported at its node: here an index
/// into text, whose bytes are reached through library functions.
#[test]
fn an_unsupported_form_is_reported_at_its_node() {
    let mut b = B::default();
    let u32 = b.u32();
    let usize = b.ty(t::Ty::Int(t::IntTy::Usize));
    let slice = b.ty(t::Ty::Str);
    let s = b.local("s", slice);
    let i = b.local("i", usize);
    let base = Box::new(b.place(s));
    let index = Box::new(b.copy(i));
    let elem = b.e(
        u32,
        K::Index {
            base,
            index,
            via: None,
            proof: None,
        },
    );
    let node = elem.node;
    let tail = b.e(
        u32,
        K::Use {
            mode: t::UseMode::Copy,
            place: Box::new(elem),
        },
    );
    let body = b.block(u32, vec![], Some(tail));
    let f = b.func(
        "app::at",
        vec![(s, t::Mode::Shr), (i, t::Mode::Val)],
        u32,
        body,
    );
    let decls = [f];
    let err = elab_program(&env(&decls), &decls).expect_err("unsupported");
    assert_eq!(err.node, node);
    assert_eq!(err.file, Some(decls[0].file));
    assert_eq!(
        err.to_string(),
        "the compiler does not support an index into this type yet"
    );
}

/// `#[derive(Logical)] struct Credits { n: Nat }`, or as `enum Opt<A> {
/// None, Some(A) }` when `generic`.
pub(super) fn logical_adt(generic: bool) -> t::TypedDecl {
    let mut b = B::default();
    let (path, kind) = if generic {
        let a = b.ty(t::Ty::Param("A".into()));
        let path = b.path("app::Opt");
        (
            path,
            t::DeclKind::Enum(t::EnumDecl {
                byte_writers: vec![],
                byte_fields: vec![],
                fixed_layout: false,
                in_register: false,
                in_memory: false,
                tag: None,
                tag_values: vec![],
                type_params: vec![t::TyParam {
                    name: "A".into(),
                    closed: false,
                    r#const: false,
                    bounds: vec![],
                    default: None,
                    maybe_linear: false,
                    maybe_local: false,
                    copy: false,
                    logical: false,
                    maybe_foreign: false,
                }],
                variants: vec![
                    ("None".into(), vec![]),
                    (
                        "Some".into(),
                        vec![t::FieldDecl {
                            name: "0".into(),
                            ty: a,
                            public: true,
                        }],
                    ),
                ],
                logical: true,
                copy: true,
                linear: false,
                drops: false,
                drop: None,
                derived_drop: false,
                union: false,
                phantom: false,
            }),
        )
    } else {
        let nat = b.nat();
        let path = b.path("app::Credits");
        (
            path,
            t::DeclKind::Struct(t::StructDecl {
                fixed_layout: false,
                coerce_field: None,
                address: false,
                register: None,
                foreign_object: false,
                cell: None,
                ambient: false,
                merged: false,
                c_abi: false,
                locals: vec![],
                type_params: vec![],
                indices: vec![],
                fields: vec![t::FieldDecl {
                    name: "n".into(),
                    ty: nat,
                    public: true,
                }],
                at_integers: vec![],
                tuple: false,
                logical: true,
                copy: true,
                linear: false,
                drops: false,
                drop: None,
                derived_drop: false,
                phantom: false,
                sealed: None,
                align: None,
            }),
        )
    };
    t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind,
    }
}

/// A logical struct and enum are inductive types of the kernel
/// (`core.decl.inductive`): parameters in `Type`, then the fields.
#[test]
fn logical_types_are_inductive_types() {
    use proverb_core::proof_kernel::{Ctor, Inductive, Term};
    let p = checks(&[logical_adt(false), logical_adt(true)]);
    let ty = |n: &str| Term::Constant {
        name: n.into(),
        levels: vec![],
    };
    let pi = |d: Term, b: Term| Term::Pi {
        domain: Box::new(d),
        body: Box::new(b),
    };
    let s1 = || Term::Sort { level: 1.into() };
    let u = proverb_core::proof_kernel::Level::param(0);
    let su = || Term::Sort { level: u.clone() };
    let opt_at = |i: u32| Term::App {
        r#fn: Box::new(Term::Constant {
            name: "app::Opt".into(),
            levels: vec![u.clone()],
        }),
        arg: Box::new(Term::Bound { index: i }),
    };
    assert_eq!(
        // after the prelude's own
        p.inductives.to_vec()[c::prelude().inductives.len()..],
        vec![
            Inductive {
                group: vec![],
                level_params: 0,
                name: "app::Credits".into(),
                params: 0,
                r#type: s1().into(),
                ctors: vec![Ctor {
                    name: "app::Credits.mk".into(),
                    r#type: pi(ty("Nat"), ty("app::Credits")).into(),
                }],
                after: None,
            },
            Inductive {
                group: vec![],
                level_params: 1,
                name: "app::Opt".into(),
                params: 1,
                r#type: pi(
                    su(),
                    Term::Sort {
                        level: proverb_core::proof_kernel::Level::Num(1).join(u.clone())
                    }
                )
                .into(),
                ctors: vec![
                    Ctor {
                        name: "app::Opt.None".into(),
                        r#type: pi(su(), opt_at(0)).into(),
                    },
                    Ctor {
                        name: "app::Opt.Some".into(),
                        r#type: pi(su(), pi(Term::Bound { index: 0 }, opt_at(1))).into(),
                    },
                ],
                after: None,
            },
        ]
    );
}

/// `logic fn get(c: Credits) -> Nat { c.n }` and its use in
/// `fn g(a: u32) -> u32 needs h: @(get(Credits { n: 4 }) === 8) { a }`:
/// a field is the recursor's projection, a struct expression the
/// constructor applied to its fields.
#[test]
fn a_logical_field_is_its_recursors_projection() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let credits = b.adt("app::Credits");
    let x = b.local("c", credits);
    let base = b.lvar(x);
    let field = b.logic(
        nat,
        Role::Term,
        K::Field {
            base: Box::new(base),
            field: "n".into(),
        },
    );
    let body = b.block(nat, vec![], Some(field));
    let mut get = b.func("app::get", vec![(x, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(f) = get.kind else {
        unreachable!()
    };
    get.kind = t::DeclKind::LogicFn(f);
    // The caller: `get(Credits { n: 4 }) === 8`.
    let mut b = B::default();
    let u32 = b.u32();
    let nat = b.nat();
    let prop = b.prop();
    let credits = b.adt("app::Credits");
    let a = b.local("a", u32);
    let four = b.nat_lit(4);
    let made = b.logic(
        credits,
        Role::Term,
        K::Struct {
            fields: vec![("n".into(), four)],
            base: None,
        },
    );
    let item = b.path("app::get");
    let call = b.logic(
        nat,
        Role::Term,
        K::Call {
            callee: t::Callee {
                outputs: vec![],
                item,
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: Vec::new(),
            },
            args: vec![made],
            needs: vec![],
        },
    );
    let eight = b.nat_lit(8);
    let is = b.op(prop, t::LogicOp::StrictEq, vec![call, eight]);
    let h_ty = b.proof_of(is);
    let h = b.local("h", h_ty);
    let tail = b.copy(a);
    let body = b.block(u32, vec![], Some(tail));
    let mut g = b.func("app::g", vec![(a, t::Mode::Val)], u32, body);
    fn_decl(&mut g).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[logical_adt(false), get, g]);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::get")
        .expect("defined");
    let credits = || k::c("app::Credits", &[]);
    let value = c::TmTree::Lam {
        domain: Arc::new(credits()),
        body: Arc::new(k::apps(
            k::c("app::Credits.rec", &[1]),
            [
                c::TmTree::Lam {
                    domain: Arc::new(credits()),
                    body: Arc::new(k::c("Nat", &[])),
                },
                c::TmTree::Lam {
                    domain: Arc::new(k::c("Nat", &[])),
                    body: Arc::new(c::TmTree::Bound { i: 0 }),
                },
                c::TmTree::Bound { i: 0 },
            ],
        )),
    };
    assert_eq!(d.value, k::lower_closed(&value).unwrap());
    let sig = &p.fns.iter().find(|f| f.0 == "app::g").unwrap().1;
    let made = k::app(k::c("app::Credits.mk", &[]), k::nat(4));
    let want = k::eq(
        k::c("Nat", &[]),
        k::app(k::c("app::get", &[]), made),
        k::nat(8),
    );
    assert_eq!(sig.needs[0].ty, lt(want));
}

/// `logic fn get(o: Opt<Nat>) -> Nat { match o { Opt::Some(x) => x,
/// other => 0 } }`: a `match` in logic is the recursor, one minor premise
/// per constructor in declaration order, each from the first arm that
/// covers it; a binding of the whole value is the constructor at the
/// fields.
#[test]
fn a_logic_match_is_the_recursor() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let opt_path = b.path("app::Opt");
    let opt = b.ty(t::Ty::Adt {
        path: opt_path,
        args: vec![nat],
        indices: vec![],
    });
    let o = b.local("o", opt);
    let x = b.local("x", nat);
    let other = b.local("other", opt);
    let xp = b.bind(x);
    let some = b.pat(
        opt,
        t::PatKind::Variant {
            variant: "Some".into(),
            fields: vec![xp],
        },
    );
    let xv = b.lvar(x);
    let arm1 = b.arm(some, None, xv);
    let op = b.bind(other);
    let zero = b.nat_lit(0);
    let arm2 = b.arm(op, None, zero);
    let scrutinee = b.lvar(o);
    let m = b.match_(nat, scrutinee, vec![arm1, arm2]);
    let body = b.block(nat, vec![], Some(m));
    let mut get = b.func("app::get", vec![(o, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(f) = get.kind else {
        unreachable!()
    };
    get.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[logical_adt(true), get]);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::get")
        .expect("defined");
    let nat = || k::c("Nat", &[]);
    let opt = || k::app(k::c("app::Opt", &[1]), nat());
    // None: `other` is `Opt.None Nat`, and the body is 0.
    let none = c::TmTree::LetE {
        ty: Arc::new(opt()),
        value: Arc::new(k::app(k::c("app::Opt.None", &[1]), nat())),
        body: Arc::new(k::nat(0)),
    };
    let some = c::TmTree::Lam {
        domain: Arc::new(nat()),
        body: Arc::new(c::TmTree::Bound { i: 0 }),
    };
    let value = c::TmTree::Lam {
        domain: Arc::new(opt()),
        body: Arc::new(k::apps(
            k::c("app::Opt.rec", &[1, 1]),
            [
                nat(),
                c::TmTree::Lam {
                    domain: Arc::new(opt()),
                    body: Arc::new(nat()),
                },
                none,
                some,
                c::TmTree::Bound { i: 0 },
            ],
        )),
    };
    assert_eq!(d.value, k::lower_closed(&value).unwrap());
}

/// `#[derive(Logical)] enum Nats { Nil, Cons(Nat, Nats) }` and
/// `logic fn head(l: Nats) -> Nat { match l { Nats::Cons(h, _) => h,
/// _ => 0 } }`: the minor premise of a recursive constructor takes an
/// induction hypothesis after its fields.
#[test]
fn a_logic_match_on_a_recursive_type_skips_the_hypothesis() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let nats = b.adt("app::Nats");
    let path = b.path("app::Nats");
    let field = |name: &str, ty| t::FieldDecl {
        name: name.into(),
        ty,
        public: true,
    };
    let decl = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Enum(t::EnumDecl {
            byte_writers: vec![],
            byte_fields: vec![],
            fixed_layout: false,
            in_register: false,
            in_memory: false,
            tag: None,
            tag_values: vec![],
            type_params: vec![],
            variants: vec![
                ("Nil".into(), vec![]),
                ("Cons".into(), vec![field("0", nat), field("1", nats)]),
            ],
            logical: true,
            copy: true,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            union: false,
            phantom: false,
        }),
    };
    let l = b.local("l", nats);
    let h = b.local("h", nat);
    let hp = b.bind(h);
    let wild = b.pat(nats, t::PatKind::Wild);
    let cons = b.pat(
        nats,
        t::PatKind::Variant {
            variant: "Cons".into(),
            fields: vec![hp, wild],
        },
    );
    let hv = b.lvar(h);
    let arm1 = b.arm(cons, None, hv);
    let rest = b.pat(nats, t::PatKind::Wild);
    let zero = b.nat_lit(0);
    let arm2 = b.arm(rest, None, zero);
    let scrutinee = b.lvar(l);
    let m = b.match_(nat, scrutinee, vec![arm1, arm2]);
    let body = b.block(nat, vec![], Some(m));
    let mut head = b.func("app::head", vec![(l, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(f) = head.kind else {
        unreachable!()
    };
    head.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[decl, head]);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::head")
        .expect("defined");
    let (nat, nats) = (|| k::c("Nat", &[]), || k::c("app::Nats", &[]));
    let lam = |d: c::TmTree, b: c::TmTree| c::TmTree::Lam {
        domain: Arc::new(d),
        body: Arc::new(b),
    };
    // Cons: fun (h: Nat) (t: Nats) (ih: Nat) => h
    let cons = lam(nat(), lam(nats(), lam(nat(), c::TmTree::Bound { i: 2 })));
    let value = lam(
        nats(),
        k::apps(
            k::c("app::Nats.rec", &[1]),
            [
                lam(nats(), nat()),
                k::nat(0),
                cons,
                c::TmTree::Bound { i: 0 },
            ],
        ),
    );
    assert_eq!(d.value, k::lower_closed(&value).unwrap());
}

/// `struct Account { bal: u32, credits: Credits }` with `Credits` logical,
/// and `fn open(a: u32) -> Account { Account { bal: a, credits: Credits {
/// n: 3 } } }`: the logical field is a term of the struct value.
#[test]
fn a_logical_field_of_a_runtime_struct_is_a_term() {
    use c::tree as k;
    let mut b = B::default();
    let u32 = b.u32();
    let credits = b.adt("app::Credits");
    let path = b.path("app::Account");
    let account_decl = t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path,
        paths: b.paths.clone(),
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys.clone(),
        terms: vec![],
        kind: t::DeclKind::Struct(t::StructDecl {
            fixed_layout: false,
            coerce_field: None,
            address: false,
            register: None,
            foreign_object: false,
            cell: None,
            ambient: false,
            merged: false,
            c_abi: false,
            locals: vec![],
            type_params: vec![],
            indices: vec![],
            fields: vec![
                t::FieldDecl {
                    name: "bal".into(),
                    ty: u32,
                    public: true,
                },
                t::FieldDecl {
                    name: "credits".into(),
                    ty: credits,
                    public: true,
                },
            ],
            at_integers: vec![],
            tuple: false,
            logical: false,
            copy: false,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            phantom: false,
            sealed: None,
            align: None,
        }),
    };
    let mut b = B::default();
    let u32 = b.u32();
    let credits = b.adt("app::Credits");
    let account = b.adt("app::Account");
    let a = b.local("a", u32);
    let three = b.nat_lit(3);
    let made = b.logic(
        credits,
        Role::Term,
        K::Struct {
            fields: vec![("n".into(), three)],
            base: None,
        },
    );
    let bal = b.copy(a);
    let value = b.e(
        account,
        K::Struct {
            fields: vec![("bal".into(), bal), ("credits".into(), made)],
            base: None,
        },
    );
    let body = b.block(account, vec![], Some(value));
    let open = b.func("app::open", vec![(a, t::Mode::Val)], account, body);
    let p = checks(&[logical_adt(false), account_decl, open]);
    let s = p.structs.iter().find(|s| s.name == "app::Account").unwrap();
    assert_eq!(s.fields[1].1, c::Ty::logical(lt(k::c("app::Credits", &[]))));
    let text = show(&body_of(&p, "app::open"));
    assert!(text.contains("app::Credits.mk"), "{text}");
}

/// `#[derive(Logical)] enum Nats { Nil, Cons(Nat, Nats) }`.
fn nats_decl() -> t::TypedDecl {
    let mut b = B::default();
    let nat = b.nat();
    let nats = b.adt("app::Nats");
    let path = b.path("app::Nats");
    let field = |name: &str, ty| t::FieldDecl {
        name: name.into(),
        ty,
        public: true,
    };
    t::TypedDecl {
        type_impls: Vec::new(),
        drops: Vec::new(),
        undropped: Vec::new(),
        lang: None,
        langs: vec![],
        opened_bodies: vec![],
        sized: vec![],
        strategies: vec![],
        path,
        paths: b.paths,
        file: 0,
        module: String::new(),
        node: NodeId(0),
        tys: b.tys,
        terms: vec![],
        kind: t::DeclKind::Enum(t::EnumDecl {
            byte_writers: vec![],
            byte_fields: vec![],
            fixed_layout: false,
            in_register: false,
            in_memory: false,
            tag: None,
            tag_values: vec![],
            type_params: vec![],
            variants: vec![
                ("Nil".into(), vec![]),
                ("Cons".into(), vec![field("0", nat), field("1", nats)]),
            ],
            logical: true,
            copy: true,
            linear: false,
            drops: false,
            drop: None,
            derived_drop: false,
            union: false,
            phantom: false,
        }),
    }
}

/// `logic fn len(l: Nats) -> Nat { match l { Nats::Cons(_, t) => len(t) + 1,
/// _ => 0 } }`: a structural recursive call is the recursor's induction
/// hypothesis for the field (`logic.fn.total.nested`).
#[test]
fn a_structural_recursive_call_is_the_induction_hypothesis() {
    use c::tree as k;
    let mut b = B::default();
    let nat = b.nat();
    let nats = b.adt("app::Nats");
    let l = b.local("l", nats);
    let tl = b.local("t", nats);
    let wild = b.pat(nat, t::PatKind::Wild);
    let tp = b.bind(tl);
    let cons = b.pat(
        nats,
        t::PatKind::Variant {
            variant: "Cons".into(),
            fields: vec![wild, tp],
        },
    );
    let item = b.path("app::len");
    let arg = b.lvar(tl);
    let call = b.logic(
        nat,
        Role::Term,
        K::Call {
            callee: t::Callee {
                outputs: vec![],
                item,
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: Vec::new(),
            },
            args: vec![arg],
            needs: vec![],
        },
    );
    let one = b.nat_lit(1);
    let plus = b.op(nat, t::LogicOp::Add, vec![call, one]);
    let arm1 = b.arm(cons, None, plus);
    let rest = b.pat(nats, t::PatKind::Wild);
    let zero = b.nat_lit(0);
    let arm2 = b.arm(rest, None, zero);
    let scrutinee = b.lvar(l);
    let m = b.match_(nat, scrutinee, vec![arm1, arm2]);
    let body = b.block(nat, vec![], Some(m));
    let mut len = b.func("app::len", vec![(l, t::Mode::Val)], nat, body);
    let t::DeclKind::Fn(f) = len.kind else {
        unreachable!()
    };
    len.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[nats_decl(), len]);
    let d = &p
        .definitions
        .iter()
        .find(|d| d.name == "app::len")
        .expect("defined");
    let (nat, nats) = (|| k::c("Nat", &[]), || k::c("app::Nats", &[]));
    let lam = |d: c::TmTree, b: c::TmTree| c::TmTree::Lam {
        domain: Arc::new(d),
        body: Arc::new(b),
    };
    // Cons: fun (h: Nat) (t: Nats) (ih: Nat) => ih + 1
    let cons = lam(
        nat(),
        lam(
            nats(),
            lam(
                nat(),
                k::nat_op("Nat.add", c::TmTree::Bound { i: 0 }, k::nat(1)),
            ),
        ),
    );
    let value = lam(
        nats(),
        k::apps(
            k::c("app::Nats.rec", &[1]),
            [
                lam(nats(), nat()),
                k::nat(0),
                cons,
                c::TmTree::Bound { i: 0 },
            ],
        ),
    );
    assert_eq!(d.value, k::lower_closed(&value).unwrap());
}

/// `fn k() -> i32 { prove!(<goal>); 0 }`, the goal built over literals.
fn proving_closed(goal: impl FnOnce(&mut B) -> Expr) -> t::TypedDecl {
    let mut b = B::default();
    let i32 = b.i32();
    let goal = goal(&mut b);
    let p_ty = b.proof_of(goal.clone());
    let prove = b.logic(p_ty, Role::Proof, K::Prove(Box::new(goal)));
    let zero = b.int(0);
    let body = b.block(i32, vec![t::Stmt::Expr(prove)], Some(zero));
    b.func("app::k", vec![], i32, body)
}

/// A closed condition with no fact for it is computed: its decider's
/// reflection lemma at `Eq.refl true` (`elab.hole`).
#[test]
fn a_closed_condition_is_proved_by_computation() {
    let d = proving_closed(|b| {
        let prop = b.prop();
        let (two, three) = (b.nat_lit(2), b.nat_lit(3));
        let lt = b.op(prop, t::LogicOp::Lt, vec![two, three]);
        let (four, four2) = (b.nat_lit(4), b.nat_lit(4));
        let eq = b.op(prop, t::LogicOp::Eq, vec![four, four2]);
        b.op(prop, t::LogicOp::And, vec![lt, eq])
    });
    let p = checks(&[d]);
    let c::Stmt::LetE { value, .. } = &*body_of(&p, "app::k") else {
        panic!("a fact")
    };
    let value = tree(*value);
    let c::TmTree::App { a, .. } = &value else {
        panic!("And.intro of two lemmas")
    };
    let mut f = &**a;
    while let c::TmTree::App { f: g, .. } = f {
        f = g;
    }
    assert_eq!(f, &c::tree::c("Nat.beq.sound", &[]));
}

/// A closed condition that is false is computed too, and the checker
/// rejects it.
#[test]
fn a_false_closed_condition_is_reported() {
    let d = proving_closed(|b| {
        let prop = b.prop();
        let (three, two) = (b.nat_lit(3), b.nat_lit(2));
        b.op(prop, t::LogicOp::Lt, vec![three, two])
    });
    let mut p = elaborated(&[d]).after(c::prelude());
    let e = fill(&mut p).expect_err("false");
    assert_eq!(e.rule, c::error::Rule::ElabHole);
}

/// `prove!(3 != 4)`: a negated comparison is refuted by its decider.
#[test]
fn a_closed_inequality_is_proved_by_computation() {
    let d = proving_closed(|b| {
        let prop = b.prop();
        let (three, four) = (b.nat_lit(3), b.nat_lit(4));
        b.op(prop, t::LogicOp::Ne, vec![three, four])
    });
    let p = checks(&[d]);
    let c::Stmt::LetE { value, .. } = &*body_of(&p, "app::k") else {
        panic!("a fact")
    };
    let value = tree(*value);
    let mut f = &value;
    while let c::TmTree::App { f: g, .. } = f {
        f = g;
    }
    assert_eq!(f, &c::tree::c("Nat.beq.refute", &[]));
}

/// `prove!(12 & 10 == 8 && (5 ^ 3) | 1 == 7)`: bit operations on `Nat` are
/// the kernel's, and compute. (Shifts are stated with the standard library's
/// `pow`; source-runs/shift-results.prvb runs them.)
#[test]
fn nat_bit_operations_compute() {
    use t::LogicOp as O;
    let d = proving_closed(|b| {
        let (prop, nat) = (b.prop(), b.nat());
        let eq = |b: &mut B, l: Expr, r: u64| {
            let r = b.nat_lit(r);
            b.op(prop, O::Eq, vec![l, r])
        };
        let (x, y) = (b.nat_lit(12), b.nat_lit(10));
        let and = b.op(nat, O::BitAnd, vec![x, y]);
        let first = eq(b, and, 8);
        let (x, y, z) = (b.nat_lit(5), b.nat_lit(3), b.nat_lit(1));
        let xor = b.op(nat, O::BitXor, vec![x, y]);
        let or = b.op(nat, O::BitOr, vec![xor, z]);
        let second = eq(b, or, 7);
        b.op(prop, O::And, vec![first, second])
    });
    checks(&[d]);
}

/// `fn g(b: i32) -> i32 needs h: @(!b === (b & b) | (b ^ b)) { b }`: on
/// `Int` the bit operations are the prelude's two's complement ones.
#[test]
fn int_bit_operations_are_the_preludes() {
    use c::tree as k;
    use t::LogicOp as O;
    let mut b = B::default();
    let (i32, prop) = (b.i32(), b.prop());
    let int = b.ty(t::Ty::IntLogic);
    let x = b.local("b", i32);
    let m: Vec<Expr> = (0..5).map(|_| b.model(x, int)).collect();
    let [m0, m1, m2, m3, m4] = <[Expr; 5]>::try_from(m).unwrap();
    let not = b.op(int, O::Complement, vec![m0]);
    let and = b.op(int, O::BitAnd, vec![m1, m2]);
    let xor = b.op(int, O::BitXor, vec![m3, m4]);
    let or = b.op(int, O::BitOr, vec![and, xor]);
    let goal = b.op(prop, O::StrictEq, vec![not, or]);
    let h_ty = b.proof_of(goal);
    let h = b.local("h", h_ty);
    let tail = b.copy(x);
    let body = b.block(i32, vec![], Some(tail));
    let mut d = b.func("app::g", vec![(x, t::Mode::Val)], i32, body);
    fn_decl(&mut d).needs = vec![t::Need {
        local: h,
        mode: t::Mode::Val,
        ty: h_ty,
        after: None,
    }];
    let p = checks(&[d]);
    let mb = k::int_model(32, true, "b");
    let rhs = k::nat_op(
        "Int.lor",
        k::nat_op("Int.land", mb.clone(), mb.clone()),
        k::nat_op("Int.xor", mb.clone(), mb.clone()),
    );
    let expected = k::eq(k::c("Int", &[]), k::app(k::c("Int.lnot", &[]), mb), rhs);
    let sig = &p.fns.iter().find(|f| f.0 == "app::g").unwrap().1;
    assert_eq!(sig.needs[0].ty, lt(expected));
}

/// `#[attr(Lang { item: "intrinsic.add.wrapping.u32" })] fn wrapping_add(a: u32, b: u32) -> u32;`
/// is the core's wrapping addition, with no body (`core.check.intrinsic`);
/// an item at another type, or a `gives`, is refused.
#[test]
fn a_language_item_binds_a_primitive() {
    let make = |item: &str| {
        let mut b = B::default();
        let u32 = b.u32();
        let (x, y) = (b.local("a", u32), b.local("b", u32));
        let tail = b.copy(x);
        let body = b.block(u32, vec![], Some(tail));
        let mut d = b.func(
            "std::wrapping_add",
            vec![(x, t::Mode::Val), (y, t::Mode::Val)],
            u32,
            body,
        );
        let t::DeclKind::Fn(f) = &mut d.kind else {
            unreachable!()
        };
        f.body = None;
        f.attrs.lang = Some(item.into());
        d
    };
    let p = checks(&[make("intrinsic.add.wrapping.u32")]);
    let sig = &p.fns.iter().find(|f| f.0 == "std::wrapping_add").unwrap().1;
    assert_eq!(
        sig.intrinsic,
        Some(c::Intrinsic::Arith {
            op: c::ArithOp::Add,
            mode: c::OpMode::Wrapping
        })
    );
    for item in [
        "intrinsic.add.wrapping.i32",
        "intrinsic.add.sideways.u32",
        "pow2",
    ] {
        let d = make(item);
        let ds = std::slice::from_ref(&d);
        assert!(elab_program(&env(ds), ds).is_err(), "{item}");
    }
}

/// Exercise both target widths without depending on installed sysroots.
#[test]
fn explicit_usize_bounds_are_checked_before_specialization() {
    let power = "foundation::logical::pow2";
    for width in [32, 64] {
        for symbolic in [true, false] {
            let mut b = B::default();
            let size = b.ty(t::Ty::Int(t::IntTy::Usize));
            let nat = b.nat();
            let prop = b.prop();
            let a = b.local("a", size);
            let x = b.model(a, nat);
            let sum = b.op(nat, t::LogicOp::Add, vec![x.clone(), x]);
            let bits = if symbolic {
                b.op(nat, t::LogicOp::PointerWidth, vec![])
            } else {
                b.nat_lit(u64::from(width))
            };
            let item = b.path(power);
            let limit = b.logic(
                nat,
                Role::Term,
                K::Call {
                    callee: t::Callee {
                        outputs: vec![],
                        item,
                        types: vec![],
                        logical: vec![],
                        impls: vec![],
                        agree: Vec::new(),
                    },
                    args: vec![bits],
                    needs: vec![],
                },
            );
            let bound = b.op(prop, t::LogicOp::Lt, vec![sum, limit]);
            let ty = b.proof_of(bound);
            let h = b.local("h", ty);
            let proof = b.logic(ty, Role::Proof, K::Local(h));
            let args = vec![b.copy(a), b.copy(a)];
            let tail = b.e(
                size,
                K::Prim {
                    op: t::PrimOp::Add,
                    args,
                    proof: Some(t::PrimProof::Term(Box::new(proof))),
                },
            );
            let body = b.block(size, vec![], Some(tail));
            let mut d = b.func("app::double", vec![(a, t::Mode::Val)], size, body);
            fn_decl(&mut d).needs = vec![t::Need {
                local: h,
                mode: t::Mode::Val,
                ty,
                after: None,
            }];
            let decls = [logic_fn(power, Some("pow2")), d];
            let env = st(|st| Env::of(st, width, &decls));
            let result = elab_program(&env, &decls);
            if symbolic {
                let mut program = result.unwrap().after(c::prelude());
                fill(&mut program).unwrap();
                check(&program).unwrap();
            } else {
                let err = result.expect_err("a target literal must not suffice");
                assert_eq!(err.diagnostic.unwrap().code, 312);
            }
        }
    }
}

#[test]
fn a_member_read_through_the_interface_is_its_projection_at_the_arguments() {
    use c::tree::{app, apps, bound, c, pi, var};
    let env = Env::empty(64);
    let carrier = app(c("List", &[1]), var("Self"));
    let interface = Interface {
        name: "Bag.interface".into(),
        params: vec!["Self".into(), "Item".into()],
        members: vec![
            ("empty".into(), carrier.clone()),
            ("add".into(), pi(var("Item"), carrier)),
            // its type names an earlier member and a parameter
            (
                "law".into(),
                pi(
                    var("Item"),
                    apps(var(&logic::field_var("add")), [bound(0), var("Self")]),
                ),
            ),
        ],
        wheres: vec![],
        supers: vec![],
        families: BTreeMap::new(),
        index_at: Default::default(),
        projections: Default::default(),
        assocs: vec![],
        defaults: BTreeMap::new(),
        laws: BTreeSet::from(["law".into()]),
    };
    // An argument may name another parameter, and a binder of the caller.
    for args in [[var("Item"), var("Self")], [bound(0), c("Nat", &[])]] {
        for at in 0..interface.members.len() {
            let witness = app(var("dict"), bound(1));
            let expected = logic::project_field(
                &env,
                (&interface.name, &interface.params),
                &interface.members,
                &[false, false, true],
                &args,
                at,
                witness.clone(),
            );
            let read = interface.projection(&env, &args, at, witness);
            assert_eq!(read, expected, "member {at}");
        }
    }
}

#[test]
fn equality_takes_the_level_of_its_carrier() {
    use c::tree::{app, c};
    let mut env = Env::empty(64);
    env.large_types.insert("Stake".into());
    for (name, levels, raised) in [
        ("Eq", vec![1], vec![2]),
        ("Eq.refl", vec![1], vec![2]),
        ("Eq.rec", vec![0, 1], vec![0, 2]),
        ("Eq.rec", vec![1, 1], vec![1, 2]),
        ("Other", vec![1], vec![1]),
    ] {
        for carrier in ["Stake", "Nat"] {
            let mut term = app(c(name, &levels), c(carrier, &[]));
            env.field_levels(&mut term, &[]);
            let expected = if carrier == "Stake" { &raised } else { &levels };
            assert_eq!(term, app(c(name, expected), c(carrier, &[])));
        }
    }
}

#[test]
fn closing_frames_preserves_origin_order_across_a_guard() {
    fn end(n: u32) -> (NodeId, Frame) {
        (NodeId(n), Frame::End { x: format!("x{n}") })
    }
    fn tail(n: u32) -> Closed {
        (
            c::Stmt::Ret {
                o: c::Operand::Const { c: c::Const::Unit },
                gives: vec![],
            },
            vec![Origin {
                node: NodeId(n),
                value: NodeId(n),
                children: vec![],
            }],
        )
    }
    fn nodes(chain: &[Origin]) -> Vec<u32> {
        chain.iter().map(|o| o.node.0).collect()
    }
    let guard = Frame::Guard {
        o: c::Operand::Copy {
            p: c::Place::Loc {
                x: "condition".into(),
            },
        },
        h: "h".into(),
        continues_on_true: false,
        exit: close(vec![end(4)], tail(5)),
    };
    let (_, origins) = close(
        vec![end(1), end(2), (NodeId(3), guard), end(6)],
        close(vec![end(7)], tail(8)),
    );
    assert_eq!(nodes(&origins), [1, 2, 3]);
    assert_eq!(nodes(&origins[2].children[0]), [4, 5]);
    assert_eq!(nodes(&origins[2].children[1]), [6, 7, 8]);
}

#[test]
fn level_marks_follow_fields_and_bounds_but_ignore_bodies() {
    let opt = generic_opt();
    let t::DeclKind::Enum(e) = &opt.kind else {
        unreachable!()
    };
    let mut ordinary = opt.clone();
    ordinary.paths[ordinary.path.0 as usize] = "app::Ordinary".into();
    ordinary.kind = t::DeclKind::Trait(t::TraitDecl {
        maybe_local: false,
        logical: false,
        type_params: vec![],
        indices: vec![],
        locals: vec![],
        wheres: vec![],
        supertraits: vec![],
        assocs: vec![],
        members: vec![],
        assoc_decls: vec![],
    });
    let mut restricted = opt.clone();
    restricted.paths[restricted.path.0 as usize] = "app::Restricted".into();
    let path = t::PathId(restricted.paths.len() as u32);
    restricted.paths.push("app::Ordinary".into());
    let t::DeclKind::Enum(r) = &mut restricted.kind else {
        unreachable!()
    };
    r.type_params[0].bounds.push(t::TraitRef {
        r#trait: path,
        args: vec![],
        indices: vec![],
        bindings: vec![],
    });
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let path = b.path("app::Restricted");
    let ty = b.ty(t::Ty::Adt {
        path,
        args: vec![tp],
        indices: vec![],
    });
    let unit = b.unit();
    let body = b.block(ty, vec![], None);
    let mut f = b.func("app::use_it", vec![], unit, body);
    let t::DeclKind::Fn(fun) = &mut f.kind else {
        unreachable!()
    };
    fun.type_params = e.type_params.clone();
    fun.type_params[0].logical = true;
    let mut g = f.clone();
    g.paths[g.path.0 as usize] = "app::returns_it".into();
    let t::DeclKind::Fn(fun) = &mut g.kind else {
        unreachable!()
    };
    fun.ret = ty;
    let mut ds = vec![g, f, restricted, ordinary, opt];
    for _ in 0..2 {
        let mut table = LayeredMap::new();
        type_levels::classify(&mut table, &ds);
        let marked = |path: &str| table.get(path).unwrap().params[0].1;
        assert!(marked("app::Opt"));
        assert!(table.get("app::Opt").unwrap().fields.contains(&0));
        assert!(!marked("app::Restricted"));
        assert!(!marked("app::returns_it"));
        assert!(marked("app::use_it"));
        ds.reverse();
    }
}

#[test]
fn a_body_cannot_narrow_a_logical_parameter_to_call_an_ordinary_function() {
    let mut b = B::default();
    let tp = b.ty(t::Ty::Param("T".into()));
    let unit = b.unit();
    let mut call = b.call("app::three", unit, vec![]);
    let K::Call { callee, .. } = &mut call.kind else {
        unreachable!()
    };
    callee.types.push(tp);
    let at = call.node;
    let body = b.block(unit, vec![], Some(call));
    let mut f = b.func("app::wrap", vec![], unit, body);
    let t::DeclKind::Fn(fun) = &mut f.kind else {
        unreachable!()
    };
    fun.type_params.push(t::TyParam {
        closed: false,
        maybe_foreign: false,
        maybe_local: false,
        name: "T".into(),
        r#const: false,
        logical: true,
        maybe_linear: false,
        copy: true,
        bounds: vec![],
        default: None,
    });
    let mut g = f.clone();
    g.paths[g.path.0 as usize] = "app::three".into();
    let t::DeclKind::Fn(fun) = &mut g.kind else {
        unreachable!()
    };
    fun.body = None;
    for marked in [false, true] {
        let t::DeclKind::Fn(fun) = &mut g.kind else {
            unreachable!()
        };
        fun.type_params[0].logical = marked;
        let mut table = LayeredMap::new();
        type_levels::classify(&mut table, &[&f, &g]);
        assert!(table.get("app::wrap").unwrap().params[0].1);
        let result = type_levels::check(&table, &f);
        if marked {
            result.unwrap()
        } else {
            let e = result.unwrap_err();
            assert_eq!(e.node, at);
            assert_eq!(e.diagnostic.unwrap().code, 336);
        }
    }
}

#[test]
fn associated_types_inherit_logical_from_their_bounds() {
    fn trait_decl(name: &str, logical: bool) -> t::TypedDecl {
        let mut d = generic_opt();
        d.paths[d.path.0 as usize] = name.into();
        d.kind = t::DeclKind::Trait(t::TraitDecl {
            maybe_local: false,
            logical,
            type_params: vec![],
            indices: vec![],
            locals: vec![],
            wheres: vec![],
            supertraits: vec![],
            assocs: vec![],
            members: vec![],
            assoc_decls: vec![],
        });
        d
    }
    let mut corp = trait_decl("app::Corp", false);
    let charter = trait_decl("app::Charter", true);
    let path = t::PathId(corp.paths.len() as u32);
    corp.paths.push("app::Charter".into());
    let t::DeclKind::Trait(tr) = &mut corp.kind else {
        unreachable!()
    };
    tr.assocs = vec!["Stake".into(), "Item".into()];
    tr.assoc_decls.push(t::AssocDecl {
        maybe_local: false,
        name: "Stake".into(),
        copy: false,
        maybe_linear: false,
        logical: false,
        indices: vec![],
        bounds: vec![t::TraitRef {
            r#trait: path,
            args: vec![],
            indices: vec![],
            bindings: vec![],
        }],
    });
    let mut table = LayeredMap::new();
    type_levels::classify(&mut table, &[corp, charter]);
    let sig = table.get("app::Corp").unwrap();
    assert!(sig.assocs.contains("Stake"));
    assert!(!sig.assocs.contains("Item"));
    assert!(!sig.params[0].1);
}

#[test]
fn a_generic_type_uses_only_its_stored_arguments_to_compute_its_level() {
    use proverb_core::proof_kernel::Level;
    let mut env = Env::empty(64);
    env.type_levels.insert(
        "Pair".into(),
        type_levels::Signature {
            params: vec![
                ("A".into(), true),
                ("B".into(), true),
                ("Unused".into(), true),
            ],
            fields: [0, 1].into_iter().collect(),
            ..Default::default()
        },
    );
    let pair = c::tree::at_levels("Pair", [Level::param(0), Level::param(1), Level::param(2)]);
    let mut st = c::new_store();
    let actual = env.level_of(&pair).intern(&mut st).unwrap();
    let x = st.level_param(0).unwrap();
    let y = st.level_param(1).unwrap();
    assert_eq!(actual, st.level_max(x, y).unwrap());
}

#[test]
fn recursive_proposition_helpers_preserve_level_parameters() {
    use proverb_core::chapter13::tree::{app, at_levels, bound, lower_closed, pi};
    use proverb_core::proof_kernel::{CheckedLogicEnv, Ctor, Inductive, Level};
    let sort = c::TmTree::Sort { u: Level::param(0) };
    let holds = |i| app(at_levels("Holds", [Level::param(0)]), bound(i));
    let family = Inductive {
        group: vec![],
        name: "Holds".into(),
        level_params: 1,
        params: 1,
        r#type: lower_closed(&pi(sort.clone(), c::TmTree::Sort { u: 0.into() })).unwrap(),
        ctors: vec![
            Ctor {
                name: "Holds.witness".into(),
                r#type: lower_closed(&pi(sort.clone(), pi(bound(0), holds(1)))).unwrap(),
            },
            Ctor {
                name: "Holds.step".into(),
                r#type: lower_closed(&pi(sort, pi(holds(0), holds(1)))).unwrap(),
            },
        ],
        after: None,
    };
    let (cases, recursive) = props::derived(&family).unwrap();
    let (with, defs) = recursive.unwrap();
    let mut env = CheckedLogicEnv::with_inductives(&[family], vec![cases]).unwrap();
    env.admit_inductive(with).unwrap();
    for def in defs {
        env.admit(def).unwrap();
    }
}

#[test]
fn a_parametric_logical_function_binds_its_level() {
    use proverb_core::proof_kernel::{Level, Term};
    let mut b = B::default();
    let a = b.ty(t::Ty::Param("A".into()));
    let x = b.local("x", a);
    let v = b.lvar(x);
    let body = b.block(a, vec![], Some(v));
    let mut d = b.func("app::keep", vec![(x, t::Mode::Val)], a, body);
    let t::DeclKind::Fn(mut f) = d.kind else {
        unreachable!()
    };
    f.type_params.push(t::TyParam {
        closed: false,
        maybe_foreign: false,
        maybe_local: false,
        name: "A".into(),
        r#const: false,
        logical: true,
        maybe_linear: false,
        copy: true,
        bounds: vec![],
        default: None,
    });
    d.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[d]);
    let def = p
        .definitions
        .iter()
        .find(|d| d.name == "app::keep")
        .unwrap();
    assert_eq!(def.level_params, 1);
    let Term::Pi { domain, .. } = &*def.r#type else {
        panic!("expected a type binder")
    };
    assert_eq!(
        **domain,
        Term::Sort {
            level: Level::param(0)
        }
    );
}

#[test]
fn a_proof_hole_can_use_the_carriers_open_level() {
    let mut b = B::default();
    let a = b.ty(t::Ty::Param("A".into()));
    let x = b.local("x", a);
    let prop = b.prop();
    let args = vec![b.lvar(x), b.lvar(x)];
    let eq = b.op(prop, t::LogicOp::StrictEq, args);
    let goal = b.proof_of(eq);
    let proof = b.logic(goal, Role::Proof, K::Hole);
    let body = b.block(goal, vec![], Some(proof));
    let mut d = b.func("app::reflexive", vec![(x, t::Mode::Val)], goal, body);
    let t::DeclKind::Fn(mut f) = d.kind else {
        unreachable!()
    };
    f.type_params.push(t::TyParam {
        closed: false,
        maybe_foreign: false,
        maybe_local: false,
        name: "A".into(),
        r#const: false,
        logical: true,
        maybe_linear: false,
        copy: true,
        bounds: vec![],
        default: None,
    });
    d.kind = t::DeclKind::LogicFn(f);
    let p = checks(&[d]);
    let def = p
        .definitions
        .iter()
        .find(|d| d.name == "app::reflexive")
        .unwrap();
    assert_eq!(def.level_params, 1);
}

#[test]
fn a_holding_has_one_model_with_a_level_for_its_stake_but_none_for_its_issuer() {
    use proverb_core::proof_kernel::Level;
    let mut env = Env::empty(64);
    let path = "lib::Holding";
    env.type_levels.insert(
        path.into(),
        type_levels::Signature {
            params: vec![("S".into(), true), ("K".into(), false)],
            ..Default::default()
        },
    );
    let model = LogicalAdt {
        name: format!("{path}.model"),
        params: ["S", "K"].map(c::kernel::model_name).to_vec(),
        numbers: Default::default(),
        snapshots: Default::default(),
        nested: false,
        ctors: vec![("mk".into(), vec![("_seal".into(), c::tree::unit_ty())])],
    };
    env.models.insert(path.into(), model.clone());
    let term = model.whole(&env);
    let (head, levels, args) = trees::spine(&term).unwrap();
    assert_eq!(head, model.name);
    assert_eq!(levels, &[Level::param(1)]);
    assert_eq!(args.len(), 2);
    assert_eq!(env.level_of(&term), Level::Num(1));
}

#[test]
fn nested_calls_take_their_levels_from_their_own_arguments() {
    use c::tree::{app, apps, at_levels, c, var};
    use proverb_core::proof_kernel::Level;
    let mut env = Env::empty(64);
    env.type_levels.insert(
        "wrap".into(),
        type_levels::Signature {
            function_slots: vec![1, 0],
            ..Default::default()
        },
    );
    let stake = var("S");
    let ordinary = c("Nat", &[]);
    let proof = app(c("Eq.refl", &[1]), stake.clone());
    let mut call = apps(c("wrap", &[1, 1]), [stake.clone(), ordinary.clone(), proof]);
    let u = Level::param(3);
    env.field_levels(&mut call, &[("S".into(), u.clone())]);
    assert_eq!(
        call,
        apps(
            at_levels("wrap", [1.into(), u.clone()]),
            [
                stake.clone(),
                ordinary,
                app(at_levels("Eq.refl", [u]), stake)
            ]
        )
    );
}

thread_local! {
    pub(super) static JOIN_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Count the work of elaboration. Counting statements in the emitted
/// Core misses every discarded pass over the nested joins.
#[test]
fn nested_join_work() {
    check_join_work(false, true, false);
    check_join_work(false, true, true);
}

#[test]
fn nested_stale_join_work() {
    check_join_work(true, false, false);
    check_join_work(true, true, false);
}

fn check_join_work(stale: bool, drops: bool, fields: bool) {
    use crate::from_source::{chapter13_program_after, std_library};
    use proverb_resolve::{PackageSource, resolve};
    use proverb_types::check_with_locals;

    let links = 10;
    let mut text = String::from(
        "
        struct G { n: u32 }
        impl Drop for G {
            type Needs = (); type NeedsMut = (); type Gives = ();
            fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
        }
        struct Pair { a: G, b: G }
        fn take(g: G) {}
        fn k(m: u32, h: @(m < 9u32)) {}
        fn f(a: u32",
    );
    if drops {
        for i in 0..links {
            let ty = if fields { "Pair" } else { "G" };
            text.push_str(&format!(", x{i}: {ty}"));
        }
    }
    text.push_str(") { ");
    if stale {
        text.push_str("let mut m = 5u32; let mut h: @(m < 9u32) = _; ");
    }
    for i in 0..links {
        text.push_str(&format!("if a == {i} {{ "));
        if drops {
            let path = if fields { ".a" } else { "" };
            text.push_str(&format!("take(x{i}{path}); "));
        }
        if stale {
            text.push_str("m = 6u32; h = _; m = 7u32; ");
        }
        text.push_str("} else ");
    }
    text.push_str("{} ");
    if stale {
        text.push_str("m = 1u32; h = _; k(m, h); ");
    }
    text.push('}');
    let resolved = resolve(PackageSource::from_example(&text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let st = &mut c::new_store();
    let (std, view, _) = std_library(st, &resolved, &checked, 0).unwrap();
    JOIN_VISITS.set(0);
    let (program, _) = chapter13_program_after(st, &resolved, &checked, &view, &std)
        .unwrap_or_else(|e| panic!("{}", e.why));
    let visits = JOIN_VISITS.get();
    assert!(
        (links..=4 * links * links).contains(&visits),
        "{visits} join visits"
    );
    let kernel = c::kernel::LibraryKernel::admit(st, &std).unwrap();
    c::check::check_program_over(st, &program, Some(&FactSearch), &kernel).unwrap();
}
