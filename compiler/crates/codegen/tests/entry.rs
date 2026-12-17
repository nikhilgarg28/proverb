//! `fn.entry.roots`: a chapter 13 executable's `main` may need root
//! permissions by value, each at most once, and nothing else.
use proverb_codegen::EntrySource13;
use proverb_core::chapter13::{self as c, Program};
use proverb_erase::chapter13::{Checked13, Specialization};

/// A program whose `main` needs `needs` and returns `0u32`.
fn program(needs: Vec<c::NeedsParam>) -> Program {
    let main = c::FnSig {
        type_params: vec![],
        generic: vec![],
        params: vec![],
        needs,
        ret: c::FnResult::Owned {
            ty: c::Ty::Int {
                width: 32,
                signed: false,
                size: false,
            },
        },
        result: "result".into(),
        gives: vec![],
        results: 0,
        held: vec![],
        scope_enter: None,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed: vec![],
        module: None,
    };
    let body = c::Stmt::Ret {
        o: c::Operand::Const {
            c: c::Const::Int {
                value: 0i128.into(),
                width: 32,
                signed: false,
                size: false,
            },
        },
        gives: vec![],
    };
    let mut p = Program::default();
    p.fns.push(("main".into(), main));
    p.bodies.push(("main".into(), body));
    p
}

fn root(name: &str, mode: c::Mode, r: c::RootPerm) -> c::NeedsParam {
    c::NeedsParam {
        name: name.into(),
        mode,
        ty: c::LogicalTy::Root { r },
        perm: true,
        after: None,
    }
}

fn entry(needs: Vec<c::NeedsParam>) -> Result<(), String> {
    let p = program(needs).after(c::prelude());
    let mut st = c::new_store();
    let checked = Checked13::new(&mut st, &p).map_err(|e| format!("checker: {}", e.message))?;
    let source = EntrySource13::new(&checked, "main")?;
    source
        .erase(
            proverb_target::Target::LITTLE_64,
            Specialization::AlwaysShare,
            1,
        )
        .map(|_| ())
        .map_err(|e| e.message)
}

#[test]
fn main_may_need_each_root_by_value() {
    entry(vec![]).unwrap();
    entry(vec![
        root("ab", c::Mode::Val, c::RootPerm::Abort),
        root("h", c::Mode::Val, c::RootPerm::Heap),
        root("g", c::Mode::Val, c::RootPerm::Globals),
    ])
    .unwrap();
}

#[test]
fn main_may_not_need_a_root_twice_or_borrowed() {
    let twice = entry(vec![
        root("a", c::Mode::Val, c::RootPerm::Abort),
        root("b", c::Mode::Val, c::RootPerm::Abort),
    ]);
    assert_eq!(twice.unwrap_err(), "an entry may list each root once");
    let borrowed = entry(vec![root("a", c::Mode::Shr, c::RootPerm::Abort)]);
    assert_eq!(borrowed.unwrap_err(), "an entry takes its roots by value");
}

#[test]
fn obligations_are_checked_before_they_disappear() {
    let mut st = c::new_store();
    let nat = c::terms::mk::c(&mut st, "Nat", &[]);
    let truth = c::terms::mk::c(&mut st, "True", &[]);
    let mut rejects = |p: Program, message: &str| {
        let p = p.after(c::prelude());
        let checked = Checked13::new(&mut st, &p).unwrap();
        let reason = EntrySource13::new(&checked, "main")
            .err()
            .expect("invalid entry");
        assert!(reason.contains(message), "{reason}");
    };
    let mut p = program(vec![]);
    p.fns.make_mut()[0]
        .1
        .generic
        .push(("n".into(), c::LogicalTy::Ty { r#type: nat }));
    rejects(p, "arguments");
    rejects(
        program(vec![c::NeedsParam {
            name: "h".into(),
            mode: c::Mode::Val,
            perm: false,
            after: None,
            ty: c::LogicalTy::Ty { r#type: truth },
        }]),
        "only root permissions",
    );
    let mut p = program(vec![]);
    p.fns.make_mut()[0]
        .1
        .params
        .push(("x".into(), (c::Mode::Val, c::Ty::Bool)));
    rejects(p, "arguments");
    let mut p = program(vec![]);
    p.fns.make_mut()[0].1.ret = c::FnResult::Owned { ty: c::Ty::Bool };
    p.bodies.make_mut()[0].1 = c::Stmt::Ret {
        o: c::Operand::Const {
            c: c::Const::Bool { value: true },
        },
        gives: vec![],
    };
    rejects(p, "return unit or u32");
    let mut p = program(vec![]);
    p.fns.make_mut()[0].1.c_abi = true;
    rejects(p, "ordinary function");
    let mut p = program(vec![]);
    p.bodies.make_mut().clear();
    rejects(p, "checked body");
    rejects(Program::default(), "needs a defined main");
}

#[test]
fn entry_token_is_tied_to_its_immutable_program() {
    let mut st = c::new_store();
    let p = program(vec![]).after(c::prelude());
    let checked = Checked13::new(&mut st, &p).unwrap();
    let executable = EntrySource13::new(&checked, "main")
        .unwrap()
        .erase(
            proverb_target::Target::LITTLE_64,
            Specialization::AlwaysSpecialize,
            2,
        )
        .unwrap();
    executable
        .entry()
        .check_program(executable.program())
        .unwrap();
    let cloned = executable.program().clone();
    assert!(
        executable
            .entry()
            .check_program(&cloned)
            .unwrap_err()
            .contains("different erased program")
    );
}

#[test]
fn an_entry_cannot_transfer_a_permission_result_to_the_host() {
    let mut p = program(vec![]);
    let sig = &mut p.fns.make_mut()[0].1;
    sig.gives.push((
        "permission".into(),
        c::LogicalTy::Root {
            r: c::RootPerm::Heap,
        },
    ));
    let error = proverb_codegen::validate_entry_roots(sig, "an entry").unwrap_err();
    assert!(error.contains("permission results"), "{error}");
}
