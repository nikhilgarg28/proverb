//! `fn.entry.roots`: a chapter 13 executable's `main` takes nothing from
//! the host. The roots are std's (RFC 0080 D7).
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
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed: vec![],
        instruction: None,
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
fn main_needs_nothing() {
    entry(vec![]).unwrap();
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
            place: None,
            form: None,
            name: "h".into(),
            ty: c::LogicalTy::Ty { r#type: truth },
        }]),
        "logical requirements",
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
fn an_entry_cannot_transfer_a_logical_result_to_the_host() {
    let mut p = program(vec![]);
    let sig = &mut p.fns.make_mut()[0].1;
    sig.results = 1;
    let error = proverb_codegen::validate_entry_roots(sig, "an entry").unwrap_err();
    assert!(error.contains("logical results"), "{error}");
}
