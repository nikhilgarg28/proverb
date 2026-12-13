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
        scope_enter: false,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed: vec![],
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
    p.after(c::prelude())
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
    let p = program(needs);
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
