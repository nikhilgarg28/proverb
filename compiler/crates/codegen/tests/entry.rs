use proverb_codegen::EntrySource;
use proverb_core::*;
use proverb_erase::Checked;

fn program() -> Program {
    Program {
        logical_definitions: Vec::new(),
        generics: Default::default(),
        target: None,
        scopes: vec![],
        statics: vec![],
        type_exports: vec![],
        structs: vec![],
        enums: vec![],
        perms: vec![("Token".into(), true)],
        fns: vec![FnDecl {
            trusted: None,
            intrinsic: None,
            permission_step: false,
            deed_contract: None,
            lresults: vec![],
            ret_mode: Mode::Val,
            typed_postcondition: None,
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            lparams: vec![],
            needs: vec![],
            needs_p: vec![],
            ret: Ty::Unit,
            gives: vec![],
            gives_p: vec![],
            body: Some(Stmt::Abort),
        }],
    }
}
fn rejects(change: impl FnOnce(&mut FnDecl), message: &str) {
    let mut p = program();
    change(&mut p.fns[0]);
    // The original core must be valid. Entry admission is a separate boundary.
    let checked = Checked::new(&p).unwrap();
    assert!(EntrySource::new(&checked).err().unwrap().contains(message));
}
#[test]
fn obligations_are_checked_before_they_disappear() {
    rejects(|f| f.needs_p.push(Term::Bool(true)), "logical requirements");
    rejects(|f| f.lparams.push("n".into()), "arguments");
    rejects(
        |f| {
            f.needs.push(Param {
                name: "p".into(),
                mode: Mode::Val,
                ty: Ty::Perm("Token".into(), Term::Nat(0)),
            })
        },
        "logical requirements",
    );
    rejects(
        |f| {
            f.gives
                .push(("p".into(), Ty::Perm("Token".into(), Term::Nat(0))))
        },
        "permission results",
    );
    rejects(
        |f| {
            f.params.push(Param {
                name: "x".into(),
                mode: Mode::Val,
                ty: Ty::Int(32),
            })
        },
        "arguments",
    );
    rejects(|f| f.ret = Ty::Bool, "return unit or u32");
    rejects(|f| f.linkage = Linkage::C, "ordinary function");
    rejects(
        |f| {
            f.body = None;
            f.trusted = Some("test trusted entry".into());
        },
        "checked body",
    );
    rejects(|f| f.name = "other".into(), "needs a defined main");
}
#[test]
fn entry_token_is_tied_to_its_immutable_program() {
    let mut p = program();
    p.fns[0].body = Some(Stmt::Ret(Operand::Unit, vec![]));
    p.fns[0].gives_p.push(Term::Bool(true));
    let checked = Checked::new(&p).unwrap();
    let executable = EntrySource::new(&checked).unwrap().erase(2).unwrap();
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
