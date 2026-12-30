//! What the objects of single functions need from elsewhere.
use cranelift_object::object::{self, Object, ObjectSymbol};
use proverb_backend_cranelift::{NativeOptions, UnitBackend};
use proverb_codegen::{Binding, Layouts, UnitPlan, VerifiedProgram};
use proverb_erase::*;

/// A program with one function, which takes and returns these types.
fn declared(types: Vec<Type>, params: &[usize], result: usize) -> VerifiedProgram {
    let locals = params.iter().map(|&ty| Local {
        name: "x".into(),
        ty: TypeId(ty),
    });
    let params = (0..params.len()).map(|local| Param {
        local: LocalId(local),
        mode: Mode::Value,
        limits: None,
        apart: true,
    });
    let function = Function {
        name: "declared".into(),
        linkage: Linkage::Internal,
        params: params.collect(),
        result: TypeId(result),
        locals: locals.collect(),
        body: None,
        statements: vec![],
    };
    let program = Program {
        types,
        functions: vec![function].into(),
        ..Program::default()
    };
    VerifiedProgram::new(program, 1).unwrap()
}

/// The names that the function's object needs from elsewhere, besides the
/// abort handler that each one names.
fn needs(verified: &VerifiedProgram, binding: &Binding) -> Option<Vec<String>> {
    let unit = UnitPlan::of(verified, 0, Some(binding), &mut Layouts::default())?;
    Some(undefined(&unit))
}

/// Like [`needs`], for the unit itself.
fn undefined(unit: &UnitPlan) -> Vec<String> {
    let backend = UnitBackend::new(&NativeOptions {
        optimize: false,
        retain_ir: false,
    });
    let output = backend.unwrap().emit_unit(&unit.unit(), false).unwrap();
    let object = object::File::parse(&output.object[..]).unwrap();
    let undefined = object.symbols().filter(|s| s.is_undefined());
    // macOS writes `_name` for a name of C.
    let c_name = |name: &str| match cfg!(target_os = "macos") {
        true => name.strip_prefix('_').unwrap_or(name).to_owned(),
        false => name.to_owned(),
    };
    let mut names: Vec<_> = undefined.map(|s| c_name(s.name().unwrap())).collect();
    names.retain(|name| !name.is_empty() && name != "jitter_abort");
    names.sort();
    names
}

#[test]
fn a_binding_calls_the_allocator_or_the_c_library() {
    let size = Type::Integer {
        bits: 64,
        signed: false,
    };
    let types = || {
        vec![
            Type::Unit,
            Type::Bool,
            Type::U32,
            Type::Pointer(TypeId(2)),
            size.clone(),
            Type::Float(64),
        ]
    };
    let allocate = declared(types(), &[4, 4], 3);
    let names = needs(&allocate, &Binding::AlignedAlloc).unwrap();
    assert_eq!(names, ["aligned_alloc"]);
    assert_eq!(needs(&allocate, &Binding::Free), None);
    let names = needs(&declared(types(), &[], 3), &Binding::AllocU32).unwrap();
    assert_eq!(names, ["malloc"]);
    let names = needs(&declared(types(), &[3], 0), &Binding::Free).unwrap();
    assert_eq!(names, ["free"]);
    let sine = Binding::External("sin".into());
    let names = needs(&declared(types(), &[5], 5), &sine).unwrap();
    assert_eq!(names, ["jitter_outside_sin"]);
}

#[test]
fn a_unit_depends_on_its_binding() {
    let verified = declared(vec![Type::Unit, Type::Bool, Type::U32], &[2], 2);
    let fingerprint = |name: &str| {
        let binding = Binding::External(name.into());
        let unit = UnitPlan::of(&verified, 0, Some(&binding), &mut Layouts::default());
        unit.unwrap().fingerprint()
    };
    assert_eq!(fingerprint("abs"), fingerprint("abs"));
    assert_ne!(fingerprint("abs"), fingerprint("labs"));
    assert!(UnitPlan::of(&verified, 0, None, &mut Layouts::default()).is_none());
}

#[test]
fn a_body_that_allocates_calls_the_c_library() {
    let types = vec![
        Type::Unit,
        Type::Bool,
        Type::Integer {
            bits: 64,
            signed: false,
        },
        Type::Pointer(TypeId(2)),
        Type::U32,
    ];
    let place = |local| Place {
        root: Root::Local(LocalId(local)),
        path: vec![],
    };
    let read = |local| Operand::Read(place(local));
    let local = |name: &str, ty| Local {
        name: name.into(),
        ty: TypeId(ty),
    };
    // Take a block and give it back, unless there was none.
    let statements = vec![
        Stmt::Assign(place(1), Value::TryAlloc(read(0), read(0))),
        Stmt::Assign(place(2), Value::IsNull(read(1))),
        Stmt::Block(vec![]),
        Stmt::Free(read(1)),
        Stmt::If(read(2), StmtId(2), StmtId(3)),
        Stmt::Return(Operand::Unit),
        Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(4), StmtId(5)]),
    ];
    let function = Function {
        name: "allocates".into(),
        linkage: Linkage::Internal,
        params: vec![Param {
            local: LocalId(0),
            mode: Mode::Value,
            limits: None,
            apart: true,
        }],
        result: TypeId(0),
        locals: vec![local("size", 2), local("block", 3), local("none", 1)],
        body: Some(StmtId(6)),
        statements,
    };
    let program = Program {
        types,
        functions: vec![function].into(),
        ..Program::default()
    };
    let verified = VerifiedProgram::new(program, 1).unwrap();
    let unit = UnitPlan::of(&verified, 0, None, &mut Layouts::default()).unwrap();
    assert_eq!(undefined(&unit), ["aligned_alloc", "free"]);
}
