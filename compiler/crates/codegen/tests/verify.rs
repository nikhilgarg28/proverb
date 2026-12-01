use proverb_codegen::{Options, Prepared, verify};
use proverb_erase::*;

fn program() -> Program {
    Program {
        types: vec![
            Type::U32,
            Type::Bool,
            Type::Unit,
            Type::Struct(0),
            Type::Pointer(TypeId(0)),
            Type::Enum(0),
        ],
        structs: vec![Struct {
            name: "Pair".into(),
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            fields: vec![Field {
                name: "n".into(),
                ty: TypeId(0),
            }],
        }],
        enums: vec![Enum {
            name: "Choice".into(),
            linkage: Linkage::Internal,
            variants: vec![Variant {
                name: "Some".into(),
                fields: vec![TypeId(0)],
            }],
        }],
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![
                Local {
                    name: "n".into(),
                    ty: TypeId(0),
                },
                Local {
                    name: "p".into(),
                    ty: TypeId(4),
                },
                Local {
                    name: "s".into(),
                    ty: TypeId(3),
                },
                Local {
                    name: "e".into(),
                    ty: TypeId(5),
                },
            ],
            body: Some(StmtId(1)),
            statements: vec![Stmt::Return(Operand::U32(42)), Stmt::Block(vec![StmtId(0)])],
        }],
        ..Program::default()
    }
}
fn rejected(change: impl FnOnce(&mut Program), expected: &str) {
    let mut p = program();
    change(&mut p);
    let error = verify(&p, 1).unwrap_err();
    assert!(error.starts_with("invalid runtime IR: "), "{error}");
    assert!(
        error.contains(expected),
        "expected {expected:?}, got {error:?}"
    );
}
fn statement(s: Stmt, expected: &str) {
    rejected(|p| p.functions[0].statements[0] = s, expected);
}
#[test]
fn diagnoses_type_tables_and_layout_cycles() {
    verify(&program(), 4).unwrap();
    rejected(|p| p.types.push(Type::U32), "duplicate interned type");
    rejected(
        |p| p.types[4] = Type::Pointer(TypeId(99)),
        "pointee must precede",
    );
    rejected(|p| p.types[3] = Type::Struct(99), "unknown struct");
    rejected(|p| p.types[5] = Type::Enum(99), "unknown enum");
    rejected(|p| p.structs[0].fields[0].ty = TypeId(99), "unknown type");
    rejected(
        |p| p.structs[0].fields[0].ty = TypeId(3),
        "no finite layout",
    );
    rejected(|p| p.functions[0].result = TypeId(99), "unknown type");
    rejected(|p| p.functions[0].locals[0].ty = TypeId(99), "unknown type");
    rejected(
        |p| p.type_exports.push(("Alias".into(), Some(TypeId(99)))),
        "unknown type",
    );
}
#[test]
fn diagnoses_statement_graph_and_loop_scope() {
    rejected(|p| p.functions[0].body = Some(StmtId(99)), "unknown body");
    statement(Stmt::Block(vec![StmtId(0)]), "child statement");
    rejected(
        |p| p.functions[0].statements[1] = Stmt::Block(vec![StmtId(0), StmtId(0)]),
        "multiple parents",
    );
    rejected(
        |p| p.functions[0].statements.push(Stmt::Abort),
        "unreachable arena entry",
    );
    statement(Stmt::Break(0), "loop label is not in scope");
    statement(Stmt::Continue(0), "loop label is not in scope");
    rejected(
        |p| p.functions[0].statements[1] = Stmt::Loop(usize::MAX, StmtId(0)),
        "loop label exceeds",
    );
    let mut p = program();
    p.functions[0].statements = vec![Stmt::Continue(0), Stmt::Loop(0, StmtId(0))];
    verify(&p, 1).unwrap();
    p.functions[0].statements.extend([Stmt::Loop(0, StmtId(1))]);
    p.functions[0].body = Some(StmtId(2));
    assert!(verify(&p, 1).unwrap_err().contains("duplicate loop label"));
    rejected(|p| p.functions[0].body = None, "declaration has statements");
}
#[test]
fn diagnoses_runtime_types_places_and_pointer_operations() {
    statement(Stmt::Return(Operand::Bool(true)), "type mismatch");
    statement(
        Stmt::Return(Operand::Read(Place::Local(LocalId(99)))),
        "unknown local",
    );
    statement(
        Stmt::Return(Operand::Read(Place::Field(LocalId(0), 0))),
        "non-struct",
    );
    statement(
        Stmt::Return(Operand::Read(Place::Field(LocalId(2), 1))),
        "unknown field",
    );
    statement(Stmt::Assert(Operand::U32(1)), "type mismatch");
    statement(
        Stmt::Store(LocalId(0), Operand::U32(1)),
        "requires a pointer",
    );
    statement(
        Stmt::Store(LocalId(1), Operand::Bool(true)),
        "type mismatch",
    );
    statement(
        Stmt::Assign(Place::Local(LocalId(0)), Value::Load(LocalId(0))),
        "requires a pointer",
    );
    statement(
        Stmt::Assign(
            Place::Local(LocalId(0)),
            Value::Prim(Op::Add, Operand::Bool(true), Operand::U32(1)),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(
            Place::Local(LocalId(0)),
            Value::Address(Place::Local(LocalId(0))),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(Place::Local(LocalId(2)), Value::Struct(0, vec![])),
        "missing aggregate fields",
    );
    statement(
        Stmt::Assign(
            Place::Local(LocalId(2)),
            Value::Struct(0, vec![Operand::Bool(true)]),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(Place::Local(LocalId(3)), Value::Enum(0, 1, vec![])),
        "unknown variant",
    );
    statement(Stmt::Case(Operand::U32(1), vec![]), "case requires an enum");
    statement(
        Stmt::Case(Operand::Read(Place::Local(LocalId(3))), vec![]),
        "not exhaustive",
    );
}
#[test]
fn diagnoses_call_signatures_and_parameter_storage() {
    statement(
        Stmt::Assign(Place::Local(LocalId(0)), Value::Call(9, vec![])),
        "unknown function",
    );
    statement(
        Stmt::Assign(
            Place::Local(LocalId(0)),
            Value::Call(0, vec![Arg::Value(Operand::U32(1))]),
        ),
        "argument count",
    );
    rejected(
        |p| {
            p.functions[0].params = vec![Param {
                local: LocalId(0),
                mode: Mode::Shared,
            }];
            p.functions[0].statements[0] = Stmt::Assign(
                Place::Local(LocalId(0)),
                Value::Call(0, vec![Arg::Value(Operand::U32(1))]),
            );
        },
        "argument mode",
    );
    rejected(
        |p| {
            p.functions[0].params = vec![Param {
                local: LocalId(99),
                mode: Mode::Value,
            }]
        },
        "unknown local",
    );
    rejected(
        |p| {
            p.functions[0].params = vec![
                Param {
                    local: LocalId(0),
                    mode: Mode::Value
                };
                2
            ]
        },
        "duplicate parameter",
    );
}
#[test]
fn shared_preparation_rechecks_runtime_foreign_representation() {
    let mut p = program();
    p.functions[0].linkage = Linkage::Export("answer".into());
    Prepared::new(&p, &Options::default()).unwrap();
    p.functions[0].params = vec![Param {
        local: LocalId(2),
        mode: Mode::Value,
    }];
    assert!(
        Prepared::new(&p, &Options::default())
            .err()
            .unwrap()
            .contains("extern signature")
    );
}
#[test]
fn diagnostic_is_stable_and_parallel_verification_is_deterministic() {
    let mut p = program();
    p.functions[0].statements[0] = Stmt::Return(Operand::Bool(true));
    p.functions.push(p.functions[0].clone());
    let error = verify(&p, 1).unwrap_err();
    assert_eq!(
        error,
        "invalid runtime IR: main: statement 0: type mismatch: Bool, expected U32"
    );
    assert_eq!(error, verify(&p, 8).unwrap_err());
}
