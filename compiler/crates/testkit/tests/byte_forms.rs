//! The byte-level IR forms of shared generic bodies
//! (issues/witness-table-dictionaries.md, W4): a type's size and alignment,
//! a pointer plus a byte count, and a copy of a run-time number of bytes,
//! run on every backend.

use proverb_erase::*;
use proverb_testkit::{run_ir_c, run_ir_native};

/// A fixed-order `Pair { a: u8, b: u64 }` copied byte by byte, then its `b` read through
/// a pointer at byte offset 8 (the layout rule's offset of `b`); `main`
/// returns `b + size_of(Pair) + align_of(Pair)` = 40 + 16 + 8.
fn program() -> Program {
    let u64_ = TypeId(0);
    let pair = TypeId(2);
    let pair_ptr = TypeId(3);
    let u64_ptr = TypeId(4);
    let types = vec![
        Type::Integer {
            bits: 64,
            signed: false,
        },
        Type::Integer {
            bits: 8,
            signed: false,
        },
        Type::Struct(0),
        Type::Pointer(pair),
        Type::Pointer(u64_),
        Type::Unit,
        Type::U32,
        Type::Bool,
    ];
    let structs = vec![Struct {
        name: "Pair".into(),
        linkage: Linkage::Internal,
        copy: true,
        discard: true,
        has_erased_fields: false,
        foreign: false,
        align: None,
        shared_writes: false,
        fixed: true,
        numbers: vec![],
        fields: vec![
            Field {
                name: "a".into(),
                ty: TypeId(1),
            },
            Field {
                name: "b".into(),
                ty: u64_,
            },
        ],
    }];
    let int = |bits, value| Operand::Integer {
        bits,
        signed: false,
        value: IntegerValue::Unsigned(value),
    };
    let local = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(local(i));
    let locals = [
        ("p", pair),
        ("q", pair),
        ("pp", pair_ptr),
        ("qp", pair_ptr),
        ("bp", u64_ptr),
        ("r", u64_),
        ("mark", u64_),
        ("s", pair_ptr),
    ]
    .into_iter()
    .map(|(name, ty)| Local {
        name: name.into(),
        ty,
    })
    .collect();
    let mut statements = vec![
        Stmt::Assign(local(0), Value::Struct(0, vec![int(8, 7), int(64, 40)])),
        Stmt::Assign(local(1), Value::Struct(0, vec![int(8, 0), int(64, 0)])),
        Stmt::Assign(local(2), Value::Address(local(0))),
        Stmt::Assign(local(3), Value::Address(local(1))),
        // Logical cells in a synthetic allocation advance by zero bytes.
        // None of the byte operations may touch the absent storage.
        Stmt::Assign(local(7), Value::EmptyPtr),
        Stmt::Assign(local(4), Value::Offset(read(7), int(64, 0))),
        Stmt::CopyBytes(read(3), read(4), int(64, 0)),
        Stmt::MoveBytes(read(4), read(2), int(64, 0)),
        Stmt::SetBytes(read(4), int(8, 0), int(64, 0)),
        // A slot of Pair's size: p's bytes go through it into q.
        Stmt::Assign(local(6), Value::SlotMark),
        Stmt::Assign(
            local(7),
            Value::Slot(Operand::SizeOf(pair), Operand::AlignOf(pair)),
        ),
        Stmt::CopyBytes(read(7), read(2), Operand::SizeOf(pair)),
        Stmt::CopyBytes(read(3), read(7), Operand::SizeOf(pair)),
        Stmt::SlotRelease(read(6)),
        Stmt::Assign(local(4), Value::Offset(read(3), int(64, 8))),
        Stmt::Assign(
            local(5),
            Value::Prim(
                Op::Add,
                Overflow::Checked,
                Operand::Read(local(4).deref()),
                Operand::SizeOf(pair),
            ),
        ),
        Stmt::Assign(
            local(5),
            Value::Prim(Op::Add, Overflow::Checked, read(5), Operand::AlignOf(pair)),
        ),
        Stmt::Return(read(5)),
    ];
    let body = StmtId(statements.len());
    statements.push(Stmt::Block((0..body.0).map(StmtId).collect()));
    Program {
        types,
        structs,
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: u64_,
            locals,
            body: Some(body),
            statements,
        }]
        .into(),
        ..Program::default()
    }
}

#[test]
fn byte_forms_run_alike_on_every_backend() {
    let p = program();
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    assert!(
        c.contains("Proverb layout rule mismatch"),
        "C checks the layout rule"
    );
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, false).unwrap(), "returns 64");
        assert_eq!(run_ir_native(&p, optimized, false).unwrap(), "returns 64");
        assert_eq!(run_ir_native(&p, optimized, true).unwrap(), "returns 64");
    }
}

/// Proofs know every type's size, and are gone here: a type whose size no
/// function and no static names is checked against the C compiler too.
#[test]
fn c_checks_the_layout_of_a_type_whose_size_is_not_named() {
    let mut p = program();
    p.functions[0].statements = vec![Stmt::Return(Operand::Integer {
        bits: 64,
        signed: false,
        value: IntegerValue::Unsigned(0),
    })];
    p.functions[0].body = Some(StmtId(0));
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    let ty = proverb_backend_c::c_type(&p, TypeId(2));
    assert!(
        c.contains(&format!("sizeof({ty}) == 16 && _Alignof({ty}) == 8")),
        "{c}"
    );
}

/// A slot larger than the slot stack aborts on every backend.
#[test]
fn a_slot_past_the_slot_stack_aborts() {
    let mut p = program();
    let f = &mut p.functions[0];
    let at = f
        .statements
        .iter()
        .position(|s| matches!(s, Stmt::Assign(_, Value::Slot(..))))
        .unwrap();
    let Stmt::Assign(dst, _) = f.statements[at].clone() else {
        unreachable!()
    };
    let huge = Operand::Integer {
        bits: 64,
        signed: false,
        value: IntegerValue::Unsigned(u128::from(SLOT_STACK_BYTES) + 1),
    };
    f.statements[at] = Stmt::Assign(dst, Value::Slot(huge, Operand::AlignOf(TypeId(2))));
    for optimized in [false, true] {
        let c = run_ir_c(&p, optimized, false).unwrap();
        assert_eq!(run_ir_native(&p, optimized, false).unwrap(), c);
        assert_eq!(run_ir_native(&p, optimized, true).unwrap(), c);
        assert!(c.contains("abort"), "{c}");
    }
}

/// A static struct holding a function address and a constant, as a member
/// table does: `main` calls through the address and adds the constant.
#[test]
fn a_static_table_of_function_addresses() {
    let u64_ = TypeId(0);
    let ten_ty = TypeId(4);
    let table = TypeId(5);
    let int = |value| Operand::Integer {
        bits: 64,
        signed: false,
        value: IntegerValue::Unsigned(value),
    };
    let types = vec![
        Type::Integer {
            bits: 64,
            signed: false,
        },
        Type::Unit,
        Type::U32,
        Type::Bool,
        Type::FnPtr(vec![], u64_),
        Type::Struct(0),
    ];
    let structs = vec![Struct {
        name: "Table".into(),
        linkage: Linkage::Internal,
        copy: true,
        discard: true,
        has_erased_fields: false,
        foreign: false,
        align: None,
        shared_writes: false,
        fixed: false,
        numbers: vec![],
        fields: vec![
            Field {
                name: "f".into(),
                ty: ten_ty,
            },
            Field {
                name: "n".into(),
                ty: u64_,
            },
        ],
    }];
    let local = |i| Place::local(LocalId(i));
    let table_field = |f| Place::static_(0).field(f);
    let main = Function {
        name: "main".into(),
        linkage: Linkage::Internal,
        params: vec![],
        result: u64_,
        locals: vec![
            Local {
                name: "a".into(),
                ty: u64_,
            },
            Local {
                name: "r".into(),
                ty: u64_,
            },
        ],
        body: Some(StmtId(3)),
        statements: vec![
            Stmt::Assign(
                local(0),
                Value::CallPtr(Operand::Read(table_field(0)), vec![]),
            ),
            Stmt::Assign(
                local(1),
                Value::Prim(
                    Op::Add,
                    Overflow::Checked,
                    Operand::Read(local(0)),
                    Operand::Read(table_field(1)),
                ),
            ),
            Stmt::Return(Operand::Read(local(1))),
            Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
        ],
    };
    let ten = Function {
        name: "ten".into(),
        linkage: Linkage::Internal,
        params: vec![],
        result: u64_,
        locals: vec![],
        body: Some(StmtId(1)),
        statements: vec![Stmt::Return(int(10)), Stmt::Block(vec![StmtId(0)])],
    };
    let p = Program {
        types,
        structs,
        statics: vec![Static {
            name: "table".into(),
            ty: table,
            init: vec![Operand::Function(1), int(5)],
            variants: vec![],
        }]
        .into(),
        functions: vec![main, ten].into(),
        ..Program::default()
    };
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, false).unwrap(), "returns 15");
        assert_eq!(run_ir_native(&p, optimized, false).unwrap(), "returns 15");
        assert_eq!(run_ir_native(&p, optimized, true).unwrap(), "returns 15");
    }
}

/// Exercise System independently of the model binding that aborts on
/// allocation failure. Rounding usize::MAX up to 64 must fail without
/// calling C. A subsequent successful allocation can be written and freed.
#[test]
fn fallible_system_allocation() {
    let mut p = program();
    let f = &mut p.functions[0];
    f.locals.push(Local {
        name: "missing".into(),
        ty: TypeId(7),
    });
    let local = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(local(i));
    let word = |value| Operand::Integer {
        bits: 64,
        signed: false,
        value: IntegerValue::Unsigned(value),
    };
    f.statements = vec![
        Stmt::Assign(local(4), Value::TryAlloc(word(u64::MAX.into()), word(64))),
        Stmt::Assign(local(8), Value::IsNull(read(4))),
        Stmt::Assert(read(8)),
        Stmt::Assign(local(4), Value::TryAlloc(word(9), word(64))),
        Stmt::Assign(local(8), Value::IsNull(read(4))),
        Stmt::Assign(local(8), Value::Not(read(8))),
        Stmt::Assert(read(8)),
        Stmt::Assign(local(4).deref(), Value::Use(word(37))),
        Stmt::Assign(local(5), Value::Use(Operand::Read(local(4).deref()))),
        Stmt::Free(read(4)),
        Stmt::Return(read(5)),
    ];
    let body = StmtId(f.statements.len());
    f.statements
        .push(Stmt::Block((0..body.0).map(StmtId).collect()));
    f.body = Some(body);
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, false).unwrap(), "returns 37");
        assert_eq!(run_ir_native(&p, optimized, false).unwrap(), "returns 37");
        assert_eq!(run_ir_native(&p, optimized, true).unwrap(), "returns 37");
    }
}

/// The signed promotion of 65535 * 65535 would overflow C's int. The older
/// value in t0 must also survive the following assignment through an alias.
#[test]
fn readable_c_preserves_small_wrapping_products_and_read_order() {
    let u16_ = TypeId(0);
    let ptr = TypeId(1);
    let local = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(local(i));
    let number = |value| Operand::Integer {
        bits: 16,
        signed: false,
        value: IntegerValue::Unsigned(value),
    };
    let mut statements = vec![
        Stmt::Assign(local(0), Value::Use(number(65535))),
        Stmt::Assign(local(1), Value::Address(local(0))),
        Stmt::Assign(local(2), Value::Use(Operand::Read(local(1).deref()))),
        Stmt::Store(LocalId(1), number(7)),
        Stmt::Assign(
            local(3),
            Value::Prim(Op::Mul, Overflow::Wrapping, read(2), number(65535)),
        ),
        Stmt::Return(read(3)),
    ];
    let body = StmtId(statements.len());
    statements.push(Stmt::Block((0..body.0).map(StmtId).collect()));
    let p = Program {
        types: vec![
            Type::Integer {
                bits: 16,
                signed: false,
            },
            Type::Pointer(u16_),
            Type::Bool,
            Type::U32,
            Type::Unit,
        ],
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: u16_,
            locals: [
                ("int", u16_),
                ("errno", ptr),
                ("$t0", u16_),
                ("$t1", u16_),
                ("GetMessage", u16_),
            ]
            .map(|(name, ty)| Local {
                name: name.into(),
                ty,
            })
            .into(),
            body: Some(body),
            statements,
        }]
        .into(),
        ..Program::default()
    };
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    assert!(
        c.contains("pv_local0_int")
            && c.contains("pv_local1_errno")
            && c.contains("pv_local4_GetMessage"),
        "{c}"
    );
    assert!(
        c.contains("(uintmax_t)") && !c.contains("(void)sizeof(t0)"),
        "{c}"
    );
    assert!(!c.contains("uint16_t t1"), "{c}");
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, true).unwrap(), "returns 1");
    }
}

/// An inner continue targets the outer loop. A break in a switch must
/// still leave that loop, while a continue in the same switch is native C.
#[test]
fn readable_c_keeps_nested_loop_targets() {
    let u32_ = TypeId(0);
    let bool_ = TypeId(1);
    let state = Place::local(LocalId(0));
    let test = Place::local(LocalId(1));
    let read = || Operand::Read(state.clone());
    let p = Program {
        types: vec![Type::U32, Type::Bool, Type::Enum(0), Type::Unit],
        enums: vec![Enum {
            tag_values: vec![],
            name: "Step".into(),
            linkage: Linkage::Internal,
            variants: vec![
                Variant {
                    name: "Again".into(),
                    fields: vec![],
                    never: false,
                },
                Variant {
                    name: "Done".into(),
                    fields: vec![],
                    never: false,
                },
            ],
            tag: None,
            untagged: false,
            fixed: false,
        }],
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: u32_,
            locals: vec![
                Local {
                    name: "state".into(),
                    ty: u32_,
                },
                Local {
                    name: "test".into(),
                    ty: bool_,
                },
                Local {
                    name: "step".into(),
                    ty: TypeId(2),
                },
            ],
            body: Some(StmtId(14)),
            statements: vec![
                Stmt::Assign(state.clone(), Value::Use(Operand::U32(0))),
                Stmt::Assign(
                    state.clone(),
                    Value::Prim(Op::Add, Overflow::Wrapping, read(), Operand::U32(1)),
                ),
                Stmt::Assign(
                    test.clone(),
                    Value::Prim(Op::Eq, Overflow::Checked, read(), Operand::U32(1)),
                ),
                Stmt::Continue(0),
                Stmt::Loop(1, StmtId(3)),
                Stmt::Block(vec![]),
                Stmt::If(Operand::Read(test), StmtId(4), StmtId(5)),
                Stmt::Assign(Place::local(LocalId(2)), Value::Enum(0, 1, vec![])),
                Stmt::Continue(0),
                Stmt::Break(0),
                Stmt::CasePlace(
                    Place::local(LocalId(2)),
                    vec![
                        Arm {
                            variant: 0,
                            binds: vec![],
                            body: StmtId(8),
                        },
                        Arm {
                            variant: 1,
                            binds: vec![],
                            body: StmtId(9),
                        },
                    ],
                ),
                Stmt::Block(vec![StmtId(1), StmtId(2), StmtId(6), StmtId(7), StmtId(10)]),
                Stmt::Loop(0, StmtId(11)),
                Stmt::Return(read()),
                Stmt::Block(vec![StmtId(0), StmtId(12), StmtId(13)]),
            ],
        }]
        .into(),
        ..Program::default()
    };
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    for expected in [
        "while (true)",
        "goto pv_continue0;",
        "goto pv_break0;",
        "continue;",
        "Step_v1_Done",
    ] {
        assert!(c.contains(expected), "missing {expected}: {c}");
    }
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, true).unwrap(), "returns 2");
    }
}

#[test]
fn readable_c_omits_redundant_loop_and_function_tails() {
    let state = Place::local(LocalId(0));
    let test = Place::local(LocalId(1));
    let read = || Operand::Read(state.clone());
    let mut p = Program {
        types: vec![Type::U32, Type::Bool, Type::Unit],
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![
                Local {
                    name: "state".into(),
                    ty: TypeId(0),
                },
                Local {
                    name: "$t1".into(),
                    ty: TypeId(1),
                },
            ],
            body: Some(StmtId(11)),
            statements: vec![
                Stmt::Assign(state.clone(), Value::Use(Operand::U32(0))),
                Stmt::Assign(
                    test.clone(),
                    Value::Prim(Op::Eq, Overflow::Checked, read(), Operand::U32(2)),
                ),
                Stmt::Break(0),
                Stmt::Block(vec![]),
                Stmt::If(Operand::Read(test), StmtId(2), StmtId(3)),
                Stmt::Assign(
                    state.clone(),
                    Value::Prim(Op::Add, Overflow::Wrapping, read(), Operand::U32(1)),
                ),
                Stmt::Continue(0),
                Stmt::Block(vec![StmtId(6)]),
                Stmt::Block(vec![StmtId(1), StmtId(4), StmtId(5), StmtId(7)]),
                Stmt::Loop(0, StmtId(8)),
                Stmt::Return(read()),
                Stmt::Block(vec![StmtId(0), StmtId(9), StmtId(10)]),
            ],
        }]
        .into(),
        ..Program::default()
    };
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    assert!(c.contains("if (state == UINT32_C(2))"), "{c}");
    clang_accepts(&c);
    assert!(!c.contains("continue;"), "{c}");
    assert!(!c.contains("core function reached its end"), "{c}");
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, true).unwrap(), "returns 2");
    }
    p.functions[0].statements[10] = Stmt::Block(vec![]);
    let c = proverb_backend_c::emit(&p, &Default::default()).unwrap();
    assert!(
        c.contains("pv_abort(\"core function reached its end\");"),
        "{c}"
    );
}

/// GCC warns at `-O0` with the address sanitizer that control reaches the end
/// of a function after nested switches whose arms all return. The warning is
/// wrong, and the abort at the end keeps it away.
#[test]
fn nested_matches_that_all_return_compile_without_a_warning() {
    let u32_ = TypeId(0);
    let value = Place::local(LocalId(0));
    let case = |local, first, second| {
        Stmt::Case(
            Operand::Read(Place::local(LocalId(local))),
            [first, second]
                .into_iter()
                .enumerate()
                .map(|(variant, body)| Arm {
                    variant,
                    binds: vec![],
                    body: StmtId(body),
                })
                .collect(),
        )
    };
    let variant = |name: &str| Variant {
        name: name.into(),
        fields: vec![],
        never: false,
    };
    let p = Program {
        types: vec![
            Type::U32,
            Type::Pointer(u32_),
            Type::Enum(0),
            Type::Unit,
            Type::Bool,
        ],
        enums: vec![Enum {
            tag_values: vec![],
            name: "Side".into(),
            linkage: Linkage::Internal,
            variants: vec![variant("Left"), variant("Right")],
            tag: None,
            untagged: false,
            fixed: false,
        }],
        functions: vec![Function {
            name: "main".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: u32_,
            locals: [
                ("value", u32_),
                ("at", TypeId(1)),
                ("outer", TypeId(2)),
                ("inner", TypeId(2)),
            ]
            .map(|(name, ty)| Local {
                name: name.into(),
                ty,
            })
            .into(),
            body: Some(StmtId(10)),
            statements: vec![
                Stmt::Assign(value.clone(), Value::Use(Operand::U32(3))),
                Stmt::Assign(Place::local(LocalId(1)), Value::Address(value.clone())),
                Stmt::Store(LocalId(1), Operand::U32(4)),
                Stmt::Assign(Place::local(LocalId(2)), Value::Enum(0, 0, vec![])),
                Stmt::Assign(Place::local(LocalId(3)), Value::Enum(0, 1, vec![])),
                Stmt::Return(Operand::U32(1)),
                Stmt::Return(Operand::Read(value)),
                case(3, 5, 6),
                Stmt::Return(Operand::U32(2)),
                case(2, 7, 8),
                Stmt::Block([0, 1, 2, 3, 4, 9].map(StmtId).into()),
            ],
        }]
        .into(),
        ..Program::default()
    };
    for optimized in [false, true] {
        assert_eq!(run_ir_c(&p, optimized, true).unwrap(), "returns 4");
    }
}

/// Clang rejects what GCC lets pass, such as `if ((a == b))`. It is the C
/// compiler of a Mac, and it is checked here wherever it is installed.
fn clang_accepts(c: &str) {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut clang = Command::new("clang");
    clang
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .args(["-Wno-unused-function", "-fsyntax-only", "-xc", "-"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match clang.spawn() {
        Ok(child) => child,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
        Err(e) => panic!("clang: {e}"),
    };
    child.stdin.take().unwrap().write_all(c.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
