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
            align: None,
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
            untagged: false,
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
fn validates_parameter_slots_before_reading_a_static_method_signature() {
    rejected(
        |p| {
            p.functions[0].params.push(Param {
                local: LocalId(99),
                mode: Mode::Value,
                limits: None,
            });
            let ty = TypeId(p.types.len());
            p.types
                .push(Type::FnPtr(vec![(Mode::Value, TypeId(0))], TypeId(0)));
            p.statics.push(Static {
                name: "method".into(),
                ty,
                init: vec![Operand::Function(0)],
                block: None,
            });
        },
        "parameter has unknown local",
    );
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
    for of in [Operand::SizeOf, Operand::AlignOf, Operand::IsPointer] {
        rejected(
            |p| p.functions[0].statements[0] = Stmt::Return(of(TypeId(99))),
            "unknown type",
        );
    }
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
    statement(Stmt::Free(Operand::U32(0)), "needs a pointer");
    statement(
        Stmt::Assign(Place::local(LocalId(0)), Value::IsNull(Operand::U32(0))),
        "needs a pointer",
    );
    for pointer in [Value::EmptyPtr, Value::NullPtr] {
        statement(
            Stmt::Assign(Place::local(LocalId(0)), pointer),
            "an empty or null pointer requires an object pointer destination",
        );
    }
    statement(
        Stmt::Assign(
            Place::local(LocalId(1)),
            Value::PointerCast(Operand::U32(0), TypeId(4)),
        ),
        "layout casts require object pointer types",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(0)),
            Value::PointerCast(Operand::Read(Place::local(LocalId(1))), TypeId(0)),
        ),
        "layout casts require object pointer types",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(1)),
            Value::PointerCast(Operand::Read(Place::local(LocalId(1))), TypeId(999)),
        ),
        "layout casts require object pointer types",
    );
    statement(Stmt::Return(Operand::Bool(true)), "type mismatch");
    statement(
        Stmt::Return(Operand::Read(Place::local(LocalId(99)))),
        "unknown local",
    );
    statement(
        Stmt::Return(Operand::Read(Place::local(LocalId(0)).field(0))),
        "non-struct",
    );
    statement(
        Stmt::Return(Operand::Read(Place::local(LocalId(2)).field(1))),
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
        Stmt::Assign(Place::local(LocalId(0)), Value::Load(LocalId(0))),
        "requires a pointer",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Prim(
                Op::Add,
                Overflow::Checked,
                Operand::Bool(true),
                Operand::U32(1),
            ),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Address(Place::local(LocalId(0))),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(Place::local(LocalId(2)), Value::Struct(0, vec![])),
        "missing aggregate fields",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(2)),
            Value::Struct(0, vec![Operand::Bool(true)]),
        ),
        "type mismatch",
    );
    statement(
        Stmt::Assign(Place::local(LocalId(3)), Value::Enum(0, 1, vec![])),
        "unknown variant",
    );
    statement(
        Stmt::CaseMove(
            Place::local(LocalId(3)),
            vec![Arm {
                variant: 0,
                binds: vec![LocalId(0), LocalId(1)],
                body: StmtId(0),
            }],
        ),
        "case binding count differs from variant",
    );
    statement(
        Stmt::Case(
            Operand::Read(Place::local(LocalId(3))),
            vec![Arm {
                variant: 0,
                binds: vec![LocalId(0), LocalId(1)],
                body: StmtId(0),
            }],
        ),
        "case binding count differs from variant",
    );
    statement(
        Stmt::CasePlace(
            Place::local(LocalId(3)),
            vec![Arm {
                variant: 0,
                binds: vec![LocalId(0)],
                body: StmtId(0),
            }],
        ),
        "case binding count differs from variant",
    );
    statement(
        Stmt::CaseShared(
            Place::local(LocalId(3)),
            vec![Arm {
                variant: 0,
                binds: vec![LocalId(0)],
                body: StmtId(0),
            }],
        ),
        "requires a pointer",
    );
    statement(Stmt::Case(Operand::U32(1), vec![]), "case requires an enum");
    statement(
        Stmt::Case(Operand::Read(Place::local(LocalId(3))), vec![]),
        "not exhaustive",
    );
}
#[test]
fn diagnoses_call_signatures_and_parameter_storage() {
    statement(
        Stmt::Assign(Place::local(LocalId(0)), Value::Call(9, vec![])),
        "unknown function",
    );
    statement(
        Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Call(0, vec![Arg::Value(Operand::U32(1))]),
        ),
        "argument count",
    );
    rejected(
        |p| {
            p.functions[0].params = vec![Param {
                local: LocalId(0),
                mode: Mode::Shared,
                limits: None,
            }];
            p.functions[0].statements[0] = Stmt::Assign(
                Place::local(LocalId(0)),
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
                limits: None,
            }]
        },
        "unknown local",
    );
    rejected(
        |p| {
            p.functions[0].params = vec![
                Param {
                    local: LocalId(0),
                    mode: Mode::Value,
                    limits: None,
                };
                2
            ]
        },
        "duplicate parameter",
    );
}
#[test]
fn a_parameter_s_limits_fit_its_type() {
    let with = |mode, least, most| {
        let mut p = program();
        p.functions[0].params = vec![Param {
            local: LocalId(0),
            mode,
            limits: Some(Limits { least, most }),
        }];
        let options = Options::default();
        let error = Prepared::new(&p, &options).err();
        error.unwrap_or_default()
    };
    let error = "limits do not fit";
    let max = u32::MAX.into();
    assert!(!with(Mode::Value, 1, max).contains(error));
    assert!(!with(Mode::Value, 7, 7).contains(error));
    for (mode, least, most) in [
        (Mode::Shared, 1, max),
        (Mode::Value, 0, max),
        (Mode::Value, 1, max + 1),
        (Mode::Value, 8, 7),
    ] {
        let found = with(mode, least, most);
        assert!(found.contains(error), "{mode:?} {least} {most}: {found}");
    }
}
#[test]
fn shared_preparation_rechecks_runtime_foreign_representation() {
    let mut p = program();
    p.functions[0].linkage = Linkage::Export("answer".into());
    Prepared::new(&p, &Options::default()).unwrap();
    p.functions[0].params = vec![Param {
        local: LocalId(2),
        mode: Mode::Value,
        limits: None,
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

fn revised_program() -> Program {
    let mut p = program();
    p.types.extend([
        Type::Array(TypeId(0), 2),
        Type::Slice(TypeId(0)),
        Type::FnPtr(vec![], TypeId(0)),
        Type::Integer {
            bits: 8,
            signed: true,
        },
    ]);
    for (name, ty) in [("array", 6), ("slice", 7), ("function", 8), ("byte", 9)] {
        p.functions[0].locals.push(Local {
            name: name.into(),
            ty: TypeId(ty),
        });
    }
    p.statics.push(Static {
        name: "values".into(),
        ty: TypeId(6),
        init: vec![Operand::U32(1), Operand::U32(2)],
        block: None,
    });
    p
}
fn revised_rejection(change: impl FnOnce(&mut Program), expected: &str) {
    let mut p = revised_program();
    verify(&p, 2).unwrap();
    change(&mut p);
    let error = verify(&p, 2).unwrap_err();
    assert!(
        error.contains(expected),
        "expected {expected:?}, got {error:?}"
    );
}
#[test]
fn static_length_is_checked_without_expanding_the_array_type() {
    revised_rejection(
        |p| p.types[6] = Type::Array(TypeId(0), u64::from(u32::MAX)),
        "initializer length",
    );
}

#[test]
fn diagnoses_revised_runtime_representation_and_constants() {
    revised_rejection(
        |p| {
            p.types[9] = Type::Integer {
                bits: 7,
                signed: true,
            }
        },
        "integer type",
    );
    revised_rejection(
        |p| {
            p.types[9] = Type::Integer {
                bits: 32,
                signed: false,
            }
        },
        "noncanonical",
    );
    revised_rejection(
        |p| p.types[6] = Type::Array(TypeId(99), 2),
        "element must precede",
    );
    revised_rejection(
        |p| p.types[6] = Type::Array(TypeId(0), u64::from(u32::MAX) + 1),
        "array length",
    );
    revised_rejection(
        |p| p.types[8] = Type::FnPtr(vec![], TypeId(99)),
        "signature types",
    );
    for value in [-129, 128] {
        revised_rejection(
            |p| {
                p.functions[0].statements[0] = Stmt::Assign(
                    Place::local(LocalId(7)),
                    Value::Use(Operand::Integer {
                        bits: 8,
                        signed: true,
                        value: IntegerValue::Signed(value),
                    }),
                )
            },
            "out of range",
        );
    }
    revised_rejection(
        |p| p.statics[0].init.pop().map(|_| ()).unwrap(),
        "initializer length",
    );
    revised_rejection(
        |p| p.statics[0].init[0] = Operand::Read(Place::local(LocalId(0))),
        "closed constant",
    );
    revised_rejection(
        |p| p.statics[0].init[0] = Operand::Bool(true),
        "type mismatch",
    );
    revised_rejection(
        |p| {
            p.functions[0].statements[0] = Stmt::Assign(
                Place::static_(0).element(Index::Literal(0)),
                Value::Use(Operand::U32(3)),
            )
        },
        "read-only",
    );
    revised_rejection(
        |p| p.functions[0].statements[0] = Stmt::Return(Operand::Read(Place::static_(99))),
        "unknown static",
    );
}
#[test]
fn diagnoses_arrays_slices_and_indirect_call_shapes() {
    for (s, message) in [
        (
            Stmt::Assign(
                Place::local(LocalId(4)),
                Value::Array(vec![Operand::U32(1)]),
            ),
            "array literal length",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(4)),
                Value::Array(vec![Operand::U32(1), Operand::Bool(true)]),
            ),
            "type mismatch",
        ),
        (
            Stmt::Return(Operand::Read(
                Place::local(LocalId(4)).element(Index::Literal(2)),
            )),
            "out of bounds",
        ),
        (
            Stmt::Return(Operand::Read(
                Place::local(LocalId(4)).element(Index::Local(LocalId(99))),
            )),
            "unknown local",
        ),
        (
            Stmt::Return(Operand::Read(
                Place::local(LocalId(4)).element(Index::Deref(LocalId(0))),
            )),
            "requires a pointer",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(5)),
                Value::Range(
                    Place::local(LocalId(4)),
                    Index::Literal(0),
                    Index::Literal(3),
                ),
            ),
            "out of bounds",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(5)),
                Value::Range(
                    Place::local(LocalId(4)),
                    Index::Literal(2),
                    Index::Literal(1),
                ),
            ),
            "reversed literal range",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::Len(Place::local(LocalId(0)), 32),
            ),
            "length requires",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::CallPtr(Operand::U32(0), vec![]),
            ),
            "requires a function pointer",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::CallPtr(Operand::Function(99), vec![]),
            ),
            "unknown function",
        ),
        (
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::CallPtr(Operand::Function(0), vec![Arg::Value(Operand::U32(1))]),
            ),
            "argument count",
        ),
    ] {
        revised_rejection(|p| p.functions[0].statements[0] = s, message);
    }
    let mut p = revised_program();
    p.functions[0].statements[0] = Stmt::Assign(
        Place::local(LocalId(0)),
        Value::CallPtr(Operand::Function(0), vec![]),
    );
    verify(&p, 2).unwrap();
    p.functions[0].params.push(Param {
        local: LocalId(0),
        mode: Mode::Mutable,
        limits: None,
    });
    p.types[8] = Type::FnPtr(vec![(Mode::Mutable, TypeId(0))], TypeId(0));
    p.functions[0].statements[0] = Stmt::Assign(
        Place::local(LocalId(0)),
        Value::CallPtr(
            Operand::Function(0),
            vec![Arg::Mutable(Place::static_(0).element(Index::Literal(0)))],
        ),
    );
    assert!(verify(&p, 1).unwrap_err().contains("read-only"));
}
#[test]
fn taking_a_trusted_function_address_requires_its_binding() {
    let mut p = revised_program();
    let mut helper = p.functions[0].clone();
    helper.name = "helper".into();
    helper.body = None;
    helper.statements.clear();
    p.functions.push(helper);
    p.functions[0].statements[0] =
        Stmt::Assign(Place::local(LocalId(6)), Value::Use(Operand::Function(1)));
    let mut options = Options::default();
    assert_eq!(
        Prepared::new(&p, &options).err().unwrap(),
        "helper: no trusted runtime binding was supplied"
    );
    options.bindings.insert(
        "helper".into(),
        proverb_codegen::Binding::External("helper".into()),
    );
    let prepared = Prepared::new(&p, &options).unwrap();
    assert!(prepared.called().contains(&1));
}

#[test]
fn bitwise_results_keep_operand_types_and_shifts_take_integers() {
    for op in [Op::Mod, Op::Shl, Op::Shr, Op::BitAnd, Op::BitOr, Op::BitXor] {
        statement(
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::Prim(op, Overflow::Checked, Operand::U32(1), Operand::Bool(true)),
            ),
            "type mismatch",
        );
        statement(
            Stmt::Assign(
                Place::local(LocalId(0)),
                Value::Prim(
                    op,
                    Overflow::Checked,
                    Operand::Bool(true),
                    Operand::Bool(false),
                ),
            ),
            "type mismatch",
        );
        let mut p = program();
        p.functions[0].statements[0] = Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Prim(op, Overflow::Checked, Operand::U32(1), Operand::U32(1)),
        );
        verify(&p, 1).unwrap();
        p.functions[0].locals[0].ty = TypeId(1);
        p.functions[0].statements[0] = Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Prim(
                op,
                Overflow::Checked,
                Operand::Bool(true),
                Operand::Bool(false),
            ),
        );
        assert_eq!(
            verify(&p, 1).is_ok(),
            matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor)
        );
    }
}

#[test]
fn finite_integer_primitive_signatures_are_verified() {
    let mut p = program();
    let ty = TypeId(p.types.len());
    p.types.push(Type::Integer {
        bits: 64,
        signed: true,
    });
    p.functions[0].locals[0].ty = ty;
    let a = Operand::Integer {
        bits: 64,
        signed: true,
        value: IntegerValue::Signed(-1),
    };
    for op in [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Mod,
        Op::Shl,
        Op::Shr,
        Op::BitAnd,
        Op::BitOr,
        Op::BitXor,
    ] {
        let shift = matches!(op, Op::Shl | Op::Shr);
        p.functions[0].statements[0] = Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Prim(
                op,
                Overflow::Checked,
                a.clone(),
                if shift { Operand::U32(1) } else { a.clone() },
            ),
        );
        verify(&p, 1).unwrap();
        // A shift counts by an integer of any type up to 64 bits; any
        // other operation takes two operands of one type.
        p.functions[0].statements[0] = Stmt::Assign(
            Place::local(LocalId(0)),
            Value::Prim(
                op,
                Overflow::Checked,
                a.clone(),
                if shift { a.clone() } else { Operand::U32(1) },
            ),
        );
        if shift {
            verify(&p, 1).unwrap();
            p.functions[0].statements[0] = Stmt::Assign(
                Place::local(LocalId(0)),
                Value::Prim(op, Overflow::Checked, a.clone(), Operand::Bool(true)),
            );
        }
        assert!(verify(&p, 1).unwrap_err().contains("type mismatch"));
    }
}

#[test]
fn unbound_declarations_do_not_hide_bad_binding_signatures() {
    use proverb_codegen::{Binding, Interface, PreparationError};
    let mut p = program();
    for name in ["missing", "supplied"] {
        let mut helper = p.functions[0].clone();
        helper.name = name.into();
        helper.body = None;
        helper.statements.clear();
        p.functions.push(helper);
    }
    p.functions[0].statements = vec![
        Stmt::Assign(Place::local(LocalId(0)), Value::Call(1, vec![])),
        Stmt::Assign(Place::local(LocalId(0)), Value::Call(2, vec![])),
        Stmt::Return(Operand::Read(Place::local(LocalId(0)))),
        Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
    ];
    p.functions[0].body = Some(StmtId(3));
    let verified = proverb_codegen::VerifiedProgram::new(p.clone(), 1).unwrap();
    for interface in [Interface::new(&p, 1).unwrap(), verified.interface()] {
        let mut options = Options::default();
        assert!(matches!(
            Prepared::for_roots(interface, &options, &[0]),
            Err(PreparationError::MissingBinding(name)) if name == "missing"
        ));
        options.bindings.insert("supplied".into(), Binding::ReadU32);
        assert!(matches!(
            Prepared::for_roots(interface, &options, &[0]),
            Err(PreparationError::Invalid(message)) if message.contains("supplied")
        ));
    }
}

#[test]
fn focused_selections_are_pinned_and_scoped_to_the_verified_image() {
    use proverb_codegen::VerifiedProgram;
    let mut p = program();
    let mut other = p.functions[0].clone();
    other.name = "other".into();
    p.functions.push(other);
    let verified = VerifiedProgram::new(p.clone(), 1).unwrap();
    let opts = Options::default();
    let select = |roots: &[usize]| Prepared::for_roots(verified.interface(), &opts, roots).unwrap();
    let first = select(&[0]);
    assert!(!first.reused_selection());
    assert!(select(&[0]).reused_selection());
    assert!(Prepared::for_roots(verified.interface(), &opts, &[2]).is_err());
    let second = select(&[1]);
    assert!(!second.reused_selection());
    assert!(select(&[1]).reused_selection());
    assert_eq!(first.emitted_functions().collect::<Vec<_>>(), [0]);
    assert_eq!(second.emitted_functions().collect::<Vec<_>>(), [1]);
    let (fresh, _) = VerifiedProgram::publish(p.into(), Some(&verified), 1).unwrap();
    assert!(
        !Prepared::for_roots(fresh.interface(), &opts, &[1])
            .unwrap()
            .reused_selection()
    );
    assert_eq!(select(&[]).emitted_functions().count(), 0);
}

#[test]
fn a_new_image_with_equal_table_lengths_rechecks_types_before_bodies() {
    use proverb_codegen::VerifiedProgram;
    let mut p = program();
    let old = VerifiedProgram::new(p.clone(), 1).unwrap();
    // The type IDs and the reverse lookup table are identical. The field
    // now embeds its own record, making the by-value layout infinite.
    p.structs[0].fields[0].ty = TypeId(3);
    let expected = verify(&p, 1).unwrap_err();
    assert!(expected.contains("no finite layout"));
    let actual = VerifiedProgram::publish(p.into(), Some(&old), 2)
        .err()
        .unwrap();
    assert_eq!(actual, expected);
}

#[test]
fn published_bodies_depend_on_their_code_and_the_types_of_imports() {
    use proverb_codegen::VerifiedProgram;
    let mut p = program();
    let mut callee = p.functions[0].clone();
    callee.name = "callee".into();
    callee.params.push(Param {
        mode: Mode::Value,
        local: LocalId(0),
        limits: None,
    });
    p.functions.push(callee);
    p.statics.push(Static {
        name: "input".into(),
        ty: TypeId(0),
        init: vec![Operand::U32(11)],
        block: None,
    });
    p.functions[0].statements[0] = Stmt::Assign(
        Place::local(LocalId(0)),
        Value::Call(1, vec![Arg::Value(Operand::Read(Place::static_(0)))]),
    );
    let old = VerifiedProgram::new(p.clone(), 1).unwrap();
    let publish = |p: Program| VerifiedProgram::publish(p.into(), Some(&old), 3);
    let reject = |p: Program| {
        let expected = VerifiedProgram::new(p.clone(), 1).err().unwrap();
        assert_eq!(publish(p).err().unwrap(), expected);
    };
    let mut removed = p.clone();
    removed.functions.pop();
    reject(removed);
    let mut removed = p.clone();
    removed.statics.clear();
    reject(removed);
    let mut edited = p.clone();
    edited.functions[1].statements[0] = Stmt::Return(Operand::U32(17));
    assert_eq!(publish(edited.clone()).unwrap().1, 1);
    edited.functions[1].statements[0] = Stmt::Return(Operand::Bool(true));
    reject(edited);

    let mut changed = p.clone();
    changed.functions[1].locals[0].ty = TypeId(1);
    reject(changed);
    let mut changed = p.clone();
    changed.functions[1].params[0].local = LocalId(100);
    reject(changed);
    p.statics[0].init[0] = Operand::U32(12);
    assert_eq!(publish(p.clone()).unwrap().1, 2);
    p.statics[0].init[0] = Operand::Bool(false);
    reject(p.clone());
    p.statics[0].ty = TypeId(1);
    reject(p);
}

#[test]
fn relink_retains_only_bodies_with_stable_imports() {
    use proverb_codegen::VerifiedProgram;
    let mut p = program();
    let mut target = p.functions[0].clone();
    target.name = "target".into();
    p.functions.push(target);
    let mut address = p.functions[0].clone();
    address.name = "address".into();
    address.result = TypeId(p.types.len());
    p.types.push(p.functions[1].pointer_type());
    address.statements[0] = Stmt::Return(Operand::Function(1));
    p.functions.push(address);
    p.statics.push(Static {
        name: "data".into(),
        ty: TypeId(0),
        init: vec![Operand::U32(1)],
        block: None,
    });
    let old = VerifiedProgram::new(p.clone(), 1).unwrap();
    let publish = |p: Program| VerifiedProgram::publish(p.into(), Some(&old), 2);
    let reject = |p: Program| {
        let expected = VerifiedProgram::new(p.clone(), 1).err().unwrap();
        assert_eq!(publish(p).err().unwrap(), expected);
    };
    let mut extended = p.clone();
    extended.types.push(Type::Char);
    let mut extra = p.functions[0].clone();
    extra.name = "extra".into();
    extended.functions.push(extra);
    assert_eq!(publish(extended.clone()).unwrap().1, 3);
    extended.functions[3].statements[0] = Stmt::Return(Operand::Bool(false));
    reject(extended);

    let mut changed = p.clone();
    changed.statics[0].ty = TypeId(1);
    changed.statics[0].init = vec![Operand::Bool(true)];
    assert_eq!(publish(changed.clone()).unwrap().1, 3);
    changed.functions[1].params.push(Param {
        mode: Mode::Value,
        local: LocalId(0),
        limits: None,
    });
    reject(changed.clone());
    changed.functions.pop();
    assert_eq!(publish(changed).unwrap().1, 1);
    p.functions.pop();
    assert_eq!(publish(p).unwrap().1, 2);
}

#[test]
fn parallel_body_errors_keep_the_first_invalid_declaration() {
    let mut p = program();
    let mut invalid = p.functions[0].clone();
    invalid.statements[0] = Stmt::Return(Operand::Bool(true));
    for name in ["first", "middle", "last"] {
        invalid.name = name.into();
        p.functions.push(invalid.clone());
    }
    let serial = verify(&p, 1).unwrap_err();
    assert!(serial.contains("first"), "{serial}");
    for threads in [2, 4, 8] {
        assert_eq!(verify(&p, threads).unwrap_err(), serial);
    }
}

/// An arm that leaves the value alone (`core.check.case`, `V => s`) binds
/// nothing, whatever its payload holds.
#[test]
fn accepts_a_case_arm_that_binds_none_of_its_payload() {
    for binds in [vec![], vec![LocalId(0)]] {
        let mut p = program();
        p.functions[0].statements[1] = Stmt::Case(
            Operand::Read(Place::local(LocalId(3))),
            vec![Arm {
                variant: 0,
                binds,
                body: StmtId(0),
            }],
        );
        verify(&p, 1).unwrap();
    }
}

/// A static block's storage, as `static.mut.block` lays it out: the bytes and
/// the flag that says they are given out.
fn block_program() -> Program {
    let mut p = program();
    p.types.extend([
        Type::Integer {
            bits: 8,
            signed: false,
        },
        Type::Array(TypeId(6), 16),
        Type::Struct(1),
    ]);
    p.structs.push(Struct {
        name: "StaticBlock".into(),
        linkage: Linkage::Internal,
        copy: false,
        discard: false,
        has_erased_fields: true,
        align: None,
        fields: vec![
            Field {
                name: "bytes".into(),
                ty: TypeId(7),
            },
            Field {
                name: "out".into(),
                ty: TypeId(1),
            },
        ],
    });
    p.statics.push(Static {
        name: "pool".into(),
        ty: TypeId(8),
        init: vec![],
        block: Some(16),
    });
    p
}
#[test]
fn a_static_block_is_bytes_and_a_flag_at_a_power_of_two() {
    verify(&block_program(), 2).unwrap();
    let malformed: [fn(&mut Program); 6] = [
        |p| p.statics[0].block = Some(12),
        |p| p.statics[0].block = Some(0),
        |p| p.statics[0].init = vec![Operand::Bool(false)],
        |p| p.types[7] = Type::Array(TypeId(6), 0),
        |p| p.types[7] = Type::Array(TypeId(0), 16),
        |p| p.statics[0].ty = TypeId(3),
    ];
    for (case, change) in malformed.into_iter().enumerate() {
        let mut p = block_program();
        change(&mut p);
        let error = verify(&p, 2).expect_err(&format!("case {case} is accepted"));
        assert!(
            error.contains("not the storage of a static block"),
            "case {case}: {error}"
        );
    }
}
