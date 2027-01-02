//! Forms no program of the differential corpus reaches, and each bound.
//! The same programs are checked in the reference
//! (`lean/Proverb/CoreSpec/TreeRun.lean`, its last section).

use proverb_erase::{
    Function, Index, Local, LocalId, Operand, Place, Program, Proj, Stmt, StmtId, Type, TypeId,
    Value,
};
use proverb_eval::{Budget, run_main};

/// A program of one function `main` returning `u32`, with the types
/// given (`u32` is type 0) and the statements of its body in order.
fn program(types: Vec<Type>, locals: Vec<usize>, body: Vec<Stmt>) -> Program {
    let mut statements = body;
    let block = Stmt::Block((0..statements.len()).map(StmtId).collect());
    statements.push(block);
    let mut all = vec![Type::U32];
    all.extend(types);
    Program {
        types: all,
        functions: vec![Function {
            name: "main".into(),
            linkage: Default::default(),
            params: vec![],
            result: TypeId(0),
            locals: locals
                .into_iter()
                .enumerate()
                .map(|(i, t)| Local {
                    name: format!("x{i}"),
                    ty: TypeId(t),
                })
                .collect(),
            body: Some(StmtId(statements.len() - 1)),
            statements,
        }]
        .into(),
        ..Program::default()
    }
}

fn local(l: usize) -> Place {
    Place::local(LocalId(l))
}

#[test]
fn a_slice_of_a_slice_starts_where_the_outer_slice_starts() {
    let p = program(
        vec![Type::Array(TypeId(0), 5), Type::Slice(TypeId(0))],
        vec![1, 2, 2],
        vec![
            Stmt::Assign(
                local(0),
                Value::Array([1, 2, 42, 3, 5].map(Operand::U32).to_vec()),
            ),
            Stmt::Assign(
                local(1),
                Value::Range(local(0), Index::Literal(1), Index::Literal(5)),
            ),
            Stmt::Assign(
                local(2),
                Value::Range(local(1), Index::Literal(1), Index::Literal(3)),
            ),
            Stmt::Return(Operand::Read(
                local(2).then(Proj::Element(Index::Literal(0))),
            )),
        ],
    );
    assert_eq!(run_main(&p, Budget::default()), "returns 42");
}

#[test]
fn a_function_that_calls_itself_without_end_meets_a_bound() {
    let p = program(
        vec![],
        vec![0],
        vec![
            Stmt::Assign(local(0), Value::Call(0, vec![])),
            Stmt::Return(Operand::Read(local(0))),
        ],
    );
    let b = Budget::default();
    assert_eq!(run_main(&p, b), "over the bound on nested calls");
    let few = Budget { steps: 100, ..b };
    assert_eq!(run_main(&p, few), "over the bound on steps");
    let small = Budget { bytes: 400, ..b };
    assert_eq!(run_main(&p, small), "over the bound on bytes");
}

#[test]
fn even_unit_elements_reserve_storage() {
    let p = program(
        vec![Type::Unit, Type::Array(TypeId(1), 1 << 30)],
        vec![2],
        vec![
            Stmt::Assign(local(0), Value::ArrayRepeat(Operand::Unit)),
            Stmt::Return(Operand::U32(0)),
        ],
    );
    assert_eq!(run_main(&p, Budget::default()), "over the bound on bytes");
}

#[test]
fn a_size_is_the_target_s_usize() {
    use proverb_target::{Endian, PointerWidth, Target};
    // `main` returns the size of a pointer to a `u32`.
    let mut p = program(
        vec![Type::Pointer(TypeId(0))],
        vec![],
        vec![Stmt::Return(Operand::SizeOf(TypeId(1)))],
    );
    assert_eq!(run_main(&p, Budget::default()), "returns 8");
    p.target = Some(Target::new(PointerWidth::W32, Endian::Little));
    assert_eq!(run_main(&p, Budget::default()), "returns 4");
}

#[test]
fn the_bound_on_bytes_is_the_same_on_every_target() {
    use proverb_target::{Endian, PointerWidth, Target};
    // A local of three pointers holds four tree nodes: 256 bytes on any target.
    let mut p = program(
        vec![Type::Pointer(TypeId(0)), Type::Array(TypeId(1), 3)],
        vec![2],
        vec![Stmt::Return(Operand::U32(0))],
    );
    for target in [None, Some(Target::new(PointerWidth::W32, Endian::Little))] {
        p.target = target;
        let b = Budget::default();
        assert_eq!(run_main(&p, Budget { bytes: 256, ..b }), "returns 0");
        assert_eq!(
            run_main(&p, Budget { bytes: 255, ..b }),
            "over the bound on bytes"
        );
    }
}

#[test]
fn a_loop_that_never_ends_meets_the_bound_on_steps() {
    let mut p = program(vec![], vec![], vec![]);
    // The body: an empty block, a loop of it, a return, and the block of
    // the last two.
    p.functions[0].statements = vec![
        Stmt::Block(vec![]),
        Stmt::Loop(0, StmtId(0)),
        Stmt::Return(Operand::U32(0)),
        Stmt::Block(vec![StmtId(1), StmtId(2)]),
    ];
    p.functions[0].body = Some(StmtId(3));
    assert_eq!(run_main(&p, Budget::default()), "over the bound on steps");
}

#[test]
fn a_form_of_shared_code_is_refused() {
    let p = program(
        vec![Type::Integer {
            bits: 64,
            signed: false,
        }],
        vec![1],
        vec![
            Stmt::Assign(local(0), Value::SlotMark),
            Stmt::Return(Operand::U32(0)),
        ],
    );
    assert_eq!(
        run_main(&p, Budget::default()),
        "stuck: slotMark: a form of code shared between types, which this run refuses"
    );
}

/// A function with no body is the compiler's: here one that makes a struct
/// of two numbers, which `main` copies twice (three nodes each) after two calls.
#[test]
fn a_function_with_no_body_is_the_compilers() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{Host, Val, run_with};
    let mut p = program(
        vec![Type::Unit],
        vec![1, 1],
        vec![
            Stmt::Assign(local(0), Value::Call(1, vec![Arg::Value(Operand::U32(7))])),
            Stmt::Assign(local(1), Value::Use(Operand::Read(local(0)))),
            Stmt::Assign(local(0), Value::Use(Operand::Read(local(1)))),
            Stmt::Return(Operand::U32(0)),
        ],
    );
    p.functions.push(Function {
        name: "make".into(),
        linkage: Default::default(),
        params: vec![Param {
            local: LocalId(0),
            mode: Mode::Value,
            limits: None,
            apart: false,
        }],
        result: TypeId(1),
        locals: vec![Local {
            name: "x".into(),
            ty: TypeId(0),
        }],
        body: None,
        statements: vec![],
    });
    struct Make;
    impl Host for Make {
        fn call(&mut self, function: usize, args: Vec<Val>) -> Option<Result<Val, String>> {
            assert_eq!(args, [Val::Int(7)]);
            (function == 1).then_some(Ok(Val::Struct(vec![Val::Int(3), Val::Int(7)])))
        }
    }
    assert_eq!(
        run_main(&p, Budget::default()),
        "stuck: a call of make, which has no body"
    );
    let b = Budget::default();
    let (result, used) = run_with(&p, 0, vec![], b, &mut Make);
    assert_eq!(result, Ok(Val::Int(0)));
    assert_eq!(used.steps, 8);
}

#[test]
fn charge_live_callers_and_aggregate_reads_at_the_boundary() {
    use proverb_eval::{run, run_main_counted};
    let mut p = program(
        vec![Type::Array(TypeId(0), 2)],
        vec![0],
        vec![
            Stmt::Assign(local(0), Value::Call(1, vec![])),
            Stmt::Return(Operand::Read(local(0))),
        ],
    );
    let mut helper = program(
        vec![Type::Array(TypeId(0), 2)],
        vec![1],
        vec![
            Stmt::Assign(
                local(0),
                Value::Array(vec![Operand::U32(7), Operand::U32(9)]),
            ),
            Stmt::Assign(local(0), Value::Use(Operand::Read(local(0)))),
            Stmt::Return(Operand::Read(local(0).element(Index::Literal(1)))),
        ],
    )
    .functions[0]
        .clone();
    helper.name = "helper".into();
    p.functions.push(helper);
    let b = Budget {
        steps: 5,
        bytes: 256,
        depth: 2,
    };
    assert_eq!(run_main_counted(&p, b), ("returns 9".into(), b));
    assert_eq!(
        run_main(&p, Budget { steps: 4, ..b }),
        "over the bound on steps"
    );
    assert_eq!(
        run_main(&p, Budget { bytes: 255, ..b }),
        "over the bound on bytes"
    );
    assert_eq!(
        run_main(&p, Budget { depth: 1, ..b }),
        "over the bound on nested calls"
    );
    assert_eq!(
        run_main_counted(
            &p,
            Budget {
                steps: 6,
                bytes: 257,
                depth: 3
            }
        ),
        ("returns 9".into(), b)
    );
    assert_eq!(run(&p, 0, Budget::default()).1, b);
}

#[test]
fn a_static_variant_contains_an_array() {
    use proverb_erase::{Enum, Static, Variant};
    let place = Place::static_(0)
        .then(Proj::Payload {
            variant: 0,
            field: 0,
        })
        .element(Index::Literal(1));
    let mut p = program(
        vec![Type::Array(TypeId(0), 2), Type::Enum(0)],
        vec![],
        vec![Stmt::Return(Operand::Read(place))],
    );
    p.enums.push(Enum {
        name: "E".into(),
        linkage: Default::default(),
        untagged: false,
        fixed: false,
        tag: None,
        tag_values: vec![],
        variants: vec![Variant {
            never: false,
            name: "Pair".into(),
            fields: vec![TypeId(1)],
        }],
    });
    p.statics.push(Static {
        name: "a".into(),
        ty: TypeId(2),
        init: vec![Operand::U32(23), Operand::U32(42)],
        variants: vec![0],
    });
    assert_eq!(run_main(&p, Budget::default()), "returns 42");
    p.statics[0].variants[0] = 1;
    assert_eq!(
        run_main(&p, Budget::default()),
        "stuck: no such static variant"
    );
}

#[test]
fn an_abort_and_a_resource_limit_have_distinct_outcomes() {
    let p = program(vec![], vec![], vec![Stmt::Abort]);
    assert_eq!(run_main(&p, Budget::default()), "aborts");
    assert_eq!(
        run_main(
            &p,
            Budget {
                steps: 0,
                ..Budget::default()
            }
        ),
        "over the bound on steps"
    );
}

#[test]
fn raw_memory_operations_are_refused_before_access() {
    let arg = Operand::U32(1);
    for (operation, name) in [
        (Value::TryAlloc(arg.clone(), arg.clone()), "tryAlloc"),
        (Value::PointerAddress(arg.clone()), "pointerAddress"),
        (Value::PointerTag(arg.clone(), arg.clone()), "pointerTag"),
        (
            Value::PointerClear(arg.clone(), arg.clone()),
            "pointerClear",
        ),
        (Value::NullPtr, "nullPtr"),
        (Value::EmptyPtr, "emptyPtr"),
        (Value::IsNull(arg.clone()), "isNull"),
    ] {
        let p = program(vec![], vec![0], vec![Stmt::Assign(local(0), operation)]);
        assert!(matches!(proverb_eval::Prepared::new(&p, 0, |_| false),
            Err(proverb_eval::Stop::Stuck(reason)) if reason.ends_with(name)));
        assert_eq!(run_main(&p, Budget::default()), format!("stuck: {name}"));
    }
    for (stmt, name) in [
        (
            Stmt::CopyBytes(arg.clone(), arg.clone(), arg.clone()),
            "copyBytes",
        ),
        (Stmt::Free(arg.clone()), "free"),
        (
            Stmt::MoveBytes(arg.clone(), arg.clone(), arg.clone()),
            "moveBytes",
        ),
        (
            Stmt::SetBytes(arg.clone(), arg.clone(), arg.clone()),
            "setBytes",
        ),
    ] {
        let p = program(vec![], vec![], vec![stmt]);
        assert!(matches!(proverb_eval::Prepared::new(&p, 0, |_| false),
            Err(proverb_eval::Stop::Stuck(reason)) if reason.ends_with(name)));
        assert_eq!(run_main(&p, Budget::default()), format!("stuck: {name}"));
    }
}

#[test]
fn admission_checks_direct_calls_in_every_arm() {
    use proverb_eval::{Prepared, Stop};
    let mut p = program(
        vec![],
        vec![0],
        vec![
            Stmt::Return(Operand::U32(42)),
            Stmt::Assign(local(0), Value::Call(1, vec![])),
            Stmt::If(Operand::Bool(true), StmtId(0), StmtId(1)),
        ],
    );
    p.functions[0].body = Some(StmtId(2));
    let mut helper = program(
        vec![],
        vec![0],
        vec![
            Stmt::Assign(local(0), Value::Call(2, vec![])),
            Stmt::Return(Operand::U32(0)),
        ],
    )
    .functions[0]
        .clone();
    helper.name = "helper".into();
    let mut other = program(vec![], vec![], vec![Stmt::Free(Operand::U32(0))]).functions[0].clone();
    other.name = "other".into();
    p.functions.push(helper);
    p.functions.push(other);
    assert_eq!(run_main(&p, Budget::default()), "returns 42");
    assert!(matches!(Prepared::new(&p, 0, |_| false),
        Err(Stop::Stuck(reason)) if reason.contains("free")));
    p.functions[1].statements[0] = Stmt::End(LocalId(0));
    assert!(Prepared::new(&p, 0, |_| false).is_ok());
    p.functions[1].linkage = proverb_erase::Linkage::C;
    assert!(matches!(Prepared::new(&p, 0, |_| true),
        Err(Stop::Stuck(reason)) if reason.contains("foreign")));
}

#[test]
fn admission_rejects_effects_even_after_a_return() {
    use proverb_erase::Order;
    use proverb_eval::{Prepared, Stop};
    for (effect, name) in [
        (Stmt::Fence(Order::SeqCst), "atomic"),
        (
            Stmt::Assign(local(0), Value::JoinThread(Operand::U32(0))),
            "thread",
        ),
    ] {
        let mut p = program(
            vec![],
            vec![0],
            vec![Stmt::Return(Operand::U32(42)), effect],
        );
        assert!(matches!(Prepared::new(&p, 0, |_| false),
            Err(Stop::Stuck(reason)) if reason.contains(name)));
        p.functions[0].statements[1] = Stmt::Start(LocalId(0));
        assert!(Prepared::new(&p, 0, |_| false).is_ok());
    }
}

#[test]
fn moved_arguments_read_the_same_value_at_the_same_cost() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::run_main_counted;
    let mut p = program(
        vec![],
        vec![0, 0],
        vec![
            Stmt::Start(LocalId(0)),
            Stmt::Assign(local(0), Value::Use(Operand::U32(42))),
            Stmt::Assign(local(1), Value::Call(1, vec![Arg::Moved(local(0))])),
            Stmt::End(LocalId(0)),
            Stmt::Return(Operand::Read(local(1))),
        ],
    );
    let mut f =
        program(vec![], vec![0], vec![Stmt::Return(Operand::Read(local(0)))]).functions[0].clone();
    f.name = "identity".into();
    f.params.push(Param {
        local: LocalId(0),
        mode: Mode::Value,
        limits: None,
        apart: false,
    });
    p.functions.push(f);
    let moved = run_main_counted(&p, Budget::default());
    assert_eq!(moved.0, "returns 42");
    p.functions[0].statements[2] = Stmt::Assign(
        local(1),
        Value::Call(1, vec![Arg::Value(Operand::Read(local(0)))]),
    );
    assert_eq!(moved, run_main_counted(&p, Budget::default()));
}

#[test]
fn supplied_identities_are_checked_once_and_each_invocation_has_its_own_budget() {
    use proverb_eval::{Bound, Host, Prepared, Stop, Val};
    let mut p = program(
        vec![],
        vec![0],
        vec![
            Stmt::Assign(local(0), Value::Call(1, vec![])),
            Stmt::Return(Operand::Read(local(0))),
        ],
    );
    let mut f = p.functions[0].clone();
    f.body = None;
    f.statements.clear();
    f.locals.clear();
    f.name = "make".into();
    p.functions.push(f.clone());
    p.functions.push(f);
    assert!(Prepared::new(&p, 0, |g| g == 2).is_err());
    let mut checks = 0;
    let prepared = Prepared::new(&p, 0, |g| {
        checks += 1;
        g == 1
    })
    .unwrap();
    struct Supply(u128);
    impl Host for Supply {
        fn call(&mut self, g: usize, args: Vec<Val>) -> Option<Result<Val, String>> {
            assert_eq!(g, 1);
            assert!(args.is_empty());
            Some(Ok(Val::Int(self.0)))
        }
    }
    let b = Budget {
        steps: 2,
        ..Budget::default()
    };
    assert_eq!(
        prepared
            .evaluate(vec![], Budget { steps: 1, ..b }, &mut Supply(1))
            .0,
        Err(Stop::Over(Bound::Steps))
    );
    for i in 0..1024 {
        let (result, used) = prepared.evaluate(vec![], b, &mut Supply(i));
        assert_eq!(result, Ok(Val::Int(i)));
        assert_eq!(used.steps, 2);
    }
    assert_eq!(checks, 1);
}

#[test]
fn only_a_cast_to_the_same_pointer_type_preserves_a_place() {
    use proverb_eval::Prepared;
    for (ty, ok) in [(TypeId(1), true), (TypeId(3), false)] {
        let p = program(
            vec![
                Type::Pointer(TypeId(0)),
                Type::Bool,
                Type::Pointer(TypeId(2)),
            ],
            vec![0, 1, ty.0],
            vec![
                Stmt::Assign(local(0), Value::Use(Operand::U32(42))),
                Stmt::Assign(local(1), Value::Address(local(0))),
                Stmt::Assign(local(2), Value::PointerCast(Operand::Read(local(1)), ty)),
                Stmt::Return(Operand::Read(local(2).then(Proj::Deref))),
            ],
        );
        assert_eq!(Prepared::new(&p, 0, |_| false).is_ok(), ok);
        assert_eq!(
            run_main(&p, Budget::default()),
            if ok {
                "returns 42"
            } else {
                "stuck: pointerCast"
            }
        );
    }
}

#[test]
fn a_shift_count_has_its_own_sign() {
    use proverb_erase::{IntegerValue, Op, Overflow};
    for bits in [8, 32, 128] {
        for op in [Op::Shl, Op::Shr] {
            let negative = Operand::Integer {
                bits,
                signed: true,
                value: IntegerValue::Signed(-1),
            };
            let p = program(
                vec![],
                vec![0],
                vec![
                    Stmt::Assign(
                        local(0),
                        Value::Prim(op, Overflow::Wrapping, Operand::U32(5), negative),
                    ),
                    Stmt::Return(Operand::Read(local(0))),
                ],
            );
            assert_eq!(run_main(&p, Budget::default()), "aborts");
        }
    }
}

#[test]
fn copying_payload_free_variants_and_repeating_empty_arrays_costs_every_node() {
    use proverb_erase::{Enum, Variant};
    use proverb_eval::{Bound, Stop, run};
    let mut p = program(
        vec![
            Type::Enum(0),
            Type::Array(TypeId(1), 100),
            Type::Array(TypeId(2), 100),
        ],
        vec![1, 2, 3],
        vec![
            Stmt::Assign(local(0), Value::Enum(0, 0, vec![])),
            Stmt::Assign(local(1), Value::ArrayRepeat(Operand::Read(local(0)))),
            Stmt::Assign(local(2), Value::ArrayRepeat(Operand::Read(local(1)))),
            Stmt::Return(Operand::U32(42)),
        ],
    );
    p.enums.push(Enum {
        name: "E".into(),
        linkage: Default::default(),
        untagged: false,
        fixed: false,
        tag: None,
        tag_values: vec![],
        variants: vec![Variant {
            never: false,
            name: "A".into(),
            fields: vec![],
        }],
    });
    let b = Budget::default();
    let (r, cost) = run(&p, 0, b);
    assert!(r.is_ok());
    assert_eq!(cost.bytes, (1 + 101 + 10101) * 64);
    assert_eq!(cost.steps, 1 + 1 + 100 + 101 + 10100);
    assert_eq!(
        run(
            &p,
            0,
            Budget {
                steps: cost.steps - 2,
                ..b
            }
        )
        .0,
        Err(Stop::Over(Bound::Steps))
    );
    p.functions[0].statements[2] = Stmt::Assign(local(1), Value::Use(Operand::Read(local(1))));
    assert_eq!(run(&p, 0, b).1.steps, cost.steps - 10100);
}

#[test]
fn a_static_is_bounded_before_building_and_before_copying() {
    use proverb_erase::Static;
    use proverb_eval::{Bound, NoHost, Prepared, Stop};
    let mut p = program(
        vec![Type::Unit, Type::Array(TypeId(1), 1 << 30)],
        vec![],
        vec![Stmt::Return(Operand::U32(0))],
    );
    p.statics.push(Static {
        name: "huge".into(),
        ty: TypeId(2),
        init: vec![],
        variants: vec![],
    });
    let plan = Prepared::new(&p, 0, |_| false).unwrap();
    assert_eq!(
        plan.evaluate(vec![], Budget::default(), &mut NoHost).1,
        Budget {
            steps: 1,
            bytes: 0,
            depth: 1
        }
    );
    p.functions[0].statements[0] = Stmt::Return(Operand::Address(0));
    assert!(matches!(
        Prepared::new(&p, 0, |_| false),
        Err(Stop::Over(Bound::Bytes))
    ));
    p.types[2] = Type::Array(TypeId(1), 8);
    p.statics[0].init = vec![Operand::Unit; 8];
    let plan = Prepared::new(&p, 0, |_| false).unwrap();
    for (b, limit) in [
        (
            Budget {
                steps: 8,
                ..Budget::default()
            },
            Bound::Steps,
        ),
        (
            Budget {
                bytes: 575,
                ..Budget::default()
            },
            Bound::Bytes,
        ),
    ] {
        assert_eq!(
            plan.evaluate(vec![], b, &mut NoHost).0,
            Err(Stop::Over(limit))
        );
    }
}

#[test]
fn old_references_cannot_use_a_later_calls_slot() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{NoHost, Prepared, Stop};
    let mut p = program(
        vec![Type::Pointer(TypeId(0))],
        vec![1, 0],
        vec![
            Stmt::Assign(local(0), Value::Call(1, vec![])),
            Stmt::Assign(
                local(1),
                Value::Call(2, vec![Arg::Value(Operand::Read(local(0)))]),
            ),
            Stmt::Return(Operand::Read(local(1))),
        ],
    );
    let mut f = program(
        vec![],
        vec![0, 1],
        vec![
            Stmt::Assign(local(1), Value::Address(local(0))),
            Stmt::Return(Operand::Read(local(1))),
        ],
    )
    .functions[0]
        .clone();
    f.name = "ended".into();
    f.result = TypeId(1);
    p.functions.push(f);
    let deref = local(1).then(Proj::Deref);
    let mut h = program(
        vec![],
        vec![0, 1],
        vec![
            Stmt::Assign(local(0), Value::Use(Operand::U32(55))),
            Stmt::Return(Operand::Read(deref.clone())),
            Stmt::Return(Operand::Read(local(0))),
        ],
    )
    .functions[0]
        .clone();
    h.name = "reuse".into();
    h.params.push(Param {
        local: LocalId(1),
        mode: Mode::Value,
        limits: None,
        apart: false,
    });
    p.functions.push(h);
    for access in [
        Stmt::Return(Operand::Read(deref.clone())),
        Stmt::Assign(deref, Value::Use(Operand::U32(42))),
    ] {
        p.functions[2].statements[1] = access;
        let plan = Prepared::new(&p, 0, |_| false).unwrap();
        assert!(
            matches!(plan.evaluate(vec![],Budget::default(),&mut NoHost).0,Err(Stop::Stuck(s)) if s.contains("ended"))
        );
    }
}

#[test]
fn deeply_nested_statements_and_types_stop_at_the_limit() {
    use proverb_eval::{Bound, NoHost, Prepared, Stop};
    let mut p = program(
        vec![],
        vec![0],
        vec![Stmt::Assign(local(0), Value::Call(0, vec![]))],
    );
    let f = &mut p.functions[0];
    for i in 1..3001 {
        f.statements.push(Stmt::Block(vec![StmtId(i)]));
        f.body = Some(StmtId(i + 1));
    }
    let plan = Prepared::new(&p, 0, |_| false).unwrap();
    assert_eq!(
        plan.evaluate(vec![], Budget::default(), &mut NoHost).0,
        Err(Stop::Over(Bound::Depth))
    );
    for i in 0..3000 {
        p.types.push(Type::Array(TypeId(i), 1));
    }
    assert!(Prepared::new(&p, 0, |_| false).is_ok());
    p.functions[0].locals[0].ty = TypeId(3000);
    assert!(matches!(
        Prepared::new(&p, 0, |_| false),
        Err(Stop::Over(Bound::Depth))
    ));
}

#[test]
fn admission_follows_addresses_to_writable_statics() {
    use proverb_erase::{Static, Struct};
    use proverb_eval::{Prepared, Stop};
    let mut p = program(
        vec![Type::Struct(0), Type::Pointer(TypeId(1))],
        vec![],
        vec![Stmt::Return(Operand::Read(Place::static_(0)))],
    );
    p.structs.push(Struct {
        name: "Cell".into(),
        linkage: Default::default(),
        copy: false,
        discard: true,
        has_erased_fields: false,
        foreign: false,
        align: None,
        shared_writes: true,
        fixed: false,
        numbers: vec![],
        fields: vec![],
    });
    p.statics.push(Static {
        name: "p".into(),
        ty: TypeId(2),
        init: vec![Operand::Address(1)],
        variants: vec![],
    });
    p.statics.push(Static {
        name: "cell".into(),
        ty: TypeId(1),
        init: vec![],
        variants: vec![],
    });
    p.functions[0].result = TypeId(2);
    assert!(matches!(Prepared::new(&p,0,|_|false),Err(Stop::Stuck(s)) if s.contains("writable")));
    p.structs[0].shared_writes = false;
    assert!(Prepared::new(&p, 0, |_| false).is_ok());
}

#[test]
fn address_queries_fail_in_admission_and_at_execution() {
    use proverb_erase::{Op, Overflow};
    use proverb_eval::{Host, Prepared, Stop, Val, run_with};
    struct Supply;
    impl Host for Supply {
        fn call(&mut self, _: usize, _: Vec<Val>) -> Option<Result<Val, String>> {
            Some(Ok(Val::Bool(true)))
        }
    }
    let ptr = Operand::Read(local(1));
    for value in [
        Value::Prim(Op::Eq, Overflow::Proved, ptr.clone(), ptr.clone()),
        Value::Prim(
            Op::Ne,
            Overflow::Proved,
            Operand::Function(0),
            Operand::Function(0),
        ),
        Value::Convert(Overflow::Proved, ptr, TypeId(0)),
        Value::Convert(Overflow::Proved, Operand::U32(1), TypeId(1)),
    ] {
        let p = program(
            vec![Type::Pointer(TypeId(0))],
            vec![0, 1],
            vec![
                Stmt::Assign(local(1), Value::Address(local(0))),
                Stmt::Assign(local(0), value),
                Stmt::Return(Operand::Read(local(0))),
            ],
        );
        assert!(Prepared::new(&p, 0, |_| true).is_err());
        assert!(matches!(
            run_with(&p, 0, vec![], Budget::default(), &mut Supply).0,
            Err(Stop::Stuck(_))
        ));
    }
    // Only the resolved identity in the caller's allow list matters.
    let mut p = program(vec![Type::Bool], vec![], vec![]);
    p.functions[0].body = None;
    p.functions[0].result = TypeId(1);
    p.functions[0].name = "arch::has_avx2".into();
    assert!(Prepared::new(&p, 0, |_| false).is_err());
    p.functions[0].name = "supplied_bool".into();
    let plan = Prepared::new(&p, 0, |g| g == 0).unwrap();
    assert_eq!(
        plan.evaluate(vec![], Budget::default(), &mut Supply).0,
        Ok(Val::Bool(true))
    );
}

#[test]
fn supplied_shared_arguments_are_charged_before_the_host_runs() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{Bound, Host, Prepared, Stop, Val};
    let mut p = program(
        vec![Type::Array(TypeId(0), 100)],
        vec![1, 0],
        vec![
            Stmt::Assign(local(0), Value::ArrayRepeat(Operand::U32(7))),
            Stmt::Assign(local(1), Value::Call(1, vec![Arg::Shared(local(0))])),
            Stmt::Return(Operand::Read(local(1))),
        ],
    );
    let mut f = p.functions[0].clone();
    f.name = "len".into();
    f.body = None;
    f.statements.clear();
    f.params = vec![Param {
        local: LocalId(0),
        mode: Mode::Shared,
        limits: None,
        apart: false,
    }];
    p.functions.push(f);
    struct Length(bool);
    impl Host for Length {
        fn call(&mut self, _: usize, args: Vec<Val>) -> Option<Result<Val, String>> {
            self.0 = true;
            let Val::Array(a) = &args[0] else {
                panic!("expected an array")
            };
            Some(Ok(Val::Int(a.len() as u128)))
        }
    }
    let plan = Prepared::new(&p, 0, |g| g == 1).unwrap();
    let mut host = Length(false);
    let budget = Budget {
        steps: 200,
        ..Budget::default()
    };
    assert_eq!(
        plan.evaluate(vec![], budget, &mut host).0,
        Err(Stop::Over(Bound::Steps))
    );
    assert!(!host.0);
    assert_eq!(
        plan.evaluate(vec![], Budget::default(), &mut host).0,
        Ok(Val::Int(100))
    );
    assert!(host.0);
}

#[test]
fn nested_repeats_of_empty_structs_are_bounded_before_expansion() {
    use proverb_erase::Struct;
    use proverb_eval::{Bound, Stop, run};
    let mut p = program(
        vec![
            Type::Struct(0),
            Type::Array(TypeId(1), 5000),
            Type::Array(TypeId(2), 5000),
        ],
        vec![1, 2, 3],
        vec![
            Stmt::Assign(local(0), Value::Struct(0, vec![])),
            Stmt::Assign(local(1), Value::ArrayRepeat(Operand::Read(local(0)))),
            Stmt::Assign(local(2), Value::ArrayRepeat(Operand::Read(local(1)))),
            Stmt::Return(Operand::U32(0)),
        ],
    );
    p.structs.push(Struct {
        name: "S".into(),
        linkage: Default::default(),
        copy: true,
        discard: true,
        has_erased_fields: false,
        foreign: false,
        align: None,
        shared_writes: false,
        fixed: false,
        numbers: vec![],
        fields: vec![],
    });
    assert_eq!(
        run(&p, 0, Budget::default()).0,
        Err(Stop::Over(Bound::Bytes))
    );
    p.types[3] = Type::Array(TypeId(2), 20);
    assert_eq!(
        run(
            &p,
            0,
            Budget {
                steps: 20000,
                ..Budget::default()
            }
        )
        .0,
        Err(Stop::Over(Bound::Steps))
    );
}

#[test]
fn all_512_calls_fit_with_thirty_nested_statements_each() {
    use proverb_eval::{Bound, NoHost, Prepared, Stop, Val};
    let mut p = program(vec![], vec![0], vec![]);
    for i in 0..512 {
        let mut f = p.functions[0].clone();
        f.name = format!("f{i}");
        f.statements = vec![
            if i == 511 {
                Stmt::Return(Operand::U32(7))
            } else {
                Stmt::Assign(local(0), Value::Call(i + 1, vec![]))
            },
            Stmt::Return(Operand::Read(local(0))),
            Stmt::Block(vec![StmtId(0), StmtId(1)]),
        ];
        for j in 2..31 {
            f.statements.push(Stmt::Block(vec![StmtId(j)]));
        }
        f.body = Some(StmtId(31));
        if i == 0 {
            p.functions[0] = f;
        } else {
            p.functions.push(f);
        }
    }
    let eval = |p: &Program| {
        Prepared::new(p, 0, |_| false)
            .unwrap()
            .evaluate(vec![], Budget::default(), &mut NoHost)
    };
    let (answer, used) = eval(&p);
    assert_eq!(answer, Ok(Val::Int(7)));
    assert_eq!(used.depth, 512);
    for f in p.functions.iter_mut() {
        for j in 31..33 {
            f.statements.push(Stmt::Block(vec![StmtId(j)]));
        }
        f.body = Some(StmtId(33));
    }
    assert_eq!(eval(&p).0, Err(Stop::Over(Bound::Depth)));
}

#[test]
fn storing_a_callback_does_not_admit_its_body() {
    use proverb_erase::Static;
    use proverb_eval::{NoHost, Prepared, Stop, Val};
    for source in [Operand::Function(1), Operand::Read(Place::static_(0))] {
        let mut p = program(
            vec![Type::FnPtr(vec![], TypeId(0))],
            vec![1, 0],
            vec![
                Stmt::Assign(local(0), Value::Use(source)),
                Stmt::Return(Operand::Read(local(0))),
            ],
        );
        p.functions[0].result = TypeId(1);
        p.statics.push(Static {
            name: "cb".into(),
            ty: TypeId(1),
            init: vec![Operand::Function(1)],
            variants: vec![],
        });
        let mut callback = program(
            vec![],
            vec![],
            vec![
                Stmt::Fence(proverb_erase::Order::SeqCst),
                Stmt::Return(Operand::U32(7)),
            ],
        )
        .functions[0]
            .clone();
        callback.name = "table".into();
        p.functions.push(callback);
        let eval = |p: &Program| {
            Prepared::new(p, 0, |_| false)
                .unwrap()
                .evaluate(vec![], Budget::default(), &mut NoHost)
                .0
        };
        assert_eq!(eval(&p), Ok(Val::Fn(1)));
        p.functions[0].result = TypeId(0);
        p.functions[0].statements[1] =
            Stmt::Assign(local(1), Value::CallPtr(Operand::Read(local(0)), vec![]));
        assert_eq!(
            eval(&p),
            Err(Stop::Stuck("call outside the admitted code".into()))
        );
    }
}

#[test]
fn static_slots_keep_their_identities_across_gaps() {
    use proverb_erase::Static;
    let mut p = program(
        vec![Type::Pointer(TypeId(0))],
        vec![],
        vec![Stmt::Return(Operand::Read(
            Place::static_(1).then(Proj::Deref),
        ))],
    );
    for i in 0..4 {
        p.statics.push(Static {
            name: format!("s{i}"),
            ty: TypeId(0),
            init: vec![Operand::U32(39 + i)],
            variants: vec![],
        });
    }
    p.statics[1].ty = TypeId(1);
    // Only IDs 1 and 3 are reached, in slots 0 and 1 respectively.
    p.statics[1].init = vec![Operand::Address(3)];
    assert_eq!(run_main(&p, Budget::default()), "returns 42");
    p.statics[1].init = vec![Operand::Address(2)];
    assert_eq!(run_main(&p, Budget::default()), "returns 41");
}

#[test]
fn offset_uses_the_target_layout_even_in_a_static() {
    use proverb_erase::{Field, Static, Struct};
    use proverb_target::{Endian, PointerWidth, Target};
    let mut p = program(
        vec![Type::Bool, Type::Pointer(TypeId(0)), Type::Struct(0)],
        vec![],
        vec![Stmt::Return(Operand::Read(Place::static_(0)))],
    );
    p.structs.push(Struct {
        name: "Record".into(),
        linkage: Default::default(),
        copy: false,
        discard: true,
        has_erased_fields: false,
        foreign: false,
        align: None,
        shared_writes: false,
        fixed: false,
        numbers: vec![],
        fields: vec![
            Field {
                name: "flag".into(),
                ty: TypeId(1),
            },
            Field {
                name: "ptr".into(),
                ty: TypeId(2),
            },
        ],
    });
    p.statics.push(Static {
        name: "offset".into(),
        ty: TypeId(0),
        init: vec![Operand::OffsetOf(TypeId(3), 1)],
        variants: vec![],
    });
    for (width, after_word) in [
        (PointerWidth::W64, "returns 8"),
        (PointerWidth::W32, "returns 4"),
    ] {
        p.target = Some(Target::new(width, Endian::Little));
        // Field indices stay in declaration order when the pointer moves first.
        for (fixed, offsets) in [
            (false, [after_word, "returns 0"]),
            (true, ["returns 0", after_word]),
        ] {
            p.structs[0].fixed = fixed;
            for (field, expected) in offsets.into_iter().enumerate() {
                p.statics[0].init[0] = Operand::OffsetOf(TypeId(3), field);
                assert_eq!(run_main(&p, Budget::default()), expected);
            }
        }
    }
}

#[test]
fn slice_data_points_at_the_first_element_without_retyping_it() {
    use proverb_eval::{NoHost, Prepared, Stop, Val};
    let mut p = program(
        vec![
            Type::Array(TypeId(0), 2),
            Type::Slice(TypeId(0)),
            Type::Pointer(TypeId(0)),
        ],
        vec![1, 2, 3],
        vec![
            Stmt::Assign(
                local(0),
                Value::Array(vec![Operand::U32(7), Operand::U32(42)]),
            ),
            Stmt::Assign(
                local(1),
                Value::Range(local(0), Index::Literal(1), Index::Literal(2)),
            ),
            Stmt::Assign(local(2), Value::SliceData(local(1))),
            Stmt::Return(Operand::Read(local(2).then(Proj::Deref))),
        ],
    );
    let plan = Prepared::new(&p, 0, |_| false).unwrap();
    assert_eq!(
        plan.evaluate(vec![], Budget::default(), &mut NoHost).0,
        Ok(Val::Int(42))
    );
    p.types[3] = Type::Pointer(TypeId(1));
    assert!(
        matches!(Prepared::new(&p, 0, |_| false), Err(Stop::Stuck(reason)) if reason.ends_with("pointerCast"))
    );
    assert_eq!(run_main(&p, Budget::default()), "stuck: pointerCast");
}
