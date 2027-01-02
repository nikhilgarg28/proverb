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
    assert_eq!(run_main(&p, Budget::default()), "returns 8");
    p.target = Some(Target::new(PointerWidth::W32, Endian::Little));
    assert_eq!(run_main(&p, Budget::default()), "returns 4");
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

#[test]
fn share_the_computed_expression_but_charge_every_logical_copy() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, Expansion, Expressions, Quote},
    };
    // quad(e) = { let t = twice(e); quote(t, t) }
    // twice(e) = quote(e, e). The constructor has no body.
    let read = |i| Arg::Value(Operand::Read(local(i)));
    let pair = |i| Stmt::Assign(local(1), Value::Call(2, vec![read(i), read(i)]));
    let ret = Stmt::Return(Operand::Read(local(1)));
    let param = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
        apart: false,
    };
    let mut p = program(
        vec![],
        vec![0, 0],
        vec![
            Stmt::Assign(local(1), Value::Call(1, vec![read(0)])),
            pair(1),
            ret.clone(),
        ],
    );
    // A stand-in for the zero-sized code handle in a checked program.
    p.types[0] = Type::Unit;
    p.functions[0].params.push(param(0));
    let mut helper = program(vec![], vec![0, 0], vec![pair(0), ret]).functions[0].clone();
    helper.params.push(param(0));
    helper.name = "twice".into();
    p.functions.push(helper.clone());
    let mut make = helper;
    make.name = "quote".into();
    make.params.push(param(1));
    make.body = None;
    make.statements.clear();
    p.functions.push(make.clone());
    p.functions.push(make);
    let quote = Quote {
        function: 2,
        template: 17,
        holes: 2,
    };
    for invalid in [
        Quote {
            function: 3,
            ..quote
        }, // same name, different declaration
        Quote {
            function: 1,
            holes: 1,
            ..quote
        },
        Quote { holes: 1, ..quote },
    ] {
        assert!(
            Expressions::new(p.clone(), &[invalid])
                .and_then(|module| module.entry(0).map(|_| ()))
                .is_err()
        );
    }
    assert!(Expressions::new(p.clone(), &[quote, quote]).is_err());
    let module = Expressions::new(p.clone(), &[quote]).unwrap();
    assert!(module.entry(2).is_err());
    assert!(module.entry(4).is_err());
    let prepared = module.entry(0).unwrap();
    let expected = Expansion {
        inputs: 1,
        applications: vec![
            Application::Quote {
                template: 17,
                splices: Box::new([0, 0]),
            },
            Application::Quote {
                template: 17,
                splices: Box::new([1, 1]),
            },
        ],
        result: 2,
    };
    // Four calls. Read the argument three times (one scalar each), the
    // inner quote three times (three each), and the outer once (seven).
    let exact = Budget {
        steps: 4 + 3 + 9 + 7,
        bytes: 4 * 64,
        depth: 2,
    };
    // The same entry and bounds run in Reference/MacroRunTests.lean.
    assert_eq!(
        prepared.expand(Budget { depth: 1, ..exact }).0,
        Err(Stop::Over(Bound::Depth))
    );
    assert_eq!(
        prepared
            .expand(Budget {
                steps: exact.steps - 1,
                ..exact
            })
            .0,
        Err(Stop::Over(Bound::Steps))
    );
    for _ in 0..128 {
        let (actual, used) = prepared.expand(exact);
        assert_eq!(actual.as_ref(), Ok(&expected));
        assert_eq!(used, exact);
    }
    // The helper sees the same constructor but has its own root. An
    // unsupplied constructor must fail admission only where reachable.
    let (helper, used) = module.entry(1).unwrap().expand(exact);
    assert_eq!(
        used,
        Budget {
            steps: 7,
            bytes: 2 * 64,
            depth: 1
        }
    );
    let helper = helper.unwrap();
    assert_eq!(helper.result, 1);
    assert_eq!(&helper.applications[..], &expected.applications[..1]);
    let mut altered = p.clone();
    altered.functions[0].statements[0] = Stmt::Return(Operand::Read(local(0)));
    altered.functions[0].statements[1] =
        Stmt::Assign(local(1), Value::Call(3, vec![read(1), read(1)]));
    // The illegal call is in the branch that would never execute.
    altered.functions[0].statements.truncate(2);
    altered.functions[0]
        .statements
        .push(Stmt::If(Operand::Bool(true), StmtId(0), StmtId(1)));
    altered.functions[0].body = Some(StmtId(2));
    let module = Expressions::new(altered, &[quote]).unwrap();
    for _ in 0..2 {
        assert!(matches!(module.entry(0), Err(Stop::Stuck(why)) if why.contains("no supplied")));
        assert_eq!(
            module.entry(1).unwrap().expand(exact).0.as_ref(),
            Ok(&helper)
        );
    }
    p.functions[0].statements[0] = Stmt::Assign(local(1), Value::Use(Operand::U32(0)));
    let module = Expressions::new(p.clone(), &[quote]).unwrap();
    let broken = module.entry(0).unwrap();
    assert!(
        matches!(broken.expand(exact).0, Err(Stop::Stuck(reason)) if reason.contains("splice"))
    );
    p.functions[0].statements[2] = Stmt::Return(Operand::U32(0));
    p.functions[0].statements[1] = Stmt::End(LocalId(1));
    let module = Expressions::new(p, &[]).unwrap();
    let broken = module.entry(0).unwrap();
    assert!(
        matches!(broken.expand(exact).0, Err(Stop::Stuck(reason)) if reason.contains("return"))
    );
}

#[test]
fn aggregate_splices_store_typed_parts_in_order_and_pay_for_each_node() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, Expansion, Expressions, Quote, Scalar},
    };

    let mut p = program(
        vec![Type::Array(TypeId(0), 2)],
        vec![1, 0],
        vec![
            Stmt::Assign(
                local(0),
                Value::Array(vec![Operand::U32(42), Operand::U32(1)]),
            ),
            Stmt::Assign(
                local(1),
                Value::Call(1, vec![Arg::Value(Operand::Read(local(0)))]),
            ),
            Stmt::Return(Operand::Read(local(1))),
        ],
    );
    let mut make = p.functions[0].clone();
    make.name = "quote".into();
    make.params.push(Param {
        local: LocalId(0),
        mode: Mode::Value,
        limits: None,
        apart: false,
    });
    make.body = None;
    make.statements.clear();
    p.functions.push(make);
    let code = Expressions::new(
        p,
        &[Quote {
            function: 1,
            template: 17,
            holes: 1,
        }],
    )
    .unwrap();
    let entry = code.entry(0).unwrap();
    let (got, used) = entry.expand(Budget::default());
    assert_eq!(
        got.unwrap(),
        Expansion {
            inputs: 0,
            applications: vec![
                Application::Literal(Scalar::Int(42)),
                Application::Literal(Scalar::Int(1)),
                Application::Aggregate {
                    tag: None,
                    fields: Box::new([0, 1])
                },
                Application::Quote {
                    template: 17,
                    splices: Box::new([2])
                },
            ],
            result: 3,
        }
    );
    let exact = Budget {
        steps: used.steps,
        ..Budget::default()
    };
    assert!(entry.expand(exact).0.is_ok());
    let short = Budget {
        steps: used.steps - 1,
        ..exact
    };
    assert_eq!(entry.expand(short).0, Err(Stop::Over(Bound::Steps)));
}

#[test]
fn scalar_splices_are_typed_literals_and_never_read_caller_handles() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::expressions::{Application, Expansion, Expressions, Quote, Scalar};

    let mut p = program(
        vec![Type::Bool],
        vec![1, 0],
        vec![
            Stmt::Assign(
                local(1),
                Value::Call(1, vec![Arg::Value(Operand::Read(local(0)))]),
            ),
            Stmt::Return(Operand::Read(local(1))),
        ],
    );
    p.functions[0].params.push(Param {
        local: LocalId(0),
        mode: Mode::Value,
        limits: None,
        apart: false,
    });
    let mut make = p.functions[0].clone();
    make.name = "quote".into();
    make.body = None;
    make.statements.clear();
    p.functions.push(make);
    for (ty, value, invalid) in [
        (Type::Bool, Scalar::Bool(true), Scalar::Int(1)),
        (Type::Bool, Scalar::Bool(false), Scalar::Char('x')),
        (Type::Char, Scalar::Char('ハ'), Scalar::Bool(false)),
        (
            Type::U32,
            Scalar::Int(u32::MAX as u128),
            Scalar::Int(1 << 32),
        ),
        (
            Type::Integer {
                bits: 8,
                signed: true,
            },
            Scalar::Int((-128i128) as u128),
            Scalar::Int(128),
        ),
        (
            Type::Integer {
                bits: 128,
                signed: false,
            },
            Scalar::Int(u128::MAX),
            Scalar::Bool(true),
        ),
    ] {
        p.types[1] = ty;
        let module = Expressions::new(
            p.clone(),
            &[Quote {
                function: 1,
                template: 17,
                holes: 1,
            }],
        )
        .unwrap();
        let entry = module.entry(0).unwrap();
        assert!(entry.expand(Budget::default()).0.is_err());
        assert!(
            entry
                .expand_with(&[(0, invalid)], Budget::default())
                .0
                .is_err()
        );
        assert!(
            entry
                .expand_with(&[(0, value), (0, value)], Budget::default())
                .0
                .is_err()
        );
        let exact = Budget {
            steps: 4,
            bytes: 2 * 64,
            depth: 1,
        };
        let (actual, used) = entry.expand_with(&[(0, value)], exact);
        assert_eq!(used, exact);
        assert_eq!(
            entry
                .expand_with(
                    &[(0, value)],
                    Budget {
                        bytes: exact.bytes - 1,
                        ..exact
                    }
                )
                .0,
            Err(proverb_eval::Stop::Over(proverb_eval::Bound::Bytes))
        );
        let actual = actual.unwrap();
        assert_eq!(
            actual,
            Expansion {
                inputs: 1,
                applications: vec![
                    Application::Literal(value),
                    Application::Quote {
                        template: 17,
                        splices: Box::new([1])
                    },
                ],
                result: 2,
            }
        );
    }
}

fn assign(out: usize, fun: usize, args: &[usize]) -> Stmt {
    use proverb_erase::Arg;
    Stmt::Assign(
        local(out),
        Value::Call(
            fun,
            args.iter()
                .map(|&i| Arg::Value(Operand::Read(local(i))))
                .collect(),
        ),
    )
}

#[test]
fn fresh_binders_with_the_same_spelling_preserve_aliases() {
    use proverb_erase::{Mode, Param};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, Expressions, Name, NameOp, Quote},
    };
    let mut p = program(
        vec![Type::Unit],
        vec![1; 4],
        vec![
            assign(0, 1, &[]),
            assign(1, 2, &[0]),
            assign(2, 2, &[0]),
            assign(3, 3, &[1, 2, 1]),
            Stmt::Return(Operand::Read(local(3))),
        ],
    );
    p.functions[0].result = TypeId(1);
    for (name, arity) in [("text", 0), ("new", 1), ("triple", 3)] {
        let mut f = p.functions[0].clone();
        f.name = name.into();
        f.body = None;
        f.statements.clear();
        f.params = (0..arity)
            .map(|i| Param {
                local: LocalId(i),
                mode: Mode::Value,
                limits: None,
                apart: false,
            })
            .collect();
        p.functions.push(f);
    }
    let x = Name::literal("x".to_owned());
    let code = Expressions::with_ops(
        p,
        &[Quote {
            function: 3,
            template: 0,
            holes: 3,
        }],
        &[],
        &[(1, NameOp::Literal(x.clone())), (2, NameOp::Variable)],
    )
    .unwrap();
    let entry = code.entry(0).unwrap();
    let budget = Budget {
        steps: 12,
        bytes: 4 * 64,
        depth: 1,
    };
    let (out, used) = entry.expand(budget);
    let out = out.unwrap();
    assert_eq!(used, budget);
    assert_eq!(out.result, 2);
    assert_eq!(
        out.applications,
        vec![
            Application::Variable(x.clone()),
            Application::Variable(x),
            Application::Quote {
                template: 0,
                splices: Box::new([0, 1, 0])
            }
        ]
    );
    assert_eq!(
        entry
            .expand(Budget {
                steps: 11,
                ..budget
            })
            .0,
        Err(Stop::Over(Bound::Steps))
    );
}

#[test]
fn supplied_names_compare_exact_text_and_charge_each_copied_character() {
    use proverb_erase::{Mode, Param};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, Expressions, Name, NameOp, Quote, Scalar},
    };
    let mut p = program(
        vec![Type::Unit, Type::Bool],
        vec![1, 1, 1, 1, 2, 1],
        vec![
            assign(0, 1, &[]),
            assign(1, 2, &[]),
            assign(2, 3, &[0, 1]),
            assign(3, 4, &[]),
            assign(4, 5, &[2, 3]),
            assign(5, 6, &[4]),
            Stmt::Return(Operand::Read(local(5))),
        ],
    );
    p.functions[0].result = TypeId(1);
    for (i, (args, ret)) in [
        (&[][..], 1),
        (&[], 1),
        (&[0, 1], 1),
        (&[], 1),
        (&[2, 3], 2),
        (&[4], 1),
    ]
    .into_iter()
    .enumerate()
    {
        let mut f = p.functions[0].clone();
        f.name = format!("supplied{i}");
        f.body = None;
        f.statements.clear();
        f.result = TypeId(ret);
        f.params = args
            .iter()
            .map(|&j| Param {
                local: LocalId(j),
                mode: Mode::Value,
                limits: None,
                apart: false,
            })
            .collect();
        p.functions.push(f);
    }
    let quotes = [Quote {
        function: 6,
        template: 0,
        holes: 1,
    }];
    let literal = |s: &str| NameOp::Literal(Name::literal(s.to_owned()));
    // The same code can compare two arguments with different source
    // spellings. The source operation cannot manufacture spelling for
    // a quote or read beyond the supplied arguments.
    let mut source = p.clone();
    let value = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
        apart: false,
    };
    source.functions[0].params = vec![value(3)];
    source.functions[0].statements[3] = assign(3, 4, &[3]);
    source.functions[4].params = vec![value(0)];
    let observe = [
        (1, literal("a/*")),
        (2, literal("猫*/b")),
        (3, NameOp::Concat),
        (4, NameOp::Source),
        (5, NameOp::Equal),
    ];
    let guest = Expressions::with_ops(source.clone(), &quotes, &[], &observe).unwrap();
    let entry = guest.entry(0).unwrap();
    assert!(matches!(
        entry.expand(Budget::default()).0,
        Err(Stop::Stuck(_))
    ));
    for (text, expected) in [
        ("a/*猫*/b", true),
        ("a/*狗*/b", false),
        ("a /*猫*/ b", false),
    ] {
        let spelled = [Name::literal(text.into())];
        let expanded = entry
            .expand_observing(&[], None, None, &spelled, Budget::default())
            .0
            .unwrap();
        assert_eq!(
            expanded.applications[0],
            Application::Literal(Scalar::Bool(expected))
        );
    }
    source.functions[0].statements[2] = assign(3, 6, &[4]);
    source.functions[0].statements[1] = Stmt::Assign(local(4), Value::Use(Operand::Bool(true)));
    let guest = Expressions::with_ops(source, &quotes, &[], &observe).unwrap();
    let denied = guest.entry(0).unwrap().expand_observing(
        &[],
        None,
        None,
        &[Name::literal("x".into())],
        Budget::default(),
    );
    assert_eq!(
        denied.0,
        Err(Stop::Stuck("only an argument has source text".into()))
    );
    for (expected, op, result) in [
        ("aé猫", NameOp::Equal, true),
        ("ae\u{301}猫", NameOp::Equal, false),
        ("ae\u{301}猫", NameOp::NotEqual, true),
    ] {
        let names = [
            (1, literal("aé")),
            (2, literal("猫")),
            (3, NameOp::Concat),
            (4, literal(expected)),
            (5, op),
        ];
        let guest = Expressions::with_ops(p.clone(), &quotes, &[], &names).unwrap();
        let entry = guest.entry(0).unwrap();
        let (expanded, cost) = entry.expand(Budget::default());
        assert_eq!(
            expanded.unwrap().applications[0],
            Application::Literal(Scalar::Bool(result))
        );
        // Six supplied calls, one entry and two scalars to read the
        // returned quote. Concat adds three characters, not six bytes.
        assert_eq!(cost.steps, 7 + 2 + 3);
        let mut empty = names.clone();
        empty[0].1 = literal("");
        empty[1].1 = literal("");
        empty[3].1 = literal("");
        let control = Expressions::with_ops(p.clone(), &quotes, &[], &empty).unwrap();
        let (control, used) = control.entry(0).unwrap().expand(Budget::default());
        assert!(control.is_ok());
        assert_eq!(cost.steps - used.steps, 3);
        assert!(entry.expand(cost).0.is_ok());
        assert_eq!(
            entry.expand(Budget { steps: 6, ..cost }).0,
            Err(Stop::Over(Bound::Steps))
        );
        assert!(Expressions::with_ops(p.clone(), &quotes, &[], &[(3, NameOp::Equal)]).is_err());
        assert!(
            Expressions::with_ops(
                p.clone(),
                &quotes,
                &[],
                &[(1, literal("x")), (1, literal("y"))]
            )
            .is_err()
        );
    }
}

#[test]
fn variadic_inputs_have_a_distinct_range_and_charge_for_copies() {
    use proverb_erase::{Arg, Mode, Param};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, ArrayOp, Expressions, Quote, Scalar},
    };
    let read = |i| Arg::Value(Operand::Read(local(i)));
    let param = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
        apart: false,
    };
    let mut p = program(
        vec![Type::U32],
        vec![0, 0, 1, 0],
        vec![
            Stmt::Assign(local(2), Value::Call(1, vec![read(1)])),
            Stmt::Assign(local(3), Value::Call(2, vec![read(0), read(2)])),
            Stmt::Return(Operand::Read(local(3))),
        ],
    );
    p.types[0] = Type::Unit;
    p.functions[0].params = vec![param(0), param(1)];
    let mut len = p.functions[0].clone();
    len.name = "length".into();
    len.body = None;
    len.statements.clear();
    len.result = TypeId(1);
    len.params = vec![param(1)];
    p.functions.push(len.clone());
    let mut quote = len;
    quote.name = "build".into();
    quote.result = TypeId(0);
    quote.params = vec![param(0), param(2)];
    p.functions.push(quote);
    let op = (1, ArrayOp::Len);
    let constructor = Quote {
        function: 2,
        template: 7,
        holes: 2,
    };
    let bind = |ops: &[_]| Expressions::with_arrays(p.clone(), &[constructor], ops);
    assert!(bind(&[op, op]).is_err());
    assert!(bind(&[(1, ArrayOp::IsEmpty)]).is_err());
    assert!(bind(&[(0, ArrayOp::Len)]).is_err());
    assert!(bind(&[(2, ArrayOp::Len)]).is_err());
    assert!(bind(&[]).unwrap().entry(0).is_err());
    let module = bind(&[op]).unwrap();
    let entry = module.entry(0).unwrap();
    assert!(entry.expand(Budget::default()).0.is_err());
    for constants in [
        &[][..],
        &[(1, Scalar::Bool(false))],
        &[(1, Scalar::Bool(true)), (3, Scalar::Bool(false))],
    ] {
        assert!(
            entry
                .expand_scalars(constants, 2, Budget::default())
                .0
                .is_err()
        );
    }
    assert!(
        entry
            .expand_variadic(&[(1, Scalar::Bool(true))], 1, Budget::default())
            .0
            .is_err()
    );
    assert!(
        entry
            .expand_variadic(&[], u32::MAX, Budget::default())
            .0
            .is_err()
    );
    let mut costs = Vec::new();
    for count in [0, 1, 7, 100] {
        let (expanded, used) = entry.expand_variadic(&[], count, Budget::default());
        assert_eq!(
            used,
            Budget {
                steps: 7 + u64::from(count),
                bytes: 4 * 64,
                depth: 1
            }
        );
        let e = expanded.unwrap();
        assert_eq!(e.inputs, 1 + count);
        assert_eq!(e.result, 2 + count);
        assert_eq!(
            e.applications,
            [
                Application::Literal(Scalar::Int(count as u128)),
                Application::Quote {
                    template: 7,
                    splices: vec![0, 1 + count].into_boxed_slice()
                },
            ]
        );
        assert_eq!(entry.expand_variadic(&[], count, used).0, Ok(e));
        assert_eq!(
            entry
                .expand_variadic(
                    &[],
                    count,
                    Budget {
                        steps: used.steps - 1,
                        ..used
                    }
                )
                .0,
            Err(Stop::Over(Bound::Steps))
        );
        costs.push(used.steps);
    }
    assert!(costs.windows(2).all(|pair| pair[0] < pair[1]), "{costs:?}");
}

#[test]
fn only_an_error_returned_by_the_entry_rejects_the_use() {
    use proverb_erase::{Arg, Enum, Mode, Param, Variant};
    use proverb_eval::{
        Stop,
        expressions::{Expressions, Name, NameOp},
    };
    let param = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
        apart: false,
    };
    let read = |i| Arg::Value(Operand::Read(local(i)));
    let explanation = Name::literal("expected another argument".into());
    // Error is the first variant here. Never infer tags from positions.
    for (tag, payload) in [(0, 3), (1, 0), (0, 0), (1, 3)] {
        let mut p = program(
            vec![Type::Unit, Type::Enum(0)],
            vec![1, 1, 1, 1, 2],
            vec![
                Stmt::Assign(local(2), Value::Call(1, vec![])),
                Stmt::Assign(local(3), Value::Call(2, vec![read(1), read(2)])),
                Stmt::Assign(
                    local(4),
                    Value::Enum(0, tag, vec![Operand::Read(local(payload))]),
                ),
                Stmt::Return(Operand::Read(local(4))),
            ],
        );
        p.enums.push(Enum {
            tag_values: vec![],
            name: "Outcome".into(),
            linkage: Default::default(),
            untagged: false,
            tag: None,
            variants: ["Fail", "Done"]
                .map(|name| Variant {
                    never: false,
                    name: name.into(),
                    fields: vec![TypeId(1)],
                })
                .to_vec(),
        });
        p.functions[0].result = TypeId(2);
        p.functions[0].params = vec![param(0), param(1)];
        for (i, params) in [vec![], vec![param(0), param(1)]].into_iter().enumerate() {
            let mut f = p.functions[0].clone();
            f.body = None;
            f.statements.clear();
            f.params = params;
            f.result = TypeId(1);
            f.name = format!("supplied{i}");
            p.functions.push(f);
        }
        let guest = Expressions::with_ops(
            p,
            &[],
            &[],
            &[
                (1, NameOp::Literal(explanation.clone())),
                (2, NameOp::ErrorAt),
            ],
        )
        .unwrap();
        assert!(guest.entry(0).unwrap().returning_result(0, 0).is_err());
        assert!(matches!(
            guest.entry(0).unwrap().expand(Budget::default()).0,
            Err(Stop::Stuck(_))
        ));
        let entry = guest.entry(0).unwrap().returning_result(1, 0).unwrap();
        let (out, _) = entry.expand(Budget::default());
        match (tag, payload) {
            (0, 3) => assert_eq!(
                out.unwrap_err(),
                Stop::Rejected {
                    argument: 1,
                    message: explanation.clone()
                }
            ),
            (1, 0) => assert_eq!(out.unwrap().result, 0),
            _ => assert!(matches!(out, Err(Stop::Stuck(_)))),
        }
    }
}

/// Same reverse fold and exact budgets as Reference/MacroRunTests.lean.
#[test]
fn a_loop_builds_quotes_from_the_fields_of_a_declaration() {
    use proverb_erase::{Arg, Arm, Enum, Mode, Param, Variant};
    use proverb_eval::{
        Bound, Stop,
        expressions::{Application, ArrayOp, Collected, Expressions, Quote},
    };
    let param = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
        apart: false,
    };
    let read = |i| Arg::Value(Operand::Read(local(i)));
    let mut p = program(vec![Type::Enum(0), Type::U32], vec![0, 0, 1, 0, 2], vec![]);
    p.types[0] = Type::Unit;
    p.enums.push(Enum {
        tag_values: vec![],
        name: "Option".into(),
        linkage: Default::default(),
        untagged: false,
        tag: None,
        variants: vec![
            Variant {
                never: false,
                name: "Some".into(),
                fields: vec![TypeId(0)],
            },
            Variant {
                never: false,
                name: "None".into(),
                fields: vec![],
            },
        ],
    });
    p.functions[0].params = vec![param(0), param(1)];
    p.functions[0].statements = vec![
        Stmt::Assign(local(1), Value::Call(1, vec![read(1)])),
        Stmt::Assign(
            local(2),
            Value::Call(2, vec![read(1), Arg::Value(Operand::U32(0))]),
        ),
        Stmt::Assign(local(0), Value::Call(3, vec![read(0), read(3)])),
        Stmt::Assign(local(1), Value::Call(4, vec![read(1)])),
        Stmt::Block(vec![StmtId(2), StmtId(3)]),
        Stmt::Return(Operand::Read(local(0))),
        Stmt::Case(
            Operand::Read(local(2)),
            vec![
                Arm {
                    variant: 0,
                    binds: vec![LocalId(3)],
                    body: StmtId(4),
                },
                Arm {
                    variant: 1,
                    binds: vec![],
                    body: StmtId(5),
                },
            ],
        ),
        Stmt::Block(vec![StmtId(1), StmtId(6)]),
        Stmt::Loop(0, StmtId(7)),
        Stmt::Block(vec![StmtId(0), StmtId(8)]),
    ];
    p.functions[0].body = Some(StmtId(9));
    for (name, params, result) in [
        ("rev", vec![1], 0),
        ("get", vec![1, 4], 1),
        ("pair", vec![0, 3], 0),
        ("tail", vec![1], 0),
    ] {
        let mut f = p.functions[0].clone();
        f.name = name.into();
        f.params = params.into_iter().map(param).collect();
        f.result = TypeId(result);
        f.statements.clear();
        f.body = None;
        p.functions.push(f);
    }
    let code = Expressions::with_arrays(
        p,
        &[Quote {
            function: 3,
            template: 9,
            holes: 2,
        }],
        &[
            (1, ArrayOp::Rev),
            (2, ArrayOp::Get { some: 0, none: 1 }),
            (4, ArrayOp::Tail),
        ],
    )
    .unwrap();
    let entry = code.entry(0).unwrap();
    for n in [0u32, 1, 2, 4, 8] {
        let fields = Some(Collected::Fields {
            choices: None,
            parameters: &[],
            parameter: 1,
            len: n,
            name: None,
            modes: None,
            arities: None,
            field_names: None,
            attributes: None,
        });
        let k = u64::from(n);
        let exact = Budget {
            steps: 6 + 11 * k + 2 * k * k,
            bytes: 6 * 64,
            depth: 1,
        };
        let (out, used) = entry.expand_args(&[], fields, None, exact);
        let out = out.unwrap();
        assert_eq!(used, exact);
        assert_eq!(out.inputs, n + 2);
        let mut acc = 0;
        let mut expected = Vec::new();
        for i in 0..n {
            expected.push(Application::Quote {
                template: 9,
                splices: Box::new([acc, n + 1 - i]),
            });
            acc = out.inputs + i;
        }
        assert_eq!(out.applications, expected);
        assert_eq!(out.result, acc);
        assert_eq!(
            entry
                .expand_args(
                    &[],
                    fields,
                    None,
                    Budget {
                        steps: exact.steps - 1,
                        ..exact
                    }
                )
                .0,
            Err(Stop::Over(Bound::Steps))
        );
    }
}
