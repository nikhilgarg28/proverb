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
fn a_long_array_of_values_holding_no_scalar_costs_a_step_per_element() {
    let p = program(
        vec![Type::Unit, Type::Array(TypeId(1), 1 << 30)],
        vec![2],
        vec![
            Stmt::Assign(local(0), Value::ArrayRepeat(Operand::Unit)),
            Stmt::Return(Operand::U32(0)),
        ],
    );
    assert_eq!(run_main(&p, Budget::default()), "over the bound on steps");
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
    // A local of three pointers holds three scalars: 24 bytes on any target.
    let mut p = program(
        vec![Type::Pointer(TypeId(0)), Type::Array(TypeId(1), 3)],
        vec![2],
        vec![Stmt::Return(Operand::U32(0))],
    );
    for target in [None, Some(Target::new(PointerWidth::W32, Endian::Little))] {
        p.target = target;
        let b = Budget::default();
        assert_eq!(run_main(&p, Budget { bytes: 24, ..b }), "returns 0");
        assert_eq!(
            run_main(&p, Budget { bytes: 23, ..b }),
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
/// of two numbers, which `main` copies twice (two steps each) after two calls.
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
    assert_eq!(used.steps, 6);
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
        steps: 4,
        bytes: 24,
        depth: 2,
    };
    assert_eq!(run_main_counted(&p, b), ("returns 9".into(), b));
    assert_eq!(
        run_main(&p, Budget { steps: 3, ..b }),
        "over the bound on steps"
    );
    assert_eq!(
        run_main(&p, Budget { bytes: 23, ..b }),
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
                steps: 5,
                bytes: 25,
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
        variants: vec![Variant {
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
        (Value::NullPtr, "nullPtr"),
        (Value::EmptyPtr, "emptyPtr"),
        (Value::IsNull(arg.clone()), "isNull"),
    ] {
        let p = program(vec![], vec![0], vec![Stmt::Assign(local(0), operation)]);
        assert_eq!(run_main(&p, Budget::default()), format!("stuck: {name}"));
    }
    for (stmt, name) in [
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
        assert_eq!(run_main(&p, Budget::default()), format!("stuck: {name}"));
    }
}

#[test]
fn admission_checks_every_arm_and_transitive_address_before_running() {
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
            Stmt::Assign(local(0), Value::Use(Operand::Function(2))),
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
