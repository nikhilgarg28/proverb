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
        }],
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
