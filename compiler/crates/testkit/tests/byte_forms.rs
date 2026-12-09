//! The byte-level IR forms of shared generic bodies
//! (issues/witness-table-dictionaries.md, W4): a type's size and alignment,
//! a pointer plus a byte count, and a copy of a run-time number of bytes,
//! run on every backend.

use proverb_erase::*;
use proverb_testkit::{run_ir_c, run_ir_native};

/// `Pair { a: u8, b: u64 }` copied byte by byte, then its `b` read through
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
        }],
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
