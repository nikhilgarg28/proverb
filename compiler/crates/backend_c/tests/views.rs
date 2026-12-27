//! Exercise the C translation unit as compiled by an external consumer.
//! An indirect access may come from a view several calls up the stack.
#![cfg(unix)]
use proverb_backend_c::{Options, emit};
use proverb_erase::*;
use std::io::Write;
use std::process::{Command, Stdio};

fn write_half() -> Program {
    let param = |i| Param {
        local: LocalId(i),
        mode: Mode::Value,
        limits: None,
    };
    let at = |i| Place::local(LocalId(i)).deref();
    Program {
        types: vec![
            Type::U32,
            Type::Integer {
                bits: 16,
                signed: false,
            },
            Type::Pointer(TypeId(0)),
            Type::Pointer(TypeId(1)),
            Type::Bool,
            Type::Unit,
        ],
        functions: vec![Function {
            name: "write_half".into(),
            linkage: Linkage::Internal,
            params: vec![param(0), param(1)],
            result: TypeId(0),
            locals: vec![
                Local {
                    name: "word".into(),
                    ty: TypeId(2),
                },
                Local {
                    name: "half".into(),
                    ty: TypeId(3),
                },
            ],
            body: Some(StmtId(3)),
            statements: vec![
                Stmt::Assign(at(0), Value::Use(Operand::U32(u32::MAX))),
                Stmt::Assign(
                    at(1),
                    Value::Use(Operand::Integer {
                        bits: 16,
                        signed: false,
                        value: IntegerValue::Unsigned(0),
                    }),
                ),
                Stmt::Return(Operand::Read(at(0))),
                Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
            ],
        }]
        .into(),
        ..Program::default()
    }
}

#[test]
fn a_write_through_another_type_is_seen_on_readback() {
    // Keep the address relationship out of the function the optimizer
    // sees. Both pointers are passed by value. No restrict qualifier.
    let mut source = emit(&write_half(), &Options::default()).unwrap();
    source.push_str(
        r#"
int main(void) {
    uint32_t word, expected = UINT32_MAX;
    uint16_t zero = 0;
    memcpy(&expected, &zero, sizeof zero);
    uint32_t got = pv_f0(&word, (uint16_t *)&word);
    return got != expected || word != expected;
}
"#,
    );
    let dir = std::env::temp_dir().join(format!("proverb-alias-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = dir.join("readback");
    let mut cc = Command::new("cc")
        .args([
            "-std=c11",
            "-O3",
            "-fstrict-aliasing",
            "-fno-inline",
            "-x",
            "c",
            "-",
            "-o",
        ])
        .arg(&file)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    cc.stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    assert!(cc.wait().unwrap().success());
    let status = Command::new(&file).status().unwrap();
    std::fs::remove_file(file).unwrap();
    std::fs::remove_dir(dir).unwrap();
    assert!(status.success());
}
