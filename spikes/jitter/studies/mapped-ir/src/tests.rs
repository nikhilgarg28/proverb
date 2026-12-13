use crate::{
    encode, fixtures,
    format::{Image, var},
    owned,
};
use proverb_erase::*;
use proverb_target::Target;

fn tiny() -> Program {
    Program {
        target: Some(Target::LITTLE_64),
        types: vec![Type::U32],
        functions: vec![Function {
            name: "leaf".into(),
            params: vec![],
            locals: vec![],
            result: TypeId(0),
            linkage: Linkage::Internal,
            body: Some(StmtId(0)),
            statements: vec![Stmt::Return(Operand::U32(123))],
        }],
        ..Default::default()
    }
}

#[test]
fn real_programs_round_trip_and_verify() {
    for (name, a, b) in [
        ("flat", 20780, 11898),
        ("normalmix", 70778, 16916),
        ("full750", 181418, 24487),
    ] {
        let p = fixtures::compile(fixtures::source(name)).unwrap();
        let hot = encode::image(&p).unwrap();
        let cold = encode::names(&p).unwrap();
        assert_eq!((hot.len(), cold.len()), (a, b));
        let img = Image::open(&hot).unwrap();
        img.valid().unwrap();
        assert!(img.function(1000).is_none());
        let q = owned::decode(&hot, &cold).unwrap();
        assert_eq!(p, q);
        proverb_codegen::verify(&q, 1).unwrap();
    }
}

#[test]
fn reject_truncation_and_broken_offsets() {
    let p = tiny();
    let hot = encode::image(&p).unwrap();
    let cold = encode::names(&p).unwrap();
    for i in 0..hot.len() {
        assert!(Image::open(&hot[..i]).is_none());
    }
    for i in 0..cold.len() {
        assert!(owned::decode(&hot, &cold[..i]).is_none());
    }
    // Single function, one type, six header bytes, two offsets, two code bytes.
    assert_eq!(hot.len(), 35);
    for index in [
        0, 4, 8, 12, 16, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    ] {
        let mut bad = hot.clone();
        bad[index] = 255;
        assert!(
            Image::open(&bad).and_then(|i| i.valid()).is_none(),
            "{index}"
        );
    }
}

#[test]
fn check_body_only_when_requested() {
    let mut p = tiny();
    let mut second = p.functions[0].clone();
    second.name = "second".into();
    p.functions.push(second);
    let mut bytes = encode::image(&p).unwrap();
    *bytes.last_mut().unwrap() = 255;
    let v = Image::open(&bytes).unwrap();
    assert!(v.function(0).unwrap().instruction(0).is_some());
    assert!(v.function(1).unwrap().instruction(0).is_none());
    assert!(v.valid().is_none());
}

#[test]
fn integer_and_width_boundaries() {
    for b in [
        &[128, 0][..],
        &[128],
        &[255, 255, 255, 255, 16],
        &[255, 255, 255, 255, 128, 1],
    ] {
        assert!(var(&mut &*b).is_none());
    }
    for (v, n, width) in [
        (123, 127, 1),
        (123, 128, 2),
        (124, 1, 1),
        (u32::MAX, 100, 2),
    ] {
        let mut p = tiny();
        p.functions[0].statements = vec![Stmt::Return(Operand::U32(v)); n];
        let bytes = encode::image(&p).unwrap();
        assert_eq!(bytes[30], width);
        assert_eq!(owned::decode(&bytes, &encode::names(&p).unwrap()), Some(p));
    }
}

#[test]
fn unsupported_shapes_fail_explicitly() {
    let mut p = tiny();
    p.functions[0].statements = vec![Stmt::Abort];
    assert!(encode::image(&p).is_err());
    p.functions[0].statements = vec![Stmt::Block(vec![]); 256];
    assert!(encode::image(&p).is_err());
    p.functions[0].statements = vec![Stmt::Block(vec![StmtId(0); 32])];
    assert!(encode::image(&p).is_err());
}
