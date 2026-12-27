//! Differential test for layout.repr and layout.offset. The ordinary suite
//! checks the two Rust calculations. With PROVERB_LAYOUT_ORACLES=1, also
//! feed the same cases to Lean and Clang (see the codegen README).
use proverb_codegen::native_layout;
use proverb_core::chapter13::{EnumDecl, Ev, Len, StructDecl, TmTree, Ty, TyParam, layout};
use proverb_erase::{Enum, Field, Linkage, Program, Struct, Type, TypeId, Variant};
use proverb_target::{ScalarAlign, Target};
use std::fmt::Write;
use std::io::Write as _;
use std::process::{Command, Stdio};

struct Decls<'a> {
    target: Target,
    structs: &'a [StructDecl],
    enums: &'a [EnumDecl],
}

impl<'a> layout::Declarations<'a> for Decls<'a> {
    fn width(&self) -> u32 {
        self.target.pointer_width.bits()
    }
    fn scalar_align(&self) -> ScalarAlign {
        self.target.scalar_align
    }
    fn r#struct(&self, name: &str) -> Option<&'a StructDecl> {
        self.structs.iter().find(|s| s.name == name)
    }
    fn r#enum(&self, name: &str) -> Option<&'a EnumDecl> {
        self.enums.iter().find(|e| e.name == name)
    }
    fn normal(&mut self, t: Ty) -> Ty {
        t
    }
    fn phantom(&mut self, _: &Ty) -> bool {
        false
    }
    fn part(&mut self, _: &[TyParam], _: &[(String, Ty)], _: &[Ev], t: &Ty) -> Ty {
        t.clone()
    }
    fn open(&mut self, _: &Ty) -> Option<TmTree> {
        None
    }
}

fn number(term: &TmTree) -> u32 {
    let TmTree::Nat { n } = term else {
        panic!("expected a closed number")
    };
    n.parse().unwrap()
}

fn integer(width: u32) -> Ty {
    Ty::Int {
        width,
        signed: false,
        size: false,
    }
}

fn check_with(mut command: Command, input: &str) {
    let mut child = command.stdin(Stdio::piped()).spawn().unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success(), "{command:?}");
}

#[test]
fn random_aggregate_layouts() {
    let external = std::env::var_os("PROVERB_LAYOUT_ORACLES").is_some();
    let mut lean = String::new();
    for triple in [
        "x86_64-unknown-linux-gnu",
        "i686-unknown-linux-gnu",
        "armv7-unknown-linux-gnueabihf",
        "s390x-unknown-linux-gnu",
    ] {
        let target = Target::from_triple(triple).unwrap();
        let mut seed = 111u64;
        let mut choose = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % n
        };
        let mut c = String::from(
            "typedef unsigned char T0; typedef unsigned short T1; typedef unsigned int T2; typedef unsigned long long T3;\n",
        );
        // Independent batches bound nesting depth. Every type after the
        // four scalar leaves can contain any earlier type in its batch.
        for group in 0..500 {
            let mut p = Program {
                target: Some(target),
                ..Program::default()
            };
            let mut types = vec![];
            let mut structs = vec![];
            let mut enums = vec![];
            for bits in [8, 16, 32, 64] {
                types.push(integer(bits));
                p.types.push(if bits == 32 {
                    Type::U32
                } else {
                    Type::Integer {
                        bits,
                        signed: false,
                    }
                });
            }
            let name = |i: usize| {
                if i < 4 {
                    format!("T{i}")
                } else {
                    format!("S{group}_{i}")
                }
            };
            let mut cases = vec![];
            for i in 4..24 {
                let n = name(i);
                let op: u32 = [0, 1, 2, 3, 4, 8, 16, 32, 64][choose(9)];
                let a = choose(i);
                let b = if op == 0 { 1 + choose(4) } else { choose(i) };
                let (x, y) = (name(a), name(b));
                cases.push((i, op, a, b));
                let nominal = Ty::Named {
                    name: n.clone(),
                    args: vec![],
                    indices: vec![],
                    evidence: Default::default(),
                };
                match op {
                    0 => {
                        writeln!(c, "typedef {x} {n}[{b}];").unwrap();
                        types.push(Ty::Array {
                            elem: Box::new(types[a].clone()),
                            len: Len::Lit { n: b as u64 },
                        });
                        p.types.push(Type::Array(TypeId(a), b as u64));
                    }
                    1 | 2 => {
                        let align = (op == 2).then_some(16);
                        let raise = if op == 2 { "_Alignas(16) " } else { "" };
                        writeln!(c, "typedef struct {{ {raise}{x} a; {y} b; }} {n};").unwrap();
                        types.push(nominal);
                        structs.push(StructDecl {
                            name: n.clone(),
                            c_abi: false,
                            type_params: vec![],
                            indices: vec![],
                            proof_indices: vec![],
                            fields: vec![
                                ("a".into(), types[a].clone()),
                                ("b".into(), types[b].clone()),
                            ],
                            proofs: vec![],
                            plain: true,
                            linear: false,
                            copy: true,
                            drop: None,
                            model: None,
                            own: None,
                            phantom: false,
                            sealed: None,
                            align: align.map(|n| Len::Lit { n }),
                        });
                        p.types.push(Type::Struct(p.structs.len()));
                        p.structs.push(Struct {
                            name: n,
                            linkage: Linkage::Internal,
                            copy: true,
                            discard: true,
                            has_erased_fields: false,
                            align,
                            shared_writes: false,
                            fields: vec![
                                Field {
                                    name: "a".into(),
                                    ty: TypeId(a),
                                },
                                Field {
                                    name: "b".into(),
                                    ty: TypeId(b),
                                },
                            ],
                        });
                    }
                    _ => {
                        let union = op == 3;
                        let tag = (op > 4).then_some(op);
                        let tag_values = if tag.is_some() { vec![5, 19] } else { vec![] };
                        if union {
                            writeln!(c, "typedef union {{ {x} a; {y} b; }} {n};").unwrap();
                        } else {
                            let t = tag.unwrap_or(32).ilog2() - 3;
                            writeln!(
                                c,
                                "typedef struct {{ T{t} tag; union {{ {x} a; {y} b; }}; }} {n};"
                            )
                            .unwrap();
                        }
                        types.push(nominal);
                        enums.push(EnumDecl {
                            name: n.clone(),
                            union,
                            tag: tag.map(integer),
                            tag_values: tag_values.clone(),
                            type_params: vec![],
                            variants: vec![
                                ("A".into(), vec![types[a].clone()]),
                                ("B".into(), vec![types[b].clone()]),
                            ],
                            linear: false,
                            plain: true,
                            copy: true,
                            drop: None,
                            model: None,
                            phantom: false,
                        });
                        let e = p.enums.len();
                        p.types.push(Type::Enum(e));
                        p.enums.push(Enum {
                            name: n,
                            linkage: Linkage::Internal,
                            untagged: union,
                            tag,
                            tag_values,
                            variants: vec![
                                Variant {
                                    name: "A".into(),
                                    fields: vec![TypeId(a)],
                                },
                                Variant {
                                    name: "B".into(),
                                    fields: vec![TypeId(b)],
                                },
                            ],
                        });
                        if !union {
                            assert_eq!(p.tag_bits(e), tag.unwrap_or(32));
                            assert_eq!(p.tag_value(e, 1), if tag.is_some() { 19 } else { 1 });
                        }
                    }
                }
            }
            let mut decls = Decls {
                target,
                structs: &structs,
                enums: &enums,
            };
            let layouts = native_layout::layouts(&p).unwrap();
            for (i, op, a, b) in cases {
                let n = name(i);
                let l = &layouts[i];
                let term = layout::layout_of(&mut decls, &types[i]).unwrap();
                // A closed, nonempty layout is Layout.make limit log count.
                let TmTree::App { f, a: count } = &term else {
                    panic!("expected Layout.make")
                };
                let TmTree::App { a: log, .. } = f.as_ref() else {
                    panic!("expected a closed alignment")
                };
                let alignment = 1 << number(log);
                assert_eq!(
                    (l.size, l.align),
                    (number(count) * alignment, alignment),
                    "{triple} {n}"
                );
                let [x, y] = match op {
                    0 => [0, 0],
                    1 | 2 => {
                        for (field, offset) in ["a", "b"].into_iter().zip(&l.fields) {
                            assert_eq!(
                                number(&layout::offset_of(&mut decls, &types[i], field).unwrap()),
                                *offset,
                                "{triple} {n}.{field}"
                            );
                        }
                        [l.fields[0], l.fields[1]]
                    }
                    _ => [l.variants[0][0], l.variants[1][0]],
                };
                if !external {
                    continue;
                }
                writeln!(
                    lean,
                    "{} {i} {op} {a} {b} {} {} {x} {y}",
                    target.scalar_align.u64, l.size, l.align
                )
                .unwrap();
                writeln!(
                    c,
                    "_Static_assert(sizeof({n})=={} && _Alignof({n})=={}, \"{n}\");",
                    l.size, l.align
                )
                .unwrap();
                if op != 0 {
                    writeln!(c,"_Static_assert(__builtin_offsetof({n},a)=={x} && __builtin_offsetof({n},b)=={y}, \"{n} offsets\");").unwrap();
                }
                if op >= 4 {
                    let bytes = if op == 4 { 4 } else { op / 8 };
                    writeln!(c,"_Static_assert(__builtin_offsetof({n},tag)==0 && sizeof((({n}*)0)->tag)=={bytes}, \"{n} tag\");").unwrap();
                }
            }
        }
        if external {
            let mut clang =
                Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
            clang.arg(format!("--target={triple}")).args([
                "-std=c11",
                "-fsyntax-only",
                "-x",
                "c",
                "-",
            ]);
            check_with(clang, &c);
        }
    }
    if external {
        let mut run = Command::new("lean");
        run.current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../lean"))
            .args(["--run", "LayoutOracle.lean"]);
        check_with(run, &lean);
    }
}
