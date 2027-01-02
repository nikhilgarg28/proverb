//! Differential test for layout.repr and layout.offset. The ordinary suite
//! checks the two Rust calculations. With PROVERB_LAYOUT_ORACLES=1, also
//! feed the same cases to Lean and Clang (see the codegen README).
use proverb_codegen::native_layout;
use proverb_core::chapter13::{
    EnumDecl, Ev, Len, LogicalTy, StructDecl, TmTree, Ty, TyParam, layout,
};
use proverb_erase::{Field, Linkage, Program, Spare, Struct, Type, TypeId, Variant};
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
    fn part(
        &mut self,
        _: &[TyParam],
        args: &[(proverb_core::chapter13::Name, Ty)],
        _: &[Ev],
        t: &Ty,
    ) -> Ty {
        t.subst_types(args)
    }
    fn open(&mut self, _: &Ty) -> Option<TmTree> {
        None
    }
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
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    // An oracle may reject a row before it reads the rest of the batch.
    assert!(child.wait().unwrap().success(), "{command:?}");
    sent.unwrap();
}

/// The same alternatives in LayoutOracle.lean. Arrays carry a length in
/// b. Extra is the alignment, the third payload, the ordinal of the empty arm
/// or how many variants without fields follow.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Shape {
    Array,
    Record,
    Aligned,
    Union,
    Enum,
    Triple,
    WithEmpty,
    Nullable,
    Tagged,
    TaggedPointer,
}

#[derive(Clone, Copy)]
struct Case {
    shape: Shape,
    a: usize,
    b: usize,
    extra: usize,
    // 0: no declared tag, 1: pointer width, otherwise a bit count
    width: u32,
    signed: bool,
    seed: u64,
}

impl Case {
    fn generate(i: usize, choose: &mut impl FnMut(usize) -> usize) -> Self {
        use Shape::*;
        let shapes = [
            Array,
            Record,
            Aligned,
            Union,
            Enum,
            Triple,
            WithEmpty,
            Nullable,
            Tagged,
            TaggedPointer,
        ];
        let shape = shapes[choose(shapes.len())];
        // Type 5 has no C spelling. Include it only in WithEmpty.
        let part = |j: usize| if j < 5 { j } else { j + 1 };
        let a = part(choose(i - 1));
        let b = if shape == Array {
            1 + choose(4)
        } else {
            part(choose(i - 1))
        };
        let extra = match shape {
            Aligned => 1 << choose(8),
            Tagged => part(choose(i - 1)),
            Nullable | TaggedPointer => choose(2),
            Enum => choose(3),
            _ => 0,
        };
        let width = if matches!(shape, Tagged | TaggedPointer) {
            [1, 8, 16, 32, 64][choose(5)]
        } else {
            0
        };
        Self {
            shape,
            a,
            b,
            extra,
            width,
            signed: choose(2) == 1,
            seed: choose(90) as u64 + 1,
        }
    }

    fn tag_bits(self, word: u32) -> Option<u32> {
        match self.width {
            0 => None,
            1 => Some(word),
            n => Some(n),
        }
    }

    /// Compare the stored bit patterns to the signed or unsigned C
    /// literals in their declared type. The generator stays in i8 range.
    fn tag_c(self) -> (&'static str, &'static str) {
        match self.width {
            1 => ("__INTPTR_TYPE__", "__UINTPTR_TYPE__"),
            8 => ("signed char", "unsigned char"),
            16 => ("short", "unsigned short"),
            64 => ("long long", "unsigned long long"),
            _ => ("int", "unsigned int"),
        }
    }
}

#[test]
fn random_aggregate_layouts() {
    use Shape::*;
    let external = std::env::var_os("PROVERB_LAYOUT_ORACLES").is_some();
    let mut lean = String::new();
    for triple in [
        "x86_64-unknown-linux-gnu",
        "i686-unknown-linux-gnu",
        "armv7-unknown-linux-gnueabihf",
        "s390x-unknown-linux-gnu",
    ] {
        let target = Target::from_triple(triple).unwrap();
        let word = target.pointer_width.bits();
        let mut seed = 111u64;
        let mut choose = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % n
        };
        let mut c = String::from(
            "typedef unsigned char T0; typedef unsigned short T1; typedef unsigned int T2; typedef unsigned long long T3; typedef T2 *T4; typedef _Bool T6; typedef T2 T7;\n",
        );
        for group in 0..500 {
            let started = c.len();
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
            types.push(Ty::Ptr {
                target: Box::new(integer(32)),
            });
            p.types.push(Type::Pointer(TypeId(2)));
            types.push(Ty::Array {
                elem: Box::new(integer(8)),
                len: Len::Lit { n: 0 },
            });
            p.types.push(Type::Array(TypeId(0), 0));
            types.extend([Ty::Bool, Ty::Char]);
            p.types.extend([Type::Bool, Type::Char]);
            let name = |i: usize| {
                if i < 8 {
                    format!("T{i}")
                } else {
                    format!("S{group}_{i}")
                }
            };
            let mut cases = vec![];
            for i in 8..28 {
                let n = name(i);
                let case = Case::generate(i, &mut choose);
                // C has only fixed layouts
                let fixed = external || i % 2 == 0;
                let Case {
                    shape, a, b, extra, ..
                } = case;
                let (x, y) = (name(a), name(b));
                cases.push((i, case));
                let nominal = Ty::Named {
                    name: n.clone().into(),
                    args: if shape == Triple {
                        vec![types[a].clone()].into()
                    } else {
                        vec![].into()
                    },
                    indices: vec![].into(),
                    evidence: Default::default(),
                };
                match shape {
                    Array => {
                        writeln!(c, "typedef {x} {n}[{b}];").unwrap();
                        types.push(Ty::Array {
                            elem: Box::new(types[a].clone()),
                            len: Len::Lit { n: b as u64 },
                        });
                        p.types.push(Type::Array(TypeId(a), b as u64));
                    }
                    Record | Aligned | Triple | WithEmpty => {
                        let align = (shape == Aligned).then_some(extra as u64);
                        let attr = align
                            .map(|k| format!("__attribute__((aligned({k})))"))
                            .unwrap_or_default();
                        let parts = match shape {
                            Triple => vec![("a", a), ("b", a), ("c", a)],
                            WithEmpty => vec![("a", a), ("empty", 5), ("b", b)],
                            _ => vec![("a", a), ("b", b)],
                        };
                        let mut fields = vec![];
                        let mut erased = vec![];
                        write!(c, "typedef struct {attr} {{").unwrap();
                        for (field, j) in parts {
                            if j != 5 {
                                write!(c, "{} {field};", name(j)).unwrap();
                            }
                            let ty = if shape == Triple {
                                Ty::Param { name: "T".into() }
                            } else {
                                types[j].clone()
                            };
                            fields.push((field.into(), ty));
                            erased.push(Field {
                                name: field.into(),
                                ty: TypeId(j),
                            });
                        }
                        writeln!(c, "}} {n};").unwrap();
                        if shape == WithEmpty {
                            fields.insert(1, ("proof".into(), Ty::logical(LogicalTy::None)));
                        }
                        types.push(nominal);
                        structs.push(StructDecl {
                            cell: None,
                            fixed_layout: fixed,
                            coerce_field: None,
                            name: n.clone(),
                            c_abi: false,
                            type_params: if shape == Triple {
                                vec![TyParam {
                                    name: "T".into(),
                                    r#const: false,
                                    bounds: vec![],
                                    maybe_linear: false,
                                    copy: true,
                                    byte_extent: false,
                                    phantom: false,
                                    any_level: false,
                                    maybe_foreign: false,
                                    maybe_local: false,
                                }]
                            } else {
                                vec![]
                            },
                            indices: vec![],
                            conditions: vec![],
                            proof_indices: vec![],
                            fields,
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
                            derived_drop: false,
                            foreign: false,
                            merged: false,
                            order: None,
                            closed: vec![],
                        });
                        p.types.push(Type::Struct(p.structs.len()));
                        p.structs.push(Struct {
                            name: n,
                            linkage: Linkage::Internal,
                            copy: true,
                            discard: true,
                            has_erased_fields: shape == WithEmpty,
                            align,
                            shared_writes: false,
                            fixed,
                            numbers: vec![],
                            foreign: false,
                            fields: erased,
                        });
                    }
                    Union | Enum | Nullable | Tagged | TaggedPointer => {
                        let union = shape == Union;
                        let tag = case.tag_bits(word);
                        let parts = match shape {
                            Nullable if extra == 0 => vec![None, Some(a)],
                            Nullable => vec![Some(a), None],
                            TaggedPointer if extra == 0 => vec![None, Some(4)],
                            TaggedPointer => vec![Some(4), None],
                            Enum => [Some(a), Some(b), None, None][..2 + extra].to_vec(),
                            Tagged => vec![Some(a), Some(b), Some(extra)],
                            _ => vec![Some(a), Some(b)],
                        };
                        let (signed, unsigned) = case.tag_c();
                        let tag_ty = if case.signed && tag.is_some() {
                            signed
                        } else {
                            unsigned
                        };
                        match shape {
                            Union => writeln!(c, "typedef union {{ {x} a; {y} b; }} {n};"),
                            // No C type has such a layout. It is a block of bytes
                            // there, once the layout is known.
                            Enum | Nullable => writeln!(c, "@{n}@"),
                            TaggedPointer => writeln!(c, "typedef struct {{ {tag_ty} tag; T4 p; }} {n};"),
                            _ => {
                                let third = if shape == Tagged { format!("{} c;", name(extra)) } else { String::new() };
                                writeln!(c, "typedef struct {{ {tag_ty} tag; union {{ {x} a; {y} b; {third} }}; }} {n};")
                            }
                        }.unwrap();
                        let mut tag_values = vec![];
                        if let Some(bits) = tag {
                            let first = if case.signed {
                                case.seed.wrapping_neg() & (u64::MAX >> (64 - bits))
                            } else {
                                case.seed
                            };
                            tag_values.extend_from_slice(
                                &[first, case.seed + 17, case.seed + 34][..parts.len()],
                            );
                        }
                        types.push(nominal);
                        enums.push(EnumDecl {
                            storage: None,
                            fixed_layout: fixed,
                            name: n.clone(),
                            union,
                            tag: tag.map(|width| Ty::Int {
                                width,
                                signed: case.signed,
                                size: case.width == 1,
                            }),
                            tag_values: tag_values.clone(),
                            type_params: vec![],
                            variants: parts
                                .iter()
                                .enumerate()
                                .map(|(v, j)| {
                                    (
                                        format!("V{v}"),
                                        j.iter().map(|&k| types[k].clone()).collect(),
                                    )
                                })
                                .collect(),
                            linear: false,
                            plain: true,
                            copy: true,
                            drop: None,
                            model: None,
                            phantom: false,
                            derived_drop: false,
                            closed: vec![],
                        });
                        let e = p.enums.len();
                        // The integers of 8 to 64 bits are the first types.
                        let tag = tag.map(|bits| TypeId(bits.ilog2() as usize - 3));
                        p.types.push(Type::Enum(e));
                        p.enums.push(proverb_erase::Enum {
                            name: n,
                            linkage: Linkage::Internal,
                            untagged: union,
                            fixed,
                            tag,
                            tag_values,
                            variants: parts
                                .iter()
                                .enumerate()
                                .map(|(v, j)| Variant {
                                    name: format!("V{v}"),
                                    fields: j.iter().copied().map(TypeId).collect(),
                                    never: false,
                                })
                                .collect(),
                        });
                    }
                }
            }
            let mut decls = Decls {
                target,
                structs: &structs,
                enums: &enums,
            };
            let layouts = native_layout::layouts(&p).unwrap();
            for (i, case) in cases {
                let Case {
                    shape,
                    a,
                    b,
                    extra,
                    width,
                    signed,
                    seed,
                } = case;
                let n = name(i);
                let l = &layouts[i];
                assert_eq!(
                    layout::dimensions(&mut decls, &types[i]),
                    Some((l.size.into(), l.align.into())),
                    "{triple} {n}"
                );
                if external && matches!(shape, Enum | Nullable) {
                    let mark = format!("@{n}@");
                    let at = started + c[started..].find(&mark).unwrap();
                    let block = format!(
                        "typedef struct {{ _Alignas({}) unsigned char bytes[{}]; }} {n};",
                        l.align, l.size
                    );
                    c.replace_range(at..at + mark.len(), &block);
                }
                let mut offsets = vec![];
                let mut tags = vec![];
                let names = ["a", "b", "c"];
                match p.types[i] {
                    Type::Struct(s) => {
                        assert_eq!(l.fields.len(), p.structs[s].fields.len(), "{triple} {n}");
                        for (f, &offset) in p.structs[s].fields.iter().zip(&l.fields) {
                            offsets.push(offset);
                            // the kernel knows an offset only in a fixed layout
                            let at = layout::offset_of(&mut decls, &types[i], &f.name);
                            assert_eq!(at.is_some(), p.structs[s].fixed);
                            let Some(at) = at else { continue };
                            assert!(!at.exceeded);
                            assert_eq!(
                                at.bytes,
                                Some(u128::from(offset)),
                                "{triple} {n}.{}",
                                f.name
                            );
                            if f.ty.0 == 5 {
                                assert_eq!(offset, layouts[a].size);
                            } else if external {
                                writeln!(c,"_Static_assert(__builtin_offsetof({n},{})=={offset}, \"{n} offset\");",f.name).unwrap();
                            }
                        }
                    }
                    Type::Enum(e) => {
                        assert_eq!(
                            l.variants.len(),
                            match shape {
                                Tagged => 3,
                                Enum => 2 + extra,
                                _ => 2,
                            },
                            "{triple} {n}"
                        );
                        for (v, fields) in l.variants.iter().enumerate() {
                            let empty = match shape {
                                Nullable | TaggedPointer => v == extra,
                                Enum => v >= 2,
                                _ => false,
                            };
                            assert_eq!(
                                fields.len(),
                                usize::from(!empty),
                                "{triple} {n} variant {v}"
                            );
                            if let [offset] = fields.as_slice() {
                                offsets.push(*offset);
                                let field = if shape == TaggedPointer {
                                    "p"
                                } else {
                                    names[v]
                                };
                                if external && !matches!(shape, Enum | Nullable) {
                                    writeln!(c,"_Static_assert(__builtin_offsetof({n},{field})=={offset}, \"{n} payload\");").unwrap();
                                }
                            }
                            if case.width != 0 {
                                let stored = p.tag_value(e, v);
                                let value = if signed && v == 0 {
                                    -(seed as i64)
                                } else {
                                    (seed + 17 * v as u64) as i64
                                };
                                let mask = u64::MAX >> (64 - case.tag_bits(word).unwrap());
                                assert_eq!(stored, value as u64 & mask);
                                if external {
                                    let (s, u) = case.tag_c();
                                    let tag_ty = if signed { s } else { u };
                                    writeln!(c,"_Static_assert(({u})({tag_ty})({value})=={stored}ULL, \"{n} tag {v}\");").unwrap();
                                }
                            }
                        }
                        assert_eq!(l.tag.is_none(), shape == Union, "{triple} {n}");
                        if let Some(tag) = &l.tag {
                            tags = [tag.at, tag.bytes].map(u128::from).to_vec();
                            tags.push(tag.held.map_or(0, |v| v as u128 + 1));
                            tags.extend(tag.values.iter().map(|n| n.map_or(0, |n| n + 1)));
                        }
                        assert_eq!(p.tag_bits(e), case.tag_bits(word));
                        if let Some(bits) = case.tag_bits(word)
                            && external
                        {
                            writeln!(c,"_Static_assert(__builtin_offsetof({n},tag)==0 && sizeof((({n}*)0)->tag)=={}, \"{n} tag\");",bits/8).unwrap();
                        }
                    }
                    _ => {}
                }
                if !external {
                    continue;
                }
                write!(
                    lean,
                    "{} {} {word} {i} {} {a} {b} {extra} {width} {} {seed} {} {}",
                    target.scalar_align.u64,
                    target.scalar_align.u128,
                    shape as u8,
                    u8::from(signed),
                    l.size,
                    l.align
                )
                .unwrap();
                let spares = Spare::ALL.map(|part| l.spare(part).into());
                let offsets = offsets.into_iter().map(u128::from);
                for value in spares.into_iter().chain(offsets).chain(tags) {
                    write!(lean, " {value}").unwrap();
                }
                lean.push('\n');
                // Apple's Clang gives `_Alignof` of an array another answer.
                writeln!(
                    c,
                    "_Static_assert(sizeof({n})=={} && __builtin_offsetof(struct {{ char c; {n} x; }}, x)=={}, \"{n}\");",
                    l.size, l.align
                )
                .unwrap();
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
