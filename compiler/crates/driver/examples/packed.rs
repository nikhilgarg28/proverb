//! Compare both codecs on the same verified, localized units.
//! cargo run --release -p proverb-driver --example packed
use proverb_backend_cranelift::{NativeOptions, UnitBackend};
use proverb_codegen::{Options, Prepared, UnitRequest, VerifiedProgram};
use proverb_erase::*;
use std::{hint::black_box, io::Write, time::Instant};

// One immutable file per format. Record boundaries have no alignment
// padding. Map exactly once, before the timed loops.
struct Mapped {
    bytes: proverb_store::Bytes,
    offsets: Vec<usize>,
}
impl Mapped {
    fn new(records: impl Iterator<Item = Vec<u8>>) -> Self {
        let path = std::env::temp_dir().join(format!("proverb-packed-{}", std::process::id()));
        let mut file = std::fs::File::create_new(&path).unwrap();
        let mut offsets = vec![0];
        for record in records {
            file.write_all(&record).unwrap();
            offsets.push(offsets.last().unwrap() + record.len());
        }
        drop(file);
        let bytes = proverb_store::Bytes::map(&path).unwrap();
        std::fs::remove_file(path).unwrap();
        Self { bytes, offsets }
    }
}
impl std::ops::Index<usize> for Mapped {
    type Output = [u8];
    fn index(&self, i: usize) -> &[u8] {
        &self.bytes[self.offsets[i]..self.offsets[i + 1]]
    }
}

fn program(count: usize, width: usize) -> Vec<UnitRequest> {
    let functions = (0..count)
        .map(|i| {
            let var = || Place::local(LocalId(0));
            let read = || Operand::Read(var());
            let mut statements = vec![Stmt::Assign(var(), Value::Use(Operand::U32(i as u32)))];
            for j in 0..width {
                statements.push(Stmt::Assign(
                    var(),
                    Value::Prim(
                        Op::Add,
                        Overflow::Wrapping,
                        read(),
                        Operand::U32((j + i) as u32),
                    ),
                ));
            }
            statements.push(Stmt::Return(read()));
            let body = StmtId(statements.len());
            statements.push(Stmt::Block((0..body.0).map(StmtId).collect()));
            Function {
                name: format!("f{i}"),
                linkage: Linkage::Internal,
                params: vec![],
                result: TypeId(0),
                locals: vec![Local {
                    name: "x".into(),
                    ty: TypeId(0),
                }],
                body: Some(body),
                statements,
            }
        })
        .collect();
    let p = VerifiedProgram::new(
        Program {
            types: vec![Type::U32, Type::Bool, Type::Unit],
            functions,
            ..Program::default()
        },
        1,
    )
    .unwrap();
    let opts = Options::default();
    let roots = (0..count).collect::<Vec<_>>();
    let input = Prepared::for_roots(p.interface(), &opts, &roots).unwrap();
    UnitRequest::selected(&p, &input).unwrap()
}

fn median(mut samples: Vec<u128>) -> u128 {
    samples.sort_unstable();
    samples[samples.len() / 2]
}

fn compare(count: usize, mut old: impl FnMut(usize), mut new: impl FnMut(usize)) -> (u128, u128) {
    let mut a = Vec::new();
    let mut b = Vec::new();
    for i in 0..=41 {
        for indexed in [i % 2 == 0, i % 2 != 0] {
            let f: &mut dyn FnMut(usize) = if indexed { &mut new } else { &mut old };
            let start = Instant::now();
            for n in 0..count {
                f(n)
            }
            let ns = start.elapsed().as_nanos();
            if i > 0 {
                if indexed { &mut b } else { &mut a }.push(ns);
            }
        }
    }
    (median(a), median(b))
}

fn main() {
    let count = 1000;
    println!("adds,format,bytes,pack_ns,open_ns,open_walk_ns");
    for width in [0, 8, 64] {
        let requests = program(count, width);
        let plans: Vec<_> = requests.iter().map(|r| r.plan().unwrap()).collect();
        assert_eq!(plans.len(), count);
        for plan in &plans {
            black_box(plan.fingerprint());
        }
        let old = Mapped::new(plans.iter().map(|p| p.pack().unwrap()));
        let new = Mapped::new(plans.iter().map(|p| p.pack_indexed().unwrap()));
        // Check a sample in each profile independently of the timed loops.
        for optimize in [false, true] {
            let backend = UnitBackend::new(&NativeOptions {
                optimize,
                ..Default::default()
            })
            .unwrap();
            for i in (0..count).step_by(101) {
                let unit = plans[i].unpack(&old[i]).unwrap();
                let view = plans[i].view(&new[i]).unwrap();
                assert_eq!(
                    backend.emit_unit(&unit, false).unwrap().object,
                    backend.emit_indexed(view, false).unwrap().object
                );
            }
        }
        let pack = compare(
            count,
            |i| {
                black_box(plans[i].pack().unwrap());
            },
            |i| {
                black_box(plans[i].pack_indexed().unwrap());
            },
        );
        let open = compare(
            count,
            |i| {
                black_box(plans[i].unpack(black_box(&old[i])).unwrap());
            },
            |i| {
                black_box(plans[i].view(black_box(&new[i])).unwrap());
            },
        );
        let walk = compare(
            count,
            |i| {
                let unit = plans[i].unpack(black_box(&old[i])).unwrap();
                let f = &unit.program().functions[0];
                let Stmt::Block(ids) = &f.statements[f.body.unwrap().0] else {
                    unreachable!()
                };
                for id in ids {
                    black_box(&f.statements[id.0]);
                }
            },
            |i| {
                let unit = plans[i].view(black_box(&new[i])).unwrap();
                let f = &unit.header().functions[0];
                let proverb_codegen::view::Stmt::Block(ids) = unit.statement(f.body.unwrap())
                else {
                    unreachable!()
                };
                for id in ids.iter() {
                    black_box(unit.statement(id));
                }
            },
        );
        for (name, records, pack, open, walk) in [
            ("postcard", &old, pack.0, open.0, walk.0),
            ("indexed", &new, pack.1, open.1, walk.1),
        ] {
            println!(
                "{width},{name},{},{pack},{open},{walk}",
                records.bytes.len()
            );
        }
    }
}
