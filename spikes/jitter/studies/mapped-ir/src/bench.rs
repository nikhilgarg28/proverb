use crate::{
    encode,
    format::{Arg, Body, Image, Inst},
    owned,
};
use anyhow::Result;
use memmap2::Mmap;
use proverb_erase::Program;
use std::{fs::File, hint::black_box, io::Write, time::Instant};

// One small consumer that reads *every* field, including variable length
// child lists and call operands. No Vec, String, or allocated instruction tree.
fn scan(body: Body<'_>) -> Option<u64> {
    let mut sum = 0u64;
    let mut feed = |v: u32| sum = sum.rotate_left(5) ^ u64::from(v);
    let val = |x: Arg| match x {
        Arg::Local(i) => i as u32,
        Arg::Num(n) => n.wrapping_add(256),
        Arg::Bool(b) => 128 + b as u32,
    };
    feed(body.params as u32);
    feed(body.entry as u32);
    feed(body.result as u32);
    for &t in body.locals {
        feed(t as u32);
    }
    for i in 0..body.count {
        match body.instruction(i)? {
            Inst::Block(xs) => {
                feed(1);
                for &x in xs {
                    feed(x as u32);
                }
            }
            Inst::If(a, t, f) => {
                feed(2);
                feed(val(a));
                feed(t as u32);
                feed(f as u32);
            }
            Inst::Loop(id, b) => {
                feed(3);
                feed(id as u32);
                feed(b as u32);
            }
            Inst::Break(i) => feed(400 + i as u32),
            Inst::Continue(i) => feed(700 + i as u32),
            Inst::End(i) => feed(1000 + i as u32),
            Inst::Return(a) => {
                feed(4);
                feed(val(a));
            }
            Inst::Assert(a) => {
                feed(5);
                feed(val(a));
            }
            Inst::Use(i, a) => {
                feed(6);
                feed(i as u32);
                feed(val(a));
            }
            Inst::Call(i, target, args) => {
                feed(7);
                feed(i as u32);
                feed(target);
                args.each(|x| feed(val(x)))?;
            }
            Inst::Prim(i, op, m, x, y) => {
                feed(8);
                feed(i as u32);
                feed(op as u32);
                feed(m as u32);
                feed(val(x));
                feed(val(y));
            }
        }
    }
    Some(sum)
}

fn all(bytes: &[u8]) -> Option<u64> {
    let view = Image::open(bytes)?;
    let mut sum = 0u64;
    for i in 0..view.n {
        sum = sum.wrapping_add(scan(view.function(i)?)?);
    }
    Some(sum)
}

// Only used on private unnamed files that we finish writing before mapping.
// Neither the benchmark nor any other process modifies or truncates the file.
fn map(file: &File) -> Mmap {
    // SAFETY: See the file ownership invariant above.
    unsafe { Mmap::map(file).unwrap() }
}

fn backing(data: &[u8]) -> Result<File> {
    let mut file = tempfile::tempfile()?;
    file.write_all(data)?;
    Ok(file)
}

fn thread_ns() -> u128 {
    use rustix::time::{ClockId, clock_gettime};
    let t = clock_gettime(ClockId::ThreadCPUTime);
    t.tv_sec as u128 * 1_000_000_000 + t.tv_nsec as u128
}

struct Job<'a> {
    name: &'static str,
    reps: usize,
    run: Box<dyn FnMut(usize) + 'a>,
}
impl<'a> Job<'a> {
    fn new<T: 'a>(name: &'static str, reps: usize, mut run: impl FnMut(usize) -> T + 'a) -> Self {
        Self {
            name,
            reps,
            run: Box::new(move |i| {
                black_box(run(i));
            }),
        }
    }
    fn batch(&mut self, start: usize) -> (u128, u128) {
        let cpu = thread_ns();
        let t = Instant::now();
        for i in start..start + self.reps {
            (self.run)(i);
        }
        (t.elapsed().as_nanos(), thread_ns() - cpu)
    }
}

pub fn measure(name: &str, p: &Program, hot: &[u8], cold: &[u8], samples: usize) -> Result<()> {
    let file = backing(hot)?;
    let bytes = map(&file);
    let names = map(&backing(cold)?);
    let view = Image::open(&bytes).unwrap();
    let expected = all(hot).unwrap();
    assert_eq!(expected, resident(p));
    assert_eq!(all(&bytes), Some(expected));
    let mut enc = encode::Encoder::default();
    let mut buf = vec![];
    // 7919 is coprime to 1000 and cycles over the entire input.
    let id = |i: usize| (7919 * i) % p.functions.len();
    let mut jobs = vec![
        Job::new("control", 100000, black_box),
        Job::new("resident", 8, |_| resident(black_box(p))),
        Job::new("open", 100000, |_| Image::open(black_box(&bytes)).unwrap()),
        Job::new("map_open_unmap", 100, |_| {
            let m = map(&file);
            black_box(Image::open(&m).unwrap());
        }),
        Job::new("map_scan_unmap", 4, |_| all(&map(&file)).unwrap()),
        Job::new("encode_hot", 6, |_| encode::image(black_box(p)).unwrap()),
        Job::new("encode_names", 6, |_| encode::names(black_box(p)).unwrap()),
        Job::new("encode_both", 4, |_| {
            (
                encode::image(black_box(p)).unwrap(),
                encode::names(black_box(p)).unwrap(),
            )
        }),
        Job::new("postcard", 4, |_| {
            postcard::to_allocvec(black_box(p)).unwrap()
        }),
        Job::new("validate", 6, |_| {
            Image::open(black_box(&bytes)).unwrap().valid().unwrap()
        }),
        Job::new("scan", 6, |_| all(black_box(&bytes)).unwrap()),
        Job::new("rebuild_drop", 2, |_| {
            owned::decode(black_box(&bytes), black_box(&names)).unwrap()
        }),
        Job::new("one_encode", 3000, |i| {
            buf.clear();
            enc.append(black_box(&p.functions[id(i)]), &mut buf)
                .unwrap();
            black_box(buf.as_slice());
        }),
        Job::new("one_lookup", 30000, |i| {
            black_box(&view).function(id(i)).unwrap()
        }),
        Job::new("one_scan", 3000, |i| {
            scan(black_box(&view).function(id(i)).unwrap()).unwrap()
        }),
    ];
    for job in &mut jobs {
        job.batch(0);
    }
    for sample in 0..samples {
        jobs.rotate_left(1);
        for j in &mut jobs {
            let (elapsed, cpu) = j.batch(sample * j.reps);
            println!("{name},{sample},{},{},{elapsed},{cpu}", j.name, j.reps);
        }
        // Also measure construction without the cost of dropping the result.
        let cpu = thread_ns();
        let t = Instant::now();
        let result = black_box(owned::decode(black_box(&bytes), black_box(&names)).unwrap());
        let elapsed = t.elapsed().as_nanos();
        let cpu = thread_ns() - cpu;
        drop(result);
        println!("{name},{sample},rebuild,1,{elapsed},{cpu}");
    }
    Ok(())
}

// Same traversal and checksum on the compiler's already resident input.
// This comparison has no allocation or structural validation to pay for.
fn resident(p: &Program) -> u64 {
    use proverb_erase::{Arg, Operand, Place, Root, Stmt, Value};
    let local = |p: &Place| match p.root {
        Root::Local(id) => id.0 as u32,
        _ => unreachable!(),
    };
    let val = |o: &Operand| match o {
        Operand::Read(p) => local(p),
        Operand::U32(x) => x.wrapping_add(256),
        Operand::Bool(b) => 128 + u32::from(*b),
        _ => unreachable!(),
    };
    let mut total = 0u64;
    for f in &p.functions {
        let mut sum = 0u64;
        let mut feed = |v: u32| sum = sum.rotate_left(5) ^ u64::from(v);
        feed(f.params.len() as u32);
        feed(f.body.unwrap().0 as u32);
        feed(f.result.0 as u32);
        for l in &f.locals {
            feed(l.ty.0 as u32);
        }
        for s in &f.statements {
            match s {
                Stmt::Block(xs) => {
                    feed(1);
                    for x in xs {
                        feed(x.0 as u32);
                    }
                }
                Stmt::If(a, t, b) => {
                    feed(2);
                    feed(val(a));
                    feed(t.0 as u32);
                    feed(b.0 as u32);
                }
                Stmt::Loop(i, b) => {
                    feed(3);
                    feed(*i as u32);
                    feed(b.0 as u32);
                }
                Stmt::Break(i) => feed(400 + *i as u32),
                Stmt::Continue(i) => feed(700 + *i as u32),
                Stmt::End(i) => feed(1000 + i.0 as u32),
                Stmt::Return(a) => {
                    feed(4);
                    feed(val(a));
                }
                Stmt::Assert(a) => {
                    feed(5);
                    feed(val(a));
                }
                Stmt::Assign(d, Value::Use(x)) => {
                    feed(6);
                    feed(local(d));
                    feed(val(x));
                }
                Stmt::Assign(d, Value::Call(i, args)) => {
                    feed(7);
                    feed(local(d));
                    feed(*i as u32);
                    for a in args {
                        let Arg::Value(x) = a else { unreachable!() };
                        feed(val(x));
                    }
                }
                Stmt::Assign(d, Value::Prim(op, m, x, y)) => {
                    feed(8);
                    feed(local(d));
                    feed(*op as u32);
                    feed(*m as u32);
                    feed(val(x));
                    feed(val(y));
                }
                _ => unreachable!(),
            }
        }
        total = total.wrapping_add(sum);
    }
    total
}
