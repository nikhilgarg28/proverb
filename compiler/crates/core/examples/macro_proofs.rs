//! Spike harness: checks `spikes/macro-proofs/requests.txt` with the
//! compiler's proof kernel. The fragments are admitted once; each instance
//! is then one `check` against that environment.
use proverb_core::proof_kernel::{CheckedLogicEnv, Definition, Term};
use std::time::Instant;

fn term<'a>(t: &mut impl Iterator<Item = &'a str>) -> Term {
    let sub = |t: &mut _| Box::new(term(t));
    match t.next().expect("a term") {
        "S" => Term::Sort { level: t.next().unwrap().parse().unwrap() },
        "B" => Term::Bound { index: t.next().unwrap().parse().unwrap() },
        "N" => Term::Nat { value: t.next().unwrap().into() },
        "C" => {
            let name = t.next().unwrap().to_string();
            let k: usize = t.next().unwrap().parse().unwrap();
            let levels = (0..k).map(|_| t.next().unwrap().parse().unwrap()).collect();
            Term::Constant { name, levels }
        }
        "A" => Term::App { r#fn: sub(t), arg: sub(t) },
        "L" => Term::Lam { domain: sub(t), body: sub(t) },
        "P" => Term::Pi { domain: sub(t), body: sub(t) },
        "E" => Term::LetE { r#type: sub(t), value: sub(t), body: sub(t) },
        other => panic!("unknown token {other}"),
    }
}
fn line(l: &str) -> Term {
    term(&mut l.split(' '))
}
fn definition<'a>(head: &str, lines: &mut impl Iterator<Item = &'a str>) -> Definition {
    Definition {
        name: head[2..].to_string(),
        r#type: line(lines.next().unwrap()),
        value: line(lines.next().unwrap()),
        opaque_body: false,
    }
}
/// The fastest of `reps` runs, each on a fresh environment: the kernel's
/// caches are warm for the fragments and cold for the instance.
fn time(defs: &[Definition], t: &Term, ty: &Term, reps: usize) -> (bool, f64) {
    let mut best = f64::MAX;
    let mut ok = true;
    for _ in 0..reps {
        let mut env = CheckedLogicEnv::new(defs.to_vec()).unwrap();
        let (t, ty) = (t.clone(), ty.clone());
        let start = Instant::now();
        ok = env.check(t, ty).is_ok();
        best = best.min(start.elapsed().as_secs_f64() * 1e6);
    }
    (ok, best)
}

fn run(text: &str) {
    let mut lines = text.lines().peekable();
    let mut defs = vec![];
    while lines.peek().is_some_and(|l| l.starts_with("D ")) {
        let head = lines.next().unwrap();
        defs.push(definition(head, &mut lines));
    }
    let mut admit = f64::MAX;
    for _ in 0..50 {
        let start = Instant::now();
        assert!(CheckedLogicEnv::new(defs.clone()).is_ok(), "the fragments are admitted");
        admit = admit.min(start.elapsed().as_secs_f64() * 1e6);
    }
    println!("fragments: {} definitions, admitted once in {admit:.1} us", defs.len());
    while let Some(head) = lines.next() {
        if head == "X" {
            let ty = line(lines.next().unwrap());
            let t = line(lines.next().unwrap());
            println!("swapped laws rejected by the Rust kernel: {}", !time(&defs, &t, &ty, 1).0);
            continue;
        }
        let f: Vec<&str> = head.split(' ').collect();
        let (kind, n, extra, inlined) = (f[1], f[2], f[3].parse::<usize>().unwrap(), f[4] == "1");
        let mut all = defs.clone();
        let start = Instant::now();
        for _ in 0..extra {
            let head = lines.next().unwrap();
            all.push(definition(head, &mut lines));
        }
        let _ = start;
        let ty = line(lines.next().unwrap());
        let t = line(lines.next().unwrap());
        let (ok, us) = time(&all, &t, &ty, 30);
        let mut out = format!("{kind} n={n}: assembled {} {us:.1} us", if ok { "accepted" } else { "REJECTED" });
        if extra > 0 {
            let mut admit_all = f64::MAX;
            for _ in 0..30 {
                let start = Instant::now();
                assert!(CheckedLogicEnv::new(all.clone()).is_ok());
                admit_all = admit_all.min(start.elapsed().as_secs_f64() * 1e6);
            }
            out += &format!(" (+ {:.1} us for the struct's {extra} definitions)", admit_all - admit);
        }
        if inlined {
            let t = line(lines.next().unwrap());
            let (ok, us) = time(&all, &t, &ty, 30);
            out += &format!(" | fragments written out {} {us:.1} us", if ok { "accepted" } else { "REJECTED" });
        }
        println!("{out}");
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("path to requests.txt");
    let text = std::fs::read_to_string(path).unwrap();
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(&text)).unwrap().join().unwrap();
}
