//! Compare the check of frames (`codegen/src/frame/check.rs`) with the proven
//! one (`lean/Proverb/FiberFrame.lean`, run as `frame-check`).
//!
//! Each case is a random function with a frame: the one that `place` chooses,
//! or that one with a few random changes. Both checkers must accept the same
//! cases. What `place` chooses must also be good whenever a good frame
//! exists.
use proverb_codegen::frame::{
    Claim, Frame, Function, Reason, Shape, Step, block_starts, check, place,
};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

/// SplitMix64, so that a case depends on its seed alone.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Below `n`, which isn't 0.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// True once in `n` times.
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
    fn of<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
}

/// A function that has a good frame most of the time: a value is used only in
/// the block that makes it and before the next wait, and the entry writes the
/// slots.
fn function(rng: &mut Rng) -> Function {
    let slots: Vec<Shape> = std::iter::once(Shape { size: 8, align: 8 })
        .chain((0..rng.below(9)).map(|_| {
            let align = rng.of(&[1, 1, 2, 4, 8]);
            Shape {
                size: align * rng.of(&[0, 1, 1, 2, 3]),
                align,
            }
        }))
        .collect();
    let mut f = Function {
        values: vec![rng.of(&[1, 4, 8])],
        params: vec![0],
        slots,
        link: 0,
        steps: vec![],
    };
    let blocks = 1 + rng.below(5);
    let mut firsts = vec![];
    let mut held = vec![0];
    for b in 0..blocks {
        firsts.push(f.steps.len() as u32);
        if b == 0 {
            for s in 1..f.slots.len() as u32 {
                match rng.below(40) {
                    0 => {}
                    1 => f.steps.push(Step::Begin(s)),
                    _ => fill(&mut f, s),
                }
            }
        }
        for _ in 0..rng.below(7) {
            step(&mut f, &mut held, rng);
        }
        let uses = some(&held, rng);
        f.steps.push(match rng.below(4) {
            // The targets are blocks for now.
            _ if b + 1 < blocks && rng.one_in(4) => {
                held.clear();
                continue;
            }
            0 => Step::Return { uses },
            _ => {
                let n = rng.of(&[0, 1, 1, 2, 2, 2, 3]);
                Step::Jump {
                    uses,
                    targets: (0..n).map(|_| rng.below(blocks) as u32).collect(),
                }
            }
        });
        if !rng.one_in(40) {
            held.clear();
        }
    }
    for step in &mut f.steps {
        if let Step::Jump { targets, .. } = step {
            targets.iter_mut().for_each(|t| *t = firsts[*t as usize]);
        }
    }
    f
}

fn value(f: &mut Function, size: u32) -> u32 {
    f.values.push(size);
    f.values.len() as u32 - 1
}

fn some(held: &[u32], rng: &mut Rng) -> Vec<u32> {
    held.iter().copied().filter(|_| rng.one_in(3)).collect()
}

/// Write all of `slot`.
fn fill(f: &mut Function, slot: u32) {
    match f.slots[slot as usize].size {
        0 => f.steps.push(Step::Begin(slot)),
        size => {
            let value = value(f, size);
            f.steps.push(Step::Compute {
                def: Some(value),
                uses: vec![],
            });
            f.steps.push(Step::Store { slot, at: 0, value });
        }
    }
}

fn step(f: &mut Function, held: &mut Vec<u32>, rng: &mut Rng) {
    let slot = rng.below(f.slots.len()) as u32;
    let size = f.slots[slot as usize].size;
    let part = |rng: &mut Rng| {
        let len = 1 + rng.below(size.max(1) as usize) as u32;
        // Now and then past the end.
        let end = if rng.one_in(200) { size + 1 } else { size };
        (
            rng.below((end.saturating_sub(len) + 1) as usize) as u32,
            len,
        )
    };
    match rng.below(12) {
        0 => {
            let uses = some(held, rng);
            let size = rng.of(&[1, 2, 4]);
            let def = Some(value(f, size));
            held.extend(def);
            f.steps.push(Step::Compute { def, uses });
        }
        1..=2 if size > 0 => {
            let (at, len) = part(rng);
            let def = value(f, len);
            held.push(def);
            f.steps.push(Step::Load { def, slot, at });
        }
        3 if size > 0 && (slot != f.link || rng.one_in(10)) => {
            let (at, len) = part(rng);
            let value = value(f, len);
            f.steps.push(Step::Compute {
                def: Some(value),
                uses: vec![],
            });
            f.steps.push(Step::Store { slot, at, value });
        }
        4 if slot != f.link => fill(f, slot),
        5 if slot != f.link => {
            f.steps.push(Step::Begin(slot));
            if rng.one_in(2) {
                f.steps.push(Step::Lend(slot));
            }
        }
        6 => f.steps.push(Step::Unlend(slot)),
        7 | 8 if slot != f.link || rng.one_in(10) => f.steps.push(Step::Lend(slot)),
        _ => {
            let uses = some(held, rng);
            let waits = !rng.one_in(3);
            let size = rng.of(&[1, 4, 8]);
            let def = rng.one_in(2).then(|| value(f, size));
            if waits && !rng.one_in(60) {
                held.clear();
            }
            held.extend(def);
            f.steps.push(Step::Call { def, uses, waits });
        }
    }
}

/// Change one thing about a frame, and keep it well formed.
fn change(f: &Function, frame: &mut Frame, rng: &mut Rng) {
    let claims = frame.claims.len();
    let set = |of: &mut Vec<u32>, len: usize, rng: &mut Rng| {
        let x = rng.below(len) as u32;
        match of.binary_search(&x) {
            Ok(i) => drop(of.remove(i)),
            Err(i) => of.insert(i, x),
        }
    };
    match rng.below(8) {
        // One slot to where another lies, or anywhere.
        0..=2 => {
            // The first is the link, whose place is fixed.
            let s = match f.slots.len() - 1 {
                n if n > 0 && !rng.one_in(20) => 1 + rng.below(n),
                _ => 0,
            };
            frame.offsets[s] = match rng.of(&frame.offsets) {
                o if rng.one_in(2) => o,
                _ => rng.below(48) as u32,
            }
            .next_multiple_of(f.slots[s].align);
        }
        3 | 4 if !frame.extents.is_empty() => {
            let e = rng.below(frame.extents.len());
            let by = rng.of(&[1, 1, 4, 8]);
            let old = frame.extents[e];
            frame.extents[e] = if rng.one_in(4) {
                old + by
            } else {
                old.saturating_sub(by)
            };
        }
        5 => set(
            &mut frame.claims[rng.below(claims)].slots,
            f.slots.len(),
            rng,
        ),
        6 => set(
            &mut frame.claims[rng.below(claims)].lent,
            f.slots.len(),
            rng,
        ),
        _ => set(
            &mut frame.claims[rng.below(claims)].values,
            f.values.len(),
            rng,
        ),
    }
}

/// As `accepts` in `lean/FrameCheckMain.lean` reads it.
fn written(f: &Function, frame: &Frame) -> Value {
    let step = |s: &Step| match s {
        Step::Compute { def, uses } => {
            json!({"step": "compute", "def": Vec::from_iter(*def), "uses": uses})
        }
        Step::Load { def, slot, at } => {
            json!({"step": "load", "def": [def], "uses": [], "slot": slot, "at": at})
        }
        Step::Store { slot, at, value } => {
            json!({"step": "store", "def": [], "uses": [value], "slot": slot, "at": at})
        }
        Step::Begin(s) => json!({"step": "begin", "def": [], "uses": [], "slot": s}),
        Step::Lend(s) => json!({"step": "lend", "def": [], "uses": [], "slot": s}),
        Step::Unlend(s) => json!({"step": "unlend", "def": [], "uses": [], "slot": s}),
        Step::Call { def, uses, waits } => {
            json!({"step": "call", "def": Vec::from_iter(*def), "uses": uses, "waits": waits})
        }
        Step::Jump { uses, targets } => {
            json!({"step": "jump", "def": [], "uses": uses, "targets": targets})
        }
        Step::Return { uses } => json!({"step": "return", "def": [], "uses": uses}),
    };
    let claim = |(step, c): (u32, &Claim)| json!({"step": step, "values": c.values, "slots": c.slots, "lent": c.lent});
    json!({
        "steps": f.steps.iter().map(step).collect::<Vec<_>>(),
        "values": f.values,
        "slots": f.slots.iter().map(|s| s.size).collect::<Vec<_>>(),
        "link": f.link,
        "params": f.params,
        "offsets": frame.offsets,
        "extents": frame.extents,
        "claims": block_starts(&f.steps).into_iter().zip(&frame.claims).map(claim).collect::<Vec<_>>(),
    })
}

/// The reason's name, without what it is about.
fn name(why: Reason) -> String {
    let text = format!("{why:?}");
    text.split('(').next().unwrap_or_default().to_string()
}

pub fn compare(root: &Path, functions: usize, seed: u64) -> bool {
    let executable = root.join("lean/.lake/build/bin/frame-check");
    if !executable.is_file() {
        eprintln!("error: build the Lean model first: cd lean && lake build frame-check");
        return false;
    }
    let mut cases = vec![];
    let (mut bad, mut good) = (0, 0);
    for n in 0..functions as u64 {
        let mut rng = Rng(seed.wrapping_add(n).wrapping_mul(0x5851_f42d_4c95_7f2d));
        let f = function(&mut rng);
        let frame = place(&f);
        // Only the function itself can be at fault here.
        match check(&f, &frame) {
            Ok(()) => good += 1,
            Err(e) => match e.why {
                Reason::Unset(_)
                | Reason::NoParameter(_)
                | Reason::OutOfSlot(_)
                | Reason::LostValue(_) => {}
                why => {
                    bad += 1;
                    eprintln!(
                        "function {n}: the frame that was chosen is refused, {why:?}\n{f:?}\n{frame:?}"
                    );
                }
            },
        }
        for _ in 0..4 {
            let mut changed = frame.clone();
            for _ in 0..1 + rng.below(2) {
                change(&f, &mut changed, &mut rng);
            }
            cases.push((n, f.clone(), changed));
        }
        cases.push((n, f, frame));
    }

    // Lean's answers, with the cases split among as many processes as there
    // are cores.
    let share = cases
        .len()
        .div_ceil(std::thread::available_parallelism().map_or(1, |n| n.get()));
    let answers: Vec<Option<String>> = std::thread::scope(|scope| {
        let parts: Vec<_> = (cases.chunks(share.max(1)))
            .map(|part| scope.spawn(|| ask(&executable, part)))
            .collect();
        parts.into_iter().map(|p| p.join().ok().flatten()).collect()
    });
    let mut lean = vec![];
    for a in &answers {
        let Some(a) = a else {
            eprintln!("error: {} failed", executable.display());
            return false;
        };
        lean.extend(a.lines().map(|l| l == "true"));
    }
    if lean.len() != cases.len() {
        eprintln!("error: {} answers for {} cases", lean.len(), cases.len());
        return false;
    }
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for ((n, f, frame), lean) in cases.iter().zip(lean) {
        let rust = check(f, frame);
        *counts
            .entry(
                rust.as_ref()
                    .map_or_else(|e| name(e.why), |()| "accepted".into()),
            )
            .or_default() += 1;
        if rust.is_ok() != lean {
            bad += 1;
            if bad <= 5 {
                eprintln!("function {n}: Rust says {rust:?}, Lean {lean}\n{f:?}\n{frame:?}");
            }
        }
    }
    println!(
        "{} frames of {functions} functions, of which {good} have a good one, {bad} disagreements: {counts:?}",
        cases.len()
    );
    bad == 0
}

fn ask(executable: &Path, cases: &[(u64, Function, Frame)]) -> Option<String> {
    let mut child = Command::new(executable)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .ok()?;
    let mut input = child.stdin.take()?;
    let text: String = cases
        .iter()
        .map(|(_, f, frame)| format!("{}\n", written(f, frame)))
        .collect();
    let writer = std::thread::spawn(move || input.write_all(text.as_bytes()));
    let output = child.wait_with_output().ok()?;
    writer.join().ok()?.ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8(output.stdout).ok())?
}
