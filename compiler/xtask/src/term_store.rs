//! Compare the stored form of kernel terms with the Lean model
//! (`lean/Proverb/TermStore.lean`, run as `term-store`).
//!
//! For each proof-kernel request of `diff-proof`, and for all of them in one
//! store (`add` and `write combined` on the Lean side): both sides put the request's terms in an empty store and write it;
//! the ids and the bytes must be the same, and each side must read the
//! other's file back to the same terms. Then damaged copies of the written
//! files: both sides must accept the same ones, and read the same terms
//! from those they accept. Rust must also write an accepted file back to
//! its own bytes (reading accepts only the bytes writing gives).
//!
//! Then Core terms (`lean/Proverb/CoreSpec/TermStore.lean`): the terms of
//! each exported chapter 13 program, in a store of their own, written and
//! read back alike, and damaged copies accepted and read alike.
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::terms::{self as core_terms, TmId};
use proverb_core::proof_kernel::stored::{intern, unfold};
use proverb_core::proof_kernel::{Request, Term, corpus};
use proverb_store::Bytes;
use proverb_store::terms::{Frozen, Id, Store};
use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;

struct Lean {
    input: BufWriter<ChildStdin>,
    output: BufReader<ChildStdout>,
}

impl Lean {
    fn ask(&mut self, request: &Value) -> Value {
        serde_json::to_writer(&mut self.input, request).expect("Lean store input");
        self.input.write_all(b"\n").expect("Lean store input");
        self.input.flush().expect("Lean store input");
        let mut line = String::new();
        self.output.read_line(&mut line).expect("Lean store output");
        // kernel terms nest deeper than serde_json's default limit
        let mut de = serde_json::Deserializer::from_str(&line);
        de.disable_recursion_limit();
        serde::Deserialize::deserialize(&mut de).unwrap_or(Value::Null)
    }
}

fn terms_of(r: &Request) -> Vec<Term> {
    let mut out = vec![];
    for i in &r.inductives {
        out.push(i.r#type.clone());
        out.extend(i.ctors.iter().map(|c| c.r#type.clone()));
    }
    for d in &r.definitions {
        out.push(d.r#type.clone());
        out.push(d.value.clone());
    }
    out.push(r.term.clone());
    out.push(r.r#type.clone());
    out
}

/// What Rust reads from `bytes` at `roots`: `None` when refused, and
/// `Some(None)` when a root is not in the store.
fn rust_read(bytes: &[u8], roots: &[u32]) -> Option<Option<Vec<Term>>> {
    let n = bytes.len();
    let f = Arc::new(Frozen::open(Bytes::from(bytes.to_vec()), 0..n).ok()?);
    let s = Store::over(f);
    Some(
        roots
            .iter()
            .map(|&r| if r < s.len() { unfold(&s, Id(r)) } else { None })
            .collect(),
    )
}

/// What Rust reads from `bytes` at `roots` as Core terms: as [`rust_read`].
fn rust_read_core(bytes: &[u8], roots: &[u32]) -> Option<Option<Vec<Tm>>> {
    let n = bytes.len();
    let f = Arc::new(Frozen::open(Bytes::from(bytes.to_vec()), 0..n).ok()?);
    let s = Store::over(f);
    Some(
        roots
            .iter()
            .map(|&r| {
                (r < s.len() && core_terms::is_tm(&s, Id(r)))
                    .then(|| core_terms::unfold(&s, TmId(Id(r))))
            })
            .collect(),
    )
}

fn lean_read_core(lean: &mut Lean, path: &Path, roots: &[u32]) -> Option<Option<Vec<Tm>>> {
    let a = lean.ask(&json!({"core read": path, "roots": roots}));
    if a.get("accept") != Some(&Value::Bool(true)) {
        return None;
    }
    Some(
        a.get("terms")
            .and_then(|t| serde_json::from_value::<Vec<Tm>>(t.clone()).ok()),
    )
}

fn lean_read(lean: &mut Lean, path: &Path, roots: &[u32]) -> Option<Option<Vec<Term>>> {
    let a = lean.ask(&json!({"read": path, "roots": roots}));
    if a.get("accept") != Some(&Value::Bool(true)) {
        return None;
    }
    Some(
        a.get("terms")
            .and_then(|t| serde_json::from_value::<Vec<Term>>(t.clone()).ok()),
    )
}

/// A small deterministic generator for the damage.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

fn damaged(good: &[u8], rng: &mut Rng) -> Vec<u8> {
    let mut b = good.to_vec();
    match rng.below(4) {
        0 => {
            let i = rng.below(b.len());
            b[i] ^= 1 << rng.below(8);
        }
        1 => b.truncate(rng.below(b.len())),
        2 => {
            // a word set to a small number or to "empty"
            let i = rng.below(b.len() / 4) * 4;
            let w = match rng.below(3) {
                0 => u32::MAX,
                _ => rng.below(64) as u32,
            };
            if i + 4 <= b.len() {
                b[i..i + 4].copy_from_slice(&w.to_le_bytes());
            }
        }
        _ => {
            // two words swapped
            let (i, j) = (rng.below(b.len() / 4) * 4, rng.below(b.len() / 4) * 4);
            if i + 4 <= b.len() && j + 4 <= b.len() {
                let wi: [u8; 4] = b[i..i + 4].try_into().unwrap();
                let wj: [u8; 4] = b[j..j + 4].try_into().unwrap();
                b[i..i + 4].copy_from_slice(&wj);
                b[j..j + 4].copy_from_slice(&wi);
            }
        }
    }
    b
}

pub fn compare(root: &Path, generated: usize, damage: usize) -> bool {
    // the terms are trees, read and compared recursively
    let root = root.to_path_buf();
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || run(&root, generated, damage))
        .expect("a thread")
        .join()
        .unwrap_or(false)
}

fn run(root: &Path, generated: usize, damage: usize) -> bool {
    let executable = root.join("lean/.lake/build/bin/term-store");
    if !executable.is_file() {
        eprintln!("error: build the Lean model first: cd lean && lake build term-store");
        return false;
    }
    let dir = root.join("compiler/target/term-store");
    if let Err(e) = fs::create_dir_all(&dir) {
        eprintln!("error: {e}");
        return false;
    }
    let mut requests: Vec<(String, Request)> = corpus::requests(generated)
        .into_iter()
        .map(|(n, r, _)| (n, r))
        .chain(corpus::arbitrary(generated))
        .collect();
    let Some(source) = crate::proof_kernel::source_requests(root) else {
        return false;
    };
    requests.extend(source.into_iter().map(|(n, r, _)| (n, r)));
    let mut child = match Command::new(&executable)
        .current_dir(root.join("lean"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let mut lean = Lean {
        input: BufWriter::new(child.stdin.take().expect("piped")),
        output: BufReader::new(child.stdout.take().expect("piped")),
    };
    let path = |name: &str| -> PathBuf { dir.join(name) };
    let mut disagreements = 0;
    let mut stores = 0;
    let mut refused = 0;
    let mut written: Vec<(Vec<u8>, Vec<u32>)> = vec![];
    // every request's terms also go into one store, on both sides
    let mut combined = Store::new();
    let mut combined_roots: Vec<u32> = vec![];
    let mut combined_terms: Vec<Term> = vec![];
    for (name, r) in &requests {
        let name = name.as_str();
        let terms = terms_of(r);
        let mut fail = |why: String| {
            disagreements += 1;
            eprintln!("store case {name}: {why}");
        };
        let mut s = Store::new();
        let rust: Result<Vec<u32>, String> = terms
            .iter()
            .map(|t| intern(&mut s, t).map(|i| i.0))
            .collect();
        let lean_answer = lean.ask(&json!({"write": path("lean.bin"), "terms": terms}));
        let lean_roots = lean_answer
            .get("roots")
            .and_then(|r| serde_json::from_value::<Vec<u32>>(r.clone()).ok());
        let roots = match (rust, lean_roots) {
            (Err(_), None) => {
                refused += 1;
                continue;
            }
            (Ok(r), Some(l)) if r == l => r,
            (r, l) => {
                fail(format!("Rust ids {r:?}, Lean {lean_answer}"));
                let _ = l;
                continue;
            }
        };
        stores += 1;
        let added = lean.ask(&json!({"add": terms}));
        let rust_added: Vec<u32> = terms
            .iter()
            .map(|t| intern(&mut combined, t).expect("interned once").0)
            .collect();
        if added.get("roots") != Some(&json!(rust_added)) {
            fail(format!(
                "ids in the one store: Rust {rust_added:?}, Lean {added}"
            ));
        }
        // a sample of the one store's terms is read back at the end
        if combined_terms.len() < 256 {
            combined_roots.extend(&rust_added);
            combined_terms.extend(terms.iter().cloned());
        }
        let bytes = s.write();
        let lean_bytes = fs::read(path("lean.bin")).unwrap_or_default();
        if bytes != lean_bytes {
            fail(format!(
                "written forms differ ({} Rust bytes, {} Lean)",
                bytes.len(),
                lean_bytes.len()
            ));
            continue;
        }
        if fs::write(path("rust.bin"), &bytes).is_err() {
            fail("cannot write".into());
            continue;
        }
        let want = Some(Some(terms.clone()));
        let got = lean_read(&mut lean, &path("rust.bin"), &roots);
        if got != want {
            let first = match &got {
                Some(Some(ts)) => ts
                    .iter()
                    .zip(&terms)
                    .find(|(a, b)| a != b)
                    .map(|(a, b)| format!("Lean {a:?}\n  want {b:?}")),
                other => Some(format!("{:?}", other.as_ref().map(Option::is_some))),
            };
            fail(format!(
                "Lean does not read Rust's file back: {}",
                first.unwrap_or_default()
            ));
        }
        if rust_read(&lean_bytes, &roots) != want {
            fail("Rust does not read Lean's file back".into());
        }
        if written.len() < 64 {
            written.push((bytes, roots));
        }
    }
    {
        let bytes = combined.write();
        let lean_answer = lean.ask(&json!({"write combined": path("lean.bin")}));
        let lean_bytes = fs::read(path("lean.bin")).unwrap_or_default();
        if lean_answer.get("written") != Some(&Value::Bool(true)) || bytes != lean_bytes {
            disagreements += 1;
            eprintln!(
                "the one store: written forms differ ({} Rust bytes, {} Lean)",
                bytes.len(),
                lean_bytes.len()
            );
        } else {
            stores += 1;
            let _ = fs::write(path("rust.bin"), &bytes);
            let want = Some(Some(combined_terms));
            if lean_read(&mut lean, &path("rust.bin"), &combined_roots) != want
                || rust_read(&lean_bytes, &combined_roots) != want
            {
                disagreements += 1;
                eprintln!("the one store is not read back alike");
            }
            println!(
                "term store: the one store holds {} nodes in {} bytes",
                combined.len(),
                bytes.len()
            );
            written.insert(0, (bytes, combined_roots));
        }
    }
    // damage: the one store's file and the others in turn
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut damaged_accepted = 0;
    for k in 0..damage.min(written.len() * 64) {
        let (good, roots) = if k % 2 == 0 {
            &written[0]
        } else {
            &written[k / 2 % written.len()]
        };
        let bad = damaged(good, &mut rng);
        if fs::write(path("bad.bin"), &bad).is_err() {
            eprintln!("error: cannot write");
            return false;
        }
        let rust = rust_read(&bad, roots);
        let lean_read = lean_read(&mut lean, &path("bad.bin"), roots);
        if rust != lean_read {
            disagreements += 1;
            eprintln!(
                "damaged case {k}: Rust {}, Lean {}",
                if rust.is_some() { "accepts" } else { "refuses" },
                if lean_read.is_some() {
                    "accepts"
                } else {
                    "refuses"
                },
            );
        }
        if rust.is_some() {
            damaged_accepted += 1;
            let f = Frozen::open(Bytes::from(bad.clone()), 0..bad.len()).expect("accepted");
            if Store::over(Arc::new(f)).write() != bad {
                disagreements += 1;
                eprintln!("damaged case {k}: accepted bytes are not what writing gives");
            }
        }
    }
    let (core_stores, core_disagreements) = core_phase(root, &mut lean, &path, &mut rng, damage);
    disagreements += core_disagreements;
    drop(lean);
    let _ = child.wait();
    println!(
        "term store: {stores} stores written alike and read back both ways ({refused} refused by both for their numerals), {} damaged files ({damaged_accepted} accepted), {disagreements} disagreements",
        damage.min(written.len() * 64)
    );
    println!(
        "term store: {core_stores} Core stores (one per corpus program) written alike and read back both ways"
    );
    disagreements == 0
}

/// The Core terms of each exported chapter 13 program: both sides put them
/// in an empty store and write it; ids and bytes must be the same, and each
/// side must read the other's file back to the same terms. Then damaged
/// copies, as for kernel terms. Answers the stores compared and the
/// disagreements.
fn core_phase(
    root: &Path,
    lean: &mut Lean,
    path: &dyn Fn(&str) -> PathBuf,
    rng: &mut Rng,
    damage: usize,
) -> (usize, usize) {
    let mut paths: Vec<PathBuf> = fs::read_dir(root.join("litmus-chapter13"))
        .map(|d| d.filter_map(|e| e.ok().map(|e| e.path())).collect())
        .unwrap_or_default();
    paths.retain(|p| p.extension().is_some_and(|e| e == "json"));
    paths.sort();
    let (mut stores, mut disagreements) = (0, 0);
    let mut written: Vec<(Vec<u8>, Vec<u32>)> = vec![];
    for p in &paths {
        let name = p.display();
        let Ok(text) = fs::read_to_string(p) else {
            continue;
        };
        let mut de = serde_json::Deserializer::from_str(&text);
        de.disable_recursion_limit();
        let Ok(v) = <Value as serde::Deserialize>::deserialize(&mut de) else {
            continue;
        };
        let mut terms = vec![];
        core_terms::terms_in_json(&v, &mut terms);
        if terms.is_empty() {
            continue;
        }
        let mut s = Store::new();
        let rust: Result<Vec<u32>, String> = terms
            .iter()
            .map(|t| core_terms::intern(&mut s, t).map(|i| i.0.0))
            .collect();
        let answer = lean.ask(&json!({"core write": path("lean.bin"), "terms": terms}));
        let lean_roots = answer
            .get("roots")
            .and_then(|r| serde_json::from_value::<Vec<u32>>(r.clone()).ok());
        let roots = match (rust, lean_roots) {
            (Ok(r), Some(l)) if r == l => r,
            (r, _) => {
                disagreements += 1;
                eprintln!("Core store {name}: Rust ids {r:?}, Lean {answer}");
                continue;
            }
        };
        let bytes = s.write();
        let lean_bytes = fs::read(path("lean.bin")).unwrap_or_default();
        if bytes != lean_bytes {
            disagreements += 1;
            eprintln!(
                "Core store {name}: written forms differ ({} Rust bytes, {} Lean)",
                bytes.len(),
                lean_bytes.len()
            );
            continue;
        }
        stores += 1;
        let _ = fs::write(path("rust.bin"), &bytes);
        let want = Some(Some(terms.clone()));
        if lean_read_core(lean, &path("rust.bin"), &roots) != want {
            disagreements += 1;
            eprintln!("Core store {name}: Lean does not read Rust's file back");
        }
        if rust_read_core(&lean_bytes, &roots) != want {
            disagreements += 1;
            eprintln!("Core store {name}: Rust does not read Lean's file back");
        }
        if written.len() < 64 {
            written.push((bytes, roots));
        }
    }
    let n = damage.min(written.len() * 32);
    for k in 0..n {
        let (good, roots) = &written[k % written.len()];
        let bad = damaged(good, rng);
        if fs::write(path("bad.bin"), &bad).is_err() {
            return (stores, disagreements + 1);
        }
        let rust = rust_read_core(&bad, roots);
        let lean = lean_read_core(lean, &path("bad.bin"), roots);
        if rust != lean {
            disagreements += 1;
            eprintln!(
                "damaged Core case {k}: Rust {}, Lean {}",
                if rust.is_some() { "accepts" } else { "refuses" },
                if lean.is_some() { "accepts" } else { "refuses" },
            );
        }
    }
    println!("term store: {n} damaged Core files");
    (stores, disagreements)
}
