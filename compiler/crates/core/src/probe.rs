//! Scratch timing probes, never committed.
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
pub struct Node { name: &'static str, parent: usize, kids: HashMap<usize, usize>, ns: u64, n: u64, hits: u64 }
#[derive(Default)]
pub struct Tree { nodes: Vec<Node>, at: usize, goals: Vec<String> }
thread_local!(static T: RefCell<Tree> = RefCell::new(Tree{nodes:vec![Node{name:"root",parent:0,kids:HashMap::new(),ns:0,n:0,hits:0}],at:0,goals:vec![]}));
#[inline(always)]
pub fn now() -> u64 { unsafe { core::arch::x86_64::_rdtsc() } }
pub struct Guard { node: usize, start: u64 }
#[inline(never)]
pub fn enter(name: &'static str) -> Guard {
    let node = T.with_borrow_mut(|t| {
        let at = t.at;
        let key = name.as_ptr() as usize;
        let node = match t.nodes[at].kids.get(&key) { Some(k) => *k, None => {
            let k = t.nodes.len();
            t.nodes.push(Node{name,parent:at,kids:HashMap::new(),ns:0,n:0,hits:0});
            t.nodes[at].kids.insert(key,k); k } };
        t.at = node; node
    });
    Guard { node, start: now() }
}
impl Drop for Guard { fn drop(&mut self) {
    let d = now() - self.start;
    T.with_borrow_mut(|t| { let n = &mut t.nodes[self.node]; n.ns += d; n.n += 1; t.at = n.parent; });
}}
pub fn hit() { T.with_borrow_mut(|t| { let a = t.at; t.nodes[a].hits += 1; }) }
pub fn goal(s: String) { T.with_borrow_mut(|t| t.goals.push(s)) }
pub fn dump() {
    let Ok(f) = std::env::var("PROBE_OUT") else { return };
    T.with_borrow_mut(|t| {
        let mut out = std::io::BufWriter::new(std::fs::File::create(&f).unwrap());
        for i in 1..t.nodes.len() {
            let mut path = vec![]; let mut a = i;
            while a != 0 { path.push(t.nodes[a].name); a = t.nodes[a].parent; }
            path.reverse();
            let kids: u64 = t.nodes[i].kids.values().map(|k| t.nodes[*k].ns).sum();
            writeln!(out, "{}\t{}\t{}\t{}", path.join(";"), t.nodes[i].ns, t.nodes[i].ns.saturating_sub(kids), t.nodes[i].n).unwrap();
        }
        let mut out = std::io::BufWriter::new(std::fs::File::create(format!("{f}.goals")).unwrap());
        for g in &t.goals { writeln!(out, "{g}").unwrap(); }
    });
}

/// Time since the last mark (a point in BODIES).
pub fn mark(name: &'static str) {
    use std::cell::Cell;
    thread_local!(static LAST: Cell<u64> = const { Cell::new(0) });
    let t = now();
    let was = LAST.replace(t);
    if was != 0 { goal(format!("MARK\t{name}\t{:.3}", (t - was) as f64 / 2.1e6)); }
}
