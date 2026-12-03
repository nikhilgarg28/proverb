//! Spike for RFC 0006, decision M17: can macros be used in the crate that
//! defines them, with names computed before types, without fixing an order
//! of items, and with edits rechecking only what they affect?
//!
//! A crate is a set of items. Every stage is a memoized query that records
//! what it read. Nothing here type-checks code: an item's "check" is that
//! every name it mentions resolves. See README.md.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq)]
enum Item {
    Struct { fields: Vec<(String, String)>, uses: Vec<String> },
    /// `ret` is the value a helper returns when a macro calls it.
    Fn { refs: Vec<String>, ret: String, salt: u32 },
    Macro {
        // Ordinary code: decides names.
        helpers: Vec<String>,
        needs: Vec<String>,
        suffix: String,
        per_field: bool,
        reads_type: bool,
        // Template insides: code to generate.
        body_refs: Vec<String>,
        body_adds: bool,
        body_salt: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Q {
    Input(String), Items, Written(String), FnValue(String), MacroPre(String), Ready, MacroReady(String), Clash(String),
    Skeleton(String), NameTable, Lookup(String), Bodies(String), Check(String), CheckAll,
}

fn kind(q: &Q) -> &'static str {
    match q {
        Q::Input(_) => "input", Q::Items => "items", Q::Written(_) => "written", Q::FnValue(_) => "helper value",
        Q::MacroPre(_) => "macro check", Q::Ready => "macro order", Q::MacroReady(_) => "macro ready", Q::Clash(_) => "clash", Q::Skeleton(_) => "names", Q::NameTable => "name table",
        Q::Lookup(_) => "lookup", Q::Bodies(_) => "bodies", Q::Check(_) => "item check", Q::CheckAll => "all",
    }
}

struct Memo { value: String, deps: Vec<Q>, changed: u64, verified: u64 }
struct Frame { q: Q, deps: Vec<Q>, cyclic: bool }

#[derive(Clone, Copy, Default)]
struct Mut {
    bypass_helper: bool,  // a macro reads its helper's value without recording that it did
    no_cutoff: bool,      // a recomputed query always counts as changed
    types_in_names: bool, // the names stage may look up a field's type
    bypass_body: bool,    // body generation reads the macro without recording that it did
}

#[derive(Default)]
struct Db {
    rev: u64,
    items: BTreeMap<String, (Item, u64)>,
    items_rev: u64,
    memo: HashMap<Q, Memo>,
    stack: Vec<Frame>,
    validating: Vec<Q>,
    runs: BTreeMap<&'static str, usize>,
    m: Mut,
}

const PRIMS: [&str; 2] = ["u32", "String"];

impl Db {
    fn set(&mut self, name: &str, item: Item) {
        self.rev += 1;
        let same_kind = self.items.get(name).map(|(old, _)| std::mem::discriminant(old) == std::mem::discriminant(&item)).unwrap_or(false);
        if !same_kind { self.items_rev = self.rev; }
        self.items.insert(name.into(), (item, self.rev));
    }

    fn remove(&mut self, name: &str) {
        self.rev += 1;
        self.items_rev = self.rev;
        self.items.remove(name);
    }

    fn get(&mut self, q: &Q) -> String {
        if let Some(top) = self.stack.last_mut() { if !top.deps.contains(q) { top.deps.push(q.clone()); } }
        self.fetch(q)
    }

    fn fetch(&mut self, q: &Q) -> String {
        if let Some(i) = self.stack.iter().position(|f| &f.q == q) {
            for f in &mut self.stack[i + 1..] { f.cyclic = true; }
            return "!cycle".into();
        }
        match q {
            Q::Input(n) => return self.items.get(n).map(|(it, _)| format!("{it:?}")).unwrap_or_default(),
            Q::Items => return self.items.keys().cloned().collect::<Vec<_>>().join(","),
            _ => {}
        }
        if let Some(m) = self.memo.get(q) {
            if m.verified == self.rev { return m.value.clone(); }
            if self.still_valid(q) {
                // Revalidation can itself run this query inside a cycle and drop the memo.
                if let Some(m) = self.memo.get_mut(q) {
                    m.verified = self.rev;
                    return m.value.clone();
                }
            }
        }
        self.stack.push(Frame { q: q.clone(), deps: vec![], cyclic: false });
        *self.runs.entry(kind(q)).or_default() += 1;
        let v = self.compute(q);
        let f = self.stack.pop().unwrap();
        // A query that ran inside a cycle saw an unfinished result; its value is not kept.
        // What it read is passed up, so the query the cycle leads back to depends on it.
        if f.cyclic {
            self.memo.remove(q);
            let on_stack: Vec<Q> = self.stack.iter().map(|f| f.q.clone()).collect();
            if let Some(top) = self.stack.last_mut() {
                for d in f.deps { if !on_stack.contains(&d) && !top.deps.contains(&d) { top.deps.push(d); } }
            }
            return v;
        }
        let changed = match self.memo.get(q) { Some(old) if old.value == v && !self.m.no_cutoff => old.changed, _ => self.rev };
        self.memo.insert(q.clone(), Memo { value: v.clone(), deps: f.deps, changed, verified: self.rev });
        v
    }

    fn changed_at(&mut self, d: &Q) -> u64 {
        match d {
            Q::Input(n) => self.items.get(n).map(|x| x.1).unwrap_or(self.items_rev),
            Q::Items => self.items_rev,
            // A dependency that is being computed right now has no settled value.
            _ if self.stack.iter().any(|f| &f.q == d) => self.rev,
            _ => { self.fetch(d); self.memo.get(d).map(|m| m.changed).unwrap_or(self.rev) }
        }
    }

    fn still_valid(&mut self, q: &Q) -> bool {
        if self.validating.contains(q) { return false; }
        let (deps, verified) = { let m = &self.memo[q]; (m.deps.clone(), m.verified) };
        self.validating.push(q.clone());
        let ok = deps.iter().all(|d| self.changed_at(d) <= verified);
        self.validating.pop();
        ok
    }

    fn item(&mut self, n: &str) -> Option<Item> {
        self.get(&Q::Input(n.into()));
        self.items.get(n).map(|x| x.0.clone())
    }

    fn structs(&mut self) -> Vec<String> {
        self.get(&Q::Items);
        self.items.iter().filter(|(_, (it, _))| matches!(it, Item::Struct { .. })).map(|(n, _)| n.clone()).collect()
    }

    /// The names one struct's macros generate, given each macro's checked form.
    fn names_of(s: &str, fields: &[(String, String)], forms: &[String]) -> Vec<String> {
        let mut out = vec![];
        for r in forms {
            let p: Vec<&str> = r.split('|').collect();
            out.push(format!("{s}{}", p[1]));
            if p[2] == "true" { for (f, _) in fields { out.push(format!("{s}{}::{}{f}", p[1], p[4])); } }
        }
        out
    }

    fn compute(&mut self, q: &Q) -> String {
        match q {
            Q::Input(_) | Q::Items => unreachable!(),
            Q::Written(n) => {
                self.get(&Q::Items);
                match self.items.get(n).map(|x| &x.0) { Some(Item::Struct { .. }) => "struct", Some(Item::Fn { .. }) => "fn", Some(Item::Macro { .. }) => "macro", None => "" }.into()
            }
            Q::FnValue(f) => {
                let Some(Item::Fn { refs, ret, .. }) = self.item(f) else { return format!("!{f} is not a function") };
                let mut v = ret;
                for r in refs {
                    if self.get(&Q::Written(r.clone())) != "fn" { return format!("!helper {f} refers to {r}"); }
                    let x = self.get(&Q::FnValue(r));
                    if x.starts_with('!') { return x; }
                    v += &x;
                }
                v
            }
            // A macro's ordinary code, checked on its own: its helpers run, and
            // the names it mentions that are not written in the crate are listed.
            Q::MacroPre(m) => {
                let Some(Item::Macro { helpers, needs, suffix, per_field, reads_type, .. }) = self.item(m) else { return format!("!{m} is not a macro") };
                let mut prefix = String::new();
                for h in helpers {
                    let v = if self.m.bypass_helper {
                        match self.items.get(&h).map(|x| x.0.clone()) { Some(Item::Fn { ret, .. }) => ret, _ => "!".into() }
                    } else { self.get(&Q::FnValue(h)) };
                    if v.starts_with('!') { return v; }
                    prefix += &v;
                }
                let mut open = vec![];
                for t in needs {
                    if PRIMS.contains(&t.as_str()) || !self.get(&Q::Written(t.clone())).is_empty() { continue; }
                    open.push(t);
                }
                format!("ok|{suffix}|{per_field}|{reads_type}|{prefix}|{}", open.join(","))
            }
            // Which macros can run. A macro whose ordinary code mentions only
            // written names can. One that mentions a generated name can once
            // some struct, all of whose macros can run, generates that name.
            // This is the least fixed point, so it does not depend on order.
            Q::Ready => {
                self.get(&Q::Items);
                let macros: Vec<String> = self.items.iter().filter(|(_, (it, _))| matches!(it, Item::Macro { .. })).map(|(n, _)| n.clone()).collect();
                let pre: BTreeMap<String, String> = macros.iter().map(|m| (m.clone(), self.get(&Q::MacroPre(m.clone())))).collect();
                let open = |m: &str| -> Vec<String> { pre[m].split('|').nth(5).unwrap_or("").split(',').filter(|x| !x.is_empty()).map(String::from).collect() };
                let mut ready: BTreeSet<String> = macros.iter().filter(|m| !pre[*m].starts_with('!') && open(m).is_empty()).cloned().collect();
                if macros.iter().any(|m| !pre[m].starts_with('!') && !open(m).is_empty()) {
                    let structs: Vec<(String, Item)> = self.structs().into_iter().filter_map(|s| self.item(&s).map(|it| (s, it))).collect();
                    loop {
                        let mut avail = BTreeSet::new();
                        for (s, it) in &structs {
                            let Item::Struct { fields, uses } = it else { continue };
                            if uses.iter().all(|m| ready.contains(m)) {
                                let forms: Vec<String> = uses.iter().map(|m| pre[m].clone()).collect();
                                if forms.iter().any(|f| f.split('|').nth(3) == Some("true")) { continue; }
                                avail.extend(Self::names_of(s, fields, &forms));
                            }
                        }
                        let more: Vec<String> = macros.iter().filter(|m| !ready.contains(*m) && !pre[*m].starts_with('!') && open(m).iter().all(|t| avail.contains(t))).cloned().collect();
                        if more.is_empty() { break; }
                        ready.extend(more);
                    }
                }
                macros.iter().map(|m| {
                    if ready.contains(m) { format!("{m}=ok") }
                    else if pre[m].starts_with('!') { format!("{m}={}", pre[m]) }
                    else { format!("{m}=!cycle or unknown: macro {m} needs {}, which no expansion that can run without it provides", open(m).join(", ")) }
                }).collect::<Vec<_>>().join("\n")
            }
            Q::MacroReady(m) => {
                let r = self.get(&Q::Ready);
                match r.lines().find_map(|l| l.strip_prefix(&format!("{m}="))) {
                    Some("ok") => self.get(&Q::MacroPre(m.clone())),
                    Some(e) => e.to_string(),
                    None => format!("!{m} is not a macro"),
                }
            }
            Q::Clash(s) => {
                let t = self.get(&Q::NameTable);
                t.lines().find(|l| l.starts_with(&format!("!{s}: generated name"))).unwrap_or("").to_string()
            }
            Q::Skeleton(s) => {
                let Some(Item::Struct { fields, uses }) = self.item(s) else { return format!("!{s} is not a struct") };
                let mut out = vec![];
                for m in uses {
                    if self.get(&Q::Written(m.clone())) != "macro" { return format!("!unknown macro {m}"); }
                    let r = self.get(&Q::MacroReady(m.clone()));
                    if r.starts_with('!') { return r; }
                    let p: Vec<&str> = r.split('|').collect();
                    let (suffix, per_field, reads_type, prefix) = (p[1], p[2] == "true", p[3] == "true", p[4]);
                    if reads_type && !self.m.types_in_names { return format!("!phase: macro {m} reads a type while deciding names"); }
                    out.push(format!("{s}{suffix}"));
                    if per_field {
                        for (f, t) in &fields {
                            if reads_type {
                                let l = self.get(&Q::Lookup(t.clone()));
                                if l.starts_with('!') { return l; }
                                if l.is_empty() { continue; }
                            }
                            out.push(format!("{s}{suffix}::{prefix}{f}"));
                        }
                    }
                }
                out.join("\n")
            }
            Q::NameTable => {
                self.get(&Q::Items);
                let mut table: BTreeMap<String, String> = self.items.keys().map(|n| (n.clone(), "src".to_string())).collect();
                let mut errs = vec![];
                for s in self.structs() {
                    let v = self.get(&Q::Skeleton(s.clone()));
                    if v.starts_with('!') { errs.push(format!("!{s}: {}", &v[1..])); continue; }
                    for n in v.lines() {
                        if table.insert(n.to_string(), s.clone()).is_some() { errs.push(format!("!{s}: generated name {n} is already taken")); }
                    }
                }
                table.iter().map(|(n, o)| format!("{n}={o}")).chain(errs).collect::<Vec<_>>().join("\n")
            }
            Q::Lookup(n) => {
                if PRIMS.contains(&n.as_str()) { return "prim".into(); }
                let w = self.get(&Q::Written(n.clone()));
                if !w.is_empty() { return w; }
                let t = self.get(&Q::NameTable);
                if t.contains("!cycle") && !t.lines().any(|l| l.starts_with(&format!("{n}="))) { return "!cycle".into(); }
                if t.lines().any(|l| l.starts_with(&format!("{n}="))) { "gen".into() } else { String::new() }
            }
            Q::Bodies(s) => {
                let sk = self.get(&Q::Skeleton(s.clone()));
                if sk.starts_with('!') { return sk; }
                let Some(Item::Struct { uses, .. }) = self.item(s) else { return "!".into() };
                let mut salts = vec![];
                for m in uses {
                    let it = if self.m.bypass_body { self.items.get(&m).map(|x| x.0.clone()) } else { self.item(&m) };
                    let Some(Item::Macro { body_refs, body_adds, body_salt, .. }) = it else { return "!".into() };
                    if body_adds { return format!("!body of {m} adds a member the names stage did not produce"); }
                    for r in body_refs {
                        let l = self.get(&Q::Lookup(r.clone()));
                        if l.is_empty() || l.starts_with('!') { return format!("!template of {m} refers to unknown {r}"); }
                    }
                    salts.push(body_salt);
                }
                format!("ok {sk} {salts:?}")
            }
            Q::Check(n) => {
                match self.item(n) {
                    Some(Item::Fn { refs, .. }) => {
                        for r in refs { let l = self.get(&Q::Lookup(r.clone())); if l.is_empty() || l.starts_with('!') { return format!("!unresolved {r}"); } }
                    }
                    Some(Item::Struct { fields, .. }) => {
                        for (_, t) in fields { let l = self.get(&Q::Lookup(t.clone())); if l.is_empty() || l.starts_with('!') { return format!("!unresolved type {t}"); } }
                        let b = self.get(&Q::Bodies(n.clone()));
                        if b.starts_with('!') { return b; }
                        let e = self.get(&Q::Clash(n.clone()));
                        if !e.is_empty() { return e; }
                    }
                    Some(Item::Macro { .. }) => { let r = self.get(&Q::MacroReady(n.clone())); if r.starts_with('!') { return r; } }
                    None => return "!missing".into(),
                }
                "ok".into()
            }
            Q::CheckAll => {
                self.get(&Q::Items);
                let names: Vec<String> = self.items.keys().cloned().collect();
                names.iter().map(|n| format!("{n}: {}", self.get(&Q::Check(n.clone())))).collect::<Vec<_>>().join("\n")
            }
        }
    }

    /// What the crate means, without the wording of errors: the generated
    /// names with their owners, the generated bodies, which items are
    /// accepted, and which generated names collide.
    fn summary(&mut self) -> Summary {
        let all = self.get(&Q::CheckAll);
        let table = self.get(&Q::NameTable);
        let names = table.lines().filter(|l| !l.starts_with('!')).map(String::from).collect();
        let collisions = table.lines().filter_map(|l| l.strip_suffix(" is already taken")).map(|l| l.rsplit("name ").next().unwrap().to_string()).collect();
        let ok = all.lines().map(|l| { let (n, v) = l.split_once(": ").unwrap(); (n.to_string(), v == "ok") }).collect();
        let bodies = self.structs().into_iter().map(|s| {
            let b = self.get(&Q::Bodies(s.clone()));
            (s, if b.starts_with('!') { "!".to_string() } else { b })
        }).collect();
        Summary { names, bodies, ok, collisions }
    }
}

#[derive(Debug, PartialEq)]
struct Summary { names: BTreeSet<String>, bodies: BTreeMap<String, String>, ok: BTreeMap<String, bool>, collisions: BTreeSet<String> }

fn db(items: &[(&str, Item)]) -> Db {
    let mut d = Db::default();
    for (n, it) in items { d.set(n, it.clone()); }
    d
}
fn strs(xs: &[&str]) -> Vec<String> { xs.iter().map(|s| s.to_string()).collect() }
fn st(fields: &[(&str, &str)], uses: &[&str]) -> Item {
    Item::Struct { fields: fields.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect(), uses: strs(uses) }
}
fn func(refs: &[&str], ret: &str) -> Item { Item::Fn { refs: strs(refs), ret: ret.into(), salt: 0 } }
fn mac(helpers: &[&str], needs: &[&str], suffix: &str, body_refs: &[&str]) -> Item {
    Item::Macro { helpers: strs(helpers), needs: strs(needs), suffix: suffix.into(), per_field: true, reads_type: false, body_refs: strs(body_refs), body_adds: false, body_salt: 0 }
}

/// A builder macro, its helper and its options type, a struct that uses it
/// and a function that calls a generated method: all in one crate.
fn same_crate() -> Vec<(&'static str, Item)> {
    vec![
        ("prefix", func(&[], "with_")),
        ("Opts", st(&[("level", "u32")], &[])),
        ("builder", mac(&["prefix"], &["Opts"], "Builder", &["Request"])),
        ("Request", st(&[("url", "String"), ("retries", "u32")], &["builder"])),
        ("main", func(&["RequestBuilder", "RequestBuilder::with_url"], "")),
        ("other", func(&["Opts"], "")),
    ]
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn chance(&mut self, pct: usize) -> bool { self.below(100) < pct }
    fn pick(&mut self, xs: &[&str]) -> String { xs[self.below(xs.len())].to_string() }
    fn some(&mut self, xs: &[&str], pct: usize) -> Vec<String> { xs.iter().filter(|_| self.chance(pct)).map(|s| s.to_string()).collect() }
}

const TYPES: [&str; 9] = ["u32", "String", "S0", "S1", "S2", "S0B", "S1B", "S2View", "Nope"];
const NAMES: [&str; 12] = ["S0", "S1", "S0B", "S1B", "S2B", "S0View", "S0B::with_a", "S1B::set_a", "S1B::with_b", "h0", "f0", "Nope"];

fn gen_item(r: &mut Rng, name: &str) -> Item {
    match &name[..1] {
        "S" => {
            let mut fields = vec![];
            for f in ["a", "b", "c"] { if r.chance(55) { fields.push((f.to_string(), r.pick(&TYPES))); } }
            Item::Struct { fields, uses: r.some(&["MA", "MB", "MC"], 40) }
        }
        "h" => Item::Fn { refs: if name == "h0" && r.chance(30) { strs(&["h1"]) } else { vec![] }, ret: r.pick(&["with_", "set_", ""]), salt: r.below(3) as u32 },
        "M" => Item::Macro {
            helpers: r.some(&["h0", "h1", "h2"], 40),
            needs: r.some(&["S0", "S0B", "S1B", "S2View", "Nope"], 14),
            suffix: if r.chance(80) { if name == "MA" { "B".into() } else { "View".into() } } else { r.pick(&["B", "View", ""]) },
            per_field: r.chance(70), reads_type: false,
            body_refs: r.some(&NAMES, 10), body_adds: r.chance(3), body_salt: r.below(3) as u32,
        },
        _ => Item::Fn { refs: r.some(&NAMES, 15), ret: String::new(), salt: r.below(3) as u32 },
    }
}

const ITEMS: [&str; 10] = ["S0", "S1", "S2", "h0", "h1", "MA", "MB", "f0", "f1", "f2"];
/// Items that edits may add, delete and add again. `S0B` and `S1B` are
/// structs whose names a macro may also generate.
const EXTRA: [&str; 6] = ["S3", "S0B", "S1B", "MC", "f3", "h2"];

fn gen_crate(r: &mut Rng) -> Vec<(&'static str, Item)> {
    let mut c: Vec<_> = ITEMS.iter().map(|n| (*n, gen_item(r, n))).collect();
    for n in EXTRA { if r.chance(30) { c.push((n, gen_item(r, n))); } }
    c
}

/// The same crate, asked in different orders, must mean the same thing.
fn order_disagreement(seed: u64, crates: usize) -> Option<String> {
    let mut r = Rng(seed);
    for _ in 0..crates {
        let c = gen_crate(&mut r);
        let base = db(&c).summary();
        for _ in 0..4 {
            let mut d = db(&c);
            for _ in 0..6 {
                let n = c[r.below(c.len())].0.to_string();
                let q = match r.below(5) { 0 => Q::Check(n), 1 => Q::NameTable, 2 if n.starts_with('M') => Q::MacroReady(n), 3 if n.starts_with('S') => Q::Skeleton(n), _ => Q::Lookup(r.pick(&NAMES)) };
                d.get(&q);
            }
            let s = d.summary();
            if s != base { return Some(format!("{c:?}\n  one order: {base:?}\n  another:   {s:?}")); }
        }
    }
    None
}

/// After any sequence of edits, the incremental result must equal a
/// rebuild from nothing. Edits change an item, add one, or delete one.
fn incremental_disagreement(seed: u64, crates: usize, edits: usize, m: Mut) -> Option<String> {
    let mut r = Rng(seed);
    for _ in 0..crates {
        let mut c: Vec<(&'static str, Item)> = gen_crate(&mut r);
        let mut d = db(&c);
        d.m = m;
        d.summary();
        for _ in 0..edits {
            let what;
            if r.chance(20) {
                let n = EXTRA[r.below(EXTRA.len())];
                if let Some(i) = c.iter().position(|(k, _)| *k == n) { c.remove(i); d.remove(n); what = format!("deleting {n}"); }
                else { let it = gen_item(&mut r, n); d.set(n, it.clone()); c.push((n, it)); what = format!("adding {n}"); }
            } else {
                let i = r.below(c.len());
                c[i].1 = gen_item(&mut r, c[i].0);
                d.set(c[i].0, c[i].1.clone());
                what = format!("editing {}", c[i].0);
            }
            let (inc, scratch) = (d.summary(), db(&c).summary());
            if inc != scratch { return Some(format!("after {what}:\n  incremental  {inc:?}\n  from nothing {scratch:?}\n  crate: {c:?}")); }
        }
    }
    None
}

fn big(n: usize) -> Db {
    let mut d = db(&same_crate());
    for i in 0..n {
        d.set(&format!("T{i}"), st(&[("a", "u32"), ("b", "String"), ("c", "Opts")], &["builder"]));
        d.set(&format!("g{i}"), Item::Fn { refs: vec![format!("T{i}Builder::with_a"), format!("T{}", (i + 1) % n)], ret: String::new(), salt: 0 });
    }
    d
}

/// Apply one edit and report how many times each kind of query ran.
fn after(d: &mut Db, name: &str, f: impl FnOnce(&mut Item)) -> BTreeMap<&'static str, usize> {
    let mut it = d.items[name].0.clone();
    f(&mut it);
    d.set(name, it);
    d.runs.clear();
    d.summary();
    d.runs.clone()
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("sweep") {
        for seed in 1..=10u64 {
            let s = seed * 0x9e3779b97f4a7c15;
            if let Some(c) = order_disagreement(s, 30_000) { println!("seed {seed}: order\n{c}"); return; }
            if let Some(c) = incremental_disagreement(s, 3_000, 30, Mut::default()) { println!("seed {seed}: incremental\n{c}"); return; }
        }
        println!("10 seeds: 300000 crates in 5 orders each, and 30000 crates x 30 edits against a rebuild: no disagreement");
        return;
    }
    let mut d = db(&same_crate());
    println!("a macro used in the crate that defines it\n{}\n", d.get(&Q::CheckAll).replace('\n', "; "));

    println!("the same crate asked in different orders: {}", match order_disagreement(1, 30_000) { None => "30000 random crates, no disagreement".into(), Some(c) => format!("DISAGREEMENT\n{c}") });
    println!("incremental against a rebuild: {}", match incremental_disagreement(2, 3_000, 30, Mut::default()) { None => "3000 crates x 30 edits, no disagreement".into(), Some(c) => format!("DISAGREEMENT\n{c}") });
    println!("  if a macro's read of its helper is not recorded: {}", if incremental_disagreement(2, 3_000, 30, Mut { bypass_helper: true, ..Mut::default() }).is_some() { "stale result found" } else { "NOT DETECTED" });

    let n = 2_000;
    let mut d = big(n);
    let t = Instant::now();
    d.summary();
    let full = t.elapsed();
    println!("\n{n} structs using one macro, {n} functions calling generated methods: first build {full:?}, {:?}", d.runs);
    let show = |what: &str, d: &mut Db, name: &str, f: &dyn Fn(&mut Item)| {
        let t = Instant::now();
        let runs = after(d, name, f);
        println!("  {what}: {:?}, reran {:?}", t.elapsed(), runs);
    };
    show("edit one function body", &mut d, "g7", &|it| if let Item::Fn { salt, .. } = it { *salt += 1 });
    show("edit the inside of the macro's template", &mut d, "builder", &|it| if let Item::Macro { body_salt, .. } = it { *body_salt += 1 });
    show("edit the helper without changing what it returns", &mut d, "prefix", &|it| if let Item::Fn { salt, .. } = it { *salt += 1 });
    show("add a field to one struct", &mut d, "T5", &|it| if let Item::Struct { fields, .. } = it { fields.push(("d".into(), "u32".into())) });
    show("change the helper so every generated name changes", &mut d, "prefix", &|it| if let Item::Fn { ret, .. } = it { *ret = "set_".into() });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_is_usable_in_its_own_crate() {
        let mut d = db(&same_crate());
        let Summary { names, ok, .. } = d.summary();
        assert!(names.contains("RequestBuilder::with_url=Request"));
        assert!(ok.values().all(|v| *v), "{ok:?}");
    }

    #[test]
    fn a_macro_that_needs_its_own_output_is_a_cycle() {
        let mut c = same_crate();
        c[2].1 = mac(&["prefix"], &["RequestBuilder"], "Builder", &[]);
        let mut d = db(&c);
        assert!(d.get(&Q::MacroReady("builder".into())).starts_with("!cycle"));
        assert!(!d.summary().ok["Request"]);
    }

    #[test]
    fn two_macros_that_need_each_other_are_a_cycle_and_one_way_is_not() {
        let mut c = vec![
            ("A", mac(&[], &["YV"], "B", &[])), ("B", mac(&[], &["XB"], "V", &[])),
            ("X", st(&[("a", "u32")], &["A"])), ("Y", st(&[("a", "u32")], &["B"])),
        ];
        assert!(db(&c).summary().ok.values().all(|v| !*v));
        c[1].1 = mac(&[], &[], "V", &[]);
        let mut d = db(&c);
        let Summary { names, ok, .. } = d.summary();
        assert!(ok.values().all(|v| *v), "{ok:?}");
        assert!(names.contains("XB=X") && names.contains("YV=Y"));
    }

    #[test]
    fn the_names_stage_cannot_read_a_type_and_bodies_cannot_add_names() {
        let mut c = same_crate();
        if let Item::Macro { reads_type, .. } = &mut c[2].1 { *reads_type = true; }
        assert!(db(&c).get(&Q::Skeleton("Request".into())).starts_with("!phase"));
        let mut c = same_crate();
        if let Item::Macro { body_adds, .. } = &mut c[2].1 { *body_adds = true; }
        assert!(db(&c).get(&Q::Bodies("Request".into())).contains("names stage did not produce"));
    }

    #[test]
    fn meaning_does_not_depend_on_the_order_of_questions() {
        let r = order_disagreement(1, 20_000);
        assert!(r.is_none(), "{}", r.unwrap());
    }

    #[test]
    fn incremental_equals_rebuild() {
        let r = incremental_disagreement(2, 2_000, 30, Mut::default());
        assert!(r.is_none(), "{}", r.unwrap());
    }

    #[test]
    fn an_unrecorded_read_gives_a_stale_result() {
        assert!(incremental_disagreement(2, 2_000, 30, Mut { bypass_helper: true, ..Mut::default() }).is_some());
    }

    #[test]
    fn an_unrecorded_read_by_body_generation_gives_a_stale_body() {
        assert!(incremental_disagreement(2, 2_000, 30, Mut { bypass_body: true, ..Mut::default() }).is_some());
    }

    #[test]
    fn a_generated_name_that_is_taken_rejects_the_item_and_is_reported() {
        let mut d = db(&[("M", Item::Macro { helpers: vec![], needs: vec![], suffix: String::new(), per_field: false, reads_type: false, body_refs: vec![], body_adds: false, body_salt: 0 }), ("S", st(&[], &["M"]))]);
        let s = d.summary();
        assert!(s.collisions.contains("S") && !s.ok["S"], "{s:?}");
        let mut d = db(&[("A", mac(&[], &[], "X", &[])), ("B", mac(&[], &[], "X", &[])), ("S", st(&[("a", "u32")], &["A", "B"]))]);
        let s = d.summary();
        assert!(s.collisions.contains("SX") && !s.ok["S"], "{s:?}");
    }

    #[test]
    fn a_producer_that_becomes_ready_later_is_still_checked_for_collisions() {
        // B can run only after A's expansion of S1 exists. Both then generate S2X.
        // Readiness says B can run; it does not say its names are free.
        let mut d = db(&[
            ("A", mac(&[], &[], "X", &[])), ("B", mac(&[], &["S1X"], "X", &[])),
            ("S1", st(&[("a", "u32")], &["A"])), ("S2", st(&[("a", "u32")], &["A", "B"])),
        ]);
        assert!(d.get(&Q::MacroReady("B".into())).starts_with("ok"));
        let s = d.summary();
        assert!(s.collisions.contains("S2X") && !s.ok["S2"] && s.ok["S1"], "{s:?}");
    }

    #[test]
    fn edits_recheck_only_what_they_affect() {
        let n = 300;
        let mut d = big(n);
        d.summary();
        let z = |r: &BTreeMap<&str, usize>, k: &str| r.get(k).copied().unwrap_or(0);

        let r = after(&mut d, "g7", |it| if let Item::Fn { salt, .. } = it { *salt += 1 });
        assert_eq!((z(&r, "item check"), z(&r, "names"), z(&r, "macro check"), z(&r, "bodies")), (1, 0, 0, 0), "{r:?}");

        let r = after(&mut d, "builder", |it| if let Item::Macro { body_salt, .. } = it { *body_salt += 1 });
        assert_eq!((z(&r, "names"), z(&r, "name table")), (0, 0), "{r:?}");
        assert_eq!(z(&r, "bodies"), n + 1, "{r:?}");

        let r = after(&mut d, "prefix", |it| if let Item::Fn { salt, .. } = it { *salt += 1 });
        assert_eq!((z(&r, "helper value"), z(&r, "macro check"), z(&r, "names"), z(&r, "bodies")), (1, 0, 0, 0), "{r:?}");

        let r = after(&mut d, "T5", |it| if let Item::Struct { fields, .. } = it { fields.push(("d".into(), "u32".into())) });
        assert_eq!(z(&r, "names"), 1, "{r:?}");
        assert!(z(&r, "item check") <= 3, "{r:?}");

        let r = after(&mut d, "prefix", |it| if let Item::Fn { ret, .. } = it { *ret = "set_".into() });
        assert_eq!(z(&r, "names"), n + 1, "{r:?}");
        assert!(!d.summary().ok["g7"] && !d.summary().ok["main"]);
        assert!(d.summary().ok["other"]);
    }

    #[test]
    fn without_early_cutoff_a_harmless_helper_edit_reruns_the_names_stage() {
        let mut d = big(50);
        d.m.no_cutoff = true;
        d.summary();
        let r = after(&mut d, "prefix", |it| if let Item::Fn { salt, .. } = it { *salt += 1 });
        assert!(r.get("names").copied().unwrap_or(0) > 0, "{r:?}");
    }
}
