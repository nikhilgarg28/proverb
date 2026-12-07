//! Spike for RFC 0016, decision M19: when a macro places argument
//! expressions into a template, which part of ownership checking can be
//! done once for the template, and what must each use still check?
//!
//! The answer tried here: check the template once with its arguments
//! abstract, and keep its *residue*: everything it does that an argument
//! could observe (argument placement, operations on argument places and on
//! binders it exposes, permission operations, control flow around them).
//! A use checks the residue with the real arguments, not the expansion.
//! See README.md.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[derive(Clone, Debug, PartialEq)]
enum Ty { Int, Unit, Res, Ref, RefMut, Never }

/// One language for programs, templates and residues. Names starting with
/// `$` are a template's argument places and exposed binder; `t..` are a
/// template's own locals; `q..` are stored quotations.
#[derive(Clone, Debug, PartialEq)]
enum E {
    Int(i64), Unit, NewRes, Var(String), Add(Box<E>, Box<E>),
    Let(String, Box<E>), Block(Vec<E>),
    Borrow(String), BorrowMut(String), Assign(String, Box<E>), SetVia(String, Box<E>),
    Obs(Box<E>), Consume(String),
    Acquire(u8), Release(u8), Need(u8),
    If(u32, Box<E>, Box<E>, Box<E>), Return(Box<E>), Repeat(Box<E>),
    // templates only
    Hole(usize), QLet(String, Box<E>), QHelper(String, String), QSplice(String),
    // produced by expansion and by slicing
    Mark(usize), Expect(Box<E>), Move(String), Touch(String, bool), Placeholder(Ty),
}

// ---------------------------------------------------------------- the ordinary checker

#[derive(Clone, Debug, PartialEq)]
struct VarI { name: String, ty: Ty, moved: bool }
#[derive(Clone, Debug, PartialEq)]
struct Bor { target: String, excl: bool, holder: String }
#[derive(Clone, Debug, PartialEq)]
struct St { scopes: Vec<Vec<VarI>>, bors: Vec<Bor>, perms: BTreeSet<u8> }

struct Ck {
    st: St,
    entry: BTreeSet<u8>,
    /// Template mode: holes are integers, permissions are not known.
    abs: bool,
    /// Mutation: a name that is not in scope is taken to be an integer.
    lax_scope: bool,
    work: usize,
    types: HashMap<String, Ty>,
}

type R = Result<Ty, String>;

impl Ck {
    fn var(&self, n: &str) -> Option<&VarI> { self.st.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|v| v.name == n) }
    fn var_mut(&mut self, n: &str) -> Option<&mut VarI> { self.st.scopes.iter_mut().rev().flat_map(|s| s.iter_mut().rev()).find(|v| v.name == n) }
    fn bind(&mut self, n: &str, ty: Ty) {
        self.types.insert(n.to_string(), ty.clone());
        self.st.scopes.last_mut().unwrap().push(VarI { name: n.into(), ty, moved: false });
    }
    fn touch(&mut self, n: &str, excl: bool) -> Result<(), String> {
        let v = self.var(n).ok_or(format!("{n} is not in scope"))?;
        if v.moved { return Err(format!("{n} was moved")); }
        if self.st.bors.iter().any(|b| b.target == n && (excl || b.excl)) { return Err(format!("{n} is borrowed")); }
        Ok(())
    }
    fn read(&mut self, n: &str) -> R {
        if self.var(n).is_none() && self.lax_scope && n.contains('#') { return Ok(Ty::Int); }
        self.touch(n, false)?;
        let ty = self.var(n).unwrap().ty.clone();
        match ty {
            Ty::Res => { self.touch(n, true)?; self.var_mut(n).unwrap().moved = true; Ok(Ty::Res) }
            Ty::Ref | Ty::RefMut => Err(format!("{n} is a reference and can only be observed or written through")),
            t => Ok(t),
        }
    }
    fn int(&mut self, e: &E) -> R {
        match self.ex(e)? { Ty::Int => Ok(Ty::Int), Ty::Never => Ok(Ty::Never), t => Err(format!("expected Int, found {t:?}")) }
    }
    fn caller_state(&self) -> (Vec<(String, bool)>, BTreeSet<u8>) {
        (self.st.scopes.iter().flatten().map(|v| (v.name.clone(), v.moved)).collect(), self.st.perms.clone())
    }
    fn ex(&mut self, e: &E) -> R {
        self.work += 1;
        Ok(match e {
            E::Int(_) => Ty::Int,
            E::Unit | E::Mark(_) => Ty::Unit,
            E::NewRes => Ty::Res,
            E::Placeholder(t) => t.clone(),
            E::Hole(_) => if self.abs { Ty::Int } else { return Err("a hole outside a template".into()) },
            E::Var(n) => self.read(n)?,
            E::Move(n) => { self.read(n)?; Ty::Unit }
            E::Touch(n, excl) => { self.touch(n, *excl)?; Ty::Unit }
            E::Add(a, b) => { if self.int(a)? == Ty::Never { return Ok(Ty::Never); } self.int(b)? }
            E::Expect(a) => self.int(a)?,
            E::Let(n, v) => {
                match &**v {
                    E::Borrow(m) => { self.touch(m, false)?; self.st.bors.push(Bor { target: m.clone(), excl: false, holder: n.clone() }); self.bind(n, Ty::Ref); }
                    E::BorrowMut(m) => { self.touch(m, true)?; self.st.bors.push(Bor { target: m.clone(), excl: true, holder: n.clone() }); self.bind(n, Ty::RefMut); }
                    _ => match self.ex(v)? {
                        Ty::Never => return Ok(Ty::Never),
                        t @ (Ty::Int | Ty::Res) => self.bind(n, t),
                        t => return Err(format!("cannot bind a {t:?}")),
                    },
                }
                Ty::Unit
            }
            E::Block(items) => {
                self.st.scopes.push(vec![]);
                let mut last = Ok(Ty::Unit);
                for it in items {
                    last = self.ex(it);
                    if matches!(last, Err(_) | Ok(Ty::Never)) { break; }
                }
                let gone: Vec<String> = self.st.scopes.pop().unwrap().into_iter().map(|v| v.name).collect();
                self.st.bors.retain(|b| !gone.contains(&b.holder) && !gone.contains(&b.target));
                last?
            }
            E::Borrow(n) => { self.touch(n, false)?; Ty::Ref }
            E::BorrowMut(n) => { self.touch(n, true)?; Ty::RefMut }
            E::Assign(n, v) => {
                let t = self.ex(v)?;
                if t == Ty::Never { return Ok(Ty::Never); }
                let want = self.var(n).ok_or(format!("{n} is not in scope"))?.ty.clone();
                if t != want || !matches!(t, Ty::Int | Ty::Res) { return Err(format!("cannot assign a {t:?} to {n}")); }
                if self.st.bors.iter().any(|b| &b.target == n) { return Err(format!("{n} is borrowed")); }
                self.var_mut(n).unwrap().moved = false;
                Ty::Unit
            }
            E::SetVia(h, v) => {
                if self.int(v)? == Ty::Never { return Ok(Ty::Never); }
                if self.var(h).map(|x| &x.ty) != Some(&Ty::RefMut) { return Err(format!("{h} is not an exclusive reference")); }
                Ty::Unit
            }
            E::Obs(a) => {
                match &**a {
                    E::Var(n) if matches!(self.var(n).map(|v| &v.ty), Some(Ty::Ref | Ty::RefMut)) => {}
                    E::Borrow(n) => self.touch(n, false)?,
                    _ => if self.int(a)? == Ty::Never { return Ok(Ty::Never); },
                }
                Ty::Unit
            }
            E::Consume(n) => {
                if self.var(n).is_none() && self.lax_scope && n.contains('#') { return Ok(Ty::Unit); }
                self.touch(n, true)?;
                if self.var(n).unwrap().ty != Ty::Res { return Err(format!("{n} is not a resource")); }
                self.var_mut(n).unwrap().moved = true;
                Ty::Unit
            }
            E::Acquire(p) => { if !self.abs && !self.st.perms.insert(*p) { return Err(format!("permission {p} is already held")); } Ty::Unit }
            E::Release(p) => { if !self.abs && !self.st.perms.remove(p) { return Err(format!("permission {p} is not held")); } Ty::Unit }
            E::Need(p) => { if !self.abs && !self.st.perms.contains(p) { return Err(format!("permission {p} is needed and not held")); } Ty::Unit }
            E::If(_, c, t, f) => {
                match self.ex(c)? { Ty::Never => return Ok(Ty::Never), Ty::Int | Ty::Unit => {} t => return Err(format!("a condition cannot be a {t:?}")) }
                let before = self.st.clone();
                let tt = self.ex(t)?;
                let after_t = std::mem::replace(&mut self.st, before);
                let tf = self.ex(f)?;
                match (tt, tf) {
                    (Ty::Never, tf) => tf,
                    (tt, Ty::Never) => { self.st = after_t; tt }
                    (tt, tf) => {
                        if after_t != self.st { return Err("the branches leave resources in different states".into()); }
                        if tt != tf { return Err("the branches have different types".into()); }
                        tt
                    }
                }
            }
            E::Return(v) => {
                if self.int(v)? == Ty::Never { return Ok(Ty::Never); }
                if !self.abs && self.st.perms != self.entry { return Err("returns holding different permissions than on entry".into()); }
                Ty::Never
            }
            E::Repeat(b) => {
                let before = self.caller_state();
                if self.ex(b)? == Ty::Never { return Ok(Ty::Never); }
                if before != self.caller_state() { return Err("a repeated body changes resources".into()); }
                Ty::Unit
            }
            E::QLet(..) | E::QHelper(..) | E::QSplice(_) => return Err("a quotation outside a template".into()),
        })
    }
}

const CALLER: [(&str, Ty); 5] = [("x", Ty::Int), ("y", Ty::Int), ("c", Ty::Int), ("r", Ty::Res), ("q", Ty::Res)];

fn checker(vars: &[(String, Ty)], entry: &BTreeSet<u8>, abs: bool, lax_scope: bool) -> Ck {
    let scope = vars.iter().map(|(n, t)| VarI { name: n.clone(), ty: t.clone(), moved: false }).collect();
    Ck { st: St { scopes: vec![scope], bors: vec![], perms: entry.clone() }, entry: entry.clone(), abs, lax_scope, work: 0, types: HashMap::new() }
}

/// Check a whole function body. Returns the work done.
fn check_fn(body: &E, entry: &BTreeSet<u8>) -> Result<usize, String> {
    let vars: Vec<(String, Ty)> = CALLER.iter().map(|(n, t)| (n.to_string(), t.clone())).collect();
    let mut ck = checker(&vars, entry, false, false);
    let t = ck.ex(body)?;
    if t != Ty::Never && ck.st.perms != *entry { return Err("ends holding different permissions than on entry".into()); }
    Ok(ck.work)
}

// ---------------------------------------------------------------- running a program

#[derive(Clone, Debug, PartialEq)]
enum V { Int(i64), Unit, Res, Ref(String) }
#[derive(Clone, Debug, PartialEq)]
enum Ev { Mark(usize), Acq(u8), Rel(u8), Need(u8), Consume(String), Ret }

/// What a caller can tell about a run: which arguments ran, in what order
/// and how often; permission operations; resources consumed; whether it
/// returned early; and the resources and permissions left.
#[derive(Debug, PartialEq)]
struct Seen { trace: Vec<Ev>, moved: BTreeSet<String>, perms: BTreeSet<u8>, returned: bool }

struct Run { scopes: Vec<Vec<(String, V)>>, moved: BTreeSet<String>, perms: BTreeSet<u8>, trace: Vec<Ev>, dec: HashMap<u32, VecDeque<bool>>, replay: bool, lost: bool }

impl Run {
    fn slot(&mut self, n: &str) -> &mut V { self.scopes.iter_mut().rev().flat_map(|s| s.iter_mut().rev()).find(|(k, _)| k == n).map(|(_, v)| v).expect("checked programs do not read unbound names") }
    fn ev(&mut self, e: &E) -> Result<V, ()> {
        Ok(match e {
            E::Int(n) => V::Int(*n),
            E::Unit => V::Unit,
            E::NewRes | E::Placeholder(Ty::Res) => V::Res,
            E::Placeholder(_) => V::Int(0),
            E::Mark(i) => { self.trace.push(Ev::Mark(*i)); V::Unit }
            E::Var(n) => { let v = self.slot(n).clone(); if v == V::Res && !n.contains('#') { self.moved.insert(n.clone()); } v }
            E::Move(n) => { if !n.contains('#') { self.moved.insert(n.clone()); } V::Unit }
            E::Touch(..) => V::Unit,
            E::Add(a, b) => { let (a, b) = (self.ev(a)?, self.ev(b)?); match (a, b) { (V::Int(a), V::Int(b)) => V::Int(a.wrapping_add(b)), _ => V::Int(0) } }
            E::Expect(a) | E::Obs(a) => { let v = self.ev(a)?; if matches!(e, E::Expect(_)) { v } else { V::Unit } }
            E::Let(n, v) => { let v = self.ev(v)?; self.scopes.last_mut().unwrap().push((n.clone(), v)); V::Unit }
            E::Block(items) => {
                self.scopes.push(vec![]);
                let mut last = Ok(V::Unit);
                for it in items { last = self.ev(it); if last.is_err() { break; } }
                self.scopes.pop();
                last?
            }
            E::Borrow(n) | E::BorrowMut(n) => V::Ref(n.clone()),
            E::Assign(n, v) => { let v = self.ev(v)?; *self.slot(n) = v; self.moved.remove(n); V::Unit }
            E::SetVia(h, v) => { let v = self.ev(v)?; if let V::Ref(t) = self.slot(h).clone() { *self.slot(&t) = v; } V::Unit }
            E::Consume(n) => { if !n.contains('#') { self.trace.push(Ev::Consume(n.clone())); self.moved.insert(n.clone()); } V::Unit }
            E::Acquire(p) => { self.trace.push(Ev::Acq(*p)); self.perms.insert(*p); V::Unit }
            E::Release(p) => { self.trace.push(Ev::Rel(*p)); self.perms.remove(p); V::Unit }
            E::Need(p) => { self.trace.push(Ev::Need(*p)); V::Unit }
            E::If(id, c, t, f) => {
                let cv = self.ev(c)?;
                let d = if self.replay {
                    self.dec.get_mut(id).and_then(|q| q.pop_front()).unwrap_or_else(|| { self.lost = true; false })
                } else { let d = matches!(cv, V::Int(n) if n != 0); self.dec.entry(*id).or_default().push_back(d); d };
                self.ev(if d { t } else { f })?
            }
            E::Return(v) => { self.ev(v)?; self.trace.push(Ev::Ret); return Err(()); }
            E::Repeat(b) => { self.ev(b)?; self.ev(b)?; V::Unit }
            E::Hole(_) | E::QLet(..) | E::QHelper(..) | E::QSplice(_) => unreachable!(),
        })
    }
}

fn run(body: &E, entry: &BTreeSet<u8>, inputs: [i64; 3], replay: Option<HashMap<u32, VecDeque<bool>>>) -> (Seen, HashMap<u32, VecDeque<bool>>, bool) {
    let scope = vec![("x".into(), V::Int(inputs[0])), ("y".into(), V::Int(inputs[1])), ("c".into(), V::Int(inputs[2])), ("r".into(), V::Res), ("q".into(), V::Res)];
    let mut r = Run { scopes: vec![scope], moved: BTreeSet::new(), perms: entry.clone(), trace: vec![], replay: replay.is_some(), dec: replay.unwrap_or_default(), lost: false };
    let returned = r.ev(body).is_err();
    // A branch the residue kept must have used every decision the expansion made at it.
    let mut kept = BTreeSet::new();
    if_ids(body, &mut kept);
    let leftover = r.replay && r.dec.iter().any(|(id, q)| kept.contains(id) && !q.is_empty());
    (Seen { trace: r.trace, moved: r.moved, perms: r.perms, returned }, r.dec, r.lost || leftover)
}

fn if_ids(e: &E, out: &mut BTreeSet<u32>) {
    match e {
        E::If(id, c, t, f) => { out.insert(*id); if_ids(c, out); if_ids(t, out); if_ids(f, out); }
        E::Add(a, b) => { if_ids(a, out); if_ids(b, out); }
        E::Let(_, a) | E::Assign(_, a) | E::SetVia(_, a) | E::Obs(a) | E::Return(a) | E::Repeat(a) | E::Expect(a) => if_ids(a, out),
        E::Block(v) => v.iter().for_each(|i| if_ids(i, out)),
        _ => {}
    }
}

// ---------------------------------------------------------------- macros

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind { Val, PlaceInt, PlaceRes }
#[derive(Clone, Debug)]
struct Macro { params: Vec<Kind>, body: E }
#[derive(Clone, Debug)]
enum Arg { Val(E), Place(String) }
#[derive(Clone, Debug)]
struct Use { args: Vec<Arg>, entry: BTreeSet<u8>, inputs: [i64; 3] }

/// Resolve a template's own names and quotations. Each of its locals gets
/// a name no program can write. A quotation is resolved where it is
/// created; if it is placed where one of its names is gone, that name
/// stays unbound.
struct Pre { ren: Vec<Vec<(String, String)>>, quotes: Vec<(String, E)>, n: usize }
impl Pre {
    fn name(&self, n: &str) -> String {
        if !n.starts_with('t') { return n.to_string(); }
        self.ren.iter().rev().flat_map(|s| s.iter().rev()).find(|(k, _)| k == n).map(|(_, v)| v.clone()).unwrap_or(format!("{n}#unbound"))
    }
    fn go(&mut self, e: &E) -> E {
        let b = |me: &mut Self, e: &E| Box::new(me.go(e));
        match e {
            E::Var(n) => E::Var(self.name(n)),
            E::Borrow(n) => E::Borrow(self.name(n)),
            E::BorrowMut(n) => E::BorrowMut(self.name(n)),
            E::Consume(n) => E::Consume(self.name(n)),
            E::Assign(n, v) => E::Assign(self.name(n), b(self, v)),
            E::SetVia(n, v) => E::SetVia(self.name(n), b(self, v)),
            E::Let(n, v) => {
                let v = b(self, v);
                if n.starts_with('t') {
                    self.n += 1;
                    let fresh = format!("{n}#{}", self.n);
                    self.ren.last_mut().unwrap().push((n.clone(), fresh.clone()));
                    E::Let(fresh, v)
                } else { E::Let(n.clone(), v) }
            }
            E::Block(items) => { self.ren.push(vec![]); let v = items.iter().map(|i| self.go(i)).collect(); self.ren.pop(); E::Block(v) }
            E::Add(x, y) => E::Add(b(self, x), b(self, y)),
            E::Obs(x) => E::Obs(b(self, x)),
            E::If(id, c, t, f) => E::If(*id, b(self, c), b(self, t), b(self, f)),
            E::Return(x) => E::Return(b(self, x)),
            E::Repeat(x) => E::Repeat(b(self, x)),
            E::QLet(q, body) => { let r = self.go(body); self.quotes.push((q.clone(), r)); E::Unit }
            E::QHelper(q2, q1) => { let r = self.quote(q1); self.quotes.push((q2.clone(), E::Block(vec![r]))); E::Unit }
            E::QSplice(q) => self.quote(q),
            other => other.clone(),
        }
    }
    fn quote(&self, q: &str) -> E { self.quotes.iter().rev().find(|(k, _)| k == q).map(|(_, e)| e.clone()).unwrap_or(E::Var(format!("{q}#unbound"))) }
}

fn resolve(m: &Macro) -> E { Pre { ren: vec![vec![]], quotes: vec![], n: 0 }.go(&m.body) }

#[derive(Clone, Copy, Default)]
struct Weak {
    no_moves: bool,    // the residue forgets moves and assignments of argument places
    no_borrows: bool,  // the residue forgets borrows of argument places
    no_perms: bool,    // the residue forgets permission operations
    no_exits: bool,    // the residue forgets early returns
    once: bool,        // the residue keeps only the first placement of each argument
    lax_scope: bool,   // the definition check accepts a name that is not in scope
}

fn visible(n: &str) -> bool { n.starts_with('$') }

/// What a template does that an argument could observe, in order.
fn slice(e: &E, types: &HashMap<String, Ty>, w: &Weak, seen: &mut BTreeSet<usize>) -> Vec<E> {
    let ty = |n: &str| types.get(n).cloned().unwrap_or(Ty::Int);
    let mut go = |e: &E| slice(e, types, w, seen);
    match e {
        E::Hole(i) => if w.once && !seen.insert(*i) { vec![] } else { vec![E::Hole(*i)] },
        E::Var(n) if visible(n) => if ty(n) == Ty::Res { if w.no_moves { vec![] } else { vec![E::Move(n.clone())] } } else { vec![E::Touch(n.clone(), false)] },
        E::Let(n, v) => match &**v {
            E::Borrow(m) | E::BorrowMut(m) if visible(m) => if w.no_borrows { vec![] } else { vec![e.clone()] },
            _ => { let mut out = go(v); if visible(n) { out.push(E::Let(n.clone(), Box::new(E::Placeholder(ty(n))))); } out }
        },
        E::Borrow(n) if visible(n) => vec![E::Touch(n.clone(), false)],
        E::BorrowMut(n) if visible(n) => vec![E::Touch(n.clone(), true)],
        E::Assign(n, v) => { let mut out = go(v); if visible(n) && !w.no_moves { out.push(E::Assign(n.clone(), Box::new(E::Placeholder(ty(n))))); } out }
        E::Consume(n) if visible(n) => if w.no_moves { vec![] } else { vec![e.clone()] },
        E::Acquire(_) | E::Release(_) | E::Need(_) => if w.no_perms { vec![] } else { vec![e.clone()] },
        E::Add(a, b) => { let mut out = go(a); out.extend(go(b)); out }
        E::Obs(a) | E::SetVia(_, a) => go(a),
        E::Block(items) => { let inner: Vec<E> = items.iter().flat_map(|i| go(i)).collect(); if inner.is_empty() { vec![] } else { vec![E::Block(inner)] } }
        E::If(id, c, t, f) => {
            let mut out = go(c);
            let (mut st, mut sf) = (go(t), go(f));
            // A branch of the residue has no value of its own.
            if !st.is_empty() || !sf.is_empty() { st.push(E::Unit); sf.push(E::Unit); out.push(E::If(*id, Box::new(E::Unit), Box::new(E::Block(st)), Box::new(E::Block(sf)))); }
            out
        }
        E::Return(v) => { let mut out = go(v); if !w.no_exits { out.push(E::Return(Box::new(E::Int(0)))); } out }
        E::Repeat(b) => { let sb = go(b); if sb.is_empty() { vec![] } else { vec![E::Repeat(Box::new(E::Block(sb)))] } }
        _ => vec![],
    }
}

struct Def { resolved: E, residue: E, work: usize }

/// Check a macro once. Its arguments are abstract: a value argument is
/// some integer expression, a place argument some variable of its type,
/// and the permissions held are unknown.
fn define(m: &Macro, w: &Weak) -> Result<Def, String> {
    let resolved = resolve(m);
    let vars: Vec<(String, Ty)> = m.params.iter().enumerate().filter_map(|(i, k)| match k {
        Kind::Val => None,
        Kind::PlaceInt => Some((format!("${i}"), Ty::Int)),
        Kind::PlaceRes => Some((format!("${i}"), Ty::Res)),
    }).collect();
    let mut ck = checker(&vars, &BTreeSet::new(), true, w.lax_scope);
    match ck.ex(&resolved)? { Ty::Int | Ty::Never => {} t => return Err(format!("a template must produce an Int, not {t:?}")) }
    let mut types = ck.types.clone();
    for (n, t) in &vars { types.insert(n.clone(), t.clone()); }
    let residue = E::Block(slice(&resolved, &types, w, &mut BTreeSet::new()));
    Ok(Def { work: ck.work + size(&resolved), resolved, residue })
}

fn size(e: &E) -> usize {
    1 + match e {
        E::Add(a, b) => size(a) + size(b),
        E::Let(_, a) | E::Assign(_, a) | E::SetVia(_, a) | E::Obs(a) | E::Return(a) | E::Repeat(a) | E::Expect(a) | E::QLet(_, a) => size(a),
        E::Block(v) => v.iter().map(size).sum(),
        E::If(_, c, t, f) => size(c) + size(t) + size(f),
        _ => 0,
    }
}

/// Put a use's arguments into resolved template code or into a residue.
fn inst(e: &E, u: &Use) -> E {
    let nm = |n: &str| -> String {
        if n == "$b" { return "b0".into(); }
        match n.strip_prefix('$').and_then(|i| i.parse::<usize>().ok()).and_then(|i| u.args.get(i)) { Some(Arg::Place(p)) => p.clone(), _ => n.to_string() }
    };
    let b = |e: &E| Box::new(inst(e, u));
    match e {
        E::Hole(i) => match u.args.get(*i) { Some(Arg::Val(a)) => E::Block(vec![E::Mark(*i), E::Expect(Box::new(a.clone()))]), _ => E::Var(format!("${i}")) },
        E::Var(n) => E::Var(nm(n)), E::Borrow(n) => E::Borrow(nm(n)), E::BorrowMut(n) => E::BorrowMut(nm(n)),
        E::Consume(n) => E::Consume(nm(n)), E::Move(n) => E::Move(nm(n)), E::Touch(n, x) => E::Touch(nm(n), *x),
        E::Let(n, v) => E::Let(nm(n), b(v)), E::Assign(n, v) => E::Assign(nm(n), b(v)), E::SetVia(n, v) => E::SetVia(nm(n), b(v)),
        E::Add(x, y) => E::Add(b(x), b(y)), E::Obs(x) => E::Obs(b(x)), E::Return(x) => E::Return(b(x)), E::Repeat(x) => E::Repeat(b(x)),
        E::Block(v) => E::Block(v.iter().map(|i| inst(i, u)).collect()),
        E::If(id, c, t, f) => E::If(*id, b(c), b(t), b(f)),
        other => other.clone(),
    }
}

fn kinds_fit(m: &Macro, u: &Use) -> bool {
    m.params.len() == u.args.len() && m.params.iter().zip(&u.args).all(|(k, a)| match (k, a) {
        (Kind::Val, Arg::Val(_)) => true,
        (Kind::PlaceInt, Arg::Place(p)) => ["x", "y"].contains(&p.as_str()),
        (Kind::PlaceRes, Arg::Place(p)) => ["r", "q"].contains(&p.as_str()),
        _ => false,
    })
}

/// A use, checked through the residue. Returns the work done.
fn compose(d: &Def, u: &Use) -> Result<usize, String> { check_fn(&inst(&d.residue, u), &u.entry) }
/// A use, checked by expanding and checking everything.
fn full(d: &Def, u: &Use) -> Result<usize, String> { check_fn(&inst(&d.resolved, u), &u.entry) }

/// The two success criteria for one macro and one use. `Err` is a
/// counterexample. `Ok(true)` means the use was accepted and compared.
fn judge(m: &Macro, u: &Use, w: &Weak) -> Result<bool, String> {
    let Ok(d) = define(m, w) else { return Ok(false) };
    if !kinds_fit(m, u) || compose(&d, u).is_err() { return Ok(false); }
    if let Err(e) = full(&d, u) { return Err(format!("safety: accepted through the residue, but the expansion is rejected: {e}")); }
    let (a, dec, _) = run(&inst(&d.resolved, u), &u.entry, u.inputs, None);
    let (b, _, lost) = run(&inst(&d.residue, u), &u.entry, u.inputs, Some(dec));
    if lost || a != b { return Err(format!("behavior: the expansion did {a:?}\n  the residue predicts {b:?}")); }
    Ok(true)
}

// ---------------------------------------------------------------- hand-written cases

fn v(n: &str) -> E { E::Var(n.into()) }
fn blk(items: Vec<E>) -> E { E::Block(items) }
fn let_(n: &str, e: E) -> E { E::Let(n.into(), Box::new(e)) }
fn arg(items: Vec<E>) -> Arg { let mut items = items; items.push(E::Int(0)); Arg::Val(blk(items)) }
fn place(n: &str) -> Arg { Arg::Place(n.into()) }
fn obs(e: E) -> E { E::Obs(Box::new(e)) }
fn use_(args: Vec<Arg>) -> Use { Use { args, entry: BTreeSet::new(), inputs: [1, 2, 1] } }
fn mac(params: &[Kind], items: Vec<E>) -> Macro { let mut items = items; items.push(E::Int(0)); Macro { params: params.to_vec(), body: blk(items) } }

/// (name, macro, a use that must be accepted, a use that must be rejected, the weakening that hides the rejection)
fn cases() -> Vec<(&'static str, Macro, Option<Use>, Option<Use>, Weak)> {
    use Kind::*;
    let set_x = || arg(vec![E::Assign("x".into(), Box::new(E::Int(1)))]);
    let set_y = || arg(vec![E::Assign("y".into(), Box::new(E::Int(1)))]);
    let eat = |n: &str| arg(vec![E::Consume(n.into())]);
    vec![
        ("a borrow of the first argument held across the second",
            mac(&[PlaceInt, Val], vec![let_("t0", E::Borrow("$0".into())), E::Hole(1), obs(v("t0"))]),
            Some(use_(vec![place("x"), set_y()])), Some(use_(vec![place("x"), set_x()])), Weak { no_borrows: true, ..Weak::default() }),
        ("a borrow of the first argument that ends before the second",
            mac(&[PlaceInt, Val], vec![blk(vec![let_("t0", E::Borrow("$0".into())), obs(v("t0"))]), E::Hole(1)]),
            Some(use_(vec![place("x"), set_x()])), None, Weak::default()),
        ("two arguments that consume",
            mac(&[Val, Val], vec![E::Hole(0), E::Hole(1)]),
            Some(use_(vec![eat("r"), eat("q")])), Some(use_(vec![eat("r"), eat("r")])), Weak { once: false, no_moves: false, ..Weak::default() }),
        ("the first argument moved by the template, then the second runs",
            mac(&[PlaceRes, Val], vec![let_("t0", v("$0")), E::Hole(1), E::Consume("t0".into())]),
            Some(use_(vec![place("r"), eat("q")])), Some(use_(vec![place("r"), eat("r")])), Weak { no_moves: true, ..Weak::default() }),
        ("a permission released between two arguments",
            mac(&[Val, Val], vec![E::Acquire(0), E::Hole(0), E::Release(0), E::Hole(1)]),
            Some(use_(vec![arg(vec![E::Need(0)]), arg(vec![])])), Some(use_(vec![arg(vec![E::Need(0)]), arg(vec![E::Need(0)])])), Weak::default()),
        ("a permission passed from one argument to the next",
            mac(&[Val, Val], vec![E::Hole(0), E::Hole(1)]),
            Some(use_(vec![arg(vec![E::Acquire(1)]), arg(vec![E::Need(1), E::Release(1)])])), Some(use_(vec![arg(vec![E::Acquire(1)]), arg(vec![])])), Weak::default()),
        ("an argument that returns while the template holds a permission",
            mac(&[Val], vec![E::Acquire(0), E::Hole(0), E::Release(0)]),
            Some(use_(vec![arg(vec![E::Need(0)])])), Some(use_(vec![arg(vec![E::Return(Box::new(E::Int(1)))])])), Weak { no_perms: true, ..Weak::default() }),
        ("an argument placed twice",
            mac(&[Val], vec![obs(E::Add(Box::new(E::Hole(0)), Box::new(E::Hole(0))))]),
            Some(use_(vec![arg(vec![obs(v("x"))])])), Some(use_(vec![eat("r")])), Weak { once: true, ..Weak::default() }),
        ("the result of the first argument kept across the second",
            mac(&[Val, Val], vec![let_("t0", E::Hole(0)), E::Hole(1), obs(v("t0"))]),
            Some(use_(vec![eat("r"), set_x()])), None, Weak::default()),
        ("a binder the template exposes to an argument",
            mac(&[Val], vec![let_("$b", E::NewRes), E::Hole(0)]),
            Some(use_(vec![eat("b0")])), Some(use_(vec![arg(vec![obs(v("b0"))])])), Weak::default()),
        ("a template that returns early past an argument's permission",
            mac(&[Val], vec![E::Hole(0), E::Return(Box::new(E::Int(1)))]),
            Some(use_(vec![arg(vec![])])), Some(use_(vec![arg(vec![E::Acquire(0)])])), Weak::default()),
    ]
}

fn stored_quotation(escape: bool) -> Macro {
    // A quotation that consumes a template local is stored, passed through
    // a helper, and placed inside the local's scope or after it.
    let inner = vec![let_("t0", E::NewRes), E::QLet("q0".into(), Box::new(E::Consume("t0".into()))), E::QHelper("q1".into(), "q0".into())];
    let mut inside = inner.clone();
    if !escape { inside.push(E::QSplice("q1".into())); }
    let mut items = vec![blk(inside)];
    if escape { items.push(E::QSplice("q1".into())); }
    items.push(E::Hole(0));
    mac(&[Kind::Val], items)
}

// ---------------------------------------------------------------- random generation

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn chance(&mut self, pct: usize) -> bool { self.below(100) < pct }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T { xs[self.below(xs.len())].clone() }
}

struct Gen<'a> { r: &'a mut Rng, params: Vec<Kind>, ints: Vec<String>, ress: Vec<String>, holders: Vec<String>, quotes: Vec<String>, n: usize, ifs: u32, binder: Option<Ty> }

impl Gen<'_> {
    fn hole(&mut self) -> Option<usize> { let hs: Vec<usize> = (0..self.params.len()).filter(|i| self.params[*i] == Kind::Val).collect(); if hs.is_empty() { None } else { Some(self.r.pick(&hs)) } }
    fn place(&mut self, k: Kind) -> Option<String> { let ps: Vec<usize> = (0..self.params.len()).filter(|i| self.params[*i] == k).collect(); if ps.is_empty() { None } else { Some(format!("${}", self.r.pick(&ps))) } }
    fn int(&mut self) -> E {
        match self.r.below(6) {
            0 | 1 => match self.hole() { Some(i) => E::Hole(i), None => E::Int(1) },
            2 if !self.ints.is_empty() => { let n = self.r.pick(&self.ints.clone()); v(&n) }
            3 => match self.place(Kind::PlaceInt) { Some(p) => v(&p), None => E::Int(2) },
            4 => E::Add(Box::new(self.int()), Box::new(E::Int(1))),
            _ => E::Int(3),
        }
    }
    fn fresh(&mut self) -> String { self.n += 1; format!("t{}", self.n) }
    fn stmt(&mut self, depth: usize) -> E {
        match self.r.below(24) {
            0 | 1 => match self.hole() { Some(i) => E::Hole(i), None => E::Unit },
            2 => { let e = self.int(); let n = self.fresh(); self.ints.push(n.clone()); let_(&n, e) }
            3 => { let n = self.fresh(); self.ress.push(n.clone()); let_(&n, E::NewRes) }
            4 => match self.place(Kind::PlaceRes) { Some(p) => { let n = self.fresh(); self.ress.push(n.clone()); let_(&n, v(&p)) } None => E::Unit },
            5 | 6 => match self.place(Kind::PlaceInt) {
                Some(p) => { let n = self.fresh(); self.holders.push(n.clone()); let_(&n, if self.r.chance(60) { E::Borrow(p) } else { E::BorrowMut(p) }) }
                None => E::Unit,
            },
            7 if !self.holders.is_empty() => { let h = self.r.pick(&self.holders.clone()); if self.r.chance(70) { obs(v(&h)) } else { E::SetVia(h, Box::new(self.int())) } }
            8 => match self.place(Kind::PlaceInt) { Some(p) => E::Assign(p, Box::new(self.int())), None => E::Unit },
            9 => match self.place(Kind::PlaceRes) { Some(p) => if self.r.chance(60) { E::Consume(p) } else { E::Assign(p, Box::new(E::NewRes)) }, None => E::Unit },
            10 if !self.ress.is_empty() => E::Consume(self.r.pick(&self.ress.clone())),
            11 => E::Acquire(self.r.below(2) as u8),
            12 => E::Release(self.r.below(2) as u8),
            13 => E::Need(self.r.below(2) as u8),
            14 | 15 if depth > 0 => {
                self.ifs += 1;
                let id = self.ifs;
                let c = self.int();
                let (t, f) = (self.block(depth - 1, 2), self.block(depth - 1, 2));
                E::If(id, Box::new(c), Box::new(t), Box::new(f))
            }
            16 if depth > 0 => E::Repeat(Box::new(self.block(depth - 1, 2))),
            17 if depth > 0 => self.block(depth - 1, 3),
            18 if self.r.chance(25) => E::Return(Box::new(self.int())),
            19 if self.binder.is_none() => { let t = if self.r.chance(50) { Ty::Int } else { Ty::Res }; self.binder = Some(t.clone()); let_("$b", if t == Ty::Int { E::Int(5) } else { E::NewRes }) }
            20 => {
                let body = match self.r.below(4) {
                    0 if !self.ress.is_empty() => E::Consume(self.r.pick(&self.ress.clone())),
                    1 if !self.ints.is_empty() => obs(v(&self.r.pick(&self.ints.clone()))),
                    2 => match self.hole() { Some(i) => E::Hole(i), None => E::Unit },
                    _ => obs(self.int()),
                };
                self.n += 1;
                let q = format!("q{}", self.n);
                self.quotes.push(q.clone());
                E::QLet(q, Box::new(body))
            }
            21 if !self.quotes.is_empty() => { let q = self.r.pick(&self.quotes.clone()); self.n += 1; let q2 = format!("q{}", self.n); self.quotes.push(q2.clone()); E::QHelper(q2, q) }
            22 | 23 if !self.quotes.is_empty() => E::QSplice(self.r.pick(&self.quotes.clone())),
            _ => obs(self.int()),
        }
    }
    fn block(&mut self, depth: usize, max: usize) -> E {
        // Names declared in a block are forgotten at its end most of the
        // time, so that most references are in scope and some are not.
        let (i, r, h) = (self.ints.len(), self.ress.len(), self.holders.len());
        let n = 1 + self.r.below(max);
        let items = (0..n).map(|_| self.stmt(depth)).collect();
        if self.r.chance(90) { self.ints.truncate(i); self.ress.truncate(r); self.holders.truncate(h); }
        blk(items)
    }
}

fn gen_macro(r: &mut Rng) -> (Macro, Option<Ty>) {
    let params: Vec<Kind> = (0..1 + r.below(3)).map(|_| r.pick(&[Kind::Val, Kind::Val, Kind::PlaceInt, Kind::PlaceRes])).collect();
    let mut g = Gen { r, params: params.clone(), ints: vec![], ress: vec![], holders: vec![], quotes: vec![], n: 0, ifs: 0, binder: None };
    let n = 2 + g.r.below(5);
    let mut items: Vec<E> = (0..n).map(|_| g.stmt(2)).collect();
    items.push(g.int());
    (Macro { params, body: blk(items) }, g.binder)
}

fn gen_arg(r: &mut Rng, binder: &Option<Ty>, ifs: &mut u32, depth: usize) -> E {
    let n = r.below(3);
    let mut items = vec![];
    let mut has_let = false;
    for _ in 0..n {
        items.push(match r.below(16) {
            0 | 1 => E::Assign(r.pick(&["x", "y"]).into(), Box::new(E::Int(7))),
            2 | 3 => E::Consume(r.pick(&["r", "q"]).into()),
            4 => E::Need(r.below(2) as u8),
            5 => E::Acquire(r.below(2) as u8),
            6 => E::Release(r.below(2) as u8),
            7 => obs(v(r.pick(&["x", "y", "c"]))),
            8 => obs(E::Borrow(r.pick(&["x", "y"]).into())),
            9 if !has_let => { has_let = true; let_("a0", E::Borrow(r.pick(&["x", "y"]).into())) }
            10 if r.chance(30) => E::Return(Box::new(E::Int(9))),
            11 | 12 if depth > 0 => { *ifs += 1; let id = 1000 + *ifs; E::If(id, Box::new(v(r.pick(&["c", "x"]))), Box::new(gen_arg(r, binder, ifs, depth - 1)), Box::new(gen_arg(r, binder, ifs, depth - 1))) }
            13 | 14 => match binder { Some(Ty::Res) => E::Consume("b0".into()), Some(_) => obs(v("b0")), None => obs(E::Int(4)) },
            _ => obs(E::Add(Box::new(v("x")), Box::new(v("y")))),
        });
    }
    items.push(if r.chance(20) { v(r.pick(&["x", "y"])) } else { E::Int(0) });
    blk(items)
}

fn gen_use(r: &mut Rng, m: &Macro, binder: &Option<Ty>) -> Use {
    let mut ifs = 0;
    let args = m.params.iter().map(|k| match k {
        Kind::Val => Arg::Val(gen_arg(r, binder, &mut ifs, 1)),
        Kind::PlaceInt => place(r.pick(&["x", "y"])),
        Kind::PlaceRes => place(r.pick(&["r", "q"])),
    }).collect();
    let entry = (0..2u8).filter(|_| r.chance(25)).collect();
    Use { args, entry, inputs: [r.below(3) as i64, r.below(3) as i64, r.below(2) as i64] }
}

#[derive(Default, Debug)]
struct Tally { macros: usize, defined: usize, uses: usize, accepted: usize, full_only: usize }

/// Search for a use that the residue accepts and the expansion does not,
/// or where the two behave differently.
fn search(seed: u64, macros: usize, uses: usize, w: &Weak) -> (Option<String>, Tally) {
    let mut r = Rng(seed);
    let mut t = Tally::default();
    for _ in 0..macros {
        let (m, binder) = gen_macro(&mut r);
        t.macros += 1;
        let honest = define(&m, &Weak::default());
        if honest.is_ok() { t.defined += 1; }
        for _ in 0..uses {
            let u = gen_use(&mut r, &m, &binder);
            t.uses += 1;
            match judge(&m, &u, w) {
                Err(why) => return (Some(format!("{why}\n  macro: {m:?}\n  use: {u:?}")), t),
                Ok(true) => t.accepted += 1,
                Ok(false) => if let Ok(d) = &honest { if full(d, &u).is_ok() { t.full_only += 1; } },
            }
        }
    }
    (None, t)
}

const WEAKENINGS: [(&str, Weak); 6] = [
    ("moves and assignments of argument places", Weak { no_moves: true, no_borrows: false, no_perms: false, no_exits: false, once: false, lax_scope: false }),
    ("borrows of argument places", Weak { no_moves: false, no_borrows: true, no_perms: false, no_exits: false, once: false, lax_scope: false }),
    ("permission operations", Weak { no_moves: false, no_borrows: false, no_perms: true, no_exits: false, once: false, lax_scope: false }),
    ("early returns", Weak { no_moves: false, no_borrows: false, no_perms: false, no_exits: true, once: false, lax_scope: false }),
    ("every placement of an argument after the first", Weak { no_moves: false, no_borrows: false, no_perms: false, no_exits: false, once: true, lax_scope: false }),
    ("names that are not in scope (at the definition)", Weak { no_moves: false, no_borrows: false, no_perms: false, no_exits: false, once: false, lax_scope: true }),
];

/// A template with `inner` statements of its own between `holes` argument
/// placements, nested `nest` blocks deep.
fn shaped(holes: usize, inner: usize, nest: usize) -> Macro {
    let mut items = vec![];
    for h in 0..holes {
        for k in 0..inner { items.push(let_(&format!("t{}", h * 100 + k), E::Add(Box::new(E::Int(1)), Box::new(E::Int(2))))); items.push(obs(v(&format!("t{}", h * 100 + k)))); }
        items.push(E::Hole(h));
    }
    let mut body = blk(items);
    for _ in 0..nest { body = blk(vec![let_("t9999", E::Int(0)), body]); }
    Macro { params: vec![Kind::Val; holes], body: blk(vec![body, E::Int(0)]) }
}

fn main() {
    println!("hand-written cases (through the residue / by expansion)");
    for (name, m, good, bad, _) in cases() {
        let d = define(&m, &Weak::default()).expect("defined");
        let show = |u: &Option<Use>| u.as_ref().map(|u| format!("{} / {}", if compose(&d, u).is_ok() { "accepted" } else { "rejected" }, if full(&d, u).is_ok() { "accepted" } else { "rejected" })).unwrap_or("-".into());
        println!("  {name}\n      valid use: {};  invalid use: {}", show(&good), show(&bad));
    }
    println!("  a stored quotation placed inside its binder: {}", if define(&stored_quotation(false), &Weak::default()).is_ok() { "defined" } else { "rejected" });
    println!("  a stored quotation placed after its binder:  {}", if define(&stored_quotation(true), &Weak::default()).is_ok() { "defined" } else { "rejected" });

    println!("\nrandom macros and uses");
    let (mut cex, mut t) = (None, Tally::default());
    for seed in 1..=10u64 {
        let (c, x) = search(seed * 0x9e3779b97f4a7c15, 30_000, 12, &Weak::default());
        t.macros += x.macros; t.defined += x.defined; t.uses += x.uses; t.accepted += x.accepted; t.full_only += x.full_only;
        if c.is_some() { cex = c; break; }
    }
    println!("  {} macros, {} accepted at definition; {} uses, {} accepted through the residue and compared", t.macros, t.defined, t.uses, t.accepted);
    println!("  uses the expansion accepts and the residue does not: {}", t.full_only);
    println!("  disagreements: {}", cex.as_deref().unwrap_or("none"));
    for (what, w) in WEAKENINGS {
        let (c, _) = search(7, 60_000, 12, &w);
        println!("  if the residue forgets {what}: {}", if c.is_some() { "counterexample found" } else { "NOT DETECTED" });
    }

    println!("\nwork, in nodes visited by the checker");
    println!("  {:>5} {:>6} {:>5} | {:>10} | {:>12} {:>13} {:>6}", "holes", "inner", "nest", "definition", "use: residue", "use: expanded", "saved");
    for (holes, inner, nest) in [(1, 0, 0), (1, 10, 0), (1, 100, 0), (4, 10, 0), (16, 10, 0), (4, 10, 8), (4, 0, 0), (16, 0, 0)] {
        let m = shaped(holes, inner, nest);
        let d = define(&m, &Weak::default()).unwrap();
        let u = use_((0..holes).map(|_| arg(vec![obs(v("x")), E::Assign("y".into(), Box::new(E::Int(1)))])).collect());
        let (a, b) = (compose(&d, &u).unwrap(), full(&d, &u).unwrap());
        println!("  {holes:>5} {inner:>6} {nest:>5} | {:>10} | {a:>12} {b:>13} {:>5}%", d.work, 100 * (b - a) / b);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_uses_are_accepted_and_invalid_ones_rejected() {
        for (name, m, good, bad, _) in cases() {
            let d = define(&m, &Weak::default()).expect(name);
            if let Some(u) = good {
                assert!(compose(&d, &u).is_ok(), "{name}: valid use rejected through the residue: {:?}", compose(&d, &u));
                assert_eq!(judge(&m, &u, &Weak::default()), Ok(true), "{name}");
            }
            if let Some(u) = bad {
                assert!(compose(&d, &u).is_err(), "{name}: invalid use accepted through the residue");
                assert!(full(&d, &u).is_err(), "{name}: invalid use accepted by expansion");
            }
        }
    }

    #[test]
    fn each_hand_written_rejection_needs_its_part_of_the_residue() {
        for (name, m, _, bad, w) in cases() {
            let Some(u) = bad else { continue };
            if !(w.no_moves || w.no_borrows || w.no_perms || w.no_exits || w.once) { continue; }
            assert!(judge(&m, &u, &w).is_err(), "{name}: the weakened residue still rejects");
        }
    }

    #[test]
    fn a_quotation_cannot_leave_its_binder() {
        assert!(define(&stored_quotation(false), &Weak::default()).is_ok());
        assert!(define(&stored_quotation(true), &Weak::default()).is_err());
        let lax = Weak { lax_scope: true, ..Weak::default() };
        let m = stored_quotation(true);
        assert!(judge(&m, &use_(vec![arg(vec![])]), &lax).is_err());
    }

    #[test]
    fn the_residue_agrees_with_expansion_on_safety_and_behavior() {
        let (cex, t) = search(1, 40_000, 12, &Weak::default());
        assert!(cex.is_none(), "{}", cex.unwrap());
        assert!(t.accepted > 20_000, "useful acceptance: {t:?}");
        assert_eq!(t.full_only, 0, "in this model the residue rejects nothing the expansion accepts: {t:?}");
    }

    #[test]
    fn each_part_of_the_residue_is_needed() {
        for (what, w) in WEAKENINGS {
            assert!(search(7, 60_000, 12, &w).0.is_some(), "no counterexample when the residue forgets {what}");
        }
    }

    #[test]
    fn a_use_costs_less_through_the_residue_when_the_template_has_code_of_its_own() {
        let d = define(&shaped(4, 10, 0), &Weak::default()).unwrap();
        let u = use_((0..4).map(|_| arg(vec![obs(v("x"))])).collect());
        assert!(compose(&d, &u).unwrap() * 2 < full(&d, &u).unwrap());
    }
}

#[cfg(test)]
mod probe {
    use super::*;
    #[test]
    #[ignore]
    fn show_uses_only_expansion_accepts() {
        let mut r = Rng(3);
        let mut why: BTreeMap<String, (usize, String)> = BTreeMap::new();
        for _ in 0..40_000 {
            let (m, binder) = gen_macro(&mut r);
            let Ok(d) = define(&m, &Weak::default()) else { continue };
            for _ in 0..12 {
                let u = gen_use(&mut r, &m, &binder);
                if let (Err(e), Ok(_)) = (compose(&d, &u), full(&d, &u)) {
                    let key: String = e.chars().filter(|c| !c.is_ascii_digit()).collect();
                    let ent = why.entry(key).or_insert((0, format!("{:?}\n   residue {:?}\n   use {:?}", d.resolved, d.residue, u.args)));
                    ent.0 += 1;
                }
            }
        }
        for (k, (n, ex)) in why { println!("{n} x {k}\n   {ex}\n"); }
    }
}
