//! Spike for RFC 0006, decision M19: do facts and path conditions crossing
//! between a template and its arguments leave anything for a definition
//! check to reuse?
//!
//! Integers only; no resources. Places are versioned by substitution: a
//! fact is about the value a place had when the fact was established.
//! See README.md.

use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------- syntax

#[derive(Clone, Debug, PartialEq)]
enum T { Int(i64), Var(String), Add(Box<T>, Box<T>) }
#[derive(Clone, Copy, Debug, PartialEq)]
enum Op { Lt, Le, Eq, Ne }
#[derive(Clone, Debug, PartialEq)]
struct P { op: Op, a: T, b: T, known: bool }

/// Names: `$0`.. are a template's place arguments, `$b` a binder it
/// exposes, `t..` its own locals. `x y z c` and `b0` are the caller's.
#[derive(Clone, Debug, PartialEq)]
enum S {
    Let(String, T),
    /// Place value argument `i` here; optionally name its result.
    Splice(Option<String>, usize),
    Set(String, T),
    /// Give a place a new value of which only the predicate is known.
    SetSuch(String, P),
    Require(u32, P),
    If(P, Vec<S>, Vec<S>),
    Return,
    Block(Vec<S>),
    Mark(usize),
    /// Check a term and discard it.
    Eval(T),
}

fn p(op: Op, a: T, b: T) -> P { P { op, a, b, known: true } }
fn var(n: &str) -> T { T::Var(n.into()) }
fn plus(a: T, k: i64) -> T { T::Add(Box::new(a), Box::new(T::Int(k))) }

// ---------------------------------------------------------------- a small prover

/// A linear term: a sum of symbols with coefficients, and a constant.
#[derive(Clone, Debug, PartialEq, Default)]
struct Lin { c: BTreeMap<u32, i64>, k: i64 }
impl Lin {
    fn int(k: i64) -> Lin { Lin { c: BTreeMap::new(), k } }
    fn sym(s: u32) -> Lin { Lin { c: [(s, 1)].into(), k: 0 } }
    fn add(&self, o: &Lin, scale: i64) -> Option<Lin> {
        let mut r = self.clone();
        for (s, v) in &o.c {
            let e = r.c.entry(*s).or_insert(0);
            *e = e.checked_add(v.checked_mul(scale)?)?;
            if *e == 0 { r.c.remove(s); }
        }
        r.k = r.k.checked_add(o.k.checked_mul(scale)?)?;
        Some(r)
    }
    fn scaled(&self, by: i64) -> Option<Lin> { Lin::default().add(self, by) }
}

/// Is the conjunction of `l <= 0` for every `l` impossible? Fourier-Motzkin
/// over the rationals: "yes" is sound for integers; "no" may be a miss.
fn unsat(mut cons: Vec<Lin>, steps: &mut usize) -> bool {
    loop {
        if cons.iter().any(|l| l.c.is_empty() && l.k > 0) { return true; }
        let Some(v) = cons.iter().flat_map(|l| l.c.keys()).next().copied() else { return false };
        let (mut pos, mut neg, mut rest) = (vec![], vec![], vec![]);
        for l in cons { match l.c.get(&v).copied().unwrap_or(0) { 0 => rest.push(l), x if x > 0 => pos.push(l), _ => neg.push(l) } }
        for a in &pos {
            for b in &neg {
                *steps += 1;
                let (ca, cb) = (a.c[&v], -b.c[&v]);
                let Some(l) = a.scaled(cb).and_then(|x| b.scaled(ca).and_then(|y| x.add(&y, 1))) else { return false };
                if !rest.contains(&l) { rest.push(l); }
            }
        }
        if rest.len() > 600 { return false; }
        cons = rest;
    }
}

// ---------------------------------------------------------------- the checker

#[derive(Clone)]
struct St { scopes: Vec<Vec<(String, Lin)>>, facts: Vec<Lin>, next: u32 }
impl St {
    fn fresh(&mut self) -> Lin { self.next += 1; Lin::sym(self.next) }
    fn get(&self, n: &str) -> Option<Lin> { self.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|(k, _)| k == n).map(|(_, l)| l.clone()) }
    fn set_place(&mut self, n: &str, l: Lin) {
        match self.scopes[0].iter_mut().find(|(k, _)| k == n) { Some(e) => e.1 = l, None => self.scopes[0].push((n.into(), l)) }
    }
}

#[derive(Default)]
struct Ck {
    /// Template mode: a splice is an unknown argument.
    abs: bool,
    lax_scope: bool,
    no_havoc: bool,
    /// Template mode: for each requirement, whether every path proved it.
    proven: BTreeMap<u32, bool>,
    queries: usize,
    steps: usize,
    facts_peak: usize,
    visits: usize,
}

enum Frame<'a> { Code(&'a [S]), Pop }

impl Ck {
    fn term(&self, st: &mut St, t: &T) -> Result<Lin, String> {
        Ok(match t {
            T::Int(k) => Lin::int(*k),
            T::Var(n) => match st.get(n) { Some(l) => l, None if self.lax_scope && n.contains('#') => st.fresh(), None => return Err(format!("{n} is not in scope")) },
            T::Add(a, b) => { let (a, b) = (self.term(st, a)?, self.term(st, b)?); a.add(&b, 1).ok_or("overflow")? }
        })
    }
    /// A predicate as `l <= 0` constraints, or none when it says nothing usable.
    fn cons(&self, st: &mut St, q: &P, negate: bool) -> Result<Vec<Lin>, String> {
        let (a, b) = (self.term(st, &q.a)?, self.term(st, &q.b)?);
        if !q.known { return Ok(vec![]); }
        let d = |x: &Lin, y: &Lin, k: i64| x.add(y, -1).and_then(|l| l.add(&Lin::int(k), 1)).ok_or("overflow".to_string());
        Ok(match (q.op, negate) {
            (Op::Lt, false) => vec![d(&a, &b, 1)?],
            (Op::Le, false) => vec![d(&a, &b, 0)?],
            (Op::Lt, true) => vec![d(&b, &a, 0)?],
            (Op::Le, true) => vec![d(&b, &a, 1)?],
            (Op::Eq, false) | (Op::Ne, true) => vec![d(&a, &b, 0)?, d(&b, &a, 0)?],
            (Op::Eq, true) | (Op::Ne, false) => vec![],
        })
    }
    fn refute(&mut self, st: &St, extra: Lin) -> bool {
        self.queries += 1;
        let mut c = st.facts.clone();
        c.push(extra);
        unsat(c, &mut self.steps)
    }
    fn prove(&mut self, st: &mut St, q: &P) -> Result<bool, String> {
        let (a, b) = (self.term(st, &q.a)?, self.term(st, &q.b)?);
        if !q.known { return Ok(false); }
        let gt = |x: &Lin, y: &Lin, k: i64| x.add(y, -1).and_then(|l| l.add(&Lin::int(k), 1));
        // To prove a claim, refute its negation.
        let (Some(not_lt), Some(not_le), Some(not_ge)) = (gt(&b, &a, 0), gt(&b, &a, 1), gt(&a, &b, 1)) else { return Ok(false) };
        Ok(match q.op {
            Op::Lt => self.refute(st, not_lt),
            Op::Le => self.refute(st, not_le),
            Op::Eq => self.refute(st, not_le) && self.refute(st, not_ge),
            Op::Ne => { let (Some(a_ge), Some(b_ge)) = (gt(&b, &a, 0), gt(&a, &b, 0)) else { return Ok(false) }; self.refute(st, a_ge) || self.refute(st, b_ge) }
        })
    }
    /// Every path through the code is followed separately.
    fn go(&mut self, mut st: St, mut work: Vec<Frame>) -> Result<(), String> {
        loop {
            self.facts_peak = self.facts_peak.max(st.facts.len());
            let s = match work.pop() {
                None => return Ok(()),
                Some(Frame::Pop) => { st.scopes.pop(); continue; }
                Some(Frame::Code([])) => continue,
                Some(Frame::Code([first, rest @ ..])) => { work.push(Frame::Code(rest)); first }
            };
            self.visits += 1;
            match s {
                S::Mark(_) => {}
                S::Eval(t) => { self.term(&mut st, t)?; }
                S::Let(n, t) => { let l = self.term(&mut st, t)?; st.scopes.last_mut().unwrap().push((n.clone(), l)); }
                S::Splice(n, _) => {
                    if !self.abs { return Err("a splice outside a template".into()); }
                    // An unknown argument may write any place it can name.
                    if !self.no_havoc { for i in 0..st.scopes[0].len() { let f = st.fresh(); st.scopes[0][i].1 = f; } }
                    if let Some(n) = n { let f = st.fresh(); st.scopes.last_mut().unwrap().push((n.clone(), f)); }
                }
                S::Set(n, t) => { let l = self.term(&mut st, t)?; st.set_place(n, l); }
                S::SetSuch(n, q) => { let f = st.fresh(); st.set_place(n, f); let c = self.cons(&mut st, q, false)?; st.facts.extend(c); }
                S::Require(id, q) => {
                    let ok = self.prove(&mut st, q)?;
                    if self.abs { let e = self.proven.entry(*id).or_insert(true); *e = *e && ok; }
                    else if !ok { return Err(format!("requirement {id} is not established")); }
                }
                S::Return => return Ok(()),
                S::Block(b) => { st.scopes.push(vec![]); work.push(Frame::Pop); work.push(Frame::Code(b)); }
                S::If(c, t, f) => {
                    for (branch, negate) in [(t, false), (f, true)] {
                        let mut s2 = st.clone();
                        let cs = self.cons(&mut s2, c, negate)?;
                        s2.facts.extend(cs);
                        // A branch whose condition contradicts what is known is not reachable.
                        s2.scopes.push(vec![]);
                        let mut w2: Vec<Frame> = work.iter().map(|f| match f { Frame::Code(c) => Frame::Code(c), Frame::Pop => Frame::Pop }).collect();
                        w2.push(Frame::Pop);
                        w2.push(Frame::Code(branch));
                        self.go(s2, w2)?;
                    }
                    return Ok(());
                }
            }
        }
    }
}

// ---------------------------------------------------------------- running

#[derive(Debug, PartialEq)]
struct Seen { marks: Vec<usize>, places: BTreeMap<String, i128>, returned: bool }

/// Values are mathematical integers, as in the prover: `i128` cannot
/// overflow on programs this small.
struct Run { scopes: Vec<Vec<(String, i128)>>, marks: Vec<usize>, broken: Option<u32>, stuck: bool }
impl Run {
    fn get(&self, n: &str) -> i128 { self.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|(k, _)| k == n).map(|x| x.1).unwrap_or(0) }
    fn set(&mut self, n: &str, v: i128) { match self.scopes[0].iter_mut().find(|(k, _)| k == n) { Some(e) => e.1 = v, None => self.scopes[0].push((n.into(), v)) } }
    fn t(&self, t: &T) -> i128 { match t { T::Int(k) => *k as i128, T::Var(n) => self.get(n), T::Add(a, b) => self.t(a) + self.t(b) } }
    fn p(&self, q: &P) -> bool { let (a, b) = (self.t(&q.a), self.t(&q.b)); match q.op { Op::Lt => a < b, Op::Le => a <= b, Op::Eq => a == b, Op::Ne => a != b } }
    fn go(&mut self, code: &[S]) -> bool {
        for s in code {
            match s {
                S::Mark(i) => self.marks.push(*i),
                S::Eval(_) => {}
                S::Let(n, t) => { let v = self.t(t); self.scopes.last_mut().unwrap().push((n.clone(), v)); }
                S::Set(n, t) => { let v = self.t(t); self.set(n, v); }
                S::SetSuch(n, q) => {
                    let pick = (0..40).map(|i: i128| if i % 2 == 0 { i / 2 } else { -(i + 1) / 2 }).find(|v| { self.set(n, *v); self.p(q) });
                    // No value found: this run says nothing about what follows.
                    match pick { Some(v) => self.set(n, v), None => { self.stuck = true; return false; } }
                }
                S::Require(id, q) => if !self.p(q) && self.broken.is_none() { self.broken = Some(*id) },
                S::Return => return false,
                S::Block(b) => { self.scopes.push(vec![]); let c = self.go(b); self.scopes.pop(); if !c { return false; } }
                S::If(c, t, f) => { let b = if self.p(c) { t } else { f }; self.scopes.push(vec![]); let c = self.go(b); self.scopes.pop(); if !c { return false; } }
                S::Splice(..) => unreachable!(),
            }
        }
        true
    }
}

/// `None` when the run could not choose a value for a place.
fn run(code: &[S], inputs: &[(&str, i64)]) -> Option<(Seen, Option<u32>)> {
    let mut r = Run { scopes: vec![inputs.iter().map(|(n, v)| (n.to_string(), *v as i128)).collect()], marks: vec![], broken: None, stuck: false };
    let returned = !r.go(code);
    if r.stuck { return None; }
    // Only the caller's places are compared; a template's locals are its own.
    Some((Seen { marks: r.marks, places: r.scopes[0].iter().filter(|(n, _)| !n.contains('#')).cloned().collect(), returned }, r.broken))
}

// ---------------------------------------------------------------- macros

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind { Val, Place }
#[derive(Clone, Debug)]
struct Macro { params: Vec<Kind>, body: Vec<S> }
#[derive(Clone, Debug)]
enum Arg { Val(Vec<S>, T), Place(String) }
#[derive(Clone, Debug)]
struct Use { args: Vec<Arg>, entry: Vec<P>, inputs: [i64; 4] }

const CALLER: [&str; 4] = ["x", "y", "z", "c"];

/// Give each of a template's locals a name no program can write.
fn resolve(code: &[S], ren: &mut Vec<Vec<(String, String)>>, n: &mut usize) -> Vec<S> {
    fn nm(ren: &[Vec<(String, String)>], x: &str) -> String {
        if !x.starts_with('t') { return x.to_string(); }
        ren.iter().rev().flat_map(|s| s.iter().rev()).find(|(k, _)| k == x).map(|(_, v)| v.clone()).unwrap_or(format!("{x}#unbound"))
    }
    fn t(ren: &[Vec<(String, String)>], x: &T) -> T { match x { T::Var(v) => T::Var(nm(ren, v)), T::Add(a, b) => T::Add(Box::new(t(ren, a)), Box::new(t(ren, b))), k => k.clone() } }
    fn pr(ren: &[Vec<(String, String)>], q: &P) -> P { P { op: q.op, a: t(ren, &q.a), b: t(ren, &q.b), known: q.known } }
    fn bind(ren: &mut Vec<Vec<(String, String)>>, n: &mut usize, x: &str) -> String { *n += 1; let f = format!("{x}#{n}"); ren.last_mut().unwrap().push((x.to_string(), f.clone())); f }
    let mut out = vec![];
    for s in code {
        out.push(match s {
            S::Let(x, e) => { let e = t(ren, e); S::Let(bind(ren, n, x), e) }
            S::Splice(x, i) => S::Splice(x.as_ref().map(|x| bind(ren, n, x)), *i),
            S::Set(x, e) => S::Set(x.clone(), t(ren, e)),
            S::SetSuch(x, q) => S::SetSuch(x.clone(), pr(ren, q)),
            S::Require(id, q) => S::Require(*id, pr(ren, q)),
            S::If(c, a, b) => {
                let c = pr(ren, c);
                ren.push(vec![]); let a = resolve(a, ren, n); ren.pop();
                ren.push(vec![]); let b = resolve(b, ren, n); ren.pop();
                S::If(c, a, b)
            }
            S::Block(b) => { ren.push(vec![]); let b = resolve(b, ren, n); ren.pop(); S::Block(b) }
            other => other.clone(),
        });
    }
    out
}

#[derive(Clone, Copy, Default, Debug)]
struct Weak {
    drop_requires: bool, // the residue keeps none of the template's requirements
    drop_sets: bool,     // the residue forgets the template's writes to places
    no_havoc: bool,      // the definition check assumes an argument writes nothing
    lax_scope: bool,     // the definition check accepts a name that is not in scope
    forget_conds: bool,  // the residue keeps a branch but not what it tests
    drop_lets: bool,     // the residue keeps no private computation
    allow_alias: bool,   // two place arguments may name one place
}

fn names_t(t: &T, out: &mut BTreeSet<String>) { match t { T::Var(n) => { out.insert(n.clone()); } T::Add(a, b) => { names_t(a, out); names_t(b, out); } _ => {} } }
fn names_p(q: &P, out: &mut BTreeSet<String>) { names_t(&q.a, out); names_t(&q.b, out); }

/// What a use must still check: placements, writes to places, the
/// requirements the definition could not establish, exits, the branches
/// around any of those with their conditions, and the private computation
/// those depend on. `need` is the set of locals wanted by what follows.
fn slice(code: &[S], need: &mut BTreeSet<String>, proven: &BTreeMap<u32, bool>, w: &Weak) -> Vec<S> {
    let mut out = vec![];
    for s in code.iter().rev() {
        match s {
            S::Let(n, e) => if need.contains(n) && !w.drop_lets { names_t(e, need); out.push(s.clone()); },
            S::Splice(n, i) => out.push(S::Splice(n.clone().filter(|n| need.contains(n) && !w.drop_lets), *i)),
            S::Set(_, e) => if !w.drop_sets { names_t(e, need); out.push(s.clone()); },
            S::SetSuch(_, q) => if !w.drop_sets { names_p(q, need); out.push(s.clone()); },
            S::Require(id, q) => if !w.drop_requires && proven.get(id) != Some(&true) { names_p(q, need); out.push(s.clone()); },
            S::Return => out.push(S::Return),
            S::Mark(_) | S::Eval(_) => {}
            S::Block(b) => { let inner = slice(b, need, proven, w); if !inner.is_empty() { out.push(S::Block(inner)); } }
            S::If(c, t, f) => {
                let (mut n1, mut n2) = (need.clone(), need.clone());
                let (st, sf) = (slice(t, &mut n1, proven, w), slice(f, &mut n2, proven, w));
                if !st.is_empty() || !sf.is_empty() {
                    need.extend(n1); need.extend(n2);
                    let mut c = c.clone();
                    if w.forget_conds { c.known = false; } else { names_p(&c, need); }
                    out.push(S::If(c, st, sf));
                }
            }
        }
    }
    out.reverse();
    out
}

struct Def { resolved: Vec<S>, residue: Vec<S>, queries: usize, steps: usize, kept_lets: usize, dropped_requires: usize }

fn count(code: &[S], f: &dyn Fn(&S) -> bool) -> usize {
    code.iter().map(|s| f(s) as usize + match s { S::If(_, a, b) => count(a, f) + count(b, f), S::Block(b) => count(b, f), _ => 0 }).sum()
}
fn size(code: &[S]) -> usize { count(code, &|_| true) }

fn define(m: &Macro, w: &Weak) -> Result<Def, String> {
    let resolved = resolve(&m.body, &mut vec![vec![]], &mut 0);
    let mut ck = Ck { abs: true, lax_scope: w.lax_scope, no_havoc: w.no_havoc, ..Ck::default() };
    let mut st = St { scopes: vec![vec![]], facts: vec![], next: 0 };
    for (i, k) in m.params.iter().enumerate() { if *k == Kind::Place { let f = st.fresh(); st.scopes[0].push((format!("${i}"), f)); } }
    ck.go(st, vec![Frame::Code(&resolved)])?;
    let residue = slice(&resolved, &mut BTreeSet::new(), &ck.proven, w);
    Ok(Def {
        kept_lets: count(&residue, &|s| matches!(s, S::Let(..) | S::Splice(Some(_), _))),
        dropped_requires: count(&resolved, &|s| matches!(s, S::Require(..))) - count(&residue, &|s| matches!(s, S::Require(..))),
        resolved, residue, queries: ck.queries, steps: ck.steps,
    })
}

fn inst(code: &[S], u: &Use) -> Vec<S> {
    fn nm(u: &Use, n: &str) -> String {
        if n == "$b" { return "b0".into(); }
        match n.strip_prefix('$').and_then(|i| i.parse::<usize>().ok()).and_then(|i| u.args.get(i)) { Some(Arg::Place(p)) => p.clone(), _ => n.to_string() }
    }
    fn t(u: &Use, x: &T) -> T { match x { T::Var(v) => T::Var(nm(u, v)), T::Add(a, b) => T::Add(Box::new(t(u, a)), Box::new(t(u, b))), k => k.clone() } }
    fn pr(u: &Use, q: &P) -> P { P { op: q.op, a: t(u, &q.a), b: t(u, &q.b), known: q.known } }
    let mut out = vec![];
    for s in code {
        match s {
            S::Splice(n, i) => match u.args.get(*i) {
                Some(Arg::Val(stmts, value)) => {
                    out.push(S::Mark(*i));
                    out.extend(stmts.iter().cloned());
                    // The argument's value is checked whether or not its result is used.
                    match n { Some(n) => out.push(S::Let(n.clone(), value.clone())), None => out.push(S::Eval(value.clone())) }
                }
                _ => out.push(S::Require(9999, p(Op::Lt, T::Int(0), T::Int(0)))),
            },
            S::Let(n, e) => out.push(S::Let(n.clone(), t(u, e))),
            S::Set(n, e) => out.push(S::Set(nm(u, n), t(u, e))),
            S::SetSuch(n, q) => out.push(S::SetSuch(nm(u, n), pr(u, q))),
            S::Require(id, q) => out.push(S::Require(*id, pr(u, q))),
            S::If(c, a, b) => out.push(S::If(pr(u, c), inst(a, u), inst(b, u))),
            S::Block(b) => out.push(S::Block(inst(b, u))),
            other => out.push(other.clone()),
        }
    }
    out
}

#[derive(Default, Clone, Copy, Debug)]
struct Cost { queries: usize, steps: usize, visits: usize, facts_peak: usize }

fn check_use(code: &[S], u: &Use) -> Result<Cost, String> {
    let mut ck = Ck::default();
    let mut st = St { scopes: vec![vec![]], facts: vec![], next: 0 };
    for n in CALLER { let f = st.fresh(); st.scopes[0].push((n.to_string(), f)); }
    for q in &u.entry { let c = ck.cons(&mut st, q, false)?; st.facts.extend(c); }
    ck.go(st, vec![Frame::Code(code)])?;
    Ok(Cost { queries: ck.queries, steps: ck.steps, visits: ck.visits, facts_peak: ck.facts_peak })
}

fn kinds_fit(m: &Macro, u: &Use) -> bool {
    m.params.len() == u.args.len() && m.params.iter().zip(&u.args).all(|(k, a)| matches!((k, a), (Kind::Val, Arg::Val(..)) | (Kind::Place, Arg::Place(_))))
}

#[derive(Debug, PartialEq)]
enum Verdict {
    /// Accepted by both routes. `ran` says whether the two were also run and compared.
    Agreed { ran: bool },
    Rejected,
    OnlyExpansion,
    /// Checked by expansion because one place was passed twice.
    Fallback { accepted: bool },
}

/// `Err` is a counterexample to safety or to behavior.
fn judge(m: &Macro, u: &Use, w: &Weak) -> Result<Verdict, String> {
    let Ok(d) = define(m, w) else { return Ok(Verdict::Rejected) };
    if !kinds_fit(m, u) { return Ok(Verdict::Rejected); }
    // What the definition established assumed its place arguments are
    // different places. A use that passes one place twice is checked by
    // expansion instead.
    let places: Vec<&String> = u.args.iter().filter_map(|a| match a { Arg::Place(p) => Some(p), _ => None }).collect();
    if !w.allow_alias && places.iter().collect::<BTreeSet<_>>().len() != places.len() {
        let full = inst(&d.resolved, u);
        if check_use(&full, u).is_err() { return Ok(Verdict::Fallback { accepted: false }); }
        let inputs: Vec<(&str, i64)> = CALLER.iter().copied().zip(u.inputs).collect();
        if let Some((_, Some(id))) = run(&full, &inputs) { return Err(format!("the prover accepted requirement {id}, which is false when run (one place passed twice)")); }
        return Ok(Verdict::Fallback { accepted: true });
    }
    let (full, res) = (inst(&d.resolved, u), inst(&d.residue, u));
    let (by_expansion, by_residue) = (check_use(&full, u), check_use(&res, u));
    if by_residue.is_err() { return Ok(if by_expansion.is_ok() { Verdict::OnlyExpansion } else { Verdict::Rejected }); }
    if let Err(e) = by_expansion { return Err(format!("safety: accepted through the residue, but the expansion is rejected: {e}")); }
    let inputs: Vec<(&str, i64)> = CALLER.iter().copied().zip(u.inputs).collect();
    let Some((a, broken)) = run(&full, &inputs) else { return Ok(Verdict::Agreed { ran: false }) };
    if let Some(id) = broken { return Err(format!("the prover accepted requirement {id}, which is false when run")); }
    if !w.forget_conds {
        match run(&res, &inputs) {
            Some((b, _)) if a == b => {}
            b => return Err(format!("behavior: the expansion did {a:?}\n  the residue predicts {:?}", b.map(|x| x.0))),
        }
    }
    Ok(Verdict::Agreed { ran: !w.forget_conds })
}

// ---------------------------------------------------------------- the acceptance cases

fn val(stmts: Vec<S>, value: T) -> Arg { Arg::Val(stmts, value) }
fn place(n: &str) -> Arg { Arg::Place(n.into()) }
fn use_(args: Vec<Arg>) -> Use { Use { args, entry: vec![], inputs: [3, 7, 1, 1] } }
fn req(a: T, op: Op, b: T) -> S { S::Require(1000, p(op, a, b)) }
fn gt0(n: &str) -> P { p(Op::Lt, T::Int(0), var(n)) }

/// (name, macro, a use that must be accepted, a use that must be rejected)
fn cases() -> Vec<(&'static str, Macro, Use, Use)> {
    use Kind::*;
    vec![
        ("the template branches on x > 0 and the argument requires it",
            Macro { params: vec![Place, Val], body: vec![S::If(gt0("$0"), vec![S::Splice(None, 1)], vec![])] },
            use_(vec![place("x"), val(vec![req(T::Int(0), Op::Lt, var("x"))], T::Int(0))]),
            use_(vec![place("x"), val(vec![req(T::Int(5), Op::Lt, var("x"))], T::Int(0))])),
        ("the argument establishes a fact that later template code requires",
            Macro { params: vec![Val, Place], body: vec![S::Splice(None, 0), S::Require(1, gt0("$1"))] },
            use_(vec![val(vec![S::SetSuch("x".into(), gt0("x"))], T::Int(0)), place("x")]),
            use_(vec![val(vec![], T::Int(0)), place("x")])),
        ("the argument changes x after a fact about x was established",
            Macro { params: vec![Place, Val], body: vec![S::SetSuch("$0".into(), gt0("$0")), S::Splice(None, 1), S::Require(1, gt0("$0"))] },
            use_(vec![place("x"), val(vec![S::Set("y".into(), T::Int(-5))], T::Int(0))]),
            use_(vec![place("x"), val(vec![S::Set("x".into(), T::Int(-5))], T::Int(0))])),
        ("a fact about the old value of x survives a write to x, and says nothing of the new value",
            Macro { params: vec![Place, Val], body: vec![S::SetSuch("$0".into(), gt0("$0")), S::Let("t0".into(), var("$0")), S::Splice(None, 1), S::Require(1, gt0("t0"))] },
            use_(vec![place("x"), val(vec![S::Set("x".into(), T::Int(-5))], T::Int(0))]),
            use_(vec![place("x"), val(vec![S::Set("x".into(), T::Int(-5)), req(T::Int(0), Op::Lt, var("x"))], T::Int(0))])),
        ("two branches establish different facts and one returns",
            Macro { params: vec![Place, Place, Val], body: vec![S::If(gt0("$0"), vec![S::SetSuch("$1".into(), p(Op::Lt, T::Int(5), var("$1")))], vec![S::Return]), S::Splice(None, 2)] },
            use_(vec![place("x"), place("y"), val(vec![req(T::Int(5), Op::Lt, var("y")), req(T::Int(0), Op::Lt, var("x"))], T::Int(0))]),
            use_(vec![place("x"), place("y"), val(vec![req(T::Int(9), Op::Lt, var("y"))], T::Int(0))])),
        ("a fact about a binder the template exposes",
            Macro { params: vec![Val], body: vec![S::SetSuch("$b".into(), gt0("$b")), S::Splice(None, 0)] },
            use_(vec![val(vec![req(T::Int(0), Op::Lt, var("b0"))], T::Int(0))]),
            use_(vec![val(vec![req(T::Int(3), Op::Lt, var("b0"))], T::Int(0))])),
        ("private computation on one argument's result guards the next argument",
            Macro { params: vec![Val, Val], body: vec![
                S::Splice(Some("t0".into()), 0), S::Let("t1".into(), plus(var("t0"), 1)),
                S::If(p(Op::Lt, T::Int(0), var("t1")), vec![S::Splice(None, 1)], vec![])] },
            use_(vec![val(vec![], var("x")), val(vec![req(T::Int(0), Op::Le, var("x"))], T::Int(0))]),
            use_(vec![val(vec![], var("x")), val(vec![req(T::Int(0), Op::Lt, var("x"))], T::Int(0))])),
    ]
}

fn escaping_witness() -> Macro {
    // A local is used after the block that declared it has ended.
    Macro { params: vec![Kind::Val], body: vec![S::Block(vec![S::Let("t0".into(), T::Int(1))]), S::Let("t1".into(), plus(var("t0"), 1)), S::Splice(None, 0)] }
}

// ---------------------------------------------------------------- random generation

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn chance(&mut self, pct: usize) -> bool { self.below(100) < pct }
    fn pick<X: Clone>(&mut self, xs: &[X]) -> X { xs[self.below(xs.len())].clone() }
}

fn gen_term(r: &mut Rng, names: &[String]) -> T {
    let base = if names.is_empty() || r.chance(25) { T::Int(r.below(6) as i64 - 2) } else { T::Var(r.pick(names)) };
    if r.chance(35) { plus(base, r.below(4) as i64 - 1) } else { base }
}
fn gen_pred(r: &mut Rng, names: &[String]) -> P {
    let op = r.pick(&[Op::Lt, Op::Lt, Op::Le, Op::Le, Op::Eq, Op::Ne]);
    p(op, gen_term(r, names), gen_term(r, names))
}

struct Gen<'a> { r: &'a mut Rng, params: Vec<Kind>, locals: Vec<String>, n: usize, req: u32, binder: bool }
impl Gen<'_> {
    fn places(&self) -> Vec<String> {
        let mut v: Vec<String> = (0..self.params.len()).filter(|i| self.params[*i] == Kind::Place).map(|i| format!("${i}")).collect();
        if self.binder { v.push("$b".into()); }
        v
    }
    fn names(&self) -> Vec<String> { let mut v = self.places(); v.extend(self.locals.iter().cloned()); v }
    fn hole(&mut self) -> Option<usize> { let hs: Vec<usize> = (0..self.params.len()).filter(|i| self.params[*i] == Kind::Val).collect(); if hs.is_empty() { None } else { Some(self.r.pick(&hs)) } }
    fn stmt(&mut self, depth: usize) -> S {
        let names = self.names();
        match self.r.below(20) {
            0..=2 => { self.n += 1; let n = format!("t{}", self.n); let e = gen_term(self.r, &names); self.locals.push(n.clone()); S::Let(n, e) }
            3..=6 => match self.hole() {
                Some(i) => if self.r.chance(50) { self.n += 1; let n = format!("t{}", self.n); self.locals.push(n.clone()); S::Splice(Some(n), i) } else { S::Splice(None, i) },
                None => S::Block(vec![]),
            },
            7 | 8 => { let ps = self.places(); if ps.is_empty() { S::Block(vec![]) } else { S::Set(self.r.pick(&ps), gen_term(self.r, &names)) } }
            9 | 10 => { let ps = self.places(); if ps.is_empty() { S::Block(vec![]) } else { let n = self.r.pick(&ps); let q = p(self.r.pick(&[Op::Lt, Op::Le]), gen_term(self.r, &names), var(&n)); S::SetSuch(n, q) } }
            11..=13 => { self.req += 1; S::Require(self.req, gen_pred(self.r, &names)) }
            14..=16 if depth > 0 => { let c = gen_pred(self.r, &names); let (t, f) = (self.block(depth - 1), self.block(depth - 1)); S::If(c, t, f) }
            17 if depth > 0 => S::Block(self.block(depth - 1)),
            18 if self.r.chance(30) => S::Return,
            19 if !self.binder => { self.binder = true; S::Set("$b".into(), gen_term(self.r, &names)) }
            _ => S::Block(vec![]),
        }
    }
    fn block(&mut self, depth: usize) -> Vec<S> {
        let keep = self.locals.len();
        let n = self.r.below(3);
        let v = (0..n).map(|_| self.stmt(depth)).collect();
        if self.r.chance(92) { self.locals.truncate(keep); }
        v
    }
}

fn gen_macro(r: &mut Rng) -> (Macro, bool) {
    let params: Vec<Kind> = (0..1 + r.below(3)).map(|_| r.pick(&[Kind::Val, Kind::Val, Kind::Place])).collect();
    let mut g = Gen { r, params: params.clone(), locals: vec![], n: 0, req: 0, binder: false };
    let n = 2 + g.r.below(6);
    let body = (0..n).map(|_| g.stmt(2)).collect();
    (Macro { params, body }, g.binder)
}

fn gen_arg(r: &mut Rng, names: &[String], depth: usize) -> Vec<S> {
    (0..r.below(3)).map(|_| match r.below(10) {
        0 | 1 => S::Set(r.pick(&["x", "y", "z"]).into(), gen_term(r, names)),
        2 | 3 => { let n: String = r.pick(&["x", "y", "z"]).into(); let q = p(r.pick(&[Op::Lt, Op::Le]), gen_term(r, names), var(&n)); S::SetSuch(n, q) }
        4..=6 => S::Require(1000 + r.below(1000) as u32, gen_pred(r, names)),
        7 if depth > 0 => S::If(gen_pred(r, names), vec![S::Return], vec![]),
        8 if depth > 0 => S::If(gen_pred(r, names), gen_arg(r, names, depth - 1), gen_arg(r, names, depth - 1)),
        _ => S::Block(vec![]),
    }).collect()
}

fn gen_use(r: &mut Rng, m: &Macro, binder: bool) -> Use {
    let mut names: Vec<String> = CALLER.iter().map(|s| s.to_string()).collect();
    if binder && r.chance(70) { names.push("b0".into()); }
    let args = m.params.iter().map(|k| match k {
        Kind::Val => { let s = gen_arg(r, &names, 1); Arg::Val(s, gen_term(r, &names)) }
        Kind::Place => place(r.pick(&["x", "y", "z"])),
    }).collect();
    let inputs = [r.below(7) as i64 - 3, r.below(7) as i64 - 3, r.below(7) as i64 - 3, r.below(2) as i64];
    // Entry facts are drawn from predicates that are true of the inputs.
    let probe = Run { scopes: vec![CALLER.iter().copied().zip(inputs).map(|(n, v)| (n.to_string(), v as i128)).collect()], marks: vec![], broken: None, stuck: false };
    let caller: Vec<String> = CALLER.iter().map(|s| s.to_string()).collect();
    let mut entry = vec![];
    for _ in 0..4 { let q = gen_pred(r, &caller); if probe.p(&q) && r.chance(60) { entry.push(q); } }
    Use { args, entry, inputs }
}

#[derive(Default, Debug)]
struct Tally { macros: usize, defined: usize, uses: usize, agreed: usize, ran: usize, only_expansion: usize, fallback_ok: usize, fallback_no: usize, dropped_requires: usize, requires: usize }

fn search(seed: u64, macros: usize, uses: usize, w: &Weak) -> (Option<String>, Tally) {
    let mut r = Rng(seed);
    let mut t = Tally::default();
    for _ in 0..macros {
        let (m, binder) = gen_macro(&mut r);
        t.macros += 1;
        if let Ok(d) = define(&m, &Weak::default()) {
            t.defined += 1;
            t.dropped_requires += d.dropped_requires;
            t.requires += count(&d.resolved, &|s| matches!(s, S::Require(..)));
        }
        for _ in 0..uses {
            let u = gen_use(&mut r, &m, binder);
            t.uses += 1;
            match judge(&m, &u, w) {
                Err(why) => return (Some(format!("{why}\n  macro: {m:?}\n  use: {u:?}")), t),
                Ok(Verdict::Agreed { ran }) => { t.agreed += 1; t.ran += ran as usize; }
                Ok(Verdict::OnlyExpansion) => t.only_expansion += 1,
                Ok(Verdict::Fallback { accepted }) => if accepted { t.fallback_ok += 1 } else { t.fallback_no += 1 },
                Ok(Verdict::Rejected) => {}
            }
        }
    }
    (None, t)
}

/// Weakenings that must let something wrong through, and weakenings that
/// must make the residue reject what the expansion accepts.
const UNSAFE: [(&str, Weak); 5] = [
    ("two place arguments may name one place", Weak { drop_requires: false, drop_sets: false, no_havoc: false, lax_scope: false, forget_conds: false, drop_lets: false, allow_alias: true }),
    ("the residue keeps none of the template's requirements", Weak { drop_requires: true, drop_sets: false, no_havoc: false, lax_scope: false, forget_conds: false, drop_lets: false, allow_alias: false }),
    ("the residue forgets the template's writes, keeping facts about the old value as if current", Weak { drop_requires: false, drop_sets: true, no_havoc: false, lax_scope: false, forget_conds: false, drop_lets: false, allow_alias: false }),
    ("the definition check assumes an argument writes nothing", Weak { drop_requires: false, drop_sets: false, no_havoc: true, lax_scope: false, forget_conds: false, drop_lets: false, allow_alias: false }),
    ("the definition check accepts a name that has left its scope", Weak { drop_requires: false, drop_sets: false, no_havoc: false, lax_scope: true, forget_conds: false, drop_lets: false, allow_alias: false }),
];
const LOSSY: [(&str, Weak); 2] = [
    ("the residue keeps a branch but forgets what it tests", Weak { drop_requires: false, drop_sets: false, no_havoc: false, lax_scope: false, forget_conds: true, drop_lets: false, allow_alias: false }),
    ("the residue keeps no private computation", Weak { drop_requires: false, drop_sets: false, no_havoc: false, lax_scope: false, forget_conds: false, drop_lets: true, allow_alias: false }),
];

/// One argument's result goes through `inner` private steps. With `feed`,
/// the last step guards the second argument; without, nothing uses it.
fn shaped(inner: usize, feed: bool, provable: usize) -> Macro {
    let mut body = vec![S::Splice(Some("t0".into()), 0)];
    for k in 1..=inner { body.push(S::Let(format!("t{k}"), plus(var(&format!("t{}", k - 1)), 1))); }
    // Requirements the template can establish for itself, once.
    for k in 0..provable { body.push(S::Require(k as u32 + 1, p(Op::Lt, var("t0"), plus(var("t0"), 1 + k as i64)))); }
    let last = format!("t{inner}");
    if feed { body.push(S::If(p(Op::Lt, T::Int(0), var(&last)), vec![S::Splice(None, 1)], vec![])); } else { body.push(S::Splice(None, 1)); }
    Macro { params: vec![Kind::Val, Kind::Val], body }
}

fn main() {
    println!("acceptance cases (through the residue / by expansion)");
    for (name, m, good, bad) in cases() {
        let d = define(&m, &Weak::default()).expect("defined");
        let show = |u: &Use| format!("{} / {}", if check_use(&inst(&d.residue, u), u).is_ok() { "accepted" } else { "rejected" }, if check_use(&inst(&d.resolved, u), u).is_ok() { "accepted" } else { "rejected" });
        println!("  {name}\n      valid use: {};  invalid use: {};  template {} statements, residue {}, private steps kept {}", show(&good), show(&bad), size(&d.resolved), size(&d.residue), d.kept_lets);
    }
    println!("  a local used after its scope has ended: {}", if define(&escaping_witness(), &Weak::default()).is_err() { "rejected at definition" } else { "ACCEPTED" });

    println!("\nrandom macros and uses");
    let (mut cex, mut t) = (None, Tally::default());
    for seed in 1..=10u64 {
        let (c, x) = search(seed * 0x9e3779b97f4a7c15, 30_000, 12, &Weak::default());
        t.macros += x.macros; t.defined += x.defined; t.uses += x.uses; t.agreed += x.agreed; t.only_expansion += x.only_expansion; t.ran += x.ran; t.fallback_ok += x.fallback_ok; t.fallback_no += x.fallback_no; t.dropped_requires += x.dropped_requires; t.requires += x.requires;
        if c.is_some() { cex = c; break; }
    }
    println!("  {} macros, {} accepted at definition; {} uses, {} accepted by both routes", t.macros, t.defined, t.uses, t.agreed);
    println!("  of those, {} were also run and compared; {} could not be run (no value found for an unknown)", t.ran, t.agreed - t.ran);
    println!("  template requirements established once at the definition: {} of {}", t.dropped_requires, t.requires);
    println!("  uses the expansion accepts and the residue does not: {}", t.only_expansion);
    println!("  uses sent to expansion because one place was passed twice: {} accepted there, {} rejected", t.fallback_ok, t.fallback_no);
    println!("  disagreements: {}", cex.as_deref().unwrap_or("none"));
    for (what, w) in UNSAFE { println!("  if {what}: {}", if search(7, 60_000, 12, &w).0.is_some() { "counterexample found" } else { "NOT DETECTED" }); }
    for (what, w) in LOSSY { println!("  if {what}: {} valid uses rejected", search(7, 20_000, 12, &w).1.only_expansion); }

    println!("\nwork per use: private steps between two arguments, {} template requirements it can establish itself", 8);
    println!("  {:>5} {:>5} | {:>9} {:>9} | {:>24} | {:>24}", "steps", "feeds", "residue", "kept", "residue: visits/queries/FM", "expansion: visits/queries/FM");
    for (inner, feed) in [(0, false), (10, false), (100, false), (0, true), (10, true), (100, true)] {
        let m = shaped(inner, feed, 8);
        let d = define(&m, &Weak::default()).unwrap();
        let u = use_(vec![val(vec![], var("x")), val(vec![req(var("y"), Op::Le, var("y"))], T::Int(0))]);
        let (a, b) = (check_use(&inst(&d.residue, &u), &u).unwrap(), check_use(&inst(&d.resolved, &u), &u).unwrap());
        println!("  {inner:>5} {:>5} | {:>9} {:>9} | {:>24} | {:>24}", if feed { "yes" } else { "no" }, size(&d.residue), d.kept_lets,
            format!("{}/{}/{}", a.visits, a.queries, a.steps), format!("{}/{}/{}", b.visits, b.queries, b.steps));
    }
    let m = shaped(20, false, 8);
    let d = define(&m, &Weak::default()).unwrap();
    let u = use_(vec![val(vec![], var("x")), val(vec![req(var("y"), Op::Le, var("y"))], T::Int(0))]);
    let (a, b) = (check_use(&inst(&d.residue, &u), &u).unwrap(), check_use(&inst(&d.resolved, &u), &u).unwrap());
    let once = size(&d.resolved) + d.queries;
    println!("\namortization (20 private steps, not fed forward): definition costs {} visits+queries once", once);
    for n in [1usize, 2, 10, 100] { println!("  {n:>3} uses: {} through the residue (with the definition), {} by expansion", once + n * (a.visits + a.queries), n * (b.visits + b.queries)); }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_acceptance_cases() {
        for (name, m, good, bad) in cases() {
            assert_eq!(judge(&m, &good, &Weak::default()), Ok(Verdict::Agreed { ran: true }), "{name}: the valid use");
            assert_eq!(judge(&m, &bad, &Weak::default()), Ok(Verdict::Rejected), "{name}: the invalid use");
        }
    }

    #[test]
    fn private_computation_that_guards_an_argument_is_kept() {
        let (_, m, good, _) = cases().pop().unwrap();
        let d = define(&m, &Weak::default()).unwrap();
        assert_eq!(d.kept_lets, 2, "{:?}", d.residue);
        let lossy = Weak { drop_lets: true, ..Weak::default() };
        assert_eq!(judge(&m, &good, &lossy), Ok(Verdict::OnlyExpansion));
    }

    #[test]
    fn a_witness_cannot_leave_its_scope() {
        assert!(define(&escaping_witness(), &Weak::default()).is_err());
        let lax = Weak { lax_scope: true, ..Weak::default() };
        assert!(judge(&escaping_witness(), &use_(vec![val(vec![], T::Int(0))]), &lax).is_err());
    }

    #[test]
    fn the_residue_agrees_with_expansion_and_rejects_nothing_extra() {
        let (cex, t) = search(1, 40_000, 12, &Weak::default());
        assert!(cex.is_none(), "{}", cex.unwrap());
        assert!(t.agreed > 20_000, "useful acceptance: {t:?}");
        assert_eq!(t.only_expansion, 0, "{t:?}");
        assert!(t.dropped_requires > 1_000, "some requirements are established once: {t:?}");
        assert!(t.ran * 10 > t.agreed * 8, "most accepted uses are also run: {t:?}");
        assert!(t.fallback_ok > 100 && t.fallback_no > 100, "the fallback route is exercised both ways: {t:?}");
    }

    #[test]
    fn arithmetic_means_the_same_to_the_prover_and_to_a_run() {
        // `x < x + 1` is proved once at the definition. It must also be true
        // when run, at the largest input: integers here do not wrap.
        let m = Macro { params: vec![Kind::Place, Kind::Val], body: vec![S::Require(1, p(Op::Lt, var("$0"), plus(var("$0"), 1))), S::Splice(None, 1)] };
        let d = define(&m, &Weak::default()).unwrap();
        assert_eq!(d.dropped_requires, 1);
        let u = Use { args: vec![place("x"), val(vec![], T::Int(0))], entry: vec![], inputs: [i64::MAX, 0, 0, 0] };
        assert_eq!(judge(&m, &u, &Weak::default()), Ok(Verdict::Agreed { ran: true }));
    }

    #[test]
    fn one_place_passed_twice_gets_the_verdict_of_expansion() {
        // The definition proves `$0 <= $0` style facts assuming two places.
        let m = Macro { params: vec![Kind::Place, Kind::Place], body: vec![S::Set("$0".into(), T::Int(1)), S::Set("$1".into(), T::Int(-2)), S::Require(1, gt0("$0"))] };
        let two = Use { args: vec![place("x"), place("y")], entry: vec![], inputs: [0, 0, 0, 0] };
        let one = Use { args: vec![place("x"), place("x")], entry: vec![], inputs: [0, 0, 0, 0] };
        assert_eq!(judge(&m, &two, &Weak::default()), Ok(Verdict::Agreed { ran: true }));
        assert_eq!(judge(&m, &one, &Weak::default()), Ok(Verdict::Fallback { accepted: false }));
        let harmless = Macro { params: vec![Kind::Place, Kind::Place], body: vec![S::Set("$0".into(), T::Int(1)), S::Set("$1".into(), T::Int(2)), S::Require(1, gt0("$0"))] };
        assert_eq!(judge(&harmless, &one, &Weak::default()), Ok(Verdict::Fallback { accepted: true }));
    }

    #[test]
    fn each_unsafe_weakening_lets_something_wrong_through() {
        for (what, w) in UNSAFE { assert!(search(7, 60_000, 12, &w).0.is_some(), "no counterexample when {what}"); }
    }

    #[test]
    fn each_lossy_weakening_rejects_valid_uses() {
        for (what, w) in LOSSY {
            let (cex, t) = search(7, 20_000, 12, &w);
            assert!(cex.is_none(), "{what}: {}", cex.unwrap());
            assert!(t.only_expansion > 0, "nothing lost when {what}");
        }
    }
}
