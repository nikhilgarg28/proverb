//! Spike for RFC 0016 (macros). See README.md for the questions and answers.
//! A toy object language, macro templates over it, a definition-time check
//! on one representative, and tests that compare that check with checking
//! every expansion directly.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

// ---------------------------------------------------------------- object language

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ty { U32, Bool, Str, Unit, Never, Named(String), Opaque(u32), Opt(Box<Ty>), Vec(Box<Ty>) }

impl Ty {
    fn symbolic(&self) -> bool {
        match self { Ty::Opaque(_) => true, Ty::Opt(t) | Ty::Vec(t) => t.symbolic(), _ => false }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tr { Eq, Display, Serialize }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AttrK { Skip, Rename }

#[derive(Clone, Debug)]
struct Field { name: String, ty: Ty, skip: bool, rename: Option<String> }

#[derive(Clone, Debug)]
struct Struct { name: String, fields: Vec<Field> }

#[derive(Clone, Debug)]
enum E {
    Bool(bool), Num(#[allow(dead_code)] u32), Text(#[allow(dead_code)] String), Var(String), Arg(usize),
    Proj(Box<E>, String), Eq(Box<E>, Box<E>), Not(Box<E>),
    If(Box<E>, Vec<E>, Vec<E>), Return(Box<E>), Let(String, Box<E>),
    Call(Tr, Box<E>), Some(Box<E>), Lit(Ty, Vec<(String, E)>), VecOf(Ty, Vec<E>),
    /// One iteration of a template loop in a block: its own scope, no value.
    Scope(Vec<E>),
}

#[derive(Clone, Debug)]
struct FnO { name: String, recv: Option<Ty>, params: Vec<(String, Ty)>, ret: Ty, body: Vec<E> }

#[derive(Clone, Debug, Default)]
struct Out {
    gen: Option<Struct>,
    fns: Vec<FnO>,
    expr: Option<(Vec<E>, Ty)>,
    reqs: Vec<(Ty, Tr)>,
    name_log: Vec<(u8, MStr, usize)>,
    reads_type: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sev { Hard, Soft, Cover, Names }

struct Ctx<'a> {
    subject: Option<&'a Struct>,
    gen: Option<&'a Struct>,
    impls: &'a BTreeSet<(Ty, Tr)>,
    args: &'a [Ty],
    /// Mutation: treat a loop iteration as if its statements were written inline.
    flatten: bool,
}

impl Ctx<'_> {
    fn implements(&self, t: &Ty, tr: Tr) -> bool {
        match t {
            Ty::U32 | Ty::Bool | Ty::Str => true,
            Ty::Unit | Ty::Never => false,
            Ty::Named(_) | Ty::Opaque(_) => self.impls.contains(&(t.clone(), tr)),
            Ty::Opt(x) | Ty::Vec(x) => tr != Tr::Display && self.implements(x, tr),
        }
    }
    fn decl(&self, t: &Ty) -> Option<&Struct> {
        let Ty::Named(n) = t else { return None };
        [self.subject, self.gen].into_iter().flatten().find(|s| &s.name == n)
    }
}

struct Chk<'a> { cx: &'a Ctx<'a>, errs: Vec<(Sev, String)>, ret: Ty, vars: Vec<(String, Ty)> }

impl Chk<'_> {
    fn err(&mut self, sev: Sev, msg: String) { self.errs.push((sev, msg)); }
    fn sev(a: &Ty, b: &Ty) -> Sev { if a.symbolic() || b.symbolic() { Sev::Soft } else { Sev::Hard } }
    fn unify(&mut self, got: &Ty, want: &Ty) {
        if *got == Ty::Never || got == want { return; }
        self.err(Self::sev(got, want), format!("expected {want:?}, found {got:?}"));
    }
    fn block(&mut self, stmts: &[E]) -> Ty {
        let mark = self.vars.len();
        let mut last = Ty::Unit;
        for s in stmts { last = self.expr(s); }
        self.vars.truncate(mark);
        last
    }
    fn expr(&mut self, e: &E) -> Ty {
        match e {
            E::Bool(_) => Ty::Bool,
            E::Num(_) => Ty::U32,
            E::Text(_) => Ty::Str,
            E::Var(n) => match self.vars.iter().rev().find(|(v, _)| v == n) {
                Some((_, t)) => t.clone(),
                None => { self.err(Sev::Hard, format!("unbound {n}")); Ty::Never }
            },
            E::Arg(i) => self.cx.args[*i].clone(),
            E::Proj(b, name) => {
                let t = self.expr(b);
                match self.cx.decl(&t) {
                    Some(s) => match s.fields.iter().find(|f| &f.name == name) {
                        Some(f) => f.ty.clone(),
                        None => { self.err(Sev::Hard, format!("no field {name} on {}", s.name)); Ty::Never }
                    },
                    None => {
                        if t != Ty::Never { self.err(Self::sev(&t, &t), format!("{t:?} has no fields")); }
                        Ty::Never
                    }
                }
            }
            E::Eq(a, b) => {
                let (ta, tb) = (self.expr(a), self.expr(b));
                if ta != Ty::Never && tb != Ty::Never {
                    if ta != tb { self.err(Self::sev(&ta, &tb), format!("compares {ta:?} with {tb:?}")); }
                    else if !self.cx.implements(&ta, Tr::Eq) { self.err(Self::sev(&ta, &ta), format!("{ta:?} is not Eq")); }
                }
                Ty::Bool
            }
            E::Not(a) => { let t = self.expr(a); self.unify(&t, &Ty::Bool); Ty::Bool }
            E::If(c, t, f) => {
                let tc = self.expr(c);
                self.unify(&tc, &Ty::Bool);
                let (tt, tf) = (self.block(t), self.block(f));
                if f.is_empty() { Ty::Unit }
                else if tt == Ty::Never { tf }
                else { self.unify(&tf, &tt); tt }
            }
            E::Return(a) => { let t = self.expr(a); let r = self.ret.clone(); self.unify(&t, &r); Ty::Never }
            E::Let(n, a) => { let t = self.expr(a); self.vars.push((n.clone(), t)); Ty::Unit }
            E::Call(tr, a) => {
                let t = self.expr(a);
                if t != Ty::Never && !self.cx.implements(&t, *tr) { self.err(Self::sev(&t, &t), format!("{t:?} is not {tr:?}")); }
                Ty::Unit
            }
            E::Some(a) => Ty::Opt(Box::new(self.expr(a))),
            E::Lit(ty, fields) => {
                match self.cx.decl(ty).cloned() {
                    None => self.err(Sev::Hard, format!("{ty:?} is not a struct")),
                    Some(s) => {
                        let mut seen = BTreeSet::new();
                        for (n, v) in fields {
                            let t = self.expr(v);
                            match s.fields.iter().find(|f| &f.name == n) {
                                None => self.err(Sev::Cover, format!("no field {n}")),
                                Some(f) => {
                                    if !seen.insert(n.clone()) { self.err(Sev::Cover, format!("field {n} twice")); }
                                    let want = f.ty.clone();
                                    self.unify(&t, &want);
                                }
                            }
                        }
                        for f in &s.fields {
                            if !seen.contains(&f.name) { self.err(Sev::Cover, format!("field {} missing", f.name)); }
                        }
                    }
                }
                ty.clone()
            }
            E::VecOf(ty, items) => {
                for i in items { let t = self.expr(i); self.unify(&t, ty); }
                Ty::Vec(Box::new(ty.clone()))
            }
            E::Scope(stmts) => {
                if self.cx.flatten {
                    let mut last = Ty::Unit;
                    for s in stmts { last = self.expr(s); }
                    last
                } else { self.block(stmts); Ty::Unit }
            }
        }
    }
}

fn dups(names: impl Iterator<Item = String>) -> Vec<String> {
    let mut seen = BTreeSet::new();
    names.filter(|n| !seen.insert(n.clone())).collect()
}

/// The ordinary checker, run on fully expanded code.
fn check_out(out: &Out, subject: Option<&Struct>, args: &[Ty], impls: &BTreeSet<(Ty, Tr)>, flatten: bool) -> Vec<(Sev, String)> {
    let cx = Ctx { subject, gen: out.gen.as_ref(), impls, args, flatten };
    let mut errs = vec![];
    if let Some(g) = &out.gen {
        for d in dups(g.fields.iter().map(|f| f.name.clone())) { errs.push((Sev::Names, format!("field {d} twice"))); }
    }
    for d in dups(out.fns.iter().map(|f| format!("{:?}::{}", f.recv, f.name))) { errs.push((Sev::Names, format!("fn {d} twice"))); }
    for f in &out.fns {
        let mut c = Chk { cx: &cx, errs: vec![], ret: f.ret.clone(), vars: vec![] };
        if let Some(r) = &f.recv { c.vars.push(("self".into(), r.clone())); }
        c.vars.extend(f.params.iter().cloned());
        let t = c.block(&f.body);
        let r = f.ret.clone();
        c.unify(&t, &r);
        errs.extend(c.errs);
    }
    if let Some((body, ty)) = &out.expr {
        let mut c = Chk { cx: &cx, errs: vec![], ret: ty.clone(), vars: vec![] };
        let t = c.block(body);
        c.unify(&t, ty);
        errs.extend(c.errs);
    }
    errs
}

// ---------------------------------------------------------------- macros

#[derive(Clone, Debug)]
enum MList { Fields, Args, Filter(Box<MList>, AttrK, bool), Rev(Box<MList>) }

#[derive(Clone, Debug, PartialEq)]
enum MStr { Lit(String), Name(String), Cat(Box<MStr>, Box<MStr>), RenameOr(String), Subj }

#[derive(Clone, Debug)]
enum TyT { Con(Ty), SelfT, Elem(String), Opt(Box<TyT>), Vec(Box<TyT>), Gen, Param }

/// A sequence position in a template: literal entries, loops, attribute
/// tests, and obligations.
#[derive(Clone, Debug)]
enum Part<X> {
    One(X),
    For(String, MList, Vec<Part<X>>),
    IfAttr(String, AttrK, Vec<Part<X>>, Vec<Part<X>>),
    /// Forbidden by the design: asks whether a field's type is known yet.
    IfKnown(String, Vec<Part<X>>),
    Require(String, Tr),
    RequireAll(MList, Tr),
}

#[derive(Clone, Debug)]
enum S {
    Bool(bool), Num(u32), Text(MStr), Var(String), Hole(String),
    Proj(Box<S>, MStr), Eq(Box<S>, Box<S>), Not(Box<S>),
    If(Box<S>, Vec<Part<S>>, Vec<Part<S>>), Return(Box<S>), Let(String, Box<S>),
    Call(Tr, Box<S>), Some(Box<S>), Lit(TyT, Vec<Part<(MStr, S)>>), VecOf(TyT, Vec<Part<S>>),
}

#[derive(Clone, Debug)]
struct FnT { name: MStr, on_gen: bool, other: bool, params: Vec<(String, TyT)>, ret: TyT, body: Vec<Part<S>> }

#[derive(Clone, Debug, Default)]
struct Macro {
    gen: Option<(MStr, Vec<Part<(MStr, TyT)>>)>,
    fns: Vec<Part<FnT>>,
    expr: Option<(Vec<Part<S>>, TyT)>,
    homog: bool,
}

#[derive(Clone, Copy)]
enum Elem { F(usize), A(usize) }

struct Exp<'a> {
    subj: Option<&'a Struct>,
    args: &'a [Ty],
    param: Ty,
    gen_name: String,
    binds: Vec<(String, Elem)>,
    depth: usize,
    known: Option<&'a BTreeSet<String>>,
    grant_all: bool,
    out: Out,
}

impl Exp<'_> {
    fn fields(&self) -> &[Field] { self.subj.map(|s| &s.fields[..]).unwrap_or(&[]) }
    fn elem(&self, v: &str) -> Elem { self.binds.iter().rev().find(|(n, _)| n == v).expect("bound").1 }
    fn elem_ty(&self, el: Elem) -> Ty { match el { Elem::F(i) => self.fields()[i].ty.clone(), Elem::A(i) => self.args[i].clone() } }
    fn eval_list(&self, l: &MList) -> Vec<Elem> {
        match l {
            MList::Fields => (0..self.fields().len()).map(Elem::F).collect(),
            MList::Args => (0..self.args.len()).map(Elem::A).collect(),
            MList::Rev(l) => { let mut v = self.eval_list(l); v.reverse(); v }
            MList::Filter(l, k, has) => self.eval_list(l).into_iter().filter(|el| match el {
                Elem::F(i) => self.attr(*i, *k) == *has,
                Elem::A(_) => true,
            }).collect(),
        }
    }
    fn attr(&self, i: usize, k: AttrK) -> bool {
        let f = &self.fields()[i];
        match k { AttrK::Skip => f.skip, AttrK::Rename => f.rename.is_some() }
    }
    fn mstr(&self, s: &MStr) -> String {
        match s {
            MStr::Lit(x) => x.clone(),
            MStr::Subj => self.subj.map(|s| s.name.clone()).unwrap_or_default(),
            MStr::Cat(a, b) => self.mstr(a) + &self.mstr(b),
            MStr::Name(v) => match self.elem(v) { Elem::F(i) => self.fields()[i].name.clone(), Elem::A(i) => format!("arg{i}") },
            MStr::RenameOr(v) => match self.elem(v) {
                Elem::F(i) => { let f = &self.fields()[i]; f.rename.clone().unwrap_or(f.name.clone()) }
                Elem::A(i) => format!("arg{i}"),
            },
        }
    }
    fn tyt(&self, t: &TyT) -> Ty {
        match t {
            TyT::Con(t) => t.clone(),
            TyT::SelfT => Ty::Named(self.subj.map(|s| s.name.clone()).unwrap_or_default()),
            TyT::Elem(v) => self.elem_ty(self.elem(v)),
            TyT::Opt(t) => Ty::Opt(Box::new(self.tyt(t))),
            TyT::Vec(t) => Ty::Vec(Box::new(self.tyt(t))),
            TyT::Gen => Ty::Named(self.gen_name.clone()),
            TyT::Param => self.param.clone(),
        }
    }
    fn parts<X, Y>(&mut self, ps: &[Part<X>], f: &dyn Fn(&mut Self, &X) -> Y, scope: Option<&dyn Fn(Vec<Y>) -> Y>) -> Vec<Y> {
        let mut out = vec![];
        for p in ps {
            match p {
                Part::One(x) => out.push(f(self, x)),
                Part::For(v, l, body) => {
                    for el in self.eval_list(l) {
                        self.binds.push((v.clone(), el));
                        self.depth += 1;
                        let ys = self.parts(body, f, scope);
                        self.depth -= 1;
                        self.binds.pop();
                        match scope { Some(w) => out.push(w(ys)), None => out.extend(ys) }
                    }
                }
                Part::IfAttr(v, k, a, b) => {
                    let yes = match self.elem(v) { Elem::F(i) => self.attr(i, *k), Elem::A(_) => false };
                    out.extend(self.parts(if yes { a } else { b }, f, scope));
                }
                Part::IfKnown(v, a) => {
                    self.out.reads_type = true;
                    let known = match (self.elem_ty(self.elem(v)), self.known) {
                        (Ty::Named(n), Some(k)) => k.contains(&n),
                        (Ty::Named(_), None) => false,
                        _ => true,
                    };
                    if known { out.extend(self.parts(a, f, scope)); }
                }
                Part::Require(v, tr) => { let t = self.elem_ty(self.elem(v)); self.out.reqs.push((t, *tr)); }
                Part::RequireAll(l, tr) => {
                    let els = if self.grant_all { self.eval_list(&MList::Fields) } else { self.eval_list(l) };
                    for el in els { let t = self.elem_ty(el); self.out.reqs.push((t, *tr)); }
                }
            }
        }
        out
    }
    fn block(&mut self, ps: &[Part<S>]) -> Vec<E> { self.parts(ps, &|me, x| me.s(x), Some(&E::Scope)) }
    fn s(&mut self, x: &S) -> E {
        let b = |me: &mut Self, x: &S| Box::new(me.s(x));
        match x {
            S::Bool(v) => E::Bool(*v),
            S::Num(v) => E::Num(*v),
            S::Text(m) => E::Text(self.mstr(m)),
            S::Var(n) => E::Var(n.clone()),
            S::Hole(v) => match self.elem(v) { Elem::A(i) => E::Arg(i), Elem::F(i) => E::Text(self.fields()[i].name.clone()) },
            S::Proj(e, m) => E::Proj(b(self, e), self.mstr(m)),
            S::Eq(l, r) => E::Eq(b(self, l), b(self, r)),
            S::Not(e) => E::Not(b(self, e)),
            S::If(c, t, f) => E::If(b(self, c), self.block(t), self.block(f)),
            S::Return(e) => E::Return(b(self, e)),
            S::Let(n, e) => E::Let(n.clone(), b(self, e)),
            S::Call(tr, e) => E::Call(*tr, b(self, e)),
            S::Some(e) => E::Some(b(self, e)),
            S::Lit(t, fs) => E::Lit(self.tyt(t), self.parts(fs, &|me, (n, e)| (me.mstr(n), me.s(e)), None)),
            S::VecOf(t, items) => E::VecOf(self.tyt(t), self.parts(items, &|me, x| me.s(x), None)),
        }
    }
}

/// Run a macro on one use. Reads only the subject's own declaration, the
/// arguments' types, and (for the forbidden form) the set of known types.
fn expand(m: &Macro, subj: Option<&Struct>, args: &[Ty], known: Option<&BTreeSet<String>>, grant_all: bool) -> Out {
    let param = if m.homog { args.first().cloned().unwrap_or(Ty::U32) } else { Ty::U32 };
    let mut x = Exp { subj, args, param, gen_name: String::new(), binds: vec![], depth: 0, known, grant_all, out: Out::default() };
    if let Some((name, fields)) = &m.gen {
        x.gen_name = x.mstr(name);
        let fs = x.parts(fields, &|me, (n, t)| {
            me.out.name_log.push((0, n.clone(), me.depth));
            Field { name: me.mstr(n), ty: me.tyt(t), skip: false, rename: None }
        }, None);
        x.out.gen = Some(Struct { name: x.gen_name.clone(), fields: fs });
    }
    let fns = x.parts(&m.fns, &|me, f: &FnT| {
        me.out.name_log.push((1 + f.on_gen as u8, f.name.clone(), me.depth));
        let recv = if f.on_gen { me.tyt(&TyT::Gen) } else { me.tyt(&TyT::SelfT) };
        let mut params: Vec<(String, Ty)> = if f.other { vec![("other".into(), recv.clone())] } else { vec![] };
        params.extend(f.params.iter().map(|(n, t)| (n.clone(), me.tyt(t))));
        FnO { name: me.mstr(&f.name), recv: Some(recv), params, ret: me.tyt(&f.ret), body: me.block(&f.body) }
    }, None);
    x.out.fns = fns;
    if let Some((body, ty)) = &m.expr {
        let b = x.block(body);
        x.out.expr = Some((b, x.tyt(ty)));
    }
    x.out
}

// ---------------------------------------------------------------- the definition-time check

#[derive(Clone, Copy, Default)]
struct Flags {
    flatten: bool,        // a loop iteration's lets and value are visible after it
    names_static: bool,   // generated names are assumed distinct
    skip_cover: bool,     // struct-literal coverage is not rechecked at a use
    soft_ok: bool,        // an undecided placement counts as checked
    one_class: bool,      // the representative has one field, with no attributes
    grant_all: bool,      // an obligation on a list covers every field
    shared_opaque: bool,  // the representative's fields share one type
    single_rep: bool,     // one representative field per class, however deep the loops nest
}

#[derive(Clone, Debug, PartialEq)]
enum Verdict { Once { names_res: bool, cover_res: bool }, PerUse, Err(String) }

fn has_elem(s: &MStr) -> bool {
    match s { MStr::Name(_) | MStr::RenameOr(_) => true, MStr::Cat(a, b) => has_elem(a) || has_elem(b), _ => false }
}
fn has_rename(s: &MStr) -> bool {
    match s { MStr::RenameOr(_) => true, MStr::Cat(a, b) => has_rename(a) || has_rename(b), _ => false }
}

/// Can the generated names in each group be shown distinct without knowing
/// the subject's field names?
fn names_static(log: &[(u8, MStr, usize)]) -> bool {
    for g in 0..3u8 {
        let mut lits: Vec<String> = vec![];
        let mut fams: Vec<(MStr, usize)> = vec![];
        for (grp, s, depth) in log {
            if *grp != g { continue; }
            if has_elem(s) {
                if !fams.iter().any(|(f, _)| f == s) { fams.push((s.clone(), *depth)); }
                else if let Some(f) = fams.iter_mut().find(|(f, _)| f == s) { f.1 = f.1.max(*depth); }
            } else if let MStr::Lit(l) = s { lits.push(l.clone()); } else { lits.push("\u{1}".into()); }
        }
        if fams.is_empty() { continue; }
        if fams.len() > 1 || fams[0].1 != 1 || has_rename(&fams[0].0) { return false; }
        let ok = match &fams[0].0 {
            MStr::Cat(a, b) => match (&**a, &**b) {
                (MStr::Lit(p), MStr::Name(_)) => !p.is_empty() && lits.iter().all(|l| !l.starts_with(p.as_str()) && l != "\u{1}"),
                (MStr::Name(_), MStr::Lit(s)) => !s.is_empty() && lits.iter().all(|l| !l.ends_with(s.as_str()) && l != "\u{1}"),
                _ => false,
            },
            MStr::Name(_) => lits.is_empty(),
            _ => false,
        };
        if !ok { return false; }
    }
    true
}

fn nest<X>(ps: &[Part<X>], f: &dyn Fn(&X) -> usize) -> usize {
    ps.iter().map(|p| match p {
        Part::One(x) => f(x),
        Part::For(_, _, b) => 1 + nest(b, f),
        Part::IfAttr(_, _, a, b) => nest(a, f).max(nest(b, f)),
        Part::IfKnown(_, a) => nest(a, f),
        _ => 0,
    }).max().unwrap_or(0)
}
fn s_nest(s: &S) -> usize {
    match s {
        S::If(c, t, f) => s_nest(c).max(nest(t, &s_nest)).max(nest(f, &s_nest)),
        S::Lit(_, fs) => nest(fs, &|(_, e)| s_nest(e)),
        S::VecOf(_, items) => nest(items, &s_nest),
        S::Proj(e, _) | S::Not(e) | S::Return(e) | S::Let(_, e) | S::Call(_, e) | S::Some(e) => s_nest(e),
        S::Eq(a, b) => s_nest(a).max(s_nest(b)),
        _ => 0,
    }
}
/// How many elements of one list a template can have bound at once.
fn depth(m: &Macro) -> usize {
    let g = m.gen.as_ref().map(|(_, fs)| nest(fs, &|_| 0)).unwrap_or(0);
    let f = nest(&m.fns, &|f: &FnT| nest(&f.body, &s_nest));
    let e = m.expr.as_ref().map(|(b, _)| nest(b, &s_nest)).unwrap_or(0);
    g.max(f).max(e).max(1)
}

/// One field of each attribute class for each element a template can hold
/// at once, every field with its own unknown type.
fn representative(fl: &Flags, copies: usize) -> Struct {
    let classes: &[(bool, bool)] = if fl.one_class { &[(false, false)] } else { &[(false, false), (true, false), (false, true), (true, true)] };
    let copies = if fl.single_rep { 1 } else { copies };
    let mut fields = vec![];
    for (i, (skip, ren)) in classes.iter().enumerate() {
        for d in 0..copies {
            fields.push(Field {
                name: format!("\u{a7}f{i}_{d}"),
                ty: Ty::Opaque(if fl.shared_opaque { 0 } else { (i * 16 + d) as u32 }),
                skip: *skip,
                rename: ren.then(|| format!("\u{a7}r{i}_{d}")),
            });
        }
    }
    Struct { name: "\u{a7}S".into(), fields }
}

/// Check a macro once, by expanding it on a representative use: a struct
/// with one field of each attribute class, each of its own unknown type,
/// and two arguments of unknown type. What the macro required of those
/// types is what is known about them.
fn defcheck(m: &Macro, fl: &Flags) -> Verdict {
    let d = depth(m);
    let rep = representative(fl, d);
    let n = if fl.single_rep { 2 } else { d.max(2) };
    let args: Vec<Ty> = (0..n).map(|i| Ty::Opaque(if m.homog { 1000 } else { 1000 + i as u32 })).collect();
    let out = expand(m, Some(&rep), &args, None, fl.grant_all);
    if out.reads_type { return Verdict::Err("reads a type while deciding what to generate".into()); }
    let impls: BTreeSet<(Ty, Tr)> = out.reqs.iter().cloned().collect();
    let errs = check_out(&out, Some(&rep), &args, &impls, fl.flatten);
    if let Some((_, msg)) = errs.iter().find(|(s, _)| matches!(s, Sev::Hard | Sev::Names)) { return Verdict::Err(msg.clone()); }
    if !fl.soft_ok && errs.iter().any(|(s, _)| *s == Sev::Soft) { return Verdict::PerUse; }
    Verdict::Once {
        names_res: !(fl.names_static || names_static(&out.name_log)),
        cover_res: errs.iter().any(|(s, _)| *s == Sev::Cover),
    }
}

// ---------------------------------------------------------------- a use

#[derive(Clone, Debug)]
struct Use { subj: Option<Struct>, args: Vec<Ty>, impls: BTreeSet<(Ty, Tr)> }

fn reqs_hold(out: &Out, u: &Use) -> bool {
    let cx = Ctx { subject: None, gen: None, impls: &u.impls, args: &[], flatten: false };
    out.reqs.iter().all(|(t, tr)| cx.implements(t, *tr))
}

/// What a use pays for a macro that was checked once: the obligations and
/// the structural conditions, with no type checking.
fn residual_ok(out: &Out, u: &Use, names_res: bool, cover_res: bool, direct: &[(Sev, String)]) -> bool {
    reqs_hold(out, u)
        && !(names_res && direct.iter().any(|(s, _)| *s == Sev::Names))
        && !(cover_res && direct.iter().any(|(s, _)| *s == Sev::Cover))
}

/// The property under test. `None` means no disagreement.
fn disagreement(m: &Macro, v: &Verdict, u: &Use, fl: &Flags) -> Option<String> {
    let Verdict::Once { names_res, cover_res } = v else { return None };
    let out = expand(m, u.subj.as_ref(), &u.args, None, false);
    let direct = check_out(&out, u.subj.as_ref(), &u.args, &u.impls, false);
    if !residual_ok(&out, u, *names_res, *cover_res && !fl.skip_cover, &direct) { return None; }
    direct.first().map(|(s, msg)| format!("{s:?}: {msg}"))
}

// ---------------------------------------------------------------- laws, in a toy logic

#[derive(Clone, Copy, PartialEq)]
enum Flow { B(bool), U, Ret(bool), Bad }

fn ev(e: &E, atoms: &BTreeMap<String, bool>) -> Flow {
    match e {
        E::Bool(b) => Flow::B(*b),
        E::Not(a) => match ev(a, atoms) { Flow::B(b) => Flow::B(!b), _ => Flow::Bad },
        E::Eq(a, b) => match (&**a, &**b) {
            (E::Proj(x, f), E::Proj(y, g)) if f == g => match (&**x, &**y) {
                (E::Var(p), E::Var(q)) if (p == "self" && q == "other") || (p == "other" && q == "self") =>
                    atoms.get(f).map(|b| Flow::B(*b)).unwrap_or(Flow::Bad),
                _ => Flow::Bad,
            },
            _ => Flow::Bad,
        },
        E::If(c, t, f) => match ev(c, atoms) {
            Flow::B(true) => match ev_block(t, atoms) { Flow::Ret(b) => Flow::Ret(b), Flow::Bad => Flow::Bad, x => if f.is_empty() { Flow::U } else { x } },
            Flow::B(false) => if f.is_empty() { Flow::U } else { ev_block(f, atoms) },
            _ => Flow::Bad,
        },
        E::Return(a) => match ev(a, atoms) { Flow::B(b) => Flow::Ret(b), _ => Flow::Bad },
        E::Scope(b) => match ev_block(b, atoms) { Flow::Ret(b) => Flow::Ret(b), Flow::Bad => Flow::Bad, _ => Flow::U },
        E::Let(_, a) => match ev(a, atoms) { Flow::Bad => Flow::Bad, Flow::Ret(b) => Flow::Ret(b), _ => Flow::U },
        _ => Flow::Bad,
    }
}
fn ev_block(b: &[E], atoms: &BTreeMap<String, bool>) -> Flow {
    let mut last = Flow::U;
    for s in b {
        last = ev(s, atoms);
        if matches!(last, Flow::Ret(_) | Flow::Bad) { return last; }
    }
    last
}

/// Does the generated `eq` return true exactly when every field is equal?
/// Field equality is an atom: the field type's own law is assumed. `None`
/// when the body is outside the toy logic.
fn eq_contract_holds(out: &Out, s: &Struct) -> Option<bool> {
    let f = out.fns.iter().find(|f| f.name == "eq")?;
    let names: Vec<&String> = s.fields.iter().map(|f| &f.name).collect();
    for mask in 0..(1u32 << names.len()) {
        let atoms: BTreeMap<String, bool> = names.iter().enumerate().map(|(i, n)| ((*n).clone(), mask >> i & 1 == 1)).collect();
        let got = match ev_block(&f.body, &atoms) { Flow::Ret(b) | Flow::B(b) => b, _ => return None };
        if got != atoms.values().all(|b| *b) { return Some(false); }
    }
    Some(true)
}

/// The contract established once, on the representative.
fn law_once(m: &Macro, fl: &Flags) -> bool {
    let rep = representative(fl, depth(m));
    let out = expand(m, Some(&rep), &[], None, false);
    eq_contract_holds(&out, &rep) == Some(true)
}

// ---------------------------------------------------------------- random generation

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn chance(&mut self, pct: usize) -> bool { self.below(100) < pct }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T { xs[self.below(xs.len())].clone() }
}

fn lit(s: &str) -> MStr { MStr::Lit(s.into()) }
fn name(v: &str) -> MStr { MStr::Name(v.into()) }
fn cat(a: MStr, b: MStr) -> MStr { MStr::Cat(Box::new(a), Box::new(b)) }
fn var(s: &str) -> S { S::Var(s.into()) }
fn proj(e: S, m: MStr) -> S { S::Proj(Box::new(e), m) }

fn gen_list(r: &mut Rng) -> MList {
    let mut l = MList::Fields;
    while r.chance(30) { l = MList::Filter(Box::new(l), r.pick(&[AttrK::Skip, AttrK::Rename]), r.chance(50)); }
    if r.chance(15) { l = MList::Rev(Box::new(l)); }
    l
}
fn gen_pat(r: &mut Rng, v: &str) -> MStr {
    match r.below(10) {
        0..=3 => cat(lit(r.pick(&["with_", "with_a_", "get_", "on_"])), name(v)),
        4..=6 => name(v),
        7 => cat(name(v), lit("_x")),
        8 => MStr::RenameOr(v.into()),
        _ => cat(lit(""), name(v)),
    }
}
fn near(r: &mut Rng, l: &MList) -> MList { if r.chance(75) { l.clone() } else { gen_list(r) } }

fn gen_macro(r: &mut Rng) -> Macro {
    match r.below(6) {
        0 | 1 => {
            // a comparison over fields, with optional getters
            let l = gen_list(r);
            let mut body = vec![];
            if r.chance(40) { body.push(Part::RequireAll(near(r, &l), Tr::Eq)); }
            let rhs = match r.below(20) { 0 => S::Num(0), 1 => proj(var("self"), name("g")), _ => proj(var("other"), name("f")) };
            let test = Part::One(S::If(
                Box::new(S::Not(Box::new(S::Eq(Box::new(proj(var("self"), name("f"))), Box::new(rhs.clone()))))),
                vec![Part::One(S::Return(Box::new(S::Bool(false))))], vec![]));
            let mut inner = vec![];
            if r.chance(50) { inner.push(Part::Require("f".into(), Tr::Eq)); }
            if r.chance(15) { inner.push(Part::One(S::Let("t".into(), Box::new(S::Bool(true))))); }
            if matches!(rhs, S::Proj(_, MStr::Name(ref g)) if g == "g") { inner.push(Part::For("g".into(), near(r, &l), vec![test])); } else { inner.push(test); }
            body.push(Part::For("f".into(), l.clone(), inner));
            match r.below(20) { 0 => {} 1 | 2 => body.push(Part::One(var("t"))), _ => body.push(Part::One(S::Bool(true))) }
            let mut fns = vec![Part::One(FnT { name: lit("eq"), on_gen: false, other: true, params: vec![], ret: TyT::Con(Ty::Bool), body })];
            for _ in 0..r.below(3) {
                let ret = match r.below(6) { 0 => TyT::Opt(Box::new(TyT::Elem("f".into()))), 1 => TyT::Con(Ty::U32), _ => TyT::Elem("f".into()) };
                let getter = FnT { name: gen_pat(r, "f"), on_gen: false, other: false, params: vec![], ret, body: vec![Part::One(proj(var("self"), name("f")))] };
                fns.push(Part::For("f".into(), gen_list(r), vec![Part::One(getter)]));
            }
            if r.chance(30) {
                let n = r.pick(&["with_a", "get_b", "a", "a_x", "with_a_b"]);
                fns.push(Part::One(FnT { name: lit(n), on_gen: false, other: false, params: vec![], ret: TyT::Con(Ty::Bool), body: vec![Part::One(S::Bool(true))] }));
            }
            Macro { fns, ..Default::default() }
        }
        2 => {
            // a companion struct with setters and a constructor of the subject
            let l1 = gen_list(r);
            let p1 = gen_pat(r, "f");
            let fty = if r.chance(70) { TyT::Elem("f".into()) } else { TyT::Opt(Box::new(TyT::Elem("f".into()))) };
            let gen = Some((cat(MStr::Subj, lit("Builder")), vec![Part::For("f".into(), l1.clone(), vec![Part::One((p1.clone(), fty))])]));
            let p1b = if r.chance(85) { p1.clone() } else { gen_pat(r, "f") };
            let setter = FnT { name: gen_pat(r, "f"), on_gen: true, other: false, params: vec![("v".into(), TyT::Elem("f".into()))], ret: TyT::Gen,
                body: vec![Part::One(S::Let("old".into(), Box::new(proj(var("self"), p1b)))), Part::One(var("self"))] };
            let build = FnT { name: lit(r.pick(&["build", "with_a", "on_x"])), on_gen: true, other: false, params: vec![], ret: TyT::SelfT,
                body: vec![Part::One(S::Lit(TyT::SelfT, vec![Part::For("f".into(), near(r, &l1), vec![Part::One((name("f"), proj(var("self"), p1.clone())))])]))] };
            Macro { gen, fns: vec![Part::For("f".into(), near(r, &l1), vec![Part::One(setter)]), Part::One(build)], ..Default::default() }
        }
        3 => {
            // a serializer with skip and rename
            let l = gen_list(r);
            let mut body = vec![];
            if r.chance(40) { body.push(Part::RequireAll(near(r, &l), Tr::Serialize)); }
            let call = Part::One(S::Call(Tr::Serialize, Box::new(proj(var("self"), name("f")))));
            let mut inner = vec![];
            if r.chance(40) {
                inner.push(Part::IfAttr("f".into(), AttrK::Skip, vec![], vec![Part::Require("f".into(), Tr::Serialize)]));
                if r.chance(70) { inner.push(Part::IfAttr("f".into(), AttrK::Skip, vec![], vec![call])); } else { inner.push(call); }
            } else {
                if r.chance(50) { inner.push(Part::Require("f".into(), Tr::Serialize)); }
                inner.push(call);
            }
            inner.push(Part::One(S::Text(MStr::RenameOr("f".into()))));
            body.push(Part::For("f".into(), l, inner));
            Macro { fns: vec![Part::One(FnT { name: lit("ser"), on_gen: false, other: false, params: vec![], ret: TyT::Con(Ty::Unit), body })], ..Default::default() }
        }
        4 => {
            let homog = r.chance(80);
            let body = vec![Part::One(S::VecOf(TyT::Param, vec![Part::For("a".into(), MList::Args, vec![Part::One(S::Hole("a".into()))])]))];
            Macro { expr: Some((body, TyT::Vec(Box::new(TyT::Param)))), homog, ..Default::default() }
        }
        _ => {
            if r.chance(20) { return Macro { expr: Some((vec![Part::One(S::Num(0))], TyT::Param)), homog: true, ..Default::default() }; }
            let mut inner = vec![];
            if r.chance(70) { inner.push(Part::Require("a".into(), Tr::Display)); }
            if r.chance(10) { inner.push(Part::One(S::Let("t".into(), Box::new(S::Text(lit("x")))))); }
            inner.push(Part::One(S::Call(Tr::Display, Box::new(S::Hole("a".into())))));
            let mut body = vec![Part::For("a".into(), MList::Args, inner)];
            match r.below(10) { 0 => {} 1 => body.push(Part::One(var("t"))), _ => body.push(Part::One(S::Text(lit("done")))) }
            Macro { expr: Some((body, TyT::Con(Ty::Str))), homog: false, ..Default::default() }
        }
    }
}

fn gen_ty(r: &mut Rng) -> Ty {
    match r.below(7) { 0 | 1 => Ty::U32, 2 => Ty::Bool, 3 => Ty::Str, 4 => Ty::Named("Label".into()), 5 => Ty::Named("Blob".into()), _ => Ty::Opt(Box::new(Ty::U32)) }
}

fn gen_use(r: &mut Rng, m: &Macro) -> Use {
    let mut impls = BTreeSet::new();
    for n in ["Label", "Blob"] { for tr in [Tr::Eq, Tr::Display, Tr::Serialize] { if r.chance(50) { impls.insert((Ty::Named(n.into()), tr)); } } }
    if m.expr.is_some() {
        let n = r.below(4);
        let first = gen_ty(r);
        let args = (0..n).map(|_| if m.homog { first.clone() } else { gen_ty(r) }).collect();
        return Use { subj: None, args, impls };
    }
    let pool = ["a", "b", "a_b", "x", "get_a", "with_x", "b_x"];
    let mut names: Vec<&str> = vec![];
    for _ in 0..r.below(5) { let n = r.pick(&pool); if !names.contains(&n) { names.push(n); } }
    let fields = names.iter().map(|n| Field {
        name: (*n).into(), ty: gen_ty(r), skip: r.chance(30),
        rename: r.chance(25).then(|| r.pick(&["a", "b", "id", "x"]).to_string()),
    }).collect();
    Use { subj: Some(Struct { name: "T".into(), fields }), args: vec![], impls }
}

/// Search for a use where a macro checked once expands to code the
/// ordinary checker rejects.
fn search(seed: u64, macros: usize, uses: usize, fl: &Flags) -> (Option<String>, [usize; 3], usize) {
    let mut r = Rng(seed);
    let (mut tally, mut passed) = ([0usize; 3], 0usize);
    for _ in 0..macros {
        let m = gen_macro(&mut r);
        let v = defcheck(&m, fl);
        tally[match v { Verdict::Once { .. } => 0, Verdict::PerUse => 1, Verdict::Err(_) => 2 }] += 1;
        for _ in 0..uses {
            let u = gen_use(&mut r, &m);
            if let Some(why) = disagreement(&m, &v, &u, fl) { return (Some(format!("{why}\n  macro: {m:?}\n  use: {u:?}")), tally, passed); }
            if matches!(v, Verdict::Once { .. }) {
                let out = expand(&m, u.subj.as_ref(), &u.args, None, false);
                if reqs_hold(&out, &u) && check_out(&out, u.subj.as_ref(), &u.args, &u.impls, false).is_empty() { passed += 1; }
            }
        }
    }
    (None, tally, passed)
}

// ---------------------------------------------------------------- the worked cases

fn derive_eq() -> Macro {
    let test = S::If(Box::new(S::Not(Box::new(S::Eq(Box::new(proj(var("self"), name("f"))), Box::new(proj(var("other"), name("f"))))))),
        vec![Part::One(S::Return(Box::new(S::Bool(false))))], vec![]);
    let body = vec![Part::RequireAll(MList::Fields, Tr::Eq), Part::For("f".into(), MList::Fields, vec![Part::One(test)]), Part::One(S::Bool(true))];
    Macro { fns: vec![Part::One(FnT { name: lit("eq"), on_gen: false, other: true, params: vec![], ret: TyT::Con(Ty::Bool), body })], ..Default::default() }
}
/// A comparison that leaves out skipped fields: well typed, and wrong
/// against the contract whenever a field is skipped.
fn derive_eq_skipping() -> Macro {
    let mut m = derive_eq();
    let Part::One(f) = &mut m.fns[0] else { unreachable!() };
    let keep = MList::Filter(Box::new(MList::Fields), AttrK::Skip, false);
    f.body[0] = Part::RequireAll(keep.clone(), Tr::Eq);
    let Part::For(_, l, _) = &mut f.body[1] else { unreachable!() };
    *l = keep;
    m
}
fn derive_serialize() -> Macro {
    let keep = MList::Filter(Box::new(MList::Fields), AttrK::Skip, false);
    let body = vec![Part::For("f".into(), keep, vec![
        Part::Require("f".into(), Tr::Serialize),
        Part::One(S::Text(MStr::RenameOr("f".into()))),
        Part::One(S::Call(Tr::Serialize, Box::new(proj(var("self"), name("f"))))),
    ])];
    Macro { fns: vec![Part::One(FnT { name: lit("ser"), on_gen: false, other: false, params: vec![], ret: TyT::Con(Ty::Unit), body })], ..Default::default() }
}
fn builder(guarded: bool) -> Macro {
    let gen = Some((cat(MStr::Subj, lit("Builder")), vec![Part::For("f".into(), MList::Fields, vec![Part::One((name("f"), TyT::Elem("f".into())))])]));
    let setter = Part::One(FnT { name: cat(lit("with_"), name("f")), on_gen: true, other: false, params: vec![("v".into(), TyT::Elem("f".into()))], ret: TyT::Gen,
        body: vec![Part::One(var("self"))] });
    let setters = if guarded { vec![Part::IfKnown("f".into(), vec![setter])] } else { vec![setter] };
    let build = FnT { name: lit("build"), on_gen: true, other: false, params: vec![], ret: TyT::SelfT,
        body: vec![Part::One(S::Lit(TyT::SelfT, vec![Part::For("f".into(), MList::Fields, vec![Part::One((name("f"), proj(var("self"), name("f"))))])]))] };
    Macro { gen, fns: vec![Part::For("f".into(), MList::Fields, setters), Part::One(build)], ..Default::default() }
}
fn vec_macro() -> Macro {
    Macro { expr: Some((vec![Part::One(S::VecOf(TyT::Param, vec![Part::For("a".into(), MList::Args, vec![Part::One(S::Hole("a".into()))])]))], TyT::Vec(Box::new(TyT::Param)))), homog: true, ..Default::default() }
}
fn format_macro() -> Macro {
    let body = vec![Part::For("a".into(), MList::Args, vec![Part::Require("a".into(), Tr::Display), Part::One(S::Call(Tr::Display, Box::new(S::Hole("a".into()))))]), Part::One(S::Text(lit("done")))];
    Macro { expr: Some((body, TyT::Con(Ty::Str))), homog: false, ..Default::default() }
}
fn zero_macro() -> Macro { Macro { expr: Some((vec![Part::One(S::Num(0))], TyT::Param)), homog: true, ..Default::default() } }

// ---------------------------------------------------------------- names before types

/// The names stage over a package: each item's macro runs with the set of
/// type names known so far. A macro that follows the design never reads it.
fn names_stage(items: &[Struct], order: &[usize], m: &Macro) -> BTreeMap<String, Vec<String>> {
    let mut known: BTreeSet<String> = items.iter().map(|s| s.name.clone()).collect();
    let mut result = BTreeMap::new();
    for &i in order {
        let out = expand(m, Some(&items[i]), &[], Some(&known), false);
        let mut names: Vec<String> = out.fns.iter().map(|f| f.name.clone()).collect();
        if let Some(g) = &out.gen { names.push(g.name.clone()); known.insert(g.name.clone()); }
        names.sort();
        result.insert(items[i].name.clone(), names);
    }
    result
}

fn cross_items() -> Vec<Struct> {
    let f = |n: &str, t: Ty| Field { name: n.into(), ty: t, skip: false, rename: None };
    vec![
        Struct { name: "A".into(), fields: vec![f("b", Ty::Named("BBuilder".into())), f("n", Ty::U32)] },
        Struct { name: "B".into(), fields: vec![f("a", Ty::Named("ABuilder".into()))] },
        Struct { name: "C".into(), fields: vec![f("a", Ty::Named("A".into())), f("cb", Ty::Named("CBuilder".into()))] },
    ]
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 { return vec![vec![]]; }
    let mut out = vec![];
    for p in permutations(n - 1) { for i in 0..=p.len() { let mut q = p.clone(); q.insert(i, n - 1); out.push(q); } }
    out
}

// ---------------------------------------------------------------- report

const MUTATIONS: [(&str, fn(&mut Flags)); 8] = [
    ("one representative field per class, however deep the loops nest", |f| f.single_rep = true),
    ("a loop iteration's lets and value are visible after it", |f| f.flatten = true),
    ("generated names are assumed distinct", |f| f.names_static = true),
    ("struct-literal coverage is not rechecked at a use", |f| f.skip_cover = true),
    ("an undecided placement counts as checked", |f| f.soft_ok = true),
    ("the representative has one field with no attributes", |f| f.one_class = true),
    ("an obligation on a list covers every field", |f| f.grant_all = true),
    ("the representative's fields share one type", |f| f.shared_opaque = true),
];

fn main() {
    let base = Flags::default();
    if std::env::args().nth(1).as_deref() == Some("sweep") {
        let (mut once, mut passed) = (0, 0);
        for seed in 1..=10u64 {
            let (cex, tally, p) = search(seed * 0x9e3779b97f4a7c15, 100_000, 8, &base);
            once += tally[0]; passed += p;
            if let Some(c) = cex { println!("seed {seed}: disagreement\n{c}"); return; }
        }
        println!("10 seeds x 100000 macros x 8 uses: {once} checked once, {passed} passing uses, no disagreement");
        return;
    }
    println!("worked cases");
    for (n, m) in [("derive_eq", derive_eq()), ("derive_serialize", derive_serialize()), ("builder", builder(false)),
                   ("vec", vec_macro()), ("format", format_macro()), ("zero", zero_macro()), ("builder reading types", builder(true))] {
        println!("  {n:24} {:?}", defcheck(&m, &base));
    }

    println!("\nchecked once against checking every expansion");
    let (cex, tally, passed) = search(0x9e3779b97f4a7c15, 40_000, 8, &base);
    println!("  40000 macros x 8 uses: once {}, per use {}, rejected {}; {} uses of once-checked macros passed", tally[0], tally[1], tally[2], passed);
    println!("  disagreements: {}", if cex.is_some() { "FOUND" } else { "none" });
    if let Some(c) = cex { println!("{c}"); }
    for (what, set) in MUTATIONS {
        let mut fl = base; set(&mut fl);
        let (cex, ..) = search(7, 40_000, 8, &fl);
        println!("  without the condition, \"{what}\": {}", if cex.is_some() { "disagreement found" } else { "NOT DETECTED" });
    }

    println!("\nnames before types");
    let items = cross_items();
    let perms = permutations(items.len());
    let clean: BTreeSet<_> = perms.iter().map(|p| format!("{:?}", names_stage(&items, p, &builder(false)))).collect();
    let bad: BTreeSet<_> = perms.iter().map(|p| format!("{:?}", names_stage(&items, p, &builder(true)))).collect();
    println!("  builder over {} orders: {} distinct result(s)", perms.len(), clean.len());
    println!("  builder that reads types: {} distinct results", bad.len());

    println!("\nthe PartialEq contract, in the toy logic");
    println!("  derive_eq established once: {}", law_once(&derive_eq(), &base));
    println!("  derive_eq skipping fields established once: {}", law_once(&derive_eq_skipping(), &base));
    let mut r = Rng(11);
    let (mut inst, mut ok, mut bad_inst) = (0, 0, 0);
    for _ in 0..20_000 {
        let u = gen_use(&mut r, &derive_eq());
        let s = u.subj.as_ref().unwrap();
        if eq_contract_holds(&expand(&derive_eq(), Some(s), &[], None, false), s) == Some(true) { ok += 1; }
        match eq_contract_holds(&expand(&derive_eq_skipping(), Some(s), &[], None, false), s) { Some(false) => bad_inst += 1, _ => {} }
        inst += 1;
    }
    println!("  derive_eq: contract holds on {ok} of {inst} random structs");
    println!("  skipping version: contract fails on {bad_inst} of {inst}, each caught when that instance is checked");

    println!("\ncost per use, in this toy (not a prediction for the compiler)");
    let mut r = Rng(5);
    let ms = [derive_eq(), derive_serialize(), builder(false)];
    let uses: Vec<Use> = (0..20_000).map(|_| { let mut u = gen_use(&mut r, &ms[0]); for n in ["Label", "Blob"] { for tr in [Tr::Eq, Tr::Serialize] { u.impls.insert((Ty::Named(n.into()), tr)); } } u }).collect();
    let t = Instant::now();
    let mut n = 0usize;
    for u in &uses { for m in &ms { let out = expand(m, u.subj.as_ref(), &[], None, false); n += reqs_hold(&out, u) as usize; } }
    let once = t.elapsed();
    let t = Instant::now();
    for u in &uses { for m in &ms { let out = expand(m, u.subj.as_ref(), &[], None, false); n += check_out(&out, u.subj.as_ref(), &[], &u.impls, false).len(); } }
    let every = t.elapsed();
    println!("  expand and discharge obligations: {once:?}; expand and check the expansion: {every:?} ({n})");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worked_cases_are_checked_once() {
        let fl = Flags::default();
        for m in [derive_eq(), derive_serialize(), builder(false), vec_macro(), format_macro()] {
            assert_eq!(defcheck(&m, &fl), Verdict::Once { names_res: false, cover_res: false });
        }
        assert_eq!(defcheck(&zero_macro(), &fl), Verdict::PerUse);
        assert!(matches!(defcheck(&builder(true), &fl), Verdict::Err(_)));
    }

    #[test]
    fn checked_once_agrees_with_checking_every_expansion() {
        let (cex, tally, passed) = search(0x9e3779b97f4a7c15, 60_000, 8, &Flags::default());
        assert!(cex.is_none(), "{}", cex.unwrap());
        assert!(tally[0] > 2_000 && passed > 10_000, "the property was exercised: {tally:?} {passed}");
    }

    #[test]
    fn each_condition_is_needed() {
        for (what, set) in MUTATIONS {
            let mut fl = Flags::default();
            set(&mut fl);
            assert!(search(7, 40_000, 8, &fl).0.is_some(), "no disagreement without: {what}");
        }
    }

    #[test]
    fn names_do_not_depend_on_order() {
        let items = cross_items();
        let results: BTreeSet<_> = permutations(3).iter().map(|p| format!("{:?}", names_stage(&items, p, &builder(false)))).collect();
        assert_eq!(results.len(), 1);
    }

    #[test]
    fn reading_a_type_makes_names_depend_on_order() {
        let items = cross_items();
        let results: BTreeSet<_> = permutations(3).iter().map(|p| format!("{:?}", names_stage(&items, p, &builder(true)))).collect();
        assert!(results.len() > 1);
    }

    #[test]
    fn contract_established_once_holds_at_every_use() {
        let fl = Flags::default();
        let mut r = Rng(3);
        let (mut claimed, mut checked) = (0, 0);
        for _ in 0..20_000 {
            let m = gen_macro(&mut r);
            if m.expr.is_some() || !law_once(&m, &fl) { continue; }
            claimed += 1;
            for _ in 0..8 {
                let u = gen_use(&mut r, &m);
                let s = u.subj.as_ref().unwrap();
                assert_eq!(eq_contract_holds(&expand(&m, Some(s), &[], None, false), s), Some(true), "{m:?} on {s:?}");
                checked += 1;
            }
        }
        assert!(claimed > 200 && checked > 1_000, "exercised: {claimed} {checked}");
    }

    #[test]
    fn a_narrow_representative_establishes_a_false_contract() {
        let fl = Flags { one_class: true, ..Flags::default() };
        assert!(law_once(&derive_eq_skipping(), &fl));
        assert!(!law_once(&derive_eq_skipping(), &Flags::default()));
    }
}
