//! Elaboration of typed declarations into chapter 13 Core
//! (`core.syntax.*`): the stage that reads the typed tree of one
//! declaration and the frozen view of the others ([`Env`]) and writes its
//! Core, so that a declaration elaborates the same whatever the number of
//! threads.
//!
//! A Core statement holds the rest of its block, so a body is built as a
//! stack of frames, each a statement waiting for its rest, closed by the
//! statement that ends the chain (`return`, `jump`, `continue`, `break`,
//! `abort`, or a `case` whose arms all end). An `if` becomes a join point
//! whose body is the code after it and whose rest is the `case`; a loop
//! becomes `loop` with its exit as the code after it.
//!
//! Join points and loops list the locals an arm writes and that are whole
//! at every arrival: those carry their new value past the join. A local an
//! arm moves, or that is whole on one path only, is unavailable after it.
//!
//! What this stage does not cover yet is reported, by the source node, as
//! [`Unsupported`]; nothing is guessed.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::mem;

use proverb_core::chapter13 as c;
use proverb_typed as t;

#[cfg(test)]
mod tests;

/// A runtime member of a trait, by the path of its declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Member {
    pub r#trait: String,
    pub name: String,
    /// The number of the trait's type arguments, the receiver first: the
    /// first so many of a call's types are the trait's, the rest the
    /// member's own.
    pub trait_arity: usize,
}

/// A struct's fields in declaration order, with whether each is logical.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructFields {
    pub fields: Vec<(String, bool)>,
}

/// What elaborating one declaration may know of the others: built once
/// from their headers before any body is elaborated, and frozen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Env {
    /// The width of `usize` and `isize` on the target.
    pub pointer_width: u32,
    pub members: BTreeMap<String, Member>,
    pub structs: BTreeMap<String, StructFields>,
    /// Permission types, by path: values of these types are logical.
    pub perms: BTreeSet<String>,
}

impl Env {
    /// The view of a set of declarations.
    pub fn of(pointer_width: u32, decls: &[t::TypedDecl]) -> Env {
        let mut env = Env {
            pointer_width,
            members: BTreeMap::new(),
            structs: BTreeMap::new(),
            perms: BTreeSet::new(),
        };
        for d in decls {
            if let t::DeclKind::Perm(_) = d.kind {
                env.perms.insert(d.path_of(d.path).to_string());
            }
        }
        for d in decls {
            let path = d.path_of(d.path).to_string();
            match &d.kind {
                t::DeclKind::Trait(tr) => {
                    for (name, m) in &tr.members {
                        env.members.insert(
                            d.path_of(*m).to_string(),
                            Member {
                                r#trait: path.clone(),
                                name: name.clone(),
                                trait_arity: 1 + tr.type_params.len(),
                            },
                        );
                    }
                }
                t::DeclKind::Struct(s) => {
                    let fields = s
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), env.logical(d, f.ty)))
                        .collect();
                    env.structs.insert(path, StructFields { fields });
                }
                _ => {}
            }
        }
        env
    }

    /// A value of the type exists only in checking.
    fn logical(&self, d: &t::TypedDecl, ty: t::TyId) -> bool {
        match d.ty(ty) {
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop | t::Ty::Proof(_) => true,
            t::Ty::Adt { path, .. } => self.perms.contains(d.path_of(*path)),
            _ => false,
        }
    }
}

/// A form of the source this stage does not elaborate yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub node: t::NodeId,
    /// The construct, in the words of the language reference.
    pub construct: &'static str,
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} is not supported yet", self.construct)
    }
}

type R<T> = Result<T, Unsupported>;

fn unsupported<T>(node: t::NodeId, construct: &'static str) -> R<T> {
    Err(Unsupported { node, construct })
}

/// One elaborated declaration.
#[derive(Debug, Clone, PartialEq)]
pub enum Elaborated {
    Fn(Box<ElabFn>),
    Struct(c::StructDecl),
    Enum(c::EnumDecl),
}

/// An elaborated function: its Core signature and body, and where each
/// statement of the body comes from.
#[derive(Debug, Clone, PartialEq)]
pub struct ElabFn {
    pub name: String,
    pub sig: c::FnSig,
    pub body: Option<c::Stmt>,
    pub origins: Origins,
}

/// Elaborate one declaration.
pub fn elaborate(env: &Env, d: &t::TypedDecl) -> R<Elaborated> {
    let tys = Types { env, d };
    let name = d.path_of(d.path).to_string();
    match &d.kind {
        t::DeclKind::Fn(f) => {
            let names = local_names(f);
            let sig = tys.sig(f, &names)?;
            let (body, origins) = match &f.body {
                Some(b) => {
                    let (s, chain) = Body::new(tys, f, names, d.node).run(b)?;
                    (Some(s), Origins { chain })
                }
                None => (None, Origins::default()),
            };
            Ok(Elaborated::Fn(Box::new(ElabFn {
                name,
                sig,
                body,
                origins,
            })))
        }
        t::DeclKind::Struct(s) => {
            if !s.indices.is_empty() {
                return unsupported(d.node, "a struct with indices");
            }
            let fields = s
                .fields
                .iter()
                .map(|f| Ok((f.name.clone(), tys.ty(d.node, f.ty)?)))
                .collect::<R<Vec<_>>>()?;
            Ok(Elaborated::Struct(c::StructDecl {
                name,
                type_params: tys.ty_params(d.node, &s.type_params)?,
                indices: vec![],
                plain: fields.iter().all(|f| plain_scalar(&f.1)),
                fields,
            }))
        }
        t::DeclKind::Enum(e) => {
            let variants = e
                .variants
                .iter()
                .map(|(v, fs)| {
                    let us = fs
                        .iter()
                        .map(|f| tys.ty(d.node, f.ty))
                        .collect::<R<Vec<_>>>()?;
                    Ok((v.clone(), us))
                })
                .collect::<R<Vec<_>>>()?;
            Ok(Elaborated::Enum(c::EnumDecl {
                name,
                type_params: tys.ty_params(d.node, &e.type_params)?,
                variants,
            }))
        }
        _ => unsupported(d.node, "this kind of declaration"),
    }
}

/// Elaborate a set of declarations into one program, in their order.
pub fn elaborate_program(env: &Env, decls: &[t::TypedDecl]) -> R<c::Program> {
    let mut p = c::Program::default();
    for d in decls {
        match elaborate(env, d)? {
            Elaborated::Fn(f) => {
                let ElabFn {
                    name, sig, body, ..
                } = *f;
                if let Some(b) = body {
                    p.bodies.push((name.clone(), b));
                }
                p.fns.push((name, sig));
            }
            Elaborated::Struct(s) => p.structs.push(s),
            Elaborated::Enum(e) => p.enums.push(e),
        }
    }
    Ok(p)
}

/// A struct whose fields are all scalars or `()` needs no cleanup. A
/// field of struct type, and a `Drop` implementation, are not looked at
/// yet, so such a struct is not plain.
fn plain_scalar(t: &c::Ty) -> bool {
    match t {
        c::Ty::Bool | c::Ty::Int { .. } | c::Ty::Ptr { .. } => true,
        c::Ty::Tuple { elems } => elems.is_empty(),
        _ => false,
    }
}

/// Core names for the locals of a function: a source name stays as it is
/// where one local has it, and shadowed names are numbered after it.
fn local_names(f: &t::FnDecl) -> Vec<String> {
    let mut seen: BTreeMap<&str, u32> = BTreeMap::new();
    f.locals
        .iter()
        .map(|l| {
            let n = seen.entry(l.name.as_str()).or_insert(0);
            *n += 1;
            if *n == 1 {
                l.name.clone()
            } else {
                format!("{}'{}", l.name, *n - 1)
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Types and signatures

#[derive(Clone, Copy)]
struct Types<'a> {
    env: &'a Env,
    d: &'a t::TypedDecl,
}

impl Types<'_> {
    fn path(&self, p: t::PathId) -> String {
        self.d.path_of(p).to_string()
    }

    fn ty(&self, node: t::NodeId, id: t::TyId) -> R<c::Ty> {
        let tys =
            |ids: &[t::TyId]| -> R<Vec<c::Ty>> { ids.iter().map(|i| self.ty(node, *i)).collect() };
        Ok(match self.d.ty(id) {
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                c::Ty::Int { width, signed }
            }
            t::Ty::Bool => c::Ty::Bool,
            t::Ty::Char => c::Ty::Char,
            t::Ty::Float { width } => c::Ty::Float { width: *width },
            t::Ty::Str => c::Ty::Str,
            t::Ty::Never => c::Ty::Never,
            t::Ty::Tuple(es) => c::Ty::Tuple { elems: tys(es)? },
            t::Ty::Array { elem, len } => c::Ty::Array {
                elem: Box::new(self.ty(node, *elem)?),
                len: match len {
                    t::LenKey::Lit(n) => c::Len::Lit { n: *n },
                    t::LenKey::Param(x) => c::Len::Param { name: x.clone() },
                },
            },
            t::Ty::Slice(e) => c::Ty::Slice {
                elem: Box::new(self.ty(node, *e)?),
            },
            t::Ty::Ptr(e) => c::Ty::Ptr {
                target: Box::new(self.ty(node, *e)?),
            },
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                if !indices.is_empty() {
                    return unsupported(node, "a type with indices");
                }
                if self.env.perms.contains(self.d.path_of(*path)) {
                    return unsupported(node, "a permission type");
                }
                c::Ty::Named {
                    name: self.path(*path),
                    args: tys(args)?,
                    indices: vec![],
                }
            }
            t::Ty::Param(x) => c::Ty::Param { name: x.clone() },
            t::Ty::Assoc {
                r#trait,
                name,
                args,
            } => c::Ty::Assoc {
                r#trait: self.path(*r#trait),
                name: name.clone(),
                args: tys(args)?,
                indices: vec![],
            },
            t::Ty::FnPtr { modes, params, ret } => c::Ty::FnPtr {
                modes: modes.iter().map(|m| mode(*m)).collect(),
                params: tys(params)?,
                ret: Box::new(self.ty(node, *ret)?),
            },
            t::Ty::Closure(_) => return unsupported(node, "a closure"),
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop | t::Ty::Proof(_) => {
                return unsupported(node, "a logical type");
            }
        })
    }

    fn int(&self, i: t::IntTy) -> (u32, bool) {
        use t::IntTy::*;
        match i {
            I8 => (8, true),
            I16 => (16, true),
            I32 => (32, true),
            I64 => (64, true),
            I128 => (128, true),
            Isize => (self.env.pointer_width, true),
            U8 => (8, false),
            U16 => (16, false),
            U32 => (32, false),
            U64 => (64, false),
            U128 => (128, false),
            Usize => (self.env.pointer_width, false),
        }
    }

    fn ty_params(&self, node: t::NodeId, ps: &[t::TyParam]) -> R<Vec<c::TyParam>> {
        ps.iter()
            .map(|p| {
                let bounds = p
                    .bounds
                    .iter()
                    .map(|b| {
                        if b.args.is_empty() {
                            Ok(self.path(b.r#trait))
                        } else {
                            unsupported(node, "a bound with type arguments")
                        }
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TyParam {
                    name: p.name.clone(),
                    bounds,
                })
            })
            .collect()
    }

    fn sig(&self, f: &t::FnDecl, names: &[String]) -> R<c::FnSig> {
        let node = self.d.node;
        if !f.generic.is_empty() {
            return unsupported(node, "a generic logical parameter");
        }
        if !f.needs.is_empty() {
            return unsupported(node, "a `needs` clause");
        }
        if !f.gives.is_empty() {
            return unsupported(node, "a `gives` clause");
        }
        if f.attrs.trusted || f.attrs.lang.is_some() {
            return unsupported(node, "a trusted or language item");
        }
        let params = f
            .params
            .iter()
            .map(|p| {
                Ok((
                    names[p.local.0 as usize].clone(),
                    (mode(p.mode), self.ty(node, p.ty)?),
                ))
            })
            .collect::<R<Vec<_>>>()?;
        Ok(c::FnSig {
            type_params: self.ty_params(node, &f.type_params)?,
            generic: vec![],
            params,
            needs: vec![],
            ret: c::FnResult::Owned {
                ty: self.ty(node, f.ret)?,
            },
            result: match f.result {
                Some(l) => names[l.0 as usize].clone(),
                None => "result".into(),
            },
            gives: vec![],
            scope_enter: false,
            scope_exit: false,
            c_abi: f.attrs.c_abi,
            drop_def: false,
            erased: f.attrs.erased,
            intrinsic: None,
        })
    }
}

fn mode(m: t::Mode) -> c::Mode {
    match m {
        t::Mode::Val => c::Mode::Val,
        t::Mode::Shr => c::Mode::Shr,
        t::Mode::Mut => c::Mode::Mut,
    }
}

// ---------------------------------------------------------------------------
// Bodies

/// The source node a Core statement comes from, and the origins of the
/// chains it holds, in the order of the core error path
/// (`chapter13::error::CoreError::path`): a `case`'s arms, a join point's
/// body then rest, a loop's body then exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Origin {
    pub node: t::NodeId,
    pub children: Vec<Vec<Origin>>,
}

/// The origins of a body: one per statement of its chain.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Origins {
    pub chain: Vec<Origin>,
}

impl Origins {
    /// The node of the statement a core error's path names: `[n]` is the
    /// `n`th statement of the chain, `[n, i, ..]` the rest of the path in
    /// the `i`th chain statement `n` holds.
    pub fn node_at(&self, path: &[u32]) -> Option<t::NodeId> {
        let mut chain = &self.chain;
        let mut path = path;
        loop {
            let (n, rest) = path.split_first()?;
            let o = chain.get(*n as usize)?;
            let Some((i, more)) = rest.split_first() else {
                return Some(o.node);
            };
            if more.is_empty() {
                return Some(o.node);
            }
            chain = o.children.get(*i as usize)?;
            path = more;
        }
    }
}

/// A statement with the origins of its chain.
type Closed = (c::Stmt, Vec<Origin>);

/// A statement waiting for the rest of its block.
enum Frame {
    Var {
        x: String,
        ty: c::Ty,
    },
    Assign {
        p: c::Place,
        r: c::RVal,
    },
    End {
        x: String,
    },
    /// A join point: the rest of the block is its body.
    Join {
        j: String,
        listed: Vec<(String, String)>,
        rest: Closed,
    },
    /// A loop: the rest of the block is its exit.
    Loop {
        l: String,
        listed: Vec<(String, String)>,
        exit_listed: Vec<(String, String)>,
        body: Closed,
    },
}

fn close(frames: Vec<(t::NodeId, Frame)>, tail: Closed) -> Closed {
    frames
        .into_iter()
        .rev()
        .fold(tail, |(rest, chain), (node, f)| {
            let rest = Box::new(rest);
            let (stmt, children, chain) = match f {
                Frame::Var { x, ty } => (c::Stmt::Var { x, ty, rest }, vec![], chain),
                Frame::Assign { p, r } => (c::Stmt::Assign { p, r, rest }, vec![], chain),
                Frame::End { x } => (c::Stmt::EndE { x, rest }, vec![], chain),
                Frame::Join {
                    j,
                    listed,
                    rest: (r, rchain),
                } => (
                    c::Stmt::Join {
                        j,
                        listed,
                        params: vec![],
                        body: rest,
                        rest: Box::new(r),
                    },
                    vec![chain, rchain],
                    vec![],
                ),
                Frame::Loop {
                    l,
                    listed,
                    exit_listed,
                    body: (b, bchain),
                } => (
                    c::Stmt::Loop {
                        l,
                        listed,
                        params: vec![],
                        inits: vec![],
                        exit_listed,
                        exit_params: vec![],
                        body: Box::new(b),
                        rest,
                    },
                    vec![bchain, chain],
                    vec![],
                ),
            };
            let mut out = vec![Origin { node, children }];
            out.extend(chain);
            (stmt, out)
        })
}

/// What elaboration knows of the locals at a point: those in scope, in
/// declaration order, and those whole there.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Flow {
    scope: Vec<String>,
    whole: BTreeSet<String>,
}

/// The statements of one path through a body, from its start or from an
/// arm's.
struct Seg {
    frames: Vec<(t::NodeId, Frame)>,
    flow: Flow,
    /// The locals of an enclosing scope it writes.
    written: BTreeSet<String>,
    /// The statement that ended the path, after which nothing runs.
    tail: Option<Closed>,
}

impl Seg {
    fn new(flow: Flow) -> Seg {
        Seg {
            frames: vec![],
            flow,
            written: BTreeSet::new(),
            tail: None,
        }
    }
}

/// Where a value goes.
#[derive(Clone)]
enum Dest {
    Discard,
    /// A place, and the node of the form that writes it (a `let`, an
    /// assignment, or the value a temporary holds).
    Place(c::Place, t::NodeId),
}

/// A loop being elaborated, and the flows that arrive at its head and
/// its exit.
struct LoopCx {
    label: Option<String>,
    l: String,
    dest: Dest,
    depth: usize,
    conts: Vec<Flow>,
    breaks: Vec<Flow>,
}

/// How an arm ends when its code does not.
enum Exit {
    Jump(String),
    Continue(usize),
}

struct Body<'a> {
    tys: Types<'a>,
    /// The node of the source form being elaborated.
    at: t::NodeId,
    names: Vec<String>,
    fresh: u32,
    seg: Seg,
    loops: Vec<LoopCx>,
}

/// Temporaries and elaboration's own names start with `$`, which no source
/// name does.
fn is_temp(x: &str) -> bool {
    x.starts_with('$')
}

fn root(p: &c::Place) -> Option<&str> {
    match p {
        c::Place::Loc { x } => Some(x),
        c::Place::Stat { .. } => None,
        c::Place::Field { p, .. }
        | c::Place::Elem { p, .. }
        | c::Place::Range { p, .. }
        | c::Place::Payload { p, .. } => root(p),
    }
}

impl<'a> Body<'a> {
    fn new(tys: Types<'a>, f: &'a t::FnDecl, names: Vec<String>, at: t::NodeId) -> Body<'a> {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| names[p.local.0 as usize].clone())
            .collect();
        let flow = Flow {
            whole: params.iter().cloned().collect(),
            scope: params,
        };
        Body {
            tys,
            at,
            names,
            fresh: 0,
            seg: Seg::new(flow),
            loops: vec![],
        }
    }

    fn run(mut self, b: &t::Block) -> R<Closed> {
        for s in &b.stmts {
            self.stmt(s)?;
        }
        if self.seg.tail.is_none() {
            let o = match &b.tail {
                Some(e) => self.operand(e)?,
                None => c::Operand::Const { c: c::Const::Unit },
            };
            if self.seg.tail.is_none() {
                self.at = b.tail.as_ref().map_or(b.node, |e| e.node);
                self.end_with(c::Stmt::Ret { o, gives: vec![] }, vec![]);
            }
        }
        let tail = self.seg.tail.take().expect("a body ends");
        Ok(close(mem::take(&mut self.seg.frames), tail))
    }

    fn fresh(&mut self, what: &str) -> String {
        self.fresh += 1;
        format!("${what}{}", self.fresh)
    }

    /// End the path with `s`, which holds the chains `children`.
    fn end_with(&mut self, s: c::Stmt, children: Vec<Vec<Origin>>) {
        self.seg.tail = Some((
            s,
            vec![Origin {
                node: self.at,
                children,
            }],
        ));
    }

    fn push(&mut self, f: Frame) {
        self.seg.frames.push((self.at, f));
    }

    fn ended(&self) -> bool {
        self.seg.tail.is_some()
    }

    fn ty(&self, e: &t::Expr) -> R<c::Ty> {
        self.tys.ty(e.node, e.ty)
    }

    fn local(&self, l: t::LocalId) -> String {
        self.names[l.0 as usize].clone()
    }

    // -- frames -------------------------------------------------------------

    fn declare(&mut self, x: String, ty: c::Ty) {
        self.seg.flow.scope.push(x.clone());
        self.push(Frame::Var { x, ty });
    }

    fn temp(&mut self, ty: c::Ty) -> String {
        let x = self.fresh("t");
        self.declare(x.clone(), ty);
        x
    }

    fn write(&mut self, p: c::Place, r: c::RVal) {
        if let Some(x) = root(&p) {
            let x = x.to_string();
            if matches!(p, c::Place::Loc { .. }) {
                self.seg.flow.whole.insert(x.clone());
            }
            self.seg.written.insert(x);
        }
        self.push(Frame::Assign { p, r });
    }

    fn write_at(&mut self, at: t::NodeId, p: c::Place, r: c::RVal) {
        let outer = mem::replace(&mut self.at, at);
        self.write(p, r);
        self.at = outer;
    }

    fn end(&mut self, x: &str) {
        self.seg.flow.scope.retain(|y| y != x);
        self.seg.flow.whole.remove(x);
        self.push(Frame::End { x: x.to_string() });
    }

    /// End every local declared after the first `depth`, latest first.
    fn end_to(&mut self, depth: usize) {
        let xs: Vec<String> = self.seg.flow.scope[depth..].to_vec();
        for x in xs.iter().rev() {
            self.end(x);
        }
    }

    /// End the temporaries declared after the first `depth`.
    fn end_temps(&mut self, depth: usize) {
        let xs: Vec<String> = self.seg.flow.scope[depth..]
            .iter()
            .filter(|x| is_temp(x))
            .cloned()
            .collect();
        for x in xs.iter().rev() {
            self.end(x);
        }
    }

    /// Run `f` on a path of its own that starts from the current flow and
    /// whose code ends by `exit` where it does not end itself. Gives the
    /// path's statement, the flow it arrives with, and what it writes.
    fn arm(
        &mut self,
        depth: usize,
        exit: Exit,
        f: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<(Closed, Option<Flow>, BTreeSet<String>)> {
        let child = Seg::new(self.seg.flow.clone());
        let parent = mem::replace(&mut self.seg, child);
        let r = f(self).map(|()| {
            if self.ended() {
                return None;
            }
            self.end_to(depth);
            let flow = self.seg.flow.clone();
            let s = match exit {
                Exit::Jump(j) => c::Stmt::Jump { j, args: vec![] },
                Exit::Continue(i) => c::Stmt::Continue {
                    l: self.loops[i].l.clone(),
                    args: vec![],
                },
            };
            self.end_with(s, vec![]);
            Some(flow)
        });
        let mut child = mem::replace(&mut self.seg, parent);
        let arrives = r?;
        let tail = child.tail.take().expect("an arm ends");
        Ok((close(child.frames, tail), arrives, child.written))
    }

    /// The locals of `base` that every arrival has whole, and of those
    /// the ones written on the way, each with a fresh name for its value.
    fn merge(
        &mut self,
        base: &[String],
        arrivals: &[Flow],
        written: &BTreeSet<String>,
    ) -> (BTreeSet<String>, Vec<(String, String)>) {
        let whole: BTreeSet<String> = base
            .iter()
            .filter(|x| arrivals.iter().all(|a| a.whole.contains(*x)))
            .cloned()
            .collect();
        let listed = base
            .iter()
            .filter(|x| whole.contains(*x) && written.contains(*x))
            .map(|x| (x.clone(), self.fresh("v")))
            .collect();
        (whole, listed)
    }

    // -- statements ---------------------------------------------------------

    fn stmt(&mut self, s: &t::Stmt) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        let depth = self.seg.flow.scope.len();
        self.at = match s {
            t::Stmt::Let { pat, .. } => pat.node,
            t::Stmt::Expr(e) => e.node,
        };
        match s {
            t::Stmt::Let { pat, init, els } => {
                if els.is_some() {
                    return unsupported(pat.node, "`let .. else`");
                }
                let t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                } = &pat.kind
                else {
                    return unsupported(pat.node, "a pattern in `let`");
                };
                let x = self.local(*local);
                let ty = self.tys.ty(pat.node, pat.ty)?;
                self.declare(x.clone(), ty);
                if let Some(e) = init {
                    self.expr_into(e, Dest::Place(c::Place::Loc { x }, pat.node))?;
                }
            }
            t::Stmt::Expr(e) => self.expr_into(e, Dest::Discard)?,
        }
        if !self.ended() {
            self.end_temps(depth);
        }
        Ok(())
    }

    fn block(&mut self, b: &t::Block, dest: Dest) -> R<()> {
        let depth = self.seg.flow.scope.len();
        for s in &b.stmts {
            self.stmt(s)?;
        }
        match &b.tail {
            Some(e) => self.expr_into(e, dest)?,
            None => self.unit_into(dest),
        }
        if !self.ended() {
            self.end_to(depth);
        }
        Ok(())
    }

    fn unit_into(&mut self, dest: Dest) {
        if let (Dest::Place(p, at), false) = (dest, self.ended()) {
            let unit = c::RVal::Use {
                o: c::Operand::Const { c: c::Const::Unit },
            };
            self.write_at(at, p, unit);
        }
    }

    // -- expressions --------------------------------------------------------

    /// Elaborate `e` and put its value in `dest`.
    fn expr_into(&mut self, e: &t::Expr, dest: Dest) -> R<()> {
        let outer = mem::replace(&mut self.at, e.node);
        let r = self.expr_at(e, dest);
        self.at = outer;
        r
    }

    fn expr_at(&mut self, e: &t::Expr, dest: Dest) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        if e.role != t::Role::Runtime {
            return unsupported(e.node, "a logical expression");
        }
        use t::ExprKind as K;
        match &e.kind {
            K::Block(b) => self.block(b, dest),
            K::If { cond, then, els } => self.if_(cond, then, els.as_deref(), dest),
            K::Loop { label, body } => self.loop_(label, dest, |fx, i| {
                fx.block(body, Dest::Discard)?;
                fx.continue_(i);
                Ok(())
            }),
            K::While { label, cond, body } => {
                self.loop_(label, Dest::Discard, |fx, i| fx.while_body(i, cond, body))?;
                self.unit_into(dest);
                Ok(())
            }
            K::Break { label, value } => {
                let i = self.loop_of(e.node, label)?;
                if let Some(v) = value {
                    let dest = self.loops[i].dest.clone();
                    self.expr_into(v, dest)?;
                }
                if self.ended() {
                    return Ok(());
                }
                self.end_to(self.loops[i].depth);
                self.loops[i].breaks.push(self.seg.flow.clone());
                let l = self.loops[i].l.clone();
                self.end_with(c::Stmt::Break { l, args: vec![] }, vec![]);
                Ok(())
            }
            K::Continue { label } => {
                let i = self.loop_of(e.node, label)?;
                self.continue_(i);
                Ok(())
            }
            K::Return(v) => {
                let o = match v {
                    Some(v) => self.operand(v)?,
                    None => c::Operand::Const { c: c::Const::Unit },
                };
                if !self.ended() {
                    self.end_with(c::Stmt::Ret { o, gives: vec![] }, vec![]);
                }
                Ok(())
            }
            K::Abort => {
                self.end_with(c::Stmt::Abort, vec![]);
                Ok(())
            }
            K::Assign { place, value } => {
                let p = self.place(place)?;
                self.expr_into(value, Dest::Place(p, e.node))?;
                self.unit_into(dest);
                Ok(())
            }
            _ => {
                let r = self.rval(e)?;
                if self.ended() {
                    return Ok(());
                }
                match dest {
                    Dest::Place(p, at) => self.write_at(at, p, r),
                    Dest::Discard => {
                        let effect = !matches!(
                            r,
                            c::RVal::Use {
                                o: c::Operand::Const { .. } | c::Operand::Copy { .. }
                            }
                        );
                        if effect {
                            let x = self.temp(self.ty(e)?);
                            self.write(c::Place::Loc { x }, r);
                        }
                    }
                }
                Ok(())
            }
        }
    }

    /// Go back to the head of loop `i`, where the path has not ended.
    fn continue_(&mut self, i: usize) {
        if self.ended() {
            return;
        }
        self.end_to(self.loops[i].depth);
        self.loops[i].conts.push(self.seg.flow.clone());
        let l = self.loops[i].l.clone();
        self.end_with(c::Stmt::Continue { l, args: vec![] }, vec![]);
    }

    fn loop_of(&self, node: t::NodeId, label: &Option<String>) -> R<usize> {
        let found = self
            .loops
            .iter()
            .rposition(|cx| label.is_none() || cx.label == *label);
        match found {
            Some(i) => Ok(i),
            None => unsupported(node, "a `break` or `continue` outside a loop"),
        }
    }

    fn if_(&mut self, cond: &t::Expr, then: &t::Block, els: Option<&t::Expr>, dest: Dest) -> R<()> {
        let o = self.operand(cond)?;
        if self.ended() {
            return Ok(());
        }
        let j = self.fresh("j");
        let h = self.fresh("h");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let (s1, a1, w1) = self.arm(depth, Exit::Jump(j.clone()), |fx| {
            fx.block(then, dest.clone())
        })?;
        let (s2, a2, w2) = self.arm(depth, Exit::Jump(j.clone()), |fx| match els {
            Some(e) => fx.expr_into(e, dest.clone()),
            None => {
                fx.unit_into(dest.clone());
                Ok(())
            }
        })?;
        let case = c::Stmt::Case {
            o,
            h,
            arms: vec![
                ("true".into(), (vec![], s1.0)),
                ("false".into(), (vec![], s2.0)),
            ],
        };
        let children = vec![s1.1, s2.1];
        let written: BTreeSet<String> = w1.union(&w2).cloned().collect();
        self.seg.written.extend(written.iter().cloned());
        let arrivals: Vec<Flow> = a1.into_iter().chain(a2).collect();
        if arrivals.is_empty() {
            self.end_with(case, children);
            return Ok(());
        }
        let (whole, listed) = self.merge(&base.scope, &arrivals, &written);
        let rest = (
            case,
            vec![Origin {
                node: self.at,
                children,
            }],
        );
        self.push(Frame::Join { j, listed, rest });
        self.seg.flow = Flow {
            scope: base.scope,
            whole,
        };
        Ok(())
    }

    /// A loop whose body `body` builds, on the path of the loop's own:
    /// the locals whole at its head are found by running it again until
    /// the arrivals agree with what it assumed.
    fn loop_(
        &mut self,
        label: &Option<String>,
        dest: Dest,
        body: impl Fn(&mut Self, usize) -> R<()>,
    ) -> R<()> {
        let l = self.fresh("l");
        let base = self.seg.flow.clone();
        let fresh = self.fresh;
        let mut head = base.whole.clone();
        let (stmt, cx, written) = loop {
            self.fresh = fresh;
            self.loops.push(LoopCx {
                label: label.clone(),
                l: l.clone(),
                dest: dest.clone(),
                depth: base.scope.len(),
                conts: vec![],
                breaks: vec![],
            });
            let i = self.loops.len() - 1;
            let flow = Flow {
                scope: base.scope.clone(),
                whole: head.clone(),
            };
            let child = Seg::new(flow);
            let parent = mem::replace(&mut self.seg, child);
            let r = body(self, i);
            let mut child = mem::replace(&mut self.seg, parent);
            let cx = self.loops.pop().expect("the loop's context");
            r?;
            let next: BTreeSet<String> = head
                .iter()
                .filter(|x| cx.conts.iter().all(|a| a.whole.contains(*x)))
                .cloned()
                .collect();
            if next == head {
                let tail = child.tail.take().expect("a loop body ends");
                break (close(child.frames, tail), cx, child.written);
            }
            head = next;
        };
        self.seg.written.extend(written.iter().cloned());
        let listed: Vec<(String, String)> = base
            .scope
            .iter()
            .filter(|x| head.contains(*x) && written.contains(*x))
            .map(|x| (x.clone(), self.fresh("v")))
            .collect();
        let (whole, exit_listed) = self.merge(&base.scope, &cx.breaks, &written);
        self.push(Frame::Loop {
            l,
            listed,
            exit_listed,
            body: stmt,
        });
        self.seg.flow = Flow {
            scope: base.scope,
            whole,
        };
        if cx.breaks.is_empty() {
            self.end_with(c::Stmt::Abort, vec![]);
        }
        Ok(())
    }

    /// `while c { b }` is `loop { if c { b } else { break } }`.
    fn while_body(&mut self, i: usize, cond: &t::Expr, body: &t::Block) -> R<()> {
        let o = self.operand(cond)?;
        if self.ended() {
            return Ok(());
        }
        let depth = self.loops[i].depth;
        let (s1, a1, w1) =
            self.arm(depth, Exit::Continue(i), |fx| fx.block(body, Dest::Discard))?;
        self.seg.written.extend(w1);
        if let Some(a) = a1 {
            self.loops[i].conts.push(a);
        }
        let mut exit = Seg::new(self.seg.flow.clone());
        mem::swap(&mut self.seg, &mut exit);
        self.end_to(depth);
        self.loops[i].breaks.push(self.seg.flow.clone());
        mem::swap(&mut self.seg, &mut exit);
        let brk = c::Stmt::Break {
            l: self.loops[i].l.clone(),
            args: vec![],
        };
        let at = self.at;
        let s2 = close(
            exit.frames,
            (
                brk,
                vec![Origin {
                    node: at,
                    children: vec![],
                }],
            ),
        );
        let h = self.fresh("h");
        let case = c::Stmt::Case {
            o,
            h,
            arms: vec![
                ("true".into(), (vec![], s1.0)),
                ("false".into(), (vec![], s2.0)),
            ],
        };
        self.end_with(case, vec![s1.1, s2.1]);
        Ok(())
    }

    /// A value that needs no statement of its own, or a temporary that
    /// holds it.
    fn operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        use t::ExprKind as K;
        match &e.kind {
            K::Lit(lit) => Ok(c::Operand::Const {
                c: self.lit(e, lit)?,
            }),
            K::Use { mode, place } => {
                let p = self.place(place)?;
                Ok(match mode {
                    t::UseMode::Copy => c::Operand::Copy { p },
                    t::UseMode::Move => {
                        match &p {
                            c::Place::Loc { x } => {
                                self.seg.flow.whole.remove(x);
                            }
                            _ => return unsupported(e.node, "moving out of a field"),
                        }
                        c::Operand::Move { p }
                    }
                })
            }
            K::FnItem(callee) => {
                let f = self.target(e.node, callee)?;
                match f.callee {
                    c::Callee::Fn { g } => Ok(c::Operand::FnAddr {
                        g,
                        types: f.types,
                        indices: f.indices,
                    }),
                    c::Callee::Member { .. } => {
                        unsupported(e.node, "a trait member as a function value")
                    }
                }
            }
            _ => {
                let ty = self.ty(e)?;
                if ty == c::Ty::Never {
                    // It does not end, so its value is never read.
                    self.expr_into(e, Dest::Discard)?;
                    return Ok(c::Operand::Const { c: c::Const::Unit });
                }
                let copy = ty.is_copy();
                let x = self.temp(ty);
                let p = c::Place::Loc { x: x.clone() };
                self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                Ok(if copy {
                    c::Operand::Copy { p }
                } else {
                    self.seg.flow.whole.remove(&x);
                    c::Operand::Move { p }
                })
            }
        }
    }

    fn operands(&mut self, es: &[t::Expr]) -> R<Vec<c::Operand>> {
        es.iter().map(|e| self.operand(e)).collect()
    }

    fn lit(&self, e: &t::Expr, lit: &t::Lit) -> R<c::Const> {
        Ok(match lit {
            t::Lit::Int(digits) => {
                let c::Ty::Int { width, signed } = self.ty(e)? else {
                    return unsupported(e.node, "a non-integer numeric literal");
                };
                let Ok(value) = digits.parse::<i128>() else {
                    return unsupported(e.node, "an integer literal above i128::MAX");
                };
                c::Const::Int {
                    value,
                    width,
                    signed,
                }
            }
            t::Lit::Bool(b) => c::Const::Bool { value: *b },
            t::Lit::Char(scalar) => c::Const::Char { scalar: *scalar },
            t::Lit::Unit => c::Const::Unit,
            t::Lit::Float(_) => return unsupported(e.node, "a floating-point literal"),
            t::Lit::Str(_) => return unsupported(e.node, "a string literal"),
        })
    }

    /// The place `e` names; a value that is not a place is put in a
    /// temporary first.
    fn place(&mut self, e: &t::Expr) -> R<c::Place> {
        use t::ExprKind as K;
        match &e.kind {
            K::Local(l) => Ok(c::Place::Loc { x: self.local(*l) }),
            K::Static(p) => Ok(c::Place::Stat {
                x: self.tys.path(*p),
            }),
            K::Field { base, field } => Ok(c::Place::Field {
                p: Box::new(self.place(base)?),
                f: field.clone(),
            }),
            K::Deref { base, via: None } => {
                if let t::Ty::Ptr(_) = self.tys.d.ty(base.ty) {
                    return unsupported(e.node, "dereferencing a pointer");
                }
                self.place(base)
            }
            K::Deref { .. } => unsupported(e.node, "an overloaded dereference"),
            K::Index { .. } => unsupported(e.node, "an index expression"),
            _ => {
                let x = self.temp(self.ty(e)?);
                let p = c::Place::Loc { x };
                self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                Ok(p)
            }
        }
    }

    fn target(&self, node: t::NodeId, callee: &t::Callee) -> R<c::Target> {
        if !callee.logical.is_empty() {
            return unsupported(node, "a logical argument");
        }
        let path = self.tys.path(callee.item);
        let types = callee
            .types
            .iter()
            .map(|t| self.tys.ty(node, *t))
            .collect::<R<Vec<_>>>()?;
        Ok(match self.tys.env.members.get(&path) {
            Some(m) => {
                if types.len() < m.trait_arity {
                    return unsupported(node, "a trait member call without its trait's types");
                }
                let (args, own) = types.split_at(m.trait_arity);
                c::Target {
                    callee: c::Callee::Member {
                        r#trait: m.r#trait.clone(),
                        args: args.to_vec(),
                        m: m.name.clone(),
                    },
                    types: own.to_vec(),
                    indices: vec![],
                }
            }
            None => c::Target {
                callee: c::Callee::Fn { g: path },
                types,
                indices: vec![],
            },
        })
    }

    fn args(&mut self, es: &[t::Expr]) -> R<Vec<c::Arg>> {
        let mut args = vec![];
        for e in es {
            args.push(match &e.kind {
                t::ExprKind::Borrow { mode, place } => {
                    let p = self.place(place)?;
                    match mode {
                        t::Mode::Shr => c::Arg::Shr { p },
                        t::Mode::Mut => {
                            if let Some(x) = root(&p) {
                                self.seg.written.insert(x.to_string());
                            }
                            c::Arg::Mut { p }
                        }
                        t::Mode::Val => return unsupported(e.node, "a borrow by value"),
                    }
                }
                t::ExprKind::PlaceTuple { mode, places } => {
                    let ps = places
                        .iter()
                        .map(|p| self.place(p))
                        .collect::<R<Vec<_>>>()?;
                    match mode {
                        t::Mode::Shr => c::Arg::Shrs { ps },
                        t::Mode::Mut => {
                            for p in &ps {
                                if let Some(x) = root(p) {
                                    self.seg.written.insert(x.to_string());
                                }
                            }
                            c::Arg::Muts { ps }
                        }
                        t::Mode::Val => return unsupported(e.node, "a borrow by value"),
                    }
                }
                _ => c::Arg::Val {
                    o: self.operand(e)?,
                },
            });
        }
        Ok(args)
    }

    /// The right-hand side that computes `e`.
    fn rval(&mut self, e: &t::Expr) -> R<c::RVal> {
        use t::ExprKind as K;
        Ok(match &e.kind {
            K::Lit(_) | K::Use { .. } | K::FnItem(_) => c::RVal::Use {
                o: self.operand(e)?,
            },
            K::Tuple(es) => c::RVal::Tuple {
                elems: self.operands(es)?,
            },
            K::Array(es) => {
                let c::Ty::Array { elem, .. } = self.ty(e)? else {
                    return unsupported(e.node, "an array of this type");
                };
                c::RVal::Array {
                    elem: *elem,
                    elems: self.operands(es)?,
                }
            }
            K::Repeat { value, len } => c::RVal::Repeated {
                o: self.operand(value)?,
                n: *len,
            },
            K::Struct { fields, base } => {
                if base.is_some() {
                    return unsupported(e.node, "struct update syntax");
                }
                let ty = self.ty(e)?;
                let c::Ty::Named { name, .. } = &ty else {
                    return unsupported(e.node, "a struct of this type");
                };
                let Some(decl) = self.tys.env.structs.get(name) else {
                    return unsupported(e.node, "a struct of this type");
                };
                let mut given = vec![];
                for (f, v) in fields {
                    given.push((f.clone(), self.operand(v)?));
                }
                let mut ordered = vec![];
                for (f, logical) in &decl.fields {
                    if *logical {
                        return unsupported(e.node, "a struct with logical fields");
                    }
                    match given.iter().position(|g| g.0 == *f) {
                        Some(i) => ordered.push(given.swap_remove(i)),
                        None => return unsupported(e.node, "a struct with a field left out"),
                    }
                }
                c::RVal::Struct {
                    ty,
                    fields: ordered,
                    logical: vec![],
                }
            }
            K::Variant { variant, fields } => c::RVal::Variant {
                ty: self.ty(e)?,
                v: variant.clone(),
                fields: self.operands(fields)?,
                logical: vec![],
            },
            K::Call { callee, args } => {
                let f = self.target(e.node, callee)?;
                c::RVal::Call {
                    f,
                    args: self.args(args)?,
                    largs: vec![],
                    binds: vec![],
                    apart: vec![],
                }
            }
            K::CallPtr { f, args } => c::RVal::CallPtr {
                o: self.operand(f)?,
                args: self.args(args)?,
            },
            K::Local(_) | K::Field { .. } | K::Deref { .. } | K::Static(_) => {
                return unsupported(e.node, "a place read without a move or a copy");
            }
            K::Match { .. } => return unsupported(e.node, "a `match` expression"),
            K::Closure(_) => return unsupported(e.node, "a closure"),
            K::Cast { .. } => return unsupported(e.node, "a cast"),
            K::For { .. } => return unsupported(e.node, "a `for` loop"),
            K::Using { .. } => return unsupported(e.node, "a `using` block"),
            K::Try { .. } => return unsupported(e.node, "the `?` operator"),
            K::Index { .. } => return unsupported(e.node, "an index expression"),
            K::Borrow { .. } | K::PlaceTuple { .. } => {
                return unsupported(e.node, "a borrow outside a call");
            }
            K::Builtin { .. } => return unsupported(e.node, "this built-in form"),
            _ => return unsupported(e.node, "a logical expression"),
        })
    }
}
