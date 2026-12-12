//! Placing a macro's typed template at its uses (RFC 0016,
//! `macro.use.expansion`).
//!
//! Type checking types a macro's template once, as the body of a function
//! whose parameters stand for the macro's code parameters, and types a use
//! as a call of that function. This module turns each such call into the
//! template itself: a copy of the typed body in which the macro's type
//! parameters are the call's type arguments, each bound is met as the call
//! met it, each local of the template is a fresh local of the user, and
//! each read of a parameter is the argument's code. Nothing is typed
//! again. The result is an ordinary typed tree; what follows type checking
//! never sees a macro.
//!
//! An argument is code, not a value: it is placed wherever its parameter
//! is read and runs there, as many times as it is placed.

use crate::*;
use std::collections::HashMap;

/// A use this module does not place yet, in source terms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotPlaced {
    /// the node of the use, in the user's file
    pub node: NodeId,
    pub what: String,
}

type R<T> = Result<T, NotPlaced>;

/// The tables of the declaration that receives code.
struct Tables {
    paths: Vec<String>,
    tys: Vec<Ty>,
    terms: Vec<Expr>,
    locals: Vec<LocalDecl>,
}

impl Tables {
    fn path(&mut self, path: &str) -> PathId {
        let at = self
            .paths
            .iter()
            .position(|p| p == path)
            .unwrap_or_else(|| {
                self.paths.push(path.to_string());
                self.paths.len() - 1
            });
        PathId(at as u32)
    }

    fn ty(&mut self, ty: Ty) -> TyId {
        let at = self.tys.iter().position(|t| *t == ty).unwrap_or_else(|| {
            self.tys.push(ty);
            self.tys.len() - 1
        });
        TyId(at as u32)
    }

    fn local(&mut self, decl: LocalDecl) -> LocalId {
        self.locals.push(decl);
        LocalId(self.locals.len() as u32 - 1)
    }
}

/// How one piece of code is copied.
struct Copy<'m> {
    /// The macro the code is the template of. `None` for code that is the
    /// user's already: types, terms and paths stay as they are.
    template: Option<&'m TypedDecl>,
    template_locals: &'m [LocalDecl],
    tys: HashMap<u32, TyId>,
    terms: HashMap<u32, TermId>,
    paths: HashMap<u32, PathId>,
    locals: HashMap<u32, LocalId>,
    /// Whether the locals the code binds get fresh ones: a second copy of
    /// an argument must not bind the locals of the first.
    rebind: bool,
    /// the template's parameters, each with the argument's code
    arguments: HashMap<u32, Expr>,
    /// how many times each argument has been placed
    placed: HashMap<u32, u32>,
    /// what the macro's code chose for each filler of the template or
    /// filler body being copied, by its part
    fills: HashMap<u32, Filled>,
    /// the macro's type parameters, each with the use's type argument
    types: HashMap<String, TyId>,
    /// what meets each bound of the macro at the use: the parameter's
    /// name, the bound in the template's tables, the implementation
    impls: Vec<(String, TraitRef, ImplRef)>,
    /// the node every copied node maps back to: the use
    node: Option<NodeId>,
}

impl Copy<'_> {
    fn own() -> Copy<'static> {
        Copy {
            template: None,
            template_locals: &[],
            tys: HashMap::new(),
            terms: HashMap::new(),
            paths: HashMap::new(),
            locals: HashMap::new(),
            rebind: false,
            arguments: HashMap::new(),
            placed: HashMap::new(),
            fills: HashMap::new(),
            types: HashMap::new(),
            impls: Vec::new(),
            node: None,
        }
    }
}

/// Runs a macro's own code for one list of constant arguments, in the
/// order of the parameters that are not code, and gives what it yields or
/// why there is none, in source terms.
pub type Run<'f> = &'f mut dyn FnMut(&Macro, &[Lit]) -> Result<Made, String>;

struct Placer<'f, 'r> {
    t: Tables,
    find: &'f dyn Fn(&str) -> Option<&'f Macro>,
    run: Run<'r>,
    /// how deep in the parts of a template being built: their code is
    /// placed before the template that holds them
    parts: u32,
    /// the uses whose macro's code gave nothing to place: each is left
    /// as it is, so that the uses after it are run and reported too
    failed: Vec<NotPlaced>,
    /// the uses being placed, outermost first: a macro whose template uses
    /// itself has no end
    open: Vec<String>,
    placed: usize,
    /// the outermost uses placed, each with whose template its code is
    uses: Vec<Placed>,
    /// the use being placed, for a report
    at: NodeId,
}

/// Replace every use of a macro in `decl` by the code the macro yields.
/// `find` gives a macro by its path, and `None` for every other path;
/// `run` runs the code of a macro that has some. Returns how many
/// templates were placed, or each use not placed: every use whose
/// macro's code gave nothing, or the first that placement refuses.
pub fn place_macros<'f, 'r>(
    decl: &mut TypedDecl,
    find: &'f dyn Fn(&str) -> Option<&'f Macro>,
    run: Run<'r>,
) -> Result<usize, Vec<NotPlaced>> {
    if !decl
        .paths
        .iter()
        .any(|p| find(p).is_some_and(|m| !m.helper))
    {
        return Ok(0);
    }
    let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &mut decl.kind else {
        return Err(vec![NotPlaced {
            node: decl.node,
            what: "a macro used outside the body of a function".into(),
        }]);
    };
    let Some(body) = f.body.take() else {
        return Ok(0);
    };
    let mut p = Placer {
        t: Tables {
            paths: std::mem::take(&mut decl.paths),
            tys: std::mem::take(&mut decl.tys),
            terms: std::mem::take(&mut decl.terms),
            locals: std::mem::take(&mut f.locals),
        },
        find,
        run,
        parts: 0,
        failed: Vec::new(),
        open: Vec::new(),
        placed: 0,
        uses: Vec::new(),
        at: decl.node,
    };
    let body = p.block(&mut Copy::own(), &body);
    decl.paths = p.t.paths;
    decl.tys = p.t.tys;
    decl.terms = p.t.terms;
    f.locals = p.t.locals;
    f.body = Some(body.map_err(|e| vec![e])?);
    decl.placed = p.uses;
    if !p.failed.is_empty() {
        return Err(p.failed);
    }
    Ok(p.placed)
}

impl<'f> Placer<'f, '_> {
    fn refuse<T>(&self, what: impl Into<String>) -> R<T> {
        Err(NotPlaced {
            node: self.at,
            what: what.into(),
        })
    }

    fn node(&self, c: &Copy<'_>, n: NodeId) -> NodeId {
        c.node.unwrap_or(n)
    }

    fn path(&mut self, c: &mut Copy<'_>, id: PathId) -> PathId {
        let Some(m) = c.template else { return id };
        if let Some(&to) = c.paths.get(&id.0) {
            return to;
        }
        let to = self.t.path(m.path_of(id));
        c.paths.insert(id.0, to);
        to
    }

    fn ty(&mut self, c: &mut Copy<'_>, id: TyId) -> R<TyId> {
        let Some(m) = c.template else { return Ok(id) };
        if let Some(&to) = c.tys.get(&id.0) {
            return Ok(to);
        }
        let ty = match m.ty(id) {
            Ty::Param(name) => match c.types.get(name) {
                Some(&to) => {
                    c.tys.insert(id.0, to);
                    return Ok(to);
                }
                None => Ty::Param(name.clone()),
            },
            Ty::Int(_)
            | Ty::Bool
            | Ty::Char
            | Ty::Float { .. }
            | Ty::Str
            | Ty::Never
            | Ty::Nat
            | Ty::IntLogic
            | Ty::Prop => m.ty(id).clone(),
            Ty::Tuple(parts) => Ty::Tuple(self.tys(c, parts)?),
            Ty::Array { elem, len } => {
                if let LenKey::Param(name) = len
                    && c.types.contains_key(name)
                {
                    return self.refuse("a length that is a parameter of the macro");
                }
                Ty::Array {
                    elem: self.ty(c, *elem)?,
                    len: len.clone(),
                }
            }
            Ty::Slice(elem) => Ty::Slice(self.ty(c, *elem)?),
            Ty::Arrow { param, ret } => Ty::Arrow {
                param: self.ty(c, *param)?,
                ret: self.ty(c, *ret)?,
            },
            Ty::Ptr(elem) => Ty::Ptr(self.ty(c, *elem)?),
            Ty::Snap(elem) => Ty::Snap(self.ty(c, *elem)?),
            Ty::Adt {
                path,
                args,
                indices,
            } => Ty::Adt {
                path: self.path(c, *path),
                args: self.tys(c, args)?,
                indices: self.terms(c, indices)?,
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => Ty::Assoc {
                r#trait: self.path(c, *r#trait),
                name: name.clone(),
                args: self.tys(c, args)?,
                indices: self.terms(c, indices)?,
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: self.tys(c, params)?,
                ret: self.ty(c, *ret)?,
            },
            Ty::Closure(_) => return self.refuse("a closure in the template of a macro"),
            Ty::Any { .. } | Ty::Bound { .. } => {
                return self.refuse("a trait value type in the template of a macro");
            }
            Ty::Proof(term) => Ty::Proof(self.term(c, *term)?),
        };
        let to = self.t.ty(ty);
        c.tys.insert(id.0, to);
        Ok(to)
    }

    fn tys(&mut self, c: &mut Copy<'_>, ids: &[TyId]) -> R<Vec<TyId>> {
        ids.iter().map(|t| self.ty(c, *t)).collect()
    }

    fn term(&mut self, c: &mut Copy<'_>, id: TermId) -> R<TermId> {
        let Some(m) = c.template else { return Ok(id) };
        if let Some(&to) = c.terms.get(&id.0) {
            return Ok(to);
        }
        let term = self.expr(c, m.term(id))?;
        self.t.terms.push(term);
        let to = TermId(self.t.terms.len() as u32 - 1);
        c.terms.insert(id.0, to);
        Ok(to)
    }

    fn terms(&mut self, c: &mut Copy<'_>, ids: &[TermId]) -> R<Vec<TermId>> {
        ids.iter().map(|t| self.term(c, *t)).collect()
    }

    /// The local that a local of the code is in the copy.
    fn local(&mut self, c: &mut Copy<'_>, id: LocalId) -> R<LocalId> {
        if let Some(&to) = c.locals.get(&id.0) {
            return Ok(to);
        }
        if c.template.is_none() {
            return Ok(id);
        }
        if c.arguments.contains_key(&id.0) {
            return self.refuse("an argument of a macro used as a place, not read");
        }
        let Some(decl) = c.template_locals.get(id.0 as usize) else {
            return self.refuse("a template that names a local it does not declare");
        };
        let decl = LocalDecl {
            name: decl.name.clone(),
            ty: self.ty(c, decl.ty)?,
            mutable: decl.mutable,
            node: self.node(c, decl.node),
        };
        let to = self.t.local(decl);
        c.locals.insert(id.0, to);
        Ok(to)
    }

    /// A local where the code binds it.
    fn bind(&mut self, c: &mut Copy<'_>, id: LocalId) -> R<LocalId> {
        if c.template.is_none() && c.rebind && !c.locals.contains_key(&id.0) {
            let decl = self.t.locals[id.0 as usize].clone();
            let to = self.t.local(decl);
            c.locals.insert(id.0, to);
            return Ok(to);
        }
        self.local(c, id)
    }

    fn bind_opt(&mut self, c: &mut Copy<'_>, id: &Option<LocalId>) -> R<Option<LocalId>> {
        id.map(|l| self.bind(c, l)).transpose()
    }

    fn trait_ref(&mut self, c: &mut Copy<'_>, r: &TraitRef) -> R<TraitRef> {
        Ok(TraitRef {
            r#trait: self.path(c, r.r#trait),
            args: self.tys(c, &r.args)?,
            indices: self.terms(c, &r.indices)?,
            bindings: r
                .bindings
                .iter()
                .map(|(n, t)| Ok((n.clone(), self.ty(c, *t)?)))
                .collect::<R<_>>()?,
        })
    }

    fn impl_ref(&mut self, c: &mut Copy<'_>, r: &ImplRef) -> R<ImplRef> {
        Ok(match r {
            ImplRef::Impl {
                path,
                args,
                indices,
                impls,
            } => ImplRef::Impl {
                path: self.path(c, *path),
                args: self.tys(c, args)?,
                indices: self.terms(c, indices)?,
                impls: self.impl_refs(c, impls)?,
            },
            ImplRef::Bound(bound, ty) => {
                if let Some(m) = c.template
                    && let Ty::Param(name) = m.ty(*ty)
                    && c.types.contains_key(name)
                {
                    // a bound of the macro: met as the use met it
                    return match c.impls.iter().find(|(p, b, _)| p == name && b == bound) {
                        Some((_, _, met)) => Ok(met.clone()),
                        None => self
                            .refuse("a template that relies on what a bound of the macro implies"),
                    };
                }
                ImplRef::Bound(self.trait_ref(c, bound)?, self.ty(c, *ty)?)
            }
            ImplRef::Builtin { r#trait, ty } => ImplRef::Builtin {
                r#trait: self.path(c, *r#trait),
                ty: self.ty(c, *ty)?,
            },
        })
    }

    fn impl_refs(&mut self, c: &mut Copy<'_>, rs: &[ImplRef]) -> R<Vec<ImplRef>> {
        rs.iter().map(|r| self.impl_ref(c, r)).collect()
    }

    fn callee(&mut self, c: &mut Copy<'_>, f: &Callee) -> R<Callee> {
        Ok(Callee {
            item: self.path(c, f.item),
            types: self.tys(c, &f.types)?,
            logical: self.exprs(c, &f.logical)?,
            impls: self.impl_refs(c, &f.impls)?,
        })
    }

    fn callee_opt(&mut self, c: &mut Copy<'_>, f: &Option<Callee>) -> R<Option<Callee>> {
        f.as_ref().map(|f| self.callee(c, f)).transpose()
    }

    fn exprs(&mut self, c: &mut Copy<'_>, es: &[Expr]) -> R<Vec<Expr>> {
        es.iter().map(|e| self.expr(c, e)).collect()
    }

    fn boxed(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Box<Expr>> {
        Ok(Box::new(self.expr(c, e)?))
    }

    fn boxed_opt(&mut self, c: &mut Copy<'_>, e: &Option<Box<Expr>>) -> R<Option<Box<Expr>>> {
        e.as_ref().map(|e| self.boxed(c, e)).transpose()
    }

    fn entries(&mut self, c: &mut Copy<'_>, es: &[Entry]) -> R<Vec<Entry>> {
        es.iter()
            .map(|e| {
                Ok(match e {
                    Entry::Hole => Entry::Hole,
                    Entry::Given(e) => Entry::Given(self.boxed(c, e)?),
                    Entry::Perm { ty, mode } => Entry::Perm {
                        ty: self.ty(c, *ty)?,
                        mode: *mode,
                    },
                })
            })
            .collect()
    }

    fn gives(&mut self, c: &mut Copy<'_>, gs: &[LoopGive]) -> R<Vec<LoopGive>> {
        gs.iter()
            .map(|g| {
                Ok(LoopGive {
                    ty: self.ty(c, g.ty)?,
                    local: self.bind_opt(c, &g.local)?,
                })
            })
            .collect()
    }

    fn pat(&mut self, c: &mut Copy<'_>, p: &Pat) -> R<Pat> {
        let kind = match &p.kind {
            PatKind::Wild => PatKind::Wild,
            PatKind::Any { .. } => {
                return self.refuse("a trait value pattern in the template of a macro");
            }
            PatKind::Bind { local, mode, sub } => PatKind::Bind {
                local: self.bind(c, *local)?,
                mode: *mode,
                sub: sub
                    .as_ref()
                    .map(|s| Ok(Box::new(self.pat(c, s)?)))
                    .transpose()?,
            },
            PatKind::Lit(l) => PatKind::Lit(l.clone()),
            PatKind::Range { lo, hi, inclusive } => PatKind::Range {
                lo: lo.clone(),
                hi: hi.clone(),
                inclusive: *inclusive,
            },
            PatKind::Tuple(ps) => PatKind::Tuple(self.pats(c, ps)?),
            PatKind::Struct { fields, rest } => PatKind::Struct {
                fields: fields
                    .iter()
                    .map(|(n, q)| Ok((n.clone(), self.pat(c, q)?)))
                    .collect::<R<_>>()?,
                rest: *rest,
            },
            PatKind::Variant { variant, fields } => PatKind::Variant {
                variant: variant.clone(),
                fields: self.pats(c, fields)?,
            },
            PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => PatKind::Slice {
                prefix: self.pats(c, prefix)?,
                rest: rest
                    .as_ref()
                    .map(|s| Ok(Box::new(self.pat(c, s)?)))
                    .transpose()?,
                suffix: self.pats(c, suffix)?,
            },
            PatKind::Or(ps) => PatKind::Or(self.pats(c, ps)?),
            PatKind::Deref(q) => PatKind::Deref(Box::new(self.pat(c, q)?)),
        };
        Ok(Pat {
            node: self.node(c, p.node),
            ty: self.ty(c, p.ty)?,
            kind,
        })
    }

    fn pats(&mut self, c: &mut Copy<'_>, ps: &[Pat]) -> R<Vec<Pat>> {
        ps.iter().map(|p| self.pat(c, p)).collect()
    }

    fn pat_opt(&mut self, c: &mut Copy<'_>, p: &Option<Pat>) -> R<Option<Pat>> {
        p.as_ref().map(|p| self.pat(c, p)).transpose()
    }

    fn links(&mut self, c: &mut Copy<'_>, ls: &[Link]) -> R<Vec<Link>> {
        ls.iter()
            .map(|l| {
                Ok(match l {
                    Link::Test(e) => Link::Test(self.expr(c, e)?),
                    Link::Let { pat, value } => {
                        let value = self.expr(c, value)?;
                        Link::Let {
                            pat: self.pat(c, pat)?,
                            value,
                        }
                    }
                    Link::Named { local, test } => Link::Named {
                        local: self.bind(c, *local)?,
                        test: self.expr(c, test)?,
                    },
                })
            })
            .collect()
    }

    fn block(&mut self, c: &mut Copy<'_>, b: &Block) -> R<Block> {
        let mut stmts = Vec::with_capacity(b.stmts.len());
        for s in &b.stmts {
            stmts.push(match s {
                Stmt::Let {
                    pat,
                    init,
                    els,
                    name,
                } => {
                    let init = init.as_ref().map(|e| self.expr(c, e)).transpose()?;
                    let els = els.as_ref().map(|b| self.block(c, b)).transpose()?;
                    Stmt::Let {
                        name: self.bind_opt(c, name)?,
                        pat: self.pat(c, pat)?,
                        init,
                        els,
                    }
                }
                Stmt::Expr(e) => Stmt::Expr(self.expr(c, e)?),
                Stmt::Rewrite { from, to, proof } => Stmt::Rewrite {
                    from: self.boxed(c, from)?,
                    to: self.boxed(c, to)?,
                    proof: self.boxed_opt(c, proof)?,
                },
            });
        }
        Ok(Block {
            node: self.node(c, b.node),
            ty: self.ty(c, b.ty)?,
            stmts,
            tail: self.boxed_opt(c, &b.tail)?,
        })
    }

    fn block_opt(&mut self, c: &mut Copy<'_>, b: &Option<Block>) -> R<Option<Block>> {
        b.as_ref().map(|b| self.block(c, b)).transpose()
    }

    fn expr(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Expr> {
        use ExprKind as K;
        let kind = match &e.kind {
            K::Lit(l) => K::Lit(l.clone()),
            K::AnyMk { .. } => return self.refuse("a trait value in the template of a macro"),
            K::Local(l) => K::Local(self.local(c, *l)?),
            K::Static(p) => K::Static(self.path(c, *p)),
            K::FnItem(f) => K::FnItem(self.callee(c, f)?),
            K::Field { base, field } => K::Field {
                base: self.boxed(c, base)?,
                field: field.clone(),
            },
            K::Index { base, index, via } => K::Index {
                base: self.boxed(c, base)?,
                index: self.boxed(c, index)?,
                via: self.callee_opt(c, via)?,
            },
            K::Deref { base, via } => K::Deref {
                base: self.boxed(c, base)?,
                via: self.callee_opt(c, via)?,
            },
            K::Use { mode, place } => {
                // a read of a parameter of the template is the argument
                if let K::Local(l) = &place.kind
                    && let Some(argument) = c.arguments.get(&l.0)
                {
                    let argument = argument.clone();
                    let times = c.placed.entry(l.0).or_insert(0);
                    *times += 1;
                    let mut own = Copy::own();
                    own.rebind = *times > 1;
                    return self.expr(&mut own, &argument);
                }
                K::Use {
                    mode: *mode,
                    place: self.boxed(c, place)?,
                }
            }
            K::Borrow { mode, place } => K::Borrow {
                mode: *mode,
                place: self.boxed(c, place)?,
            },
            K::PlaceTuple { mode, places } => K::PlaceTuple {
                mode: *mode,
                places: self.exprs(c, places)?,
            },
            K::Tuple(es) => K::Tuple(self.exprs(c, es)?),
            K::Array(es) => K::Array(self.exprs(c, es)?),
            K::Repeat { value, len } => K::Repeat {
                value: self.boxed(c, value)?,
                len: *len,
            },
            K::Struct { fields, base } => K::Struct {
                fields: fields
                    .iter()
                    .map(|(n, v)| Ok((n.clone(), self.expr(c, v)?)))
                    .collect::<R<_>>()?,
                base: self.boxed_opt(c, base)?,
            },
            K::Variant { variant, fields } => K::Variant {
                variant: variant.clone(),
                fields: self.exprs(c, fields)?,
            },
            K::Closure(closure) => {
                if c.template.is_some() || c.rebind {
                    return self.refuse("a closure in code a macro places");
                }
                K::Closure(Box::new(Closure {
                    ty: closure.ty,
                    is_move: closure.is_move,
                    captures: closure.captures.clone(),
                    params: closure.params.clone(),
                    body: self.boxed(c, &closure.body)?,
                }))
            }
            K::Prim { op, args, proof } => K::Prim {
                op: *op,
                args: self.exprs(c, args)?,
                proof: self.boxed_opt(c, proof)?,
            },
            K::Call {
                callee,
                args,
                needs,
            } => {
                let callee = self.callee(c, callee)?;
                let args = self.exprs(c, args)?;
                let needs = self.entries(c, needs)?;
                let find = self.find;
                if let Some(m) = find(&self.t.paths[callee.item.0 as usize]).filter(|m| !m.helper) {
                    let node = self.node(c, e.node);
                    let ty = self.ty(c, e.ty)?;
                    let u = Use {
                        m,
                        callee,
                        args,
                        needs,
                        node,
                        role: e.role,
                    };
                    return self.place_use(u, ty);
                }
                K::Call {
                    callee,
                    args,
                    needs,
                }
            }
            K::CallPtr { f, args } => K::CallPtr {
                f: self.boxed(c, f)?,
                args: self.exprs(c, args)?,
            },
            K::Cast { value } => K::Cast {
                value: self.boxed(c, value)?,
            },
            K::Assign { place, value } => K::Assign {
                place: self.boxed(c, place)?,
                value: self.boxed(c, value)?,
            },
            K::Block(b) => K::Block(self.block(c, b)?),
            K::If {
                cond,
                then,
                els,
                name,
            } => {
                let name = self.bind_opt(c, name)?;
                K::If {
                    cond: self.boxed(c, cond)?,
                    then: self.block(c, then)?,
                    els: self.boxed_opt(c, els)?,
                    name,
                }
            }
            K::IfLet {
                links,
                then,
                els,
                name,
            } => {
                let name = self.bind_opt(c, name)?;
                K::IfLet {
                    links: self.links(c, links)?,
                    then: self.block(c, then)?,
                    els: self.boxed_opt(c, els)?,
                    name,
                }
            }
            K::Match { scrutinee, arms } => K::Match {
                scrutinee: self.boxed(c, scrutinee)?,
                arms: arms
                    .iter()
                    .map(|a| {
                        let name = self.bind_opt(c, &a.name)?;
                        let pat = self.pat(c, &a.pat)?;
                        Ok(Arm {
                            pat,
                            guard: a.guard.as_ref().map(|g| self.expr(c, g)).transpose()?,
                            body: self.expr(c, &a.body)?,
                            name,
                        })
                    })
                    .collect::<R<_>>()?,
            },
            K::Matches {
                scrutinee,
                pat,
                guard,
            } => K::Matches {
                scrutinee: self.boxed(c, scrutinee)?,
                pat: self.pat(c, pat)?,
                guard: self.boxed_opt(c, guard)?,
            },
            K::Named { local, cond } => K::Named {
                local: self.bind(c, *local)?,
                cond: self.boxed(c, cond)?,
            },
            K::Loop { label, body, gives } => K::Loop {
                label: label.clone(),
                gives: self.gives(c, gives)?,
                body: self.block(c, body)?,
            },
            K::While {
                label,
                cond,
                body,
                name,
                gives,
                els,
                else_entries,
            } => {
                let name = self.bind_opt(c, name)?;
                let gives = self.gives(c, gives)?;
                K::While {
                    label: label.clone(),
                    cond: self.boxed(c, cond)?,
                    body: self.block(c, body)?,
                    name,
                    gives,
                    els: self.block_opt(c, els)?,
                    else_entries: self.entries(c, else_entries)?,
                }
            }
            K::WhileLet {
                label,
                links,
                body,
                name,
                gives,
                els,
                else_entries,
            } => {
                let name = self.bind_opt(c, name)?;
                let gives = self.gives(c, gives)?;
                K::WhileLet {
                    label: label.clone(),
                    links: self.links(c, links)?,
                    body: self.block(c, body)?,
                    name,
                    gives,
                    els: self.block_opt(c, els)?,
                    else_entries: self.entries(c, else_entries)?,
                }
            }
            K::For {
                label,
                head,
                iter,
                item,
                next,
                step,
                gives,
                body,
                els,
                else_entries,
                within,
            } => {
                let head = self.boxed(c, head)?;
                let iter = self.bind_opt(c, iter)?;
                let item = self.bind(c, *item)?;
                let next = self.boxed(c, next)?;
                let step = match self.links(c, std::slice::from_ref(step.as_ref()))?.pop() {
                    Some(step) => Box::new(step),
                    None => return self.refuse("a loop with no step"),
                };
                let within = match within {
                    Some(w) => Some(Box::new(ForWithin {
                        within: self.callee(c, &w.within)?,
                        start: self.callee(c, &w.start)?,
                        step: self.callee(c, &w.step)?,
                        st: self.bind_opt(c, &w.st)?,
                        w: self.bind_opt(c, &w.w)?,
                    })),
                    None => None,
                };
                let gives = self.gives(c, gives)?;
                K::For {
                    label: label.clone(),
                    head,
                    iter,
                    item,
                    next,
                    step,
                    gives,
                    body: self.block(c, body)?,
                    els: self.block_opt(c, els)?,
                    else_entries: self.entries(c, else_entries)?,
                    within,
                }
            }
            K::Using {
                key,
                heads,
                pat,
                scope,
                body,
            } => {
                let heads = self.exprs(c, heads)?;
                K::Using {
                    key: self.pat_opt(c, key)?,
                    heads,
                    pat: self.pat_opt(c, pat)?,
                    scope: self.impl_ref(c, scope)?,
                    body: self.block(c, body)?,
                }
            }
            K::Break {
                label,
                value,
                entries,
            } => K::Break {
                label: label.clone(),
                value: self.boxed_opt(c, value)?,
                entries: self.entries(c, entries)?,
            },
            K::Continue { label } => K::Continue {
                label: label.clone(),
            },
            K::Return(value) => {
                if c.template.is_some() {
                    return self.refuse("`return` in the template of a macro");
                }
                K::Return(self.boxed_opt(c, value)?)
            }
            K::Try { value, protocol } => {
                if c.template.is_some() {
                    return self.refuse("`?` in the template of a macro");
                }
                K::Try {
                    value: self.boxed(c, value)?,
                    protocol: self.callee(c, protocol)?,
                }
            }
            K::Abort => K::Abort,
            K::Fill { part, bodies } => {
                let Some(filled) = c.fills.get(part).cloned() else {
                    return self.refuse("a filler the macro's code did not fill");
                };
                return self.fill(c, e, filled, bodies);
            }
            K::LogicOp { op, args } => K::LogicOp {
                op: *op,
                args: self.exprs(c, args)?,
            },
            K::Quant {
                quantifier,
                binders,
                body,
            } => K::Quant {
                quantifier: *quantifier,
                binders: binders.iter().map(|b| self.bind(c, *b)).collect::<R<_>>()?,
                body: self.boxed(c, body)?,
            },
            K::Prove(p) => K::Prove(self.boxed(c, p)?),
            K::Unfold { call } => K::Unfold {
                call: self.boxed(c, call)?,
            },
            K::IndexRange { base, start, end } => K::IndexRange {
                base: self.boxed(c, base)?,
                start: self.boxed_opt(c, start)?,
                end: self.boxed_opt(c, end)?,
            },
            K::Len { base } => K::Len {
                base: self.boxed(c, base)?,
            },
            K::Lambda { params, body } => K::Lambda {
                params: params
                    .iter()
                    .map(|(l, t)| Ok((self.bind(c, *l)?, self.ty(c, *t)?)))
                    .collect::<R<_>>()?,
                body: self.boxed(c, body)?,
            },
            K::Apply { fun, args } => K::Apply {
                fun: self.boxed(c, fun)?,
                args: self.exprs(c, args)?,
            },
            K::ApplyProof { proof, args } => K::ApplyProof {
                proof: self.boxed(c, proof)?,
                args: self.exprs(c, args)?,
            },
            K::PropApp { prop, args } => K::PropApp {
                prop: self.path(c, *prop),
                args: self.exprs(c, args)?,
            },
            K::Assume(p) => K::Assume(self.boxed(c, p)?),
            K::Model(v) => K::Model(self.boxed(c, v)?),
            K::Snap(v) => K::Snap(self.boxed(c, v)?),
            K::Final(l) => K::Final(self.local(c, *l)?),
            K::Take(v) => K::Take(self.boxed(c, v)?),
            K::Hole => K::Hole,
            K::Builtin { name, args } => K::Builtin {
                name: name.clone(),
                args: self.exprs(c, args)?,
            },
        };
        Ok(Expr {
            node: self.node(c, e.node),
            ty: self.ty(c, e.ty)?,
            role: e.role,
            kind,
        })
    }

    /// The code the use `u` stands for, all of it in the user's tables;
    /// `ty` is the type of the use.
    fn place_use(&mut self, u: Use<'f>, ty: TyId) -> R<Expr> {
        let (m, node) = (u.m, u.node);
        let outer = std::mem::replace(&mut self.at, node);
        if m.code.len() != u.args.len() {
            return self.refuse("a use with a different number of arguments");
        }
        let made = match &m.fixed {
            Some(made) => made.clone(),
            None => {
                let mut constants = Vec::new();
                for (arg, code) in u.args.iter().zip(&m.code) {
                    match &arg.kind {
                        _ if *code => {}
                        ExprKind::Lit(l) => constants.push(l.clone()),
                        _ => return self.refuse("a constant argument that is not a literal"),
                    }
                }
                match (self.run)(m, &constants) {
                    Ok(made) => made,
                    Err(why) => {
                        // the use stays a call, and the uses after it run
                        self.failed.push(NotPlaced { node, what: why });
                        self.at = outer;
                        return Ok(Expr {
                            node,
                            ty,
                            role: u.role,
                            kind: ExprKind::Call {
                                callee: u.callee,
                                args: u.args,
                                needs: u.needs,
                            },
                        });
                    }
                }
            }
        };
        let mut times = vec![0u32; u.args.len()];
        let code = self.made(&u, &made, &mut times)?;
        self.at = outer;
        Ok(code)
    }

    /// The code of what a macro yielded, at the use `u`. `times` counts
    /// how often each argument has been placed: a second copy of an
    /// argument binds locals of its own.
    fn made(&mut self, u: &Use<'f>, made: &Made, times: &mut [u32]) -> R<Expr> {
        match made {
            Made::Argument(i) => {
                let Some(argument) = u.args.get(*i as usize) else {
                    return self.refuse("a macro that yields an argument the use does not give");
                };
                times[*i as usize] += 1;
                let mut own = Copy::own();
                own.rebind = times[*i as usize] > 1;
                self.expr(&mut own, argument)
            }
            Made::Lit(_) => self.refuse("a macro that yields a value where code is expected"),
            Made::Body { .. } | Made::Seq(_) => {
                self.refuse("a macro that yields what a filler places where code is expected")
            }
            Made::TypeArgument(_) | Made::Type { .. } => {
                self.refuse("a macro that yields a type where code is expected")
            }
            Made::Template {
                template,
                parts,
                types,
            } => {
                // the template is the macro's own, or one of a function
                // that builds code which the macro's code called
                let find = self.find;
                let owner = if u.m.path == Macro::owner_of(template) {
                    Some(u.m)
                } else {
                    find(Macro::owner_of(template)).filter(|m| m.helper)
                };
                let Some((owner, t)) = owner.and_then(|owner| {
                    let t = owner
                        .templates
                        .iter()
                        .find(|t| t.path_of(t.path) == template.as_str())?;
                    Some((owner, t))
                }) else {
                    return self.refuse("a macro that yields a template it does not have");
                };
                self.parts += 1;
                let placed = self.parts(u, parts, times)?;
                self.parts -= 1;
                let types = types
                    .iter()
                    .map(|ty| self.placed_type(u, ty))
                    .collect::<R<Vec<_>>>()?;
                self.place(owner, t, u, placed, &types)
            }
        }
    }

    /// A type the macro's code recorded, in the user's tables: a type
    /// argument of the use, or a shape with the type each of its owner's
    /// type parameters has.
    fn placed_type(&mut self, u: &Use<'f>, made: &Made) -> R<TyId> {
        match made {
            Made::TypeArgument(i) => match u.callee.types.get(*i as usize) {
                Some(ty) => Ok(*ty),
                None => self.refuse("a macro that names a type argument the use does not give"),
            },
            Made::Type { shape, parts } => {
                let find = self.find;
                let owner = if u.m.path == Macro::owner_of(shape) {
                    Some(u.m)
                } else {
                    find(Macro::owner_of(shape))
                };
                let Some(decl) = owner.and_then(|o| {
                    o.shapes
                        .iter()
                        .find(|d| d.path_of(d.path) == shape.as_str())
                }) else {
                    return self.refuse("a macro that names a type it does not have");
                };
                let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &decl.kind else {
                    return self.refuse("a type that is not one");
                };
                if f.type_params.len() != parts.len() {
                    return self.refuse("a type given a different number of parts");
                }
                let mut given = Vec::with_capacity(parts.len());
                for part in parts {
                    given.push(self.placed_type(u, part)?);
                }
                let mut c = Copy {
                    template: Some(decl),
                    template_locals: &f.locals,
                    node: Some(u.node),
                    types: f
                        .type_params
                        .iter()
                        .zip(given)
                        .map(|(p, t)| (p.name.clone(), t))
                        .collect(),
                    ..Copy::own()
                };
                self.ty(&mut c, f.ret)
            }
            _ => self.refuse("a macro that names a type with code"),
        }
    }

    /// What each part of a template or filler body places, its code in
    /// the user's tables.
    fn parts(&mut self, u: &Use<'f>, parts: &[Made], times: &mut [u32]) -> R<Vec<Part>> {
        let mut placed = Vec::with_capacity(parts.len());
        for part in parts {
            placed.push(match part {
                Made::Lit(l) => Part::Lit(l.clone()),
                Made::Body { .. } | Made::Seq(_) => Part::Fill(self.filled(u, part, times)?),
                other => Part::Code(Box::new(self.made(u, other, times)?)),
            });
        }
        Ok(placed)
    }

    /// What the macro's code chose for a filler, with the parts of each
    /// body it chose.
    fn filled(&mut self, u: &Use<'f>, made: &Made, times: &mut [u32]) -> R<Filled> {
        match made {
            Made::Seq(items) => Ok(Filled::Seq(
                items
                    .iter()
                    .map(|m| self.filled(u, m, times))
                    .collect::<R<_>>()?,
            )),
            Made::Body { body, parts } => Ok(Filled::Body {
                path: body.clone(),
                parts: self.parts(u, parts, times)?,
            }),
            _ => self.refuse("a filler that places code that is not one of its bodies"),
        }
    }

    /// A filler of the template being copied, as the bodies chosen for it
    /// (`macro.template.fill`): a body is its code with what its parts
    /// place, and each copy of it binds locals of its own; a sequence is
    /// one statement for each.
    fn fill(&mut self, c: &mut Copy<'_>, e: &Expr, filled: Filled, bodies: &[FillBody]) -> R<Expr> {
        match filled {
            Filled::Seq(items) => {
                let mut stmts = Vec::with_capacity(items.len());
                for item in items {
                    stmts.push(Stmt::Expr(self.fill(c, e, item, bodies)?));
                }
                let node = self.node(c, e.node);
                let ty = self.ty(c, e.ty)?;
                Ok(Expr {
                    node,
                    ty,
                    role: e.role,
                    kind: ExprKind::Block(Block {
                        node,
                        ty,
                        stmts,
                        tail: None,
                    }),
                })
            }
            Filled::Body { path, parts } => {
                let Some(body) = bodies.iter().find(|b| b.path == path) else {
                    return self.refuse("a filler given a body it does not have");
                };
                if body.params.len() + body.fills as usize != parts.len() {
                    return self.refuse("a filler body given a different number of parts");
                }
                // the locals the body binds are its own in each copy; the
                // ones it names from around it are already mapped
                let locals = c.locals.clone();
                let outer = self.bind_parts(c, &body.params, parts)?;
                let code = self.expr(c, &body.code);
                c.locals = locals;
                c.fills = outer;
                code
            }
        }
    }

    /// Give each parameter its part and each filler after them its own,
    /// for the code to be copied next; returns the fillers' parts before.
    fn bind_parts(
        &mut self,
        c: &mut Copy<'_>,
        params: &[Param],
        parts: Vec<Part>,
    ) -> R<HashMap<u32, Filled>> {
        let mut fills = HashMap::new();
        for (i, part) in parts.into_iter().enumerate() {
            let code = match (params.get(i), part) {
                (None, Part::Fill(f)) => {
                    fills.insert(i as u32, f);
                    continue;
                }
                (Some(_), Part::Code(code)) => *code,
                // a value is placed as its literal, of the type the
                // template has there
                (Some(p), Part::Lit(l)) => Expr {
                    node: self.at,
                    ty: self.ty(c, p.ty)?,
                    role: Role::Runtime,
                    kind: ExprKind::Lit(l),
                },
                _ => return self.refuse("a part that does not fit where it is placed"),
            };
            let local = params[i].local.0;
            c.arguments.insert(local, code);
            c.placed.remove(&local);
        }
        Ok(std::mem::replace(&mut c.fills, fills))
    }

    /// The template `m` in place of a use of its macro, with what each of
    /// its splices places.
    fn place(
        &mut self,
        owner: &'f Macro,
        m: &'f TypedDecl,
        u: &Use<'f>,
        parts: Vec<Part>,
        recorded: &[TyId],
    ) -> R<Expr> {
        let node = u.node;
        let name = m.path_of(m.path).to_string();
        if self.open.contains(&name) {
            return self.refuse("a macro whose template uses the macro itself");
        }
        let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &m.kind else {
            return self.refuse("a template that is not code");
        };
        let Some(body) = &f.body else {
            return self.refuse("a template with no code");
        };
        let callee = &u.callee;
        // a template of a function that builds code has the types the
        // run recorded; the macro's own, the use's
        let (types, impls): (&[TyId], &[ImplRef]) = if owner.helper {
            (recorded, &[])
        } else {
            (&callee.types, &callee.impls)
        };
        if !f.generic.is_empty() || !callee.logical.is_empty() {
            return self.refuse("a macro with logical parameters");
        }
        if !f.needs.is_empty() || !f.gives.is_empty() || !u.needs.is_empty() {
            return self.refuse("a macro with `needs` or `gives`");
        }
        if owner.helper && f.type_params.iter().any(|p| !p.bounds.is_empty()) {
            return self.refuse(
                "a template of a function that builds code whose type parameters have bounds",
            );
        }
        let fills = owner.parts_of(&name).map_or(0, |(_, _, fills)| fills) as usize;
        if f.params.len() + fills != parts.len() || f.type_params.len() != types.len() {
            return self.refuse("a use with a different number of arguments");
        }
        let bounds: Vec<(String, TraitRef)> = f
            .type_params
            .iter()
            .flat_map(|p| p.bounds.iter().map(|b| (p.name.clone(), b.clone())))
            .collect();
        if !f.wheres.is_empty() || bounds.len() != impls.len() {
            return self.refuse("a macro with a `where` clause");
        }
        let mut c = Copy {
            template: Some(m),
            template_locals: &f.locals,
            node: Some(node),
            types: f
                .type_params
                .iter()
                .zip(types)
                .map(|(p, t)| (p.name.clone(), *t))
                .collect(),
            impls: bounds
                .into_iter()
                .zip(impls.iter().cloned())
                .map(|((p, b), met)| (p, b, met))
                .collect(),
            ..Copy::own()
        };
        self.bind_parts(&mut c, &f.params, parts)?;
        if self.open.is_empty() && self.parts == 0 {
            // the code of a use inside a template has the node of the
            // outermost use, so that one is the use a report names
            self.uses.push(Placed {
                node,
                file: m.file,
                template: body.tail.as_ref().map_or(m.node, |code| code.node),
            });
        }
        self.open.push(name);
        let block = self.block(&mut c, body)?;
        self.open.pop();
        self.placed += 1;
        // a body that is its template alone is that template's code
        if block.stmts.is_empty()
            && let Some(code) = block.tail
        {
            return Ok(*code);
        }
        Ok(Expr {
            node,
            ty: self.ty(&mut c, f.ret)?,
            role: u.role,
            kind: ExprKind::Block(block),
        })
    }
}

/// A use being placed, in the user's tables.
struct Use<'f> {
    m: &'f Macro,
    callee: Callee,
    args: Vec<Expr>,
    needs: Vec<Entry>,
    node: NodeId,
    role: Role,
}

/// What a splice of a template places.
#[derive(Clone)]
enum Part {
    Code(Box<Expr>),
    Lit(Lit),
    Fill(Filled),
}

/// What the macro's code chose for a filler: a body with the parts it
/// places, or several one after another.
#[derive(Clone)]
enum Filled {
    Seq(Vec<Filled>),
    Body { path: String, parts: Vec<Part> },
}
