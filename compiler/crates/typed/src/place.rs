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
            types: HashMap::new(),
            impls: Vec::new(),
            node: None,
        }
    }
}

struct Placer<'f> {
    t: Tables,
    find: &'f dyn Fn(&str) -> Option<&'f TypedDecl>,
    /// the uses being placed, outermost first: a macro whose template uses
    /// itself has no end
    open: Vec<String>,
    placed: usize,
    remaining: usize,
    loops: usize,
    /// the use being placed, for a report
    at: NodeId,
}

/// Replace every use of a macro in `decl` by the macro's template.
/// `find` gives the typed declaration of a macro by its path, and `None`
/// for every other path. Returns how many uses were placed. The caller
/// supplies a work budget in expression visits. On refusal, including
/// budget exhaustion, the input declaration is unchanged.
pub fn place_macros<'f>(
    decl: &mut TypedDecl,
    budget: usize,
    find: &'f dyn Fn(&str) -> Option<&'f TypedDecl>,
) -> R<usize> {
    if !decl.paths.iter().any(|p| find(p).is_some()) {
        return Ok(0);
    }
    let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &mut decl.kind else {
        return Err(NotPlaced {
            node: decl.node,
            what: "a macro used outside the body of a function".into(),
        });
    };
    let Some(body) = f.body.as_ref() else {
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
        open: Vec::new(),
        placed: 0,
        remaining: budget,
        loops: 0,
        at: decl.node,
    };
    // Every table only grows at the end. Roll back those additions on
    // error so a refused use cannot leave a half-placed body or binder.
    let sizes = (
        p.t.paths.len(),
        p.t.tys.len(),
        p.t.terms.len(),
        p.t.locals.len(),
    );
    let body = p.block(&mut Copy::own(), body);
    if body.is_err() {
        p.t.paths.truncate(sizes.0);
        p.t.tys.truncate(sizes.1);
        p.t.terms.truncate(sizes.2);
        p.t.locals.truncate(sizes.3);
    }
    decl.paths = p.t.paths;
    decl.tys = p.t.tys;
    decl.terms = p.t.terms;
    f.locals = p.t.locals;
    f.body = Some(body?);
    Ok(p.placed)
}

impl<'f> Placer<'f> {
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
            Ty::FnPtr {
                modes,
                params,
                ret,
                needs,
                gives,
            } => Ty::FnPtr {
                modes: modes.clone(),
                params: self.tys(c, params)?,
                ret: self.ty(c, *ret)?,
                needs: needs
                    .iter()
                    .map(|(m, t)| Ok((*m, self.ty(c, *t)?)))
                    .collect::<R<_>>()?,
                gives: self.tys(c, gives)?,
            },
            Ty::Arrow { param, ret } => Ty::Arrow {
                param: self.ty(c, *param)?,
                ret: self.ty(c, *ret)?,
            },
            Ty::Dependent { names, parts } => Ty::Dependent {
                names: names
                    .iter()
                    .map(|l| self.bind_opt(c, l))
                    .collect::<R<_>>()?,
                parts: self.tys(c, parts)?,
            },
            Ty::Infer | Ty::Const(_) => m.ty(id).clone(),
            Ty::Closure(_) => return self.refuse("a closure in the template of a macro"),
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
                impls,
                indices,
            } => ImplRef::Impl {
                indices: self.terms(c, indices)?,
                path: self.path(c, *path),
                args: self.tys(c, args)?,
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
            ImplRef::Builtin {
                r#trait,
                elems,
                impls,
            } => ImplRef::Builtin {
                r#trait: self.path(c, *r#trait),
                elems: self.tys(c, elems)?,
                impls: self.impl_refs(c, impls)?,
            },
        })
    }

    fn impl_refs(&mut self, c: &mut Copy<'_>, rs: &[ImplRef]) -> R<Vec<ImplRef>> {
        rs.iter().map(|r| self.impl_ref(c, r)).collect()
    }

    fn outputs(&mut self, c: &mut Copy<'_>, outputs: &[(usize, Give)]) -> R<Vec<(usize, Give)>> {
        outputs
            .iter()
            .map(|(i, g)| {
                Ok((
                    *i,
                    Give {
                        local: self.bind(c, g.local)?,
                        ty: self.ty(c, g.ty)?,
                        at_release: g.at_release,
                    },
                ))
            })
            .collect()
    }

    fn proof(&mut self, c: &mut Copy<'_>, proof: &Option<PrimProof>) -> R<Option<PrimProof>> {
        proof
            .as_ref()
            .map(|p| {
                Ok(match p {
                    PrimProof::Term(t) => PrimProof::Term(self.boxed(c, t)?),
                    PrimProof::By(n) => PrimProof::By(self.node(c, *n)),
                })
            })
            .transpose()
    }

    fn callee(&mut self, c: &mut Copy<'_>, f: &Callee) -> R<Callee> {
        Ok(Callee {
            item: self.path(c, f.item),
            outputs: self.outputs(c, &f.outputs)?,
            agree: f
                .agree
                .iter()
                .map(|a| {
                    Ok(Agreement {
                        param: a.param,
                        logical: a.logical,
                        term: self.expr(c, &a.term)?,
                    })
                })
                .collect::<R<_>>()?,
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
                    Entry::Passed(e) => Entry::Passed(self.boxed(c, e)?),
                    Entry::Perm {
                        ty,
                        mode,
                        explicit,
                        projection,
                    } => Entry::Perm {
                        explicit: explicit.map(|l| self.local(c, l)).transpose()?,
                        projection: projection
                            .as_ref()
                            .map(|ps| {
                                ps.iter()
                                    .map(|(t, i)| Ok((self.ty(c, *t)?, *i)))
                                    .collect::<R<_>>()
                            })
                            .transpose()?,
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
            PatKind::Proof {
                prop,
                arm,
                witnesses,
                names,
            } => PatKind::Proof {
                prop: self.path(c, *prop),
                arm: arm.clone(),
                witnesses: self.pats(c, witnesses)?,
                names: names
                    .iter()
                    .map(|l| self.bind_opt(c, l))
                    .collect::<R<_>>()?,
            },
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
        ls.iter().map(|l| self.link(c, l)).collect()
    }

    fn link(&mut self, c: &mut Copy<'_>, l: &Link) -> R<Link> {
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

    fn heads(&mut self, c: &mut Copy<'_>, heads: &[UsingHead]) -> R<Vec<UsingHead>> {
        heads
            .iter()
            .map(|h| {
                Ok(UsingHead {
                    place: self.expr(c, &h.place)?,
                    scope: self.impl_ref(c, &h.scope)?,
                    exclusive: h.exclusive,
                    key: self.bind(c, h.key)?,
                    pin: self.bind(c, h.pin)?,
                    inside: self.ty(c, h.inside)?,
                    held: self.ty(c, h.held)?,
                    parts: self.heads(c, &h.parts)?,
                })
            })
            .collect()
    }

    fn expr(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Expr> {
        use ExprKind as K;
        if self.remaining == 0 {
            return self.refuse("placement work budget exhausted");
        }
        self.remaining -= 1;
        // A caller's exit must pass through a loop introduced by the
        // macro. Refuse that case until we can assign fresh target labels.
        if c.template.is_none()
            && self.loops > 0
            && matches!(e.kind, K::Break { .. } | K::Continue { .. })
        {
            return self.refuse("a caller exit under a template loop");
        }
        let inner = c.template.is_some()
            && matches!(
                e.kind,
                K::Loop { .. } | K::While { .. } | K::WhileLet { .. } | K::For { .. }
            );
        self.loops += usize::from(inner);
        let out = self.copy_expr(c, e);
        self.loops -= usize::from(inner);
        out
    }

    fn copy_expr(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Expr> {
        use ExprKind as K;
        let kind = match &e.kind {
            K::Lit(l) => K::Lit(l.clone()),
            K::Local(l) => K::Local(self.local(c, *l)?),
            K::Static(p) => K::Static(self.path(c, *p)),
            K::FnItem(f) => K::FnItem(self.callee(c, f)?),
            K::Field { base, field } => K::Field {
                base: self.boxed(c, base)?,
                field: field.clone(),
            },
            K::IndexRange {
                base,
                start,
                end,
                proof,
            } => K::IndexRange {
                base: self.boxed(c, base)?,
                start: self.boxed_opt(c, start)?,
                end: self.boxed_opt(c, end)?,
                proof: self.proof(c, proof)?,
            },
            K::SequenceWrite {
                base,
                start,
                end,
                value,
            } => K::SequenceWrite {
                base: self.boxed(c, base)?,
                start: self.boxed(c, start)?,
                end: self.boxed_opt(c, end)?,
                value: self.boxed(c, value)?,
            },
            K::Len { base } => K::Len {
                base: self.boxed(c, base)?,
            },
            K::FreshField { mode, value, path } => K::FreshField {
                mode: *mode,
                value: self.boxed(c, value)?,
                path: path.clone(),
            },
            K::ConstParam(name) => K::ConstParam(name.clone()),
            K::Index {
                base,
                index,
                via,
                proof,
            } => K::Index {
                proof: self.proof(c, proof)?,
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
                    let times = c.placed.entry(l.0).or_insert(0);
                    *times += 1;
                    let mut own = Copy::own();
                    own.rebind = *times > 1;
                    return self.expr(&mut own, argument);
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
                len: len.clone(),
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
                proof: self.proof(c, proof)?,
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
                if let Some(m) = find(&self.t.paths[callee.item.0 as usize]) {
                    let node = self.node(c, e.node);
                    let ty = self.ty(c, e.ty)?;
                    return self.place(m, callee, args, needs, node, ty, e.role);
                }
                K::Call {
                    callee,
                    args,
                    needs,
                }
            }
            K::CallPtr {
                f,
                args,
                needs,
                outputs,
            } => K::CallPtr {
                needs: self.entries(c, needs)?,
                outputs: self.outputs(c, outputs)?,
                f: self.boxed(c, f)?,
                args: self.exprs(c, args)?,
            },
            K::Transport { value, proofs } => K::Transport {
                value: self.boxed(c, value)?,
                proofs: self.exprs(c, proofs)?,
            },
            K::CompoundAssign {
                place,
                op,
                rhs,
                proof,
            } => K::CompoundAssign {
                place: self.boxed(c, place)?,
                op: *op,
                rhs: self.boxed(c, rhs)?,
                proof: self.proof(c, proof)?,
            },
            K::Cast { value, proof } => K::Cast {
                proof: self.proof(c, proof)?,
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
            } => K::For {
                label: label.clone(),
                head: self.boxed(c, head)?,
                iter: self.bind_opt(c, iter)?,
                item: self.bind(c, *item)?,
                next: self.boxed(c, next)?,
                step: Box::new(self.link(c, step)?),
                gives: self.gives(c, gives)?,
                body: self.block(c, body)?,
                els: self.block_opt(c, els)?,
                else_entries: self.entries(c, else_entries)?,
                within: within
                    .as_ref()
                    .map(|w| {
                        Ok(Box::new(ForWithin {
                            within: self.callee(c, &w.within)?,
                            start: self.callee(c, &w.start)?,
                            step: self.callee(c, &w.step)?,
                            st: self.bind_opt(c, &w.st)?,
                            w: self.bind_opt(c, &w.w)?,
                        }))
                    })
                    .transpose()?,
            },
            K::Using { heads, pat, body } => K::Using {
                heads: self.heads(c, heads)?,
                pat: self.pat_opt(c, pat)?,
                body: self.block(c, body)?,
            },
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
            K::TryBlock { label, body } => K::TryBlock {
                label: label.clone(),
                body: self.block(c, body)?,
            },
            K::Continued(l) => K::Continued(self.local(c, *l)?),
            K::Giving { value, entries } => K::Giving {
                value: self.boxed(c, value)?,
                entries: self.entries(c, entries)?,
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
            K::PropApp { prop, types, args } => K::PropApp {
                prop: self.path(c, *prop),
                types: self.tys(c, types)?,
                args: self.exprs(c, args)?,
            },
            K::PropBuild {
                prop,
                arm,
                witnesses,
                proofs,
            } => K::PropBuild {
                prop: self.path(c, *prop),
                arm: arm.clone(),
                witnesses: self.exprs(c, witnesses)?,
                proofs: self.exprs(c, proofs)?,
            },
            K::Decide(e) => K::Decide(self.boxed(c, e)?),
            K::Decided { call, by } => K::Decided {
                call: self.boxed(c, call)?,
                by: self.callee(c, by)?,
            },
            K::Same { callee, args } => K::Same {
                callee: self.callee(c, callee)?,
                args: self.exprs(c, args)?,
            },
            K::Classical(e) => K::Classical(self.boxed(c, e)?),
            K::ToInt(e) => K::ToInt(self.boxed(c, e)?),
            K::ByProof(e) => K::ByProof(self.boxed(c, e)?),
            K::Component { depth, index } => K::Component {
                depth: *depth,
                index: *index,
            },
            K::Names(ns) => K::Names(
                ns.iter()
                    .map(|n| StrategyName {
                        path: self.path(c, n.path),
                        lemma: n.lemma,
                    })
                    .collect(),
            ),
            K::Abort => K::Abort,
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
            K::ApplyProof { proof, args } => K::ApplyProof {
                proof: self.boxed(c, proof)?,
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

    /// The template of the macro `m` in place of a use of it: `callee`,
    /// `args` and `needs` are the use's, in the user's tables.
    #[allow(clippy::too_many_arguments)]
    fn place(
        &mut self,
        m: &'f TypedDecl,
        callee: Callee,
        args: Vec<Expr>,
        needs: Vec<Entry>,
        node: NodeId,
        ty: TyId,
        role: Role,
    ) -> R<Expr> {
        let outer = std::mem::replace(&mut self.at, node);
        let name = m.path_of(m.path).to_string();
        if self.open.contains(&name) {
            return self.refuse("a macro whose template uses the macro itself");
        }
        if self.open.len() >= 64 {
            return self.refuse("placement nesting budget exhausted");
        }
        let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &m.kind else {
            return self.refuse("a macro that is not one template");
        };
        let Some(body) = &f.body else {
            return self.refuse("a macro with no body");
        };
        if !m.strategies.is_empty()
            || !m.opened_bodies.is_empty()
            || !m.langs.is_empty()
            || !m.type_impls.is_empty()
            || !f.passed_on.is_empty()
        {
            return self.refuse("a template with additional evidence or body dependencies");
        }
        if !callee.outputs.is_empty()
            || !callee.agree.is_empty()
            || f.type_params.iter().any(|p| p.r#const)
        {
            return self
                .refuse("a macro call with outputs, inferred equalities or const arguments");
        }
        if !f.generic.is_empty() || !callee.logical.is_empty() {
            return self.refuse("a macro with logical parameters");
        }
        if !f.needs.is_empty() || !f.gives.is_empty() || !needs.is_empty() {
            return self.refuse("a macro with `needs` or `gives`");
        }
        if f.params.len() != args.len() || f.type_params.len() != callee.types.len() {
            return self.refuse("a use with a different number of arguments");
        }
        let bounds: Vec<(String, TraitRef)> = f
            .type_params
            .iter()
            .flat_map(|p| p.bounds.iter().map(|b| (p.name.clone(), b.clone())))
            .collect();
        if !f.wheres.is_empty() || bounds.len() != callee.impls.len() {
            return self.refuse("a macro with a `where` clause");
        }
        let mut c = Copy {
            template: Some(m),
            template_locals: &f.locals,
            node: Some(node),
            types: f
                .type_params
                .iter()
                .zip(&callee.types)
                .map(|(p, t)| (p.name.clone(), *t))
                .collect(),
            impls: bounds
                .into_iter()
                .zip(callee.impls)
                .map(|((p, b), met)| (p, b, met))
                .collect(),
            arguments: f
                .params
                .iter()
                .zip(args)
                .map(|(p, a)| (p.local.0, a))
                .collect(),
            ..Copy::own()
        };
        self.open.push(name);
        let block = self.block(&mut c, body)?;
        self.open.pop();
        self.placed += 1;
        self.at = outer;
        // a body that is its template alone is that template's code
        if block.stmts.is_empty()
            && let Some(code) = block.tail
        {
            return Ok(*code);
        }
        Ok(Expr {
            node,
            ty,
            role,
            kind: ExprKind::Block(block),
        })
    }
}

#[cfg(test)]
mod tests;
