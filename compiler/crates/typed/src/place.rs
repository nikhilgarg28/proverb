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

mod arms;
pub use arms::ArmHole;
mod compose;
mod sequence;
pub use sequence::{Piece, Sequence, SequenceError};
mod variables;
use compose::Argument;
pub use compose::{
    Application, FieldInput, ProjectionInput, Scalar, SubjectInput, compose_expression,
    compose_method, compose_method_with_subject,
};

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
    paths: Vec<Name>,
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
                self.paths.push(path.into());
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

/// A lexical address in the output, independent of source files and node
/// numbers. Siblings can share an address because their scopes are disjoint.
/// Encode it as a reserved label only at the typed tree boundary.
#[derive(Clone, Copy)]
enum Target {
    Loop(usize),
    Try(usize),
}

impl Target {
    fn label(self) -> String {
        match self {
            Self::Loop(depth) => format!("$macro_loop_{depth}"),
            Self::Try(depth) => format!("$macro_try_{depth}"),
        }
    }
}

/// How one piece of code is copied.
struct Copy<'m> {
    /// The macro the code is the template of. `None` for code that is the
    /// user's already. Repeated splices still remap types and terms.
    template: Option<&'m TypedDecl>,
    template_locals: &'m [LocalDecl],
    arm_holes: &'m [ArmHole],
    /// The consuming arm supplies the result of a match with no written arms.
    arm_result: Option<(NodeId, TyId)>,
    tys: HashMap<u32, TyId>,
    terms: HashMap<u32, TermId>,
    paths: HashMap<u32, PathId>,
    locals: HashMap<u32, LocalId>,
    /// Whether the locals the code binds get fresh ones: a second copy of
    /// an argument must not bind the locals of the first.
    rebind: bool,
    /// the template's parameters, each with the argument's code
    arguments: HashMap<u32, Argument<'m>>,
    /// The enclosing source binders in this piece and their depths in the
    /// output. A splice and its surrounding template have separate scopes.
    labels: Vec<(Option<String>, Target)>,
    /// how many times each argument has been placed
    placed: HashMap<u32, u32>,
    /// the macro's type parameters, each with the use's type argument
    types: HashMap<String, TyId>,
    // Captured parameter name, checked subject type and selected field.
    fields: Vec<(String, TyId, String)>,
    projected: Vec<(TyId, TraitRef, ImplRef)>,
    /// what meets each bound of the macro at the use: the parameter's
    /// name, the bound in the template's tables, the implementation
    impls: Vec<(String, TraitRef, ImplRef)>,
    /// the node every copied node maps back to: the use
    node: Option<NodeId>,
}

impl Copy<'_> {
    fn read_mode(&self, mode: UseMode) -> UseMode {
        if mode == UseMode::Move && !self.types.is_empty() {
            UseMode::Placed
        } else {
            mode
        }
    }

    fn own() -> Copy<'static> {
        Copy {
            template: None,
            template_locals: &[],
            arm_holes: &[],
            arm_result: None,
            tys: HashMap::new(),
            terms: HashMap::new(),
            paths: HashMap::new(),
            locals: HashMap::new(),
            rebind: false,
            arguments: HashMap::new(),
            labels: Vec::new(),
            placed: HashMap::new(),
            types: HashMap::new(),
            fields: vec![],
            projected: vec![],
            impls: Vec::new(),
            node: None,
        }
    }
}

/// Fixed templates and code-only computations can borrow their result.
/// A cache keyed by arguments can release its lock before placement by
/// returning a shared result.
pub enum Template<'a> {
    Fixed(&'a TypedDecl),
    Shared(std::sync::Arc<TypedDecl>),
}

impl Template<'_> {
    fn tree(&self) -> &TypedDecl {
        match self {
            Self::Fixed(t) => t,
            Self::Shared(t) => t,
        }
    }
}

/// An expansion failure is reusable across callers. The checked guest
/// can identify an argument but never knows this occurrence's source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpansionFailure {
    pub argument: Option<u32>,
    pub reason: String,
}

impl From<String> for ExpansionFailure {
    fn from(reason: String) -> Self {
        Self {
            argument: None,
            reason,
        }
    }
}

impl From<&str> for ExpansionFailure {
    fn from(reason: &str) -> Self {
        reason.to_owned().into()
    }
}

type Lookup<'f> =
    dyn Fn(&str, &[Expr], Option<NodeId>) -> Result<Option<Template<'f>>, ExpansionFailure> + 'f;

/// Declaration-only restrictions are shared by preparation and placement.
/// No instantiation can supply a missing template dependency.
pub fn template_signature(m: &TypedDecl) -> Result<&FnDecl, &'static str> {
    let (DeclKind::Fn(f) | DeclKind::LogicFn(f)) = &m.kind else {
        return Err("a macro that is not one template");
    };
    let Some(_) = &f.body else {
        return Err("a macro with no body");
    };
    if !m.strategies.is_empty()
        || !m.opened_bodies.is_empty()
        || !m.langs.is_empty()
        || !m.type_impls.is_empty()
        || !f.passed_on.is_empty()
    {
        return Err("a template with additional evidence or body dependencies");
    }
    if f.type_params.iter().any(|p| p.r#const) {
        return Err("a fixed expression macro cannot have a const parameter");
    }
    if !f.generic.is_empty() {
        return Err("a macro with logical parameters");
    }
    if !f.wheres.is_empty() {
        return Err("a macro with a `where` clause");
    }
    if !f.needs.is_empty() || !f.gives.is_empty() {
        return Err("a macro with `needs` or `gives`");
    }
    if m.tys.iter().any(|ty| matches!(ty, Ty::Closure(_))) {
        return Err("a closure in a fixed expression template");
    }
    Ok(f)
}

struct Placer<'f> {
    record_subject: bool,
    // Count copied evidence, including copies hidden in a non-tail
    // expression. Only generated proof arms need the final exit check.
    copied_givings: usize,
    has_proof_arm: bool,
    has_arm_gap: bool,
    // Interface member, selected dictionary, and visible structural body.
    openable: Vec<(PathId, PathId, PathId)>,
    opened: Vec<PathId>,
    t: Tables,
    find: &'f Lookup<'f>,
    /// the uses being placed, outermost first: a macro whose template uses
    /// itself has no end
    open: Vec<String>,
    /// Only allocated while assembling a template with `Var` bindings.
    bindings: Option<Box<variables::Bindings>>,
    placed: usize,
    /// None when composing a single evaluated result. Composition
    /// charges the whole result, including repeated fragments.
    use_limit: Option<usize>,
    remaining: usize,
    target_depth: usize,
    /// the use being placed, for a report
    at: NodeId,
}

/// Replace every use of a macro in `decl` by the macro's template.
/// `find` gives the typed declaration of a macro by its path, and `None`
/// for every other path. Returns how many uses were placed. The caller
/// supplies a per-use work budget in expression visits. On refusal, including
/// budget exhaustion, the input declaration is unchanged.
pub fn place_macros<'f>(
    decl: &mut TypedDecl,
    budget: usize,
    find: &'f dyn Fn(&str) -> Option<&'f TypedDecl>,
) -> R<usize> {
    try_place_macros(decl, budget, &|p| find(p).is_some(), &|p, _, _| {
        Ok(find(p).map(Template::Fixed))
    })
}

/// Test path membership without evaluating any macro. Request the template
/// only at a call, so failed evaluations point to the responsible use.
/// A nested call inherits the source location of the outer use.
pub fn try_place_macros<'f>(
    decl: &mut TypedDecl,
    budget: usize,
    contains: &dyn Fn(&str) -> bool,
    find: &'f Lookup<'f>,
) -> R<usize> {
    if !decl.paths.iter().any(|p| contains(p)) {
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
        record_subject: false,
        copied_givings: 0,
        has_proof_arm: false,
        has_arm_gap: false,
        openable: vec![],
        opened: vec![],
        t: Tables {
            paths: std::mem::take(&mut decl.paths),
            tys: std::mem::take(&mut decl.tys),
            terms: std::mem::take(&mut decl.terms),
            locals: std::mem::take(&mut f.locals),
        },
        find,
        open: Vec::new(),
        bindings: None,
        placed: 0,
        use_limit: Some(budget),
        remaining: 0,
        target_depth: 0,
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
        if c.template.is_none() && !c.rebind {
            return Ok(id);
        }
        if let Some(&to) = c.tys.get(&id.0) {
            return Ok(to);
        }
        // Templates read a separate table. Repeated arguments read the
        // destination itself, which can grow during the same traversal.
        let owned;
        let source = if let Some(m) = c.template {
            m.ty(id)
        } else {
            owned = self.t.tys[id.0 as usize].clone();
            &owned
        };
        let ty = match source {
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
            | Ty::Prop => source.clone(),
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
            Ty::Static(elem) => Ty::Static(self.ty(c, *elem)?),
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: self.tys(c, params)?,
                ret: self.ty(c, *ret)?,
            },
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
                result,
            } => Ty::FnPtr {
                result: self.bind_opt(c, result)?,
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
            Ty::Any { binders, body } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|b| {
                        Ok(AnyBinder {
                            bounds: b
                                .bounds
                                .iter()
                                .map(|r| self.trait_ref(c, r))
                                .collect::<R<_>>()?,
                            ..b.clone()
                        })
                    })
                    .collect::<R<_>>()?,
                body: self.ty(c, *body)?,
            },
            Ty::Bound { .. } | Ty::Infer | Ty::Const(_) => source.clone(),
            Ty::Closure(_) => return self.refuse("a closure in the template of a macro"),
            Ty::Proof(term) => Ty::Proof(self.term(c, *term)?),
        };
        let to = if c.template.is_none() && *source == ty {
            id
        } else {
            self.t.ty(ty)
        };
        c.tys.insert(id.0, to);
        Ok(to)
    }

    fn tys(&mut self, c: &mut Copy<'_>, ids: &[TyId]) -> R<Vec<TyId>> {
        ids.iter().map(|t| self.ty(c, *t)).collect()
    }

    fn term(&mut self, c: &mut Copy<'_>, id: TermId) -> R<TermId> {
        if c.template.is_none() && !c.rebind {
            return Ok(id);
        }
        if let Some(&to) = c.terms.get(&id.0) {
            return Ok(to);
        }
        let term = if let Some(m) = c.template {
            self.expr(c, m.term(id))?
        } else {
            let source = self.t.terms[id.0 as usize].clone();
            let term = self.expr(c, &source)?;
            if term == source {
                c.terms.insert(id.0, id);
                return Ok(id);
            }
            term
        };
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
            opaque_linear: decl.opaque_linear,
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
            let ty = decl.ty;
            let to = self.t.local(decl);
            c.locals.insert(id.0, to);
            let ty = self.ty(c, ty)?;
            self.t.locals[to.0 as usize].ty = ty;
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
                let placed = self.trait_ref(c, bound)?;
                if let Some((_, _, evidence)) =
                    c.projected.iter().find(|(t, b, _)| t == ty && *b == placed)
                {
                    return Ok(evidence.clone());
                }
                ImplRef::Bound(placed, self.ty(c, *ty)?)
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
                    Entry::Perm { ty, mode, explicit } => Entry::Perm {
                        explicit: explicit.map(|l| self.local(c, l)).transpose()?,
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
            // A whole model pattern on the abstract subject assumes a
            // single constructor. A Decl template can also be selected
            // on an enum, even if its author intended a record branch.
            PatKind::Struct { rest: true, fields }
                if fields.is_empty()
                    && !self.record_subject
                    && c.template.is_some_and(|t| match t.ty(p.ty) {
                        Ty::Param(_) => true,
                        Ty::Snap(arg) => matches!(t.ty(*arg), Ty::Param(_)),
                        Ty::Assoc { args, .. } => {
                            matches!(args.as_slice(), [arg] if matches!(t.ty(*arg), Ty::Param(_)))
                        }
                        _ => false,
                    }) =>
            {
                return self.refuse("a whole structural model pattern requires a struct subject");
            }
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
            PatKind::Any { params, sub } => PatKind::Any {
                params: params.clone(),
                sub: Box::new(self.pat(c, sub)?),
            },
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
        let mark = self.bindings.as_ref().map_or(0, |v| v.mark());
        let mut stmts = Vec::with_capacity(b.stmts.len());
        self.statements(c, &b.stmts, &mut stmts)?;
        let block = Block {
            node: self.node(c, b.node),
            ty: self.ty(c, b.ty)?,
            stmts,
            tail: self.boxed_opt(c, &b.tail)?,
        };
        if let Some(bindings) = self.bindings.as_mut() {
            bindings.restore(mark);
        }
        Ok(block)
    }

    fn statements(&mut self, c: &mut Copy<'_>, source: &[Stmt], stmts: &mut Vec<Stmt>) -> R<()> {
        for s in source {
            if let Stmt::Expr(e) = s
                && self.statement_splice(c, e, stmts)?
            {
                continue;
            }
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
                        pat: self.let_pattern(c, pat)?,
                        init,
                        els,
                    }
                }
                Stmt::Expr(e) => Stmt::Expr(self.expr(c, e)?),
            });
        }
        Ok(())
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
                    period: h.period,
                    key: self.bind(c, h.key)?,
                    pin: self.bind(c, h.pin)?,
                    inside: self.ty(c, h.inside)?,
                    held: self.ty(c, h.held)?,
                    parts: self.heads(c, &h.parts)?,
                })
            })
            .collect()
    }

    fn target_body(
        &mut self,
        c: &mut Copy<'_>,
        source: Option<&str>,
        target: Target,
        body: &Block,
    ) -> R<Block> {
        c.labels.push((source.map(str::to_owned), target));
        self.target_depth += 1;
        let out = self.block(c, body);
        self.target_depth -= 1;
        c.labels.pop();
        out
    }

    fn loop_body(&mut self, c: &mut Copy<'_>, label: &Option<String>, body: &Block) -> R<Block> {
        self.target_body(c, label.as_deref(), Target::Loop(self.target_depth), body)
    }

    fn exit_label(&self, c: &Copy<'_>, label: &Option<String>) -> R<Option<String>> {
        if let Some((_, target)) = c.labels.iter().rev().find(|(old, target)| {
            if label.is_none() {
                matches!(target, Target::Loop(_))
            } else {
                old == label
            }
        }) {
            return Ok(Some(target.label()));
        }
        // Before placement a caller's exits have been resolved while
        // copying the arguments. Keep these targets across the splice,
        // including the synthetic targets of an enclosing try block.
        if label.is_none() && self.target_depth > 0 {
            return self.refuse("a caller exit under a template loop");
        }
        Ok(label.clone())
    }

    fn expr(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Expr> {
        // Walking the pre-existing caller finds invocations. Once inside
        // a placement, charge each visit, including each copy of a splice.
        if self.use_limit.is_none() || !self.open.is_empty() {
            if self.remaining == 0 {
                return self.refuse("placement work budget exhausted");
            }
            self.remaining -= 1;
        }
        if matches!(e.kind, ExprKind::Lambda { .. } | ExprKind::Quant { .. }) {
            let mark = self.bindings.as_ref().map_or(0, |v| v.mark());
            let result = self.copy_expr(c, e);
            if let Some(bindings) = self.bindings.as_mut() {
                bindings.restore(mark);
            }
            return result;
        }
        self.copy_expr(c, e)
    }

    fn expression_type(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<TyId> {
        if let Some((node, ty)) = c.arm_result
            && node == e.node
        {
            return Ok(ty);
        }
        self.ty(c, e.ty)
    }

    fn copy_expr(&mut self, c: &mut Copy<'_>, e: &Expr) -> R<Expr> {
        use ExprKind as K;
        let kind = match &e.kind {
            K::Lit(l) => K::Lit(l.clone()),
            K::Constant(e) => K::Constant(self.boxed(c, e)?),
            K::Handle(e) => K::Handle(self.boxed(c, e)?),
            K::AnyMk {
                witnesses,
                impls,
                value,
            } => K::AnyMk {
                witnesses: self.tys(c, witnesses)?,
                impls: self.impl_refs(c, impls)?,
                value: self.boxed(c, value)?,
            },
            K::Size { member, of, args } => K::Size {
                member: *member,
                of: self.ty(c, *of)?,
                args: args.as_ref().map(|es| self.exprs(c, es)).transpose()?,
            },
            // Keep the proof term and its original claim. The caller's
            // obligation remains independent and is checked by elaboration.
            K::Local(l)
                if e.role == Role::Proof
                    && let Some(&Argument::Computed(plan, index, depth)) =
                        c.arguments.get(&l.0) =>
            {
                let Some(template) = c.template else {
                    return self.refuse("missing proof template");
                };
                if !matches!(template.ty(e.ty),Ty::Proof(id) if matches!(template.term(*id).kind,ExprKind::Hole))
                {
                    return self.refuse("expected an inferred proof slot");
                }
                return self.computed_proof(plan, index, depth, c);
            }
            // Logical snapshot splices consume a term with the exact placed
            // type. They never move the runtime value it describes.
            K::Local(l)
                if e.role == Role::Term
                    && let Some(&Argument::Computed(plan, index, depth)) =
                        c.arguments.get(&l.0) =>
            {
                let expected = self.ty(c, e.ty)?;
                let actual = self.build(plan, index, expected, depth, Some(c))?;
                if actual.ty != expected || actual.role != Role::Term {
                    return self.refuse("a logical expression splice requires a matching term");
                }
                return Ok(actual);
            }
            // A proposition read carries no Move or Copy operation. A
            // template parameter in this position denotes the caller's
            // proposition, including its bindings, not a fresh local.
            K::Local(l)
                if e.role == Role::Prop
                    && c.arguments
                        .get(&l.0)
                        .is_some_and(|a| !matches!(a, Argument::Variable(..))) =>
            {
                if let Some(&Argument::Computed(plan, index, depth)) = c.arguments.get(&l.0) {
                    let expected = self.ty(c, e.ty)?;
                    let actual = self.build(plan, index, expected, depth, Some(c))?;
                    if actual.ty != expected || actual.role != Role::Prop {
                        return self.refuse("a computed proposition splice requires a proposition");
                    }
                    return Ok(actual);
                }
                let Some(Argument::Caller(argument)) = c.arguments.get(&l.0) else {
                    return self.refuse("missing proposition argument");
                };
                if argument.role != Role::Prop {
                    return self.refuse("a proposition splice without a proposition");
                }
                let times = c.placed.entry(l.0).or_insert(0);
                *times += 1;
                let mut own = Copy::own();
                own.rebind = *times > 1;
                return self.expr(&mut own, argument);
            }
            K::Local(l) => {
                if let Some(&Argument::Variable(key, display)) = c.arguments.get(&l.0) {
                    // Lookup only at actual local occurrences. A binding
                    // pattern cannot reuse a previously allocated local.
                    return self.variable(c, key, display, e);
                } else {
                    K::Local(self.local(c, *l)?)
                }
            }
            K::Static(p) => K::Static(self.path(c, *p)),
            K::FnItem(f) => K::FnItem(self.callee(c, f)?),
            K::Field { base, field } if field.is_empty() => {
                let base = self.boxed(c, base)?;
                let Some(template) = c.template else {
                    return self.refuse("a field selector without a template");
                };
                let (selected, carrier) = match template.ty(e.ty) {
                    Ty::Snap(inner) => {
                        let Some(Ty::Snap(subject)) = self.t.tys.get(base.ty.0 as usize) else {
                            return self.refuse("a snapshot selector without a snapshot base");
                        };
                        (template.ty(*inner), *subject)
                    }
                    ty => (ty, base.ty),
                };
                let Ty::Param(name) = selected else {
                    return self.refuse("a field selector without an opened type");
                };
                let Some((_, _, field)) = c
                    .fields
                    .iter()
                    .find(|(p, subject, _)| p == name && *subject == carrier)
                else {
                    return self.refuse("a field selector without a matching subject");
                };
                K::Field {
                    base,
                    field: field.clone(),
                }
            }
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
                mode: c.read_mode(*mode),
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
            K::Deref(base) => K::Deref(self.boxed(c, base)?),
            K::Use { mode, place } => {
                // a read of a parameter of the template is the argument
                if let K::Local(l) = &place.kind
                    && let Some(argument) = c.arguments.get(&l.0)
                {
                    match argument {
                        Argument::Caller(expression) => {
                            let times = c.placed.entry(l.0).or_insert(0);
                            *times += 1;
                            let mut own = Copy::own();
                            own.rebind = *times > 1;
                            return self.expr(&mut own, expression);
                        }
                        Argument::Computed(plan, index, depth) => {
                            let (plan, index, depth) = (*plan, *index, *depth);
                            let expected = self.ty(c, e.ty)?;
                            return self.build(plan, index, expected, depth, Some(c));
                        }
                        // Keep the read mode and copy the place below.
                        Argument::Variable(..) => {}
                    }
                }
                K::Use {
                    mode: c.read_mode(*mode),
                    place: self.boxed(c, place)?,
                }
            }
            K::Borrow { mode, place } => K::Borrow {
                mode: *mode,
                place: if *mode == Mode::Mut {
                    self.write_place(c, place)?
                } else if let K::Local(id) = place.kind
                    && let Some(arg) = c.arguments.get(&id.0)
                    && !matches!(arg, Argument::Variable(..))
                {
                    // A bare parameter under a loan must stay a place.
                    // Substitution first identifies the caller slot, then
                    // checks the actual expression in that slot.
                    let value = match arg {
                        Argument::Computed(plan, index, depth)
                            if matches!(plan.get(*index), Some(Application::Witness { .. })) =>
                        {
                            let (plan, index, depth) = (*plan, *index, *depth);
                            let expected = self.ty(c, place.ty)?;
                            self.build(plan, index, expected, depth, Some(c))?
                        }
                        Argument::Caller(expression) => {
                            let mut own = Copy::own();
                            let times = c.placed.entry(id.0).or_insert(0);
                            *times += 1;
                            own.rebind = *times > 1;
                            self.expr(&mut own, expression)?
                        }
                        _ => return self.refuse("an explicit borrow requires a bound place"),
                    };
                    let K::Use { place, .. } = value.kind else {
                        return self.refuse("an explicit borrow requires a bound place");
                    };
                    place
                } else {
                    // Arguments are typed as values before the use is known.
                    // A shared loan of a splice borrows its location directly,
                    // just as lent_place does for a written operand. Keep
                    // computed placeholders intact until caller substitution.
                    let splice = match &place.kind {
                        K::Use { place, .. } => matches!(&place.kind, K::Local(l)
                            if matches!(c.arguments.get(&l.0), Some(Argument::Caller(_) | Argument::Variable(..)))),
                        K::Call { .. } => true,
                        _ => false,
                    };
                    let operand = self.expr(c, place)?;
                    if splice && let K::Use { place, .. } = operand.kind {
                        place
                    } else {
                        Box::new(operand)
                    }
                },
            },
            K::PlaceTuple {
                mode,
                parts,
                merged,
            } => K::PlaceTuple {
                merged: *merged,
                mode: *mode,
                parts: self.exprs(c, parts)?,
            },
            K::Tuple(es) => K::Tuple(self.tuple_entries(c, e.ty, es)?),
            K::Array(es) => K::Array(self.array_entries(c, e.ty, es)?),
            K::Repeat { value, len } => K::Repeat {
                value: self.boxed(c, value)?,
                len: len.clone(),
            },
            K::Struct {
                fields, base: None, ..
            } if matches!(fields.as_slice(),[(name,_)] if name.is_empty()) => {
                let expected = self.ty(c, e.ty)?;
                self.initializers(c, &fields[0].1, expected)?
            }
            K::Struct {
                fields,
                base,
                definition,
            } => K::Struct {
                definition: definition.clone().or_else(|| {
                    let template = c.template?;
                    matches!(template.ty(e.ty), Ty::Adt { .. })
                        .then(|| template.module.as_str().into())
                }),
                fields: fields
                    .iter()
                    .map(|(n, v)| Ok((n.clone(), self.expr(c, v)?)))
                    .collect::<R<_>>()?,
                base: self.boxed_opt(c, base)?,
            },
            K::Variant { variant, fields } if variant.is_empty() => {
                self.construct_variant(c, e, fields)?
            }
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
                let node = self.node(c, e.node);
                if let Some(m) = find(
                    &self.t.paths[callee.item.0 as usize],
                    &args,
                    c.template.is_none().then_some(node),
                )
                .map_err(|failure| NotPlaced {
                    node: failure
                        .argument
                        .and_then(|i| args.get(i as usize))
                        .map_or(node, |argument| argument.node),
                    what: failure.reason,
                })? {
                    let ty = self.ty(c, e.ty)?;
                    return self.place(m.tree(), callee, args, needs, node, ty, e.role);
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
                place: self.write_place(c, place)?,
                op: *op,
                rhs: self.boxed(c, rhs)?,
                proof: self.proof(c, proof)?,
            },
            K::Cast { value, proof } => K::Cast {
                proof: self.proof(c, proof)?,
                value: self.boxed(c, value)?,
            },
            K::Assign { place, value } => K::Assign {
                place: self.write_place(c, place)?,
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
                arms: self.match_arms(c, e, scrutinee.ty, arms)?,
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
                label: Some(Target::Loop(self.target_depth).label()),
                gives: self.gives(c, gives)?,
                body: self.loop_body(c, label, body)?,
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
                    label: Some(Target::Loop(self.target_depth).label()),
                    cond: self.boxed(c, cond)?,
                    body: self.loop_body(c, label, body)?,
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
                    label: Some(Target::Loop(self.target_depth).label()),
                    links: self.links(c, links)?,
                    body: self.loop_body(c, label, body)?,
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
                label: Some(Target::Loop(self.target_depth).label()),
                head: self.boxed(c, head)?,
                iter: self.bind_opt(c, iter)?,
                item: self.bind(c, *item)?,
                next: self.boxed(c, next)?,
                step: Box::new(self.link(c, step)?),
                gives: self.gives(c, gives)?,
                body: self.loop_body(c, label, body)?,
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
            K::Using {
                periods,
                heads,
                pat,
                body,
            } => K::Using {
                periods: periods
                    .iter()
                    .map(|p| {
                        Ok(UsingPeriod {
                            node: self.node(c, p.node),
                            ty: self.ty(c, p.ty)?,
                            period: self.impl_ref(c, &p.period)?,
                            key: self.bind(c, p.key)?,
                            pin: self.bind(c, p.pin)?,
                            held: self.ty(c, p.held)?,
                        })
                    })
                    .collect::<R<_>>()?,
                heads: self.heads(c, heads)?,
                pat: self.pat_opt(c, pat)?,
                body: self.block(c, body)?,
            },
            K::Break {
                label,
                value,
                entries,
            } => K::Break {
                label: self.exit_label(c, label)?,
                value: self.boxed_opt(c, value)?,
                entries: self.entries(c, entries)?,
            },
            K::Continue { label } => K::Continue {
                label: self.exit_label(c, label)?,
            },
            K::Return(value) => {
                if c.template.is_some() {
                    return self.refuse("`return` in the template of a macro");
                }
                K::Return(self.boxed_opt(c, value)?)
            }
            K::TryBlock { label, body } => {
                let target = Target::Try(self.target_depth);
                K::TryBlock {
                    label: target.label(),
                    body: self.target_body(c, Some(label), target, body)?,
                }
            }
            K::Continued(l) => K::Continued(self.local(c, *l)?),
            K::Giving { value, entries } => {
                self.copied_givings += 1;
                K::Giving {
                    value: self.boxed(c, value)?,
                    entries: self.entries(c, entries)?,
                }
            }
            K::Lambda { params, body } => K::Lambda {
                params: params
                    .iter()
                    .map(|(l, t)| Ok((self.logical_binder(c, *l, e.node)?, self.ty(c, *t)?)))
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
                binders: binders
                    .iter()
                    .map(|b| self.logical_binder(c, *b, e.node))
                    .collect::<R<_>>()?,
                body: self.boxed(c, body)?,
            },
            K::Prove(p) => K::Prove(self.boxed(c, p)?),
            K::Unfold { call } if c.template.is_some() => {
                let call = self.boxed(c, call)?;
                let K::Call { callee, .. } = &call.kind else {
                    return self.refuse("an opening needs a logical call");
                };
                let Some(ImplRef::Impl { path, .. }) = callee.impls.first() else {
                    return self.refuse("missing the selected relation");
                };
                let Some(&(_, _, body)) =
                    self.openable.iter().find(|(member, implementation, _)| {
                        *member == callee.item && implementation == path
                    })
                else {
                    return self.refuse("opening the model requires a structural relation");
                };
                if !self.opened.contains(&body) {
                    self.opened.push(body);
                }
                K::Unfold { call }
            }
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
            ty: self.expression_type(c, e)?,
            role: e.role,
            kind,
        })
    }

    /// The template of the macro `m` in place of a use of it: `callee`,
    /// `args` and `needs` are the use's, in the user's tables.
    #[allow(clippy::too_many_arguments)]
    fn place(
        &mut self,
        m: &TypedDecl,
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
        let f = template_signature(m).map_err(|what| NotPlaced {
            node,
            what: what.into(),
        })?;
        let body = f.body.as_ref().expect("validated template");
        if !callee.outputs.is_empty() || !callee.agree.is_empty() {
            return self
                .refuse("a macro call with outputs, inferred equalities or const arguments");
        }
        if !callee.logical.is_empty() {
            return self.refuse("a macro with logical parameters");
        }
        if !needs.is_empty() {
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
        if bounds.len() != callee.impls.len() {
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
                .map(|(p, a)| (p.local.0, Argument::Caller(a)))
                .collect(),
            ..Copy::own()
        };
        // A template invoking another template shares its caller's limit.
        if self.open.is_empty()
            && let Some(limit) = self.use_limit
        {
            self.remaining = limit;
        }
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
