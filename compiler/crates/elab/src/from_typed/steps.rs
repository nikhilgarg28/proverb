//! Permission steps (`fn.erase`): their bodies and the calls in them.
//!
//! A step's Core signature has the shape of Core's trusted rules
//! ([`Types::step_sig`]): no run-time parameters, generics for its logical
//! values, `needs` for the permissions and proofs it takes, `gives` for
//! its result's parts. Its body is a sequence of step calls and moves of
//! deeds ending in the deeds it gives.
//!
//! A deed's Core type is taken only from the binding that introduced it:
//! the step's own `needs`, a call's `gives` at its arguments. The typed
//! tree's type of a deed it inferred carries no index terms, and is never
//! read here. A move of a deed into another name is a rename: the old
//! name leaves the map, so a second use of it is refused.

use super::PermissionInput;

use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use proverb_typed as t;

use super::{R, Types, holes, logic, unsupported};

/// Where a call finds one generic argument of a step.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Gen {
    /// The `k`th of the call's type models and witnesses, in the order
    /// `generic_args` gives them.
    Type(usize),
    /// The `k`th generic logical argument, or, where the call leaves it to
    /// infer, the deeds passed.
    Logical(usize),
    /// The logical value passed for a parameter.
    Param,
}

/// Where one parameter of a step goes in its Core signature.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Slot {
    /// A logical value: the generic of this name, or none where the
    /// signature never names it.
    Generic(Option<String>),
    /// The `needs` entry at this index: a permission or a proof.
    Need(usize),
    /// A permission record taken whole, flattened: each field's slot, by
    /// name, in declaration order. Its logical fields are generics.
    Record(Vec<(String, Slot)>),
}

/// A permission step as a call reaches it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PermStep {
    /// Core's name for it: the bound rule's (`Deed::update`), or its path.
    pub callee: String,
    /// Positions of Core type arguments in the typed source call.
    pub type_slots: Vec<usize>,
    pub sig: c::FnSig,
    /// The suffix of `sig.gives` contributed by the written contract.
    pub contract_outputs: usize,
    /// For each of `sig.generic`, where a call finds it.
    pub from: Vec<Gen>,
    /// For each parameter, in order.
    pub params: Vec<Slot>,
    /// For each part of the result, the permission record it gives
    /// flattened, one `gives` entry for each field; none for one entry.
    #[serde(default)]
    pub parts: Vec<Option<RecordPart>>,
    /// For each written `needs` entry, in order: its `needs` entry, or a
    /// permission record's fields flattened (`needs(v: &R)`). Empty where
    /// each is the entry at its place in the suffix of `sig.needs`.
    #[serde(default)]
    pub entries: Vec<Slot>,
}

/// A permission record a step gives, flattened.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RecordPart {
    pub fields: Vec<String>,
    /// Its type over the step's type parameters (`type_params`, by name),
    /// generics and earlier `gives`.
    pub ty: c::Ty,
    pub type_params: Vec<String>,
}

impl PermStep {
    /// The parts of its result a call binds: one for each record and each
    /// other `gives` entry its result has.
    pub(super) fn part_count(&self) -> usize {
        match self.parts.is_empty() {
            true => self.sig.gives.len() - self.contract_outputs,
            false => self.parts.len(),
        }
    }
}

/// A permission record held flattened (`fn.erase`): each field a
/// permission held under a Core name or a logical value's term.
#[derive(Debug, Clone)]
pub(super) struct Bundle {
    pub local: t::LocalId,
    pub fields: Vec<(String, Field)>,
    /// Its type, where a step gave it.
    pub ty: Option<c::Ty>,
    /// Declared `!Discard`: a step must pass it on or take it apart.
    pub linear: bool,
    /// A record the step borrows, at this mode: read, never moved or taken
    /// apart, and holding no permission (`fn.erase`).
    pub lent: Option<c::Mode>,
}

#[derive(Debug, Clone)]
pub(super) enum Field {
    Perm {
        k: String,
        ty: c::LogicalTy,
    },
    Term(c::TmTree),
    /// A permission field of a run-time record lent by a `needs` entry:
    /// its place.
    Place {
        p: c::Place,
        ty: c::LogicalTy,
    },
}

impl Bundle {
    /// The record held at `local`, taken; a borrowed one is not.
    pub(super) fn take(records: &mut Vec<Bundle>, local: t::LocalId) -> Option<Bundle> {
        let i = records
            .iter()
            .rposition(|b| b.local == local && b.lent.is_none())?;
        Some(records.remove(i))
    }

    /// Whether its permissions can be passed at `mode`: an owned record's
    /// at any, a lent one's at its loan or weaker.
    pub(super) fn lends(&self, mode: c::Mode) -> bool {
        matches!(
            (self.lent, mode),
            (None, _) | (_, c::Mode::Shr) | (Some(c::Mode::Mut), c::Mode::Mut)
        )
    }

    /// The record held at `local`, owned or borrowed, left held.
    pub(super) fn held(records: &[Bundle], local: t::LocalId) -> Option<&Bundle> {
        records.iter().rev().find(|b| b.local == local)
    }

    /// Its fields as the arguments of a call or return, in order.
    fn largs(&self, st: &mut Store) -> Vec<c::LArg> {
        self.fields
            .iter()
            .map(|(_, f)| match f {
                Field::Perm { k, .. } => c::LArg::Perm {
                    k: k.clone(),
                    mode: c::Mode::Val,
                },
                Field::Term(t) => c::LArg::Term {
                    t: c::tree::id(st, t),
                },
                Field::Place { p, .. } => c::LArg::Place {
                    p: p.clone(),
                    exclusive: false,
                },
            })
            .collect()
    }
}

/// `t` with `s` for its variables.
pub(super) fn subst_logical(
    st: &mut Store,
    t: &c::LogicalTy,
    s: &[(String, c::TmTree)],
) -> c::LogicalTy {
    match t {
        c::LogicalTy::Ty { r#type } => c::LogicalTy::Ty {
            r#type: c::tree::id(st, &holes::subst_under(&c::tree::tree(st, *r#type), s)),
        },
        c::LogicalTy::Perm { name, indices } => c::LogicalTy::Perm {
            name: name.clone(),
            indices: indices
                .iter()
                .map(|i| super::contracts::instantiate_index(st, &c::tree::tree(st, *i), s))
                .collect(),
        },
        other => other.clone(),
    }
}

/// A statement whose rest is still to come.
enum Frame {
    Call {
        tmp: String,
        call: c::RVal,
    },
    /// A proof named by `let`, which the checker's fill pass finds where
    /// it is left to the search (`elab.hole`).
    Let {
        x: String,
        ty: c::LogicalTy,
        value: c::Tm,
    },
}

struct StepBody<'t, 'a> {
    tys: &'t Types<'a>,
    st: &'t mut Store,
    sig: &'t c::FnSig,
    names: Vec<String>,
    /// The locals a term may name: the step's logical values and the
    /// logical values its calls give.
    logical: Vec<t::LocalId>,
    locals: &'t [t::LocalDecl],
    perms: Vec<PermissionInput>,
    /// The permission records held, flattened.
    records: Vec<Bundle>,
    outputs: &'t [t::Give],
    frames: Vec<Frame>,
    fresh: u32,
    /// The logical values the body names by `let`, each its Core name
    /// and the term it stands for.
    lets: Vec<(String, c::TmTree)>,
    /// The number of the next proof left to the search.
    next_id: u32,
}

impl Types<'_> {
    pub(super) fn is_step_call(&self, e: &t::Expr) -> bool {
        matches!(&e.kind,t::ExprKind::Call{callee,..} if self.env.steps.contains_key(self.d.path_of(callee.item)))
    }

    /// The body of the permission step `f`, whose Core signature is `sig`.
    pub(super) fn step_body(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        sig: &c::FnSig,
        b: &t::Block,
    ) -> R<c::Stmt> {
        let step = self.step(st, f, names, String::new())?;
        let mut logical = super::contract_locals(self.d, f);
        let mut perms = vec![];
        let mut records = vec![];
        // a record parameter read as a term is its snapshot, read from its
        // fields (`Types::flat_snapshot`)
        let mut lets = vec![];
        for (p, slot) in f.params.iter().zip(&step.params) {
            match slot {
                Slot::Record(fields) => {
                    let mut held = vec![];
                    for (field, slot) in fields {
                        held.push((
                            field.clone(),
                            match slot {
                                Slot::Need(i) => Field::Perm {
                                    k: sig.needs[*i].name.clone(),
                                    ty: sig.needs[*i].ty.clone(),
                                },
                                Slot::Generic(Some(x)) => {
                                    Field::Term(c::TmTree::Var { x: x.clone() })
                                }
                                _ => {
                                    return unsupported(
                                        self.d.node,
                                        "a record field the step does not take",
                                    );
                                }
                            },
                        ));
                    }
                    let terms: Vec<(String, c::TmTree)> = held
                        .iter()
                        .filter_map(|(g, v)| match v {
                            Field::Term(t) => Some((g.clone(), t.clone())),
                            _ => None,
                        })
                        .collect();
                    let snapshot = self.flat_snapshot(self.d.node, p.ty, &|g| {
                        terms.iter().find(|(h, _)| h == g).map(|(_, t)| t.clone())
                    })?;
                    lets.push((names[p.local.0 as usize].clone(), snapshot));
                    logical.push(p.local);
                    let lent = (p.mode != t::Mode::Val).then(|| super::mode(p.mode));
                    records.push(Bundle {
                        local: p.local,
                        fields: held,
                        ty: None,
                        linear: lent.is_none() && self.linear_record(p.ty),
                        lent,
                    });
                }
                Slot::Generic(_) => logical.push(p.local),
                Slot::Need(i) if sig.needs[*i].perm => {
                    let n = &sig.needs[*i];
                    perms.push(PermissionInput {
                        mode: p.mode,
                        ..PermissionInput::owned(p.local, n.name.clone(), p.ty, n.ty.clone(), 0)
                    });
                }
                Slot::Need(_) => logical.push(p.local),
            }
        }
        if step.entries.is_empty() {
            perms.extend(self.permission_inputs(f, sig));
        }
        for (q, slot) in f.needs.iter().zip(&step.entries) {
            match slot {
                Slot::Need(i) if sig.needs[*i].perm => {
                    let n = &sig.needs[*i];
                    perms.push(PermissionInput {
                        mode: q.mode,
                        unnamed: f.locals[q.local.0 as usize].name == "_",
                        ..PermissionInput::owned(q.local, n.name.clone(), q.ty, n.ty.clone(), 0)
                    });
                }
                Slot::Need(_) | Slot::Generic(_) => {}
                // a record `needs` lends or gives: held flattened, its
                // snapshot read from its fields
                Slot::Record(fields) => {
                    let mut held = vec![];
                    let mut terms = vec![];
                    for (field, slot) in fields {
                        held.push((
                            field.clone(),
                            match slot {
                                Slot::Need(i) => Field::Perm {
                                    k: sig.needs[*i].name.clone(),
                                    ty: sig.needs[*i].ty.clone(),
                                },
                                Slot::Generic(Some(x)) => {
                                    let t = c::TmTree::Var { x: x.clone() };
                                    terms.push((field.clone(), t.clone()));
                                    Field::Term(t)
                                }
                                _ => {
                                    return unsupported(
                                        self.d.node,
                                        "a record field the step does not take",
                                    );
                                }
                            },
                        ));
                    }
                    let snapshot = self.flat_snapshot(self.d.node, q.ty, &|g| {
                        terms.iter().find(|(h, _)| h == g).map(|(_, t)| t.clone())
                    })?;
                    lets.push((names[q.local.0 as usize].clone(), snapshot));
                    logical.push(q.local);
                    let lent = (q.mode != t::Mode::Val).then(|| super::mode(q.mode));
                    records.push(Bundle {
                        local: q.local,
                        fields: held,
                        ty: None,
                        linear: lent.is_none() && self.linear_record(q.ty),
                        lent,
                    });
                }
            }
        }
        let mut body = StepBody {
            tys: self,
            st,
            sig,
            names: names.to_vec(),
            logical,
            perms,
            records,
            locals: &f.locals,
            outputs: &f.gives,
            frames: vec![],
            fresh: 0,
            lets,
            next_id: 0,
        };
        let ret = body.block(b)?;
        if body.next_id >= holes::LIMIT {
            return unsupported(b.node, "too many proof and current-value slots in one step");
        }
        Ok(body.close(ret))
    }
}

/// The local `e` reads, through a move or a borrow.
pub(super) fn read_local(e: &t::Expr) -> Option<t::LocalId> {
    match &e.kind {
        t::ExprKind::Local(l) => Some(*l),
        t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => read_local(place),
        _ => None,
    }
}

/// The field of a local `e` reads, through a move or a borrow.
fn read_field(e: &t::Expr) -> Option<(t::LocalId, String)> {
    match &e.kind {
        t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => read_field(place),
        t::ExprKind::Field { base, field } => Some((read_local(base)?, field.clone())),
        _ => None,
    }
}

impl StepBody<'_, '_> {
    fn node(&self) -> t::NodeId {
        self.tys.d.node
    }

    fn fresh(&mut self, base: &str) -> String {
        self.fresh += 1;
        format!("${base}{}", self.fresh)
    }

    fn term(&self, e: &t::Expr) -> R<c::TmTree> {
        logical_term(
            self.tys,
            &mut logic::Scope::new(&self.logical, &[], &self.names),
            &self.lets,
            e,
        )
    }

    /// The statements so far around `last`.
    fn close(&mut self, last: c::Stmt) -> c::Stmt {
        let mut out = last;
        while let Some(f) = self.frames.pop() {
            out = match f {
                Frame::Let { x, ty, value } => c::Stmt::LetE {
                    x,
                    ty,
                    value,
                    rest: Box::new(out),
                },
                Frame::Call { tmp, call } => c::Stmt::Var {
                    x: tmp.clone(),
                    ty: c::Ty::Tuple { elems: vec![] },
                    rest: Box::new(c::Stmt::Assign {
                        p: c::Place::Loc { x: tmp },
                        r: call,
                        rest: Box::new(out),
                    }),
                },
            };
        }
        out
    }

    /// The block's statements, then its result given.
    fn block(&mut self, b: &t::Block) -> R<c::Stmt> {
        for s in &b.stmts {
            match s {
                t::Stmt::Let {
                    pat,
                    init: Some(init),
                    els: None,
                    name: None,
                } => self.let_(pat, init)?,
                t::Stmt::Expr(e) if self.tys.is_step_call(e) => {
                    self.call(e, vec![])?;
                }
                _ => return unsupported(self.node(), "this statement in a permission step"),
            }
        }
        match &b.tail {
            Some(e) => self.give(e),
            None if self.sig.gives.len() == self.outputs.len() => self.ret(vec![]),
            None => unsupported(b.node, "a permission step that gives nothing back"),
        }
    }

    fn ret(&mut self, mut gives: Vec<c::LArg>) -> R<c::Stmt> {
        if self.records.iter().any(|b| b.linear) {
            return Err(self.tys.unconsumed_linear(self.node()));
        }
        for output in self.outputs {
            if matches!(self.tys.d.ty(output.ty), t::Ty::Proof(_)) {
                gives.push(proof_hole(self.st, &mut self.next_id));
                continue;
            }
            let k = self.tys.permission_input(
                self.locals,
                &mut self.perms,
                self.tys.d.node,
                super::PermissionRequest {
                    erased: true,
                    ty: output.ty,
                    requested: t::Mode::Val,
                    exact: Some(&self.sig.gives[gives.len()].1),
                    explicit: None,
                },
                gives.iter(),
            )?;
            gives.push(c::LArg::Perm {
                k,
                mode: c::Mode::Val,
            });
        }
        Ok(c::Stmt::Ret {
            o: c::Operand::Const { c: c::Const::Unit },
            gives,
        })
    }

    fn bindings(pat: &t::Pat) -> R<Vec<t::LocalId>> {
        let binds: Vec<t::LocalId> = match &pat.kind {
            t::PatKind::Wild => vec![],
            t::PatKind::Bind {
                local, sub: None, ..
            } => vec![*local],
            t::PatKind::Tuple(ps) => ps
                .iter()
                .map(|p| match &p.kind {
                    t::PatKind::Bind {
                        local, sub: None, ..
                    } => Ok(*local),
                    _ => unsupported(p.node, "this pattern in a permission step"),
                })
                .collect::<R<_>>()?,
            _ => return unsupported(pat.node, "this pattern in a permission step"),
        };
        Ok(binds)
    }

    fn let_(&mut self, pat: &t::Pat, init: &t::Expr) -> R<()> {
        if let t::PatKind::Struct { fields, .. } = &pat.kind {
            return self.let_record(pat, fields, init);
        }
        let binds = Self::bindings(pat)?;
        if let [to] = binds.as_slice()
            && let Some(bundle) = self.record(init)?
        {
            self.records.push(Bundle {
                local: *to,
                ..bundle
            });
            return Ok(());
        }
        if self.tys.is_step_call(init) {
            let given = self.call(init, binds.iter().map(|l| Some(*l)).collect())?;
            debug_assert_eq!(given.len(), binds.len());
            return Ok(());
        }
        // a deed moved into another name
        if let ([to], Some(from)) = (binds.as_slice(), read_local(init))
            && let Some(d) = PermissionInput::take(&mut self.perms, from)
        {
            self.perms.push(PermissionInput {
                local: *to,
                unnamed: false,
                ..d
            });
            return Ok(());
        }
        // a proof named: a `let` of Core, its proof found by the search
        // where it is left to it
        if let ([to], t::Ty::Proof(_)) = (binds.as_slice(), self.tys.d.ty(init.ty)) {
            let mut scope = logic::Scope::in_body(&self.logical, &self.names, self.next_id);
            let (goal, perm) = self.tys.entry_type(init.node, init.ty, &mut scope)?;
            let value = self.tys.term(init, &mut scope)?;
            self.next_id = scope.next_id.unwrap_or(self.next_id);
            if perm {
                return unsupported(
                    init.node,
                    "a permission named by `let` in a permission step",
                );
            }
            let (goal, value) = match self.lets.is_empty() {
                true => (goal.core(self.st), value),
                false => {
                    let v = holes::subst_under(&value, &self.lets);
                    let g = goal.core(self.st);
                    (subst_logical(self.st, &g, &self.lets), v)
                }
            };
            let value = c::tree::id(self.st, &value);
            let x = self.names[to.0 as usize].clone();
            self.frames.push(Frame::Let { x, ty: goal, value });
            self.logical.push(*to);
            return Ok(());
        }
        // a logical value named: the term it stands for, wherever the
        // body names it
        if let [to] = binds.as_slice()
            && read_local(init).is_none_or(|l| !self.perms.iter().any(|p| p.local == l))
        {
            let t = self.term(init)?;
            self.logical.push(*to);
            self.lets.push((self.names[to.0 as usize].clone(), t));
            return Ok(());
        }
        unsupported(init.node, "this value in a permission step")
    }

    /// The record `e` stands for, taken: a record held, moved, or one
    /// built from its fields. None where `e` is no record.
    fn record(&mut self, e: &t::Expr) -> R<Option<Bundle>> {
        if let Some(l) = read_local(e)
            && let Some(b) = Bundle::take(&mut self.records, l)
        {
            return Ok(Some(b));
        }
        let t::ExprKind::Struct { fields, base: None } = &e.kind else {
            return Ok(None);
        };
        let x = self.fresh("record");
        let mut s = logic::Scope::new(&self.logical, &[], &self.names);
        let Some(declared) = self.tys.record_fields(self.st, e.node, e.ty, &x, &mut s)? else {
            return Ok(None);
        };
        let mut out = vec![];
        for (name, ty) in declared {
            let f = &name[x.len() + 1..];
            let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                return unsupported(e.node, "a permission record with a field left out");
            };
            let field = match ty {
                c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. } => {
                    let Some(PermissionInput {
                        name: k,
                        core: Some(ty),
                        ..
                    }) = read_local(v).and_then(|l| PermissionInput::take(&mut self.perms, l))
                    else {
                        return Err(self.tys.missing_permission(v.node));
                    };
                    Field::Perm { k, ty }
                }
                _ => {
                    let mut scope = logic::Scope::in_body(&self.logical, &self.names, self.next_id);
                    let t = logical_term(self.tys, &mut scope, &self.lets, v)?;
                    self.next_id = scope.next_id.unwrap_or(self.next_id);
                    Field::Term(t)
                }
            };
            out.push((f.to_string(), field));
        }
        Ok(Some(Bundle {
            local: t::LocalId(u32::MAX),
            fields: out,
            ty: None,
            linear: self.tys.linear_record(e.ty),
            lent: None,
        }))
    }

    /// `let R { f: p, .. } = r;`: each field bound by name, the record's
    /// permissions passing to the names that bind them.
    fn let_record(&mut self, pat: &t::Pat, fields: &[(String, t::Pat)], init: &t::Expr) -> R<()> {
        if let Some(l) = read_local(init)
            && let Some(b) = Bundle::held(&self.records, l).filter(|b| b.lent.is_some())
        {
            let b = b.clone();
            return self.let_lent_record(pat, fields, b);
        }
        let Some(bundle) = self.record(init)? else {
            return unsupported(pat.node, "this pattern in a permission step");
        };
        for (f, field) in bundle.fields {
            let Some((_, p)) = fields.iter().find(|(g, _)| *g == f) else {
                if matches!(field, Field::Perm { .. }) {
                    return unsupported(pat.node, "omitting a permission field of a record");
                }
                continue;
            };
            let local = match &p.kind {
                t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                } => *local,
                t::PatKind::Wild if !matches!(field, Field::Perm { .. }) => continue,
                _ => return unsupported(p.node, "a nested pattern in a permission record"),
            };
            match field {
                Field::Perm { k, ty } => {
                    let held = PermissionInput::owned(local, k, p.ty, ty, 0);
                    self.perms.push(held);
                }
                Field::Term(t) => {
                    self.logical.push(local);
                    self.lets.push((self.names[local.0 as usize].clone(), t));
                }
                Field::Place { .. } => {
                    return unsupported(pat.node, "a lent record taken apart");
                }
            }
        }
        Ok(())
    }

    /// `let R { f: p, .. } = r;` of a record the step borrows: each
    /// permission field bound to a loan of it at the record's mode, each
    /// logical field to its value. The record stays held.
    fn let_lent_record(
        &mut self,
        pat: &t::Pat,
        fields: &[(String, t::Pat)],
        bundle: Bundle,
    ) -> R<()> {
        let mode = match bundle.lent {
            Some(c::Mode::Mut) => t::Mode::Mut,
            _ => t::Mode::Shr,
        };
        for (f, field) in bundle.fields {
            let Some((_, p)) = fields.iter().find(|(g, _)| *g == f) else {
                continue;
            };
            let local = match &p.kind {
                t::PatKind::Bind {
                    local, sub: None, ..
                } => *local,
                t::PatKind::Wild => continue,
                _ => return unsupported(p.node, "a nested pattern in a permission record"),
            };
            match field {
                Field::Perm { k, ty } => self.perms.push(PermissionInput {
                    mode,
                    ..PermissionInput::owned(local, k, p.ty, ty, 0)
                }),
                Field::Term(t) => {
                    self.logical.push(local);
                    self.lets.push((self.names[local.0 as usize].clone(), t));
                }
                Field::Place { .. } => {
                    return unsupported(pat.node, "a lent record taken apart");
                }
            }
        }
        Ok(())
    }

    /// The step's result: what `e` gives, each part as the step's `gives`.
    fn give(&mut self, e: &t::Expr) -> R<c::Stmt> {
        let gives = if self.tys.is_step_call(e) {
            let parts = match &e.kind {
                t::ExprKind::Call { callee, .. } => self
                    .tys
                    .env
                    .steps
                    .get(self.tys.d.path_of(callee.item))
                    .map_or(0, |s| s.part_count()),
                _ => 0,
            };
            self.call(e, vec![None; parts])?
        } else {
            let parts: Vec<&t::Expr> = match &e.kind {
                t::ExprKind::Tuple(es) => es.iter().collect(),
                _ => vec![e],
            };
            let mut out = vec![];
            for p in parts {
                if let Some(bundle) = self.record(p)? {
                    out.extend(bundle.largs(self.st));
                    continue;
                }
                if self.tys.is_record(p.ty) {
                    return Err(self.tys.missing_permission(p.node));
                }
                out.push(
                    match read_local(p).and_then(|l| PermissionInput::take(&mut self.perms, l)) {
                        Some(PermissionInput { name: k, .. }) => c::LArg::Perm {
                            k,
                            mode: c::Mode::Val,
                        },
                        None => {
                            // Each return slot is checked against its declared
                            // type with previous outputs substituted. Allocate
                            // holes from the same supply as proof lets.
                            let mut scope =
                                logic::Scope::in_body(&self.logical, &self.names, self.next_id);
                            let t = logical_term(self.tys, &mut scope, &self.lets, p)?;
                            self.next_id = scope.next_id.unwrap_or(self.next_id);
                            c::LArg::Term {
                                t: c::tree::id(self.st, &t),
                            }
                        }
                    },
                );
            }
            out
        };
        if gives.len() + self.outputs.len() != self.sig.gives.len() {
            return unsupported(e.node, "a permission step's result of another shape");
        }
        self.ret(gives)
    }

    /// A call of a step, its `gives` bound to `binds` where given: the
    /// call's statement is added, and what it gives is returned as
    /// arguments, in order.
    fn call(&mut self, e: &t::Expr, binds: Vec<Option<t::LocalId>>) -> R<Vec<c::LArg>> {
        let (call, given) = Call {
            places: Default::default(),
            lent: Default::default(),
            need_records: Default::default(),
            level: 0,
            tys: self.tys,
            st: self.st,
            names: &self.names,
            logical: &mut self.logical,
            perms: &mut self.perms,
            records: &mut self.records,
            locals: self.locals,
            lets: &self.lets,
            next_id: &mut self.next_id,
            fresh: &mut self.fresh,
        }
        .lower(e, binds)?;
        let tmp = self.fresh("step");
        self.frames.push(Frame::Call { tmp, call });
        Ok(given)
    }
}

/// A step has the same arguments and results in a runtime function as
/// in another step. Keep the caller's control flow outside this operation.
struct Call<'t, 'a> {
    places: std::collections::BTreeMap<usize, (c::Place, c::LogicalTy)>,
    /// The logical fields of the run-time records the step borrows, by
    /// argument.
    lent: std::collections::BTreeMap<usize, Vec<(String, Field)>>,
    /// The run-time records the `needs` entries pass, by entry: taken
    /// apart, or lent field by field.
    need_records: std::collections::BTreeMap<usize, Vec<(String, Field)>>,
    level: usize,
    tys: &'t Types<'a>,
    st: &'t mut Store,
    names: &'t [String],
    logical: &'t mut Vec<t::LocalId>,
    perms: &'t mut Vec<PermissionInput>,
    records: &'t mut Vec<Bundle>,
    locals: &'t [t::LocalDecl],
    lets: &'t [(String, c::TmTree)],
    next_id: &'t mut u32,
    fresh: &'t mut u32,
}

/// Leave an obligation at the call or return. Only Core knows the
/// proposition after substituting the preceding arguments at that edge.
fn proof_hole(st: &mut Store, next_id: &mut u32) -> c::LArg {
    let t = c::terms::mk::hole(st, *next_id);
    *next_id += 1;
    c::LArg::Term { t }
}

impl Call<'_, '_> {
    fn term(&self, e: &t::Expr) -> R<c::TmTree> {
        logical_term(
            self.tys,
            &mut logic::Scope::new(self.logical, &[], self.names),
            self.lets,
            e,
        )
    }

    /// Both kinds of permission supply indices to the same inference
    /// below. Only the permission context can transfer ownership.
    fn permission_argument(
        &mut self,
        index: usize,
        a: &t::Expr,
        mode: c::Mode,
    ) -> R<(c::LArg, c::LogicalTy)> {
        if let Some((p, ty)) = self.places.remove(&index) {
            if mode != c::Mode::Shr {
                return Err(self.tys.missing_permission(a.node));
            }
            return Ok((
                c::LArg::Place {
                    p,
                    exclusive: false,
                },
                ty,
            ));
        }
        // a permission field of a record the step holds whole, borrowed
        if let Some((l, f)) = read_field(a)
            && let Some(b) = Bundle::held(self.records, l)
        {
            let Some((_, Field::Perm { k, ty })) = b.fields.iter().find(|(g, _)| *g == f) else {
                return Err(self.tys.missing_permission(a.node));
            };
            // a lent record's permission is passed at its loan or weaker
            if !b.lends(mode) {
                return Err(self.tys.missing_permission(a.node));
            }
            // an owned record's permission passed by value leaves it
            if mode == c::Mode::Val {
                return unsupported(a.node, "a permission moved out of a record held whole");
            }
            return Ok((c::LArg::Perm { k: k.clone(), mode }, ty.clone()));
        }
        let Some(l) = read_local(a) else {
            return unsupported(a.node, "a permission argument without a binding or place");
        };
        let held = if mode == c::Mode::Val {
            PermissionInput::take(self.perms, l)
        } else {
            let loan = if mode == c::Mode::Shr {
                t::Mode::Shr
            } else {
                t::Mode::Mut
            };
            self.perms
                .iter()
                .find(|p| p.local == l && !p.pinned && p.can_pass(self.locals, loan))
                .cloned()
        };
        let Some(PermissionInput {
            name: k,
            core: Some(ty),
            ..
        }) = held
        else {
            return Err(self.tys.missing_permission(a.node));
        };
        Ok((c::LArg::Perm { k, mode }, ty))
    }

    fn lower(&mut self, e: &t::Expr, binds: Vec<Option<t::LocalId>>) -> R<(c::RVal, Vec<c::LArg>)> {
        let node = e.node;
        let t::ExprKind::Call {
            callee,
            args,
            needs,
        } = &e.kind
        else {
            return unsupported(node, "a step call");
        };
        let path = self.tys.d.path_of(callee.item);
        let Some(step) = self.tys.env.steps.get(path) else {
            return unsupported(node, "a call of a permission step not known here");
        };
        if args.len() != step.params.len() || binds.len() != step.part_count() {
            return unsupported(node, "a step call of another arity");
        }
        // each part bound, a record's fields each as its own entry
        let mut fields: Vec<Option<(t::LocalId, String)>> = vec![];
        let mut record_tys: Vec<(t::LocalId, &RecordPart)> = vec![];
        let mut binds_out = vec![];
        for (i, b) in binds.into_iter().enumerate() {
            match step.parts.get(i) {
                Some(Some(part)) => {
                    for f in &part.fields {
                        fields.push(b.map(|l| (l, f.clone())));
                        binds_out.push(None);
                    }
                    if let Some(l) = b {
                        record_tys.push((l, part));
                    }
                }
                _ => {
                    fields.push(None);
                    binds_out.push(b);
                }
            }
        }
        let ordinary = binds_out.len();
        if ordinary + step.contract_outputs != step.sig.gives.len() {
            return unsupported(node, "a step call of another arity");
        }
        let mut binds = binds_out;
        // A proof with no binding still gets a fresh name in Core. Keep
        // later permissions in their declared positions even across gaps.
        binds.resize(step.sig.gives.len(), None);
        for (slot, output) in &callee.outputs {
            let Some(binding) = binds[ordinary..].get_mut(*slot) else {
                return unsupported(node, "a binding outside the step's outputs");
            };
            *binding = Some(output.local);
        }
        // the generic arguments the call states
        let types = self.tys.generic_args(node, path, callee, None)?;
        let mut solved: Vec<(String, Option<c::TmTree>)> = Vec::new();
        for ((x, _), from) in step.sig.generic.iter().zip(&step.from) {
            let value = match from {
                Gen::Type(k) => types.get(*k).cloned(),
                Gen::Logical(k) => match callee.logical.get(*k) {
                    Some(a) if !matches!(a.kind, t::ExprKind::Hole) => Some(self.term(a)?),
                    _ => None,
                },
                Gen::Param => None,
            };
            solved.push((x.clone(), value));
        }
        let at = |solved: &mut Vec<(String, Option<c::TmTree>)>, x: &str, v: c::TmTree| {
            if let Some(slot) = solved.iter_mut().find(|(y, _)| y == x) {
                slot.1 = Some(v);
            }
        };
        // the logical values passed, and the deeds and proofs, in order
        let mut largs: Vec<Option<c::LArg>> = vec![None; step.sig.needs.len()];
        for (index, (a, slot)) in args.iter().zip(&step.params).enumerate() {
            match slot {
                Slot::Record(slots) => {
                    let borrowed = matches!(a.kind, t::ExprKind::Borrow { .. });
                    let fields = match self.lent.remove(&index) {
                        Some(fields) => fields,
                        None => {
                            let held = match (read_local(a), borrowed) {
                                (Some(l), false) => Bundle::take(self.records, l),
                                (Some(l), true) => Bundle::held(self.records, l).cloned(),
                                (None, _) => None,
                            };
                            let Some(held) = held else {
                                return Err(self.tys.missing_permission(a.node));
                            };
                            held.fields
                        }
                    };
                    for (name, slot) in slots {
                        let Some((_, field)) = fields.iter().find(|(g, _)| g == name).cloned()
                        else {
                            return unsupported(a.node, "a record of another layout");
                        };
                        match (slot, field) {
                            (Slot::Need(i), Field::Perm { k, ty }) => {
                                if let (
                                    c::LogicalTy::Perm { indices: want, .. },
                                    c::LogicalTy::Perm { indices: have, .. },
                                ) = (&step.sig.needs[*i].ty, &ty)
                                {
                                    for (w, h) in want.iter().zip(have) {
                                        let (w, h) = (
                                            c::tree::tree(self.st, *w),
                                            c::tree::tree(self.st, *h),
                                        );
                                        logic::first_order_match(&w, &h, &mut solved);
                                    }
                                }
                                largs[*i] = Some(c::LArg::Perm {
                                    k,
                                    mode: c::Mode::Val,
                                });
                            }
                            (Slot::Generic(Some(x)), Field::Term(t)) => at(&mut solved, x, t),
                            (Slot::Generic(None), Field::Term(_)) => {}
                            _ => return unsupported(a.node, "a record of another layout"),
                        }
                    }
                }
                Slot::Generic(x) => {
                    let v = self.term(a)?;
                    if let Some(x) = x {
                        at(&mut solved, x, v);
                    }
                }
                Slot::Need(i) => {
                    let need = &step.sig.needs[*i];
                    if need.perm {
                        let (argument, ty) = self.permission_argument(index, a, need.mode)?;
                        if let (
                            c::LogicalTy::Perm { indices: want, .. },
                            c::LogicalTy::Perm { indices: have, .. },
                        ) = (&need.ty, &ty)
                        {
                            for (w, h) in want.iter().zip(have) {
                                let (w, h) =
                                    (c::tree::tree(self.st, *w), c::tree::tree(self.st, *h));
                                logic::first_order_match(&w, &h, &mut solved);
                            }
                        }
                        largs[*i] = Some(argument);
                    } else {
                        let t = self.term(a)?;
                        largs[*i] = Some(c::LArg::Term {
                            t: c::tree::id(self.st, &t),
                        });
                    }
                }
            }
        }
        // a record a `needs` entry passes, flattened: each permission field
        // its entry, each logical field the generic it fixes
        for (i, slot) in step.entries.iter().enumerate() {
            let Slot::Record(slots) = slot else { continue };
            let Some(t::Entry::Perm { mode, explicit, .. }) = needs.get(i) else {
                return unsupported(
                    node,
                    "a permission record in `needs` not written at the call",
                );
            };
            let fields = match self.need_records.remove(&i) {
                Some(fields) => fields,
                None => {
                    let held = match (explicit, mode) {
                        (Some(l), t::Mode::Val) => Bundle::take(self.records, *l),
                        (Some(l), _) => Bundle::held(self.records, *l)
                            .filter(|b| b.lends(super::mode(*mode)))
                            .cloned(),
                        (None, _) => {
                            return unsupported(
                                node,
                                "a permission record in `needs` not written at the call",
                            );
                        }
                    };
                    let Some(held) = held else {
                        return Err(self.tys.missing_permission(node));
                    };
                    held.fields
                }
            };
            for (name, slot) in slots {
                let Some((_, field)) = fields.iter().find(|(g, _)| g == name).cloned() else {
                    return unsupported(node, "a record of another layout");
                };
                match (slot, field) {
                    (Slot::Need(j), field @ (Field::Perm { .. } | Field::Place { .. })) => {
                        let need = &step.sig.needs[*j];
                        let (arg, ty) = match field {
                            Field::Perm { k, ty } => (c::LArg::Perm { k, mode: need.mode }, ty),
                            Field::Place { p, ty } => (
                                c::LArg::Place {
                                    p,
                                    exclusive: need.mode == c::Mode::Mut,
                                },
                                ty,
                            ),
                            Field::Term(_) => unreachable!(),
                        };
                        if let (
                            c::LogicalTy::Perm { indices: want, .. },
                            c::LogicalTy::Perm { indices: have, .. },
                        ) = (&need.ty, &ty)
                        {
                            for (w, h) in want.iter().zip(have) {
                                let (w, h) =
                                    (c::tree::tree(self.st, *w), c::tree::tree(self.st, *h));
                                logic::first_order_match(&w, &h, &mut solved);
                            }
                        }
                        largs[*j] = Some(arg);
                    }
                    (Slot::Generic(Some(x)), Field::Term(t)) => at(&mut solved, x, t),
                    (Slot::Generic(None), Field::Term(_)) => {}
                    _ => return unsupported(node, "a record of another layout"),
                }
            }
        }
        let mut indices = vec![];
        let mut subst = vec![];
        for (x, v) in solved {
            let Some(v) = v else {
                return unsupported(node, "a step call whose generic arguments are not found");
            };
            indices.push(c::tree::id(self.st, &v));
            subst.push((x, v));
        }
        let Some(first) = largs.len().checked_sub(needs.len()) else {
            return unsupported(node, "a step call with too many contract entries");
        };
        for (i, entry) in super::ordered_entries(needs) {
            let at = match step.entries.get(i) {
                None if step.entries.is_empty() => first + i,
                Some(Slot::Need(j)) => *j,
                Some(_) => continue,
                None => return unsupported(node, "a step call with another `needs`"),
            };
            largs[at] = Some(match entry {
                t::Entry::Hole => proof_hole(self.st, self.next_id),
                t::Entry::Given(p) => {
                    let mut scope = logic::Scope::in_body(self.logical, self.names, *self.next_id);
                    let term = logical_term(self.tys, &mut scope, self.lets, p)?;
                    *self.next_id = scope.next_id.unwrap_or(*self.next_id);
                    c::LArg::Term {
                        t: c::tree::id(self.st, &term),
                    }
                }
                t::Entry::Perm { ty, mode, explicit } => {
                    let exact = subst_logical(self.st, &step.sig.needs[at].ty, &subst);
                    let k = self.tys.permission_input(
                        self.locals,
                        self.perms,
                        node,
                        super::PermissionRequest {
                            erased: true,
                            ty: *ty,
                            requested: *mode,
                            exact: Some(&exact),
                            explicit: *explicit,
                        },
                        largs.iter().flatten(),
                    )?;
                    c::LArg::Perm {
                        k,
                        mode: super::mode(*mode),
                    }
                }
            });
        }
        let Some(largs) = largs.into_iter().collect::<Option<Vec<_>>>() else {
            return unsupported(node, "a step call missing an argument");
        };
        // what it gives, by the names bound
        let mut given = vec![];
        let mut bound = vec![];
        let mut made: Vec<Bundle> = vec![];
        for (i, ((g, ty), b)) in step.sig.gives.iter().zip(&binds).enumerate() {
            let field = fields.get(i).cloned().flatten();
            let name = match (b, &field) {
                (Some(l), _) => self.names[l.0 as usize].clone(),
                (None, Some((l, f))) => format!("{}.{f}", self.names[l.0 as usize]),
                (None, None) => {
                    *self.fresh += 1;
                    format!("$given{}", self.fresh)
                }
            };
            subst.push((g.clone(), c::TmTree::Var { x: name.clone() }));
            let ty = subst_logical(self.st, ty, &subst);
            let perm = matches!(ty, c::LogicalTy::Perm { .. });
            if let Some((l, f)) = field {
                let value = match perm {
                    true => Field::Perm {
                        k: name.clone(),
                        ty: ty.clone(),
                    },
                    false => Field::Term(c::TmTree::Var { x: name.clone() }),
                };
                match made.iter_mut().find(|m| m.local == l) {
                    Some(m) => m.fields.push((f, value)),
                    None => made.push(Bundle {
                        local: l,
                        fields: vec![(f, value)],
                        ty: None,
                        linear: self.tys.linear_record(self.locals[l.0 as usize].ty),
                        lent: None,
                    }),
                }
            }
            match (b, perm) {
                (Some(l), true) => {
                    let local = &self.locals[l.0 as usize];
                    self.tys.check_permission_binding(
                        self.st,
                        local,
                        &ty,
                        &mut logic::Scope::new(self.logical, &[], self.names),
                    )?;
                    let mut held =
                        PermissionInput::owned(*l, name.clone(), local.ty, ty, self.level);
                    held.unnamed = local.name == "_";
                    self.perms.push(held);
                }
                (Some(l), false) => self.logical.push(*l),
                (None, _) => {}
            }
            given.push(match perm {
                true => c::LArg::Perm {
                    k: name.clone(),
                    mode: c::Mode::Val,
                },
                false => c::LArg::Term {
                    t: c::terms::mk::var(self.st, &name),
                },
            });
            bound.push(name);
        }
        let types = step
            .type_slots
            .iter()
            .map(|&i| {
                let Some(&ty) = callee.types.get(i) else {
                    return unsupported(node, "a missing type argument at a permission step");
                };
                self.tys.ty(self.st, node, ty)
            })
            .collect::<R<Vec<_>>>()?;
        let call = c::RVal::Call {
            f: self
                .tys
                .call_target(node, callee, step.callee.clone(), types, indices)?,
            args: vec![],
            largs,
            binds: bound,
            apart: vec![],
        };
        given.truncate(ordinary);
        for (l, part) in record_tys {
            let c::Ty::Named {
                name,
                args,
                indices,
            } = &part.ty
            else {
                return unsupported(node, "a record of this type given by a step");
            };
            let mut sigma = vec![];
            for (i, q) in part.type_params.iter().enumerate() {
                let Some(&ty) = callee.types.get(i) else {
                    return unsupported(node, "a missing type argument at a permission step");
                };
                sigma.push((q.clone(), self.tys.ty(self.st, node, ty)?));
            }
            let args = args.iter().map(|a| a.subst_types(&sigma)).collect();
            let indices = indices
                .iter()
                .map(|i| {
                    let i = c::tree::tree(self.st, *i);
                    super::contracts::instantiate_index(self.st, &i, &subst)
                })
                .collect();
            let ty = c::Ty::Named {
                name: name.clone(),
                args,
                indices,
            };
            if let Some(m) = made.iter_mut().find(|m| m.local == l) {
                m.ty = Some(ty);
            }
        }
        self.records.extend(made);
        Ok((call, given))
    }
}

impl super::Body<'_> {
    pub(super) fn step_call(&mut self, e: &t::Expr, pat: Option<&t::Pat>) -> R<()> {
        let binds = match pat {
            Some(p) => StepBody::bindings(p)?.into_iter().map(Some).collect(),
            None => vec![],
        };
        self.emit_step(e, binds)?;
        if let Some(p) = pat
            && matches!(p.kind, t::PatKind::Tuple(_))
        {
            for local in StepBody::bindings(p)? {
                self.check_proof_binding(local)?;
            }
        }
        Ok(())
    }

    /// A return can consume a step's output directly. The fresh binder
    /// belongs to that call and is never an ambient permission candidate.
    pub(super) fn emit_step(
        &mut self,
        e: &t::Expr,
        binds: Vec<Option<t::LocalId>>,
    ) -> R<Vec<c::LArg>> {
        let mut records = vec![];
        let (r, outputs) = self.step_rval_with(e, binds, &mut records)?;
        let x = self.temp(c::Ty::Tuple { elems: vec![] });
        self.write_at(e.node, c::Place::Loc { x }, r);
        for bundle in records {
            self.pack_record(e.node, bundle)?;
        }
        Ok(outputs)
    }

    pub(super) fn step_rval(
        &mut self,
        e: &t::Expr,
        binds: Vec<Option<t::LocalId>>,
    ) -> R<(c::RVal, Vec<c::LArg>)> {
        let mut records = vec![];
        let r = self.step_rval_with(e, binds, &mut records)?;
        if !records.is_empty() {
            return unsupported(e.node, "a permission record a step gives, used as a value");
        }
        Ok(r)
    }

    /// [`Self::step_rval`], the records it takes taken apart before it,
    /// and the records it gives left in `records` to be built after it.
    fn step_rval_with(
        &mut self,
        e: &t::Expr,
        binds: Vec<Option<t::LocalId>>,
        records: &mut Vec<Bundle>,
    ) -> R<(c::RVal, Vec<c::LArg>)> {
        let mut places = std::collections::BTreeMap::new();
        let mut lent = std::collections::BTreeMap::new();
        let mut need_records = std::collections::BTreeMap::new();
        if let t::ExprKind::Call {
            callee,
            args,
            needs,
        } = &e.kind
        {
            let entries = self
                .tys
                .env
                .steps
                .get(self.tys.d.path_of(callee.item))
                .map(|s| s.entries.clone())
                .unwrap_or_default();
            // a record a `needs` entry names: given whole, or lent
            for (i, (entry, slot)) in needs.iter().zip(&entries).enumerate() {
                let Slot::Record(_) = slot else { continue };
                let t::Entry::Perm {
                    ty,
                    mode,
                    explicit: Some(l),
                } = entry
                else {
                    return unsupported(
                        e.node,
                        "a permission record in `needs` not written at the call",
                    );
                };
                let local = t::Expr {
                    node: e.node,
                    ty: *ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Local(*l),
                };
                let fields = match mode {
                    t::Mode::Val => self.unpack_record(&local)?,
                    m => self.borrowed_record(
                        &t::Expr {
                            node: e.node,
                            ty: *ty,
                            role: t::Role::Term,
                            kind: t::ExprKind::Borrow {
                                mode: *m,
                                place: Box::new(local),
                            },
                        },
                        true,
                    )?,
                };
                need_records.insert(i, fields);
            }
            let slots = self
                .tys
                .env
                .steps
                .get(self.tys.d.path_of(callee.item))
                .map(|s| s.params.clone())
                .unwrap_or_default();
            for (i, arg) in args.iter().enumerate() {
                if matches!(slots.get(i), Some(Slot::Record(_)))
                    && matches!(arg.kind, t::ExprKind::Borrow { .. })
                {
                    lent.insert(i, self.borrowed_record(arg, false)?);
                    continue;
                }
                if matches!(slots.get(i), Some(Slot::Record(_))) {
                    let Some(local) = read_local(arg) else {
                        return unsupported(arg.node, "a permission record other than a local");
                    };
                    let fields = self.unpack_record(arg)?;
                    records.push(Bundle {
                        local,
                        fields,
                        ty: None,
                        linear: false,
                        lent: None,
                    });
                    continue;
                }
                if let Some(place) = self.permission_place(arg)? {
                    places.insert(i, place);
                }
            }
        }
        Call {
            places,
            lent,
            need_records,
            level: self.level,
            tys: &self.tys,
            st: self.st,
            names: &self.names,
            logical: &mut self.contract,
            perms: &mut self.seg.flow.perms,
            records,
            locals: self.locals,
            lets: &[],
            next_id: &mut self.next_id,
            fresh: &mut self.fresh,
        }
        .lower(e, binds)
    }
}

fn logical_term(
    tys: &Types<'_>,
    scope: &mut logic::Scope,
    lets: &[(String, c::TmTree)],
    e: &t::Expr,
) -> R<c::TmTree> {
    let t = tys.term(e, scope)?;
    Ok(match lets.is_empty() {
        true => t,
        false => super::search::record_fields(&holes::subst_under(&t, lets)),
    })
}
