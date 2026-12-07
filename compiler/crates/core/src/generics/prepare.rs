//! Private decomposition of generic core checking. Template bodies are checked
//! once under opaque parameters; call signatures come only from validated
//! declarations. This is not the representation used for runtime compilation.
use super::environment::{Environment, Scope, exist_bounds};
use super::substitute::{Substitution, abstract_indices, index_variables};
use super::{calls, declarations, matching, termination};
use crate::intern::FxMap;
use crate::syntax::*;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
const CHECKED_NAME_PREFIX: &str = "$checked generic ";
#[derive(Clone)]
pub(crate) struct Prepared {
    pub program: Program,
    pub abstract_types: Vec<TypeParameter>,
    pub discard_types: Vec<(String, bool)>,
    /// Formal index binders of private shape declarations. Their values
    /// come from each type application; they never become part of its name.
    pub shape_slots: BTreeMap<String, Vec<String>>,
    /// Kept with each generated signature, never guessed from a name/layout.
    pub calls: Vec<(String, CallTarget, calls::ResolvedCall)>,
    pub bodies: Vec<(crate::source_fact_scope::Declaration, usize)>,
}
struct Builder<'p> {
    env: Environment<'p>,
    out: Prepared,
    reserved: &'p BTreeSet<usize>,
    serial: usize,
    shapes: Vec<(Ty, String)>,
    projections: Vec<(Ty, String)>,
    /// Trait value types: each prepared identity is one abstract type.
    exists: Vec<(Ty, String)>,
    /// A private unit sees ordinary callees through their declarations.
    ordinary: Option<&'p FxMap<&'p str, &'p FnDecl>>,
    imported: BTreeSet<&'p str>,
    /// Every builder lowers bodies in exactly one evidence context.
    instances: FxMap<CallTarget, String>,
    /// The abstract types of the destructures being prepared.
    hidden: BTreeSet<String>,
}
impl Builder<'_> {
    fn fresh(&mut self) -> String {
        loop {
            let serial = self.serial;
            self.serial += 1;
            if !self.reserved.contains(&serial) {
                return format!("{CHECKED_NAME_PREFIX}{serial}");
            }
        }
    }
    fn preserve_scope_role(&mut self, original: &str, prepared: &str) {
        for (enter, exit) in &self.env.program.scopes {
            if enter == original || exit == original {
                self.out.program.scopes.push((
                    if enter == original {
                        prepared.into()
                    } else {
                        enter.clone()
                    },
                    if exit == original {
                        prepared.into()
                    } else {
                        exit.clone()
                    },
                ));
            }
        }
    }
    fn ty(&mut self, scope: &Scope, rename: &Substitution, t: &Ty) -> Result<Ty> {
        self.env.well_formed(scope, t)?;
        let t = self.env.normalize(scope, t)?;
        Ok(match &t {
            Ty::Param(_) => rename.ty(&t),
            Ty::Apply(n, _, _) => {
                let (shape, arguments) = abstract_indices(&t);
                let identity = rename.ty(&shape);
                let actual = || {
                    arguments
                        .iter()
                        .map(|(_, term)| term.clone())
                        .collect::<Vec<_>>()
                };
                if let Some((_, name)) = self.shapes.iter().find(|(u, _)| *u == identity) {
                    return Ok(shape_type(name.clone(), &actual()));
                }
                let name = self.fresh();
                self.shapes.push((identity, name.clone()));
                let slots: Vec<_> = arguments.iter().map(|_| self.fresh()).collect();
                let formal = Substitution {
                    indices: arguments
                        .iter()
                        .map(|(n, _)| n.clone())
                        .zip(slots.iter().cloned().map(Term::Var))
                        .collect(),
                    ..Default::default()
                };
                let formal_shape = formal.ty(&shape);
                let classes = self.env.classes(scope, &formal_shape)?;
                let Ty::Apply(_, formal_args, formal_indices) = formal_shape else {
                    unreachable!()
                };
                if !slots.is_empty() {
                    self.out.shape_slots.insert(name.clone(), slots);
                }
                self.out.discard_types.push((name.clone(), classes.discard));
                if let Some(d) = self
                    .env
                    .program
                    .generics
                    .structs
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
                    let subst = Substitution {
                        types: d
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(formal_args.clone())
                            .collect(),
                        indices: d
                            .indices
                            .iter()
                            .cloned()
                            .zip(formal_indices.clone())
                            .collect(),
                    };
                    let mut definition = d.definition.clone();
                    definition.name = name.clone();
                    definition.copy = classes.copy;
                    definition.plain = classes.plain;
                    definition.fields = d
                        .definition
                        .fields
                        .iter()
                        .map(|(n, t)| {
                            let t = subst.ty(t);
                            if !matches!(t, Ty::Perm(..)) && has_indices(&t) {
                                let mut variables = BTreeSet::new();
                                index_variables(&t, &mut variables);
                                if d.definition.fields.iter().any(|(field, _)| variables.contains(field)) {
                                    return Err("a runtime field indexed by a sibling requires dependent runtime field state".into());
                                }
                            }
                            Ok((n.clone(), self.ty(scope, rename, &t)?))
                        })
                        .collect::<Result<_>>()?;
                    definition.invariants = d
                        .definition
                        .invariants
                        .iter()
                        .map(|t| subst.term(t))
                        .collect();
                    self.out.program.structs.push(definition);
                } else if let Some(d) = self
                    .env
                    .program
                    .generics
                    .enums
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
                    let subst = Substitution {
                        types: d
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(formal_args.clone())
                            .collect(),
                        indices: d.indices.iter().cloned().zip(formal_indices).collect(),
                    };
                    let mut definition = d.definition.clone();
                    definition.name = name.clone();
                    definition.copy = classes.copy;
                    definition.plain = classes.plain;
                    definition.variants = d
                        .definition
                        .variants
                        .iter()
                        .map(|(n, ts)| {
                            Ok((
                                n.clone(),
                                ts.iter()
                                    .map(|t| self.ty(scope, rename, &subst.ty(t)))
                                    .collect::<Result<_>>()?,
                            ))
                        })
                        .collect::<Result<_>>()?;
                    self.out.program.enums.push(definition);
                } else {
                    return Err(format!("unknown generic aggregate {n}"));
                }
                shape_type(name, &actual())
            }
            Ty::Assoc(..) => {
                if has_indices(&t) {
                    return Err(
                        "indexed associated projections require explicit shape slots".into(),
                    );
                }
                let identity = rename.ty(&t);
                if let Some((_, name)) = self.projections.iter().find(|(u, _)| *u == identity) {
                    return Ok(Ty::Param(name.clone()));
                }
                let classes = self.env.classes(scope, &t)?;
                let name = self.fresh();
                self.projections.push((identity, name.clone()));
                self.out.abstract_types.push(TypeParameter {
                    name: name.clone(),
                    copy: classes.copy,
                    discard: classes.discard,
                });
                Ty::Param(name)
            }
            Ty::Exist(..) => {
                // A trait value type is an abstract type to the body checker:
                // construction and destructuring are prepared below.
                let identity = rename.ty(&t);
                if let Some((_, name)) = self.exists.iter().find(|(u, _)| *u == identity) {
                    return Ok(Ty::Param(name.clone()));
                }
                let classes = self.env.classes(scope, &t)?;
                let name = self.fresh();
                self.exists.push((identity, name.clone()));
                self.out.abstract_types.push(TypeParameter {
                    name: name.clone(),
                    copy: false,
                    discard: classes.discard,
                });
                Ty::Param(name)
            }
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.ty(scope, rename, u)?)),
            Ty::Array(u, n) => Ty::Array(Box::new(self.ty(scope, rename, u)?), *n),
            Ty::Slice(u) => Ty::Slice(Box::new(self.ty(scope, rename, u)?)),
            Ty::Ref(i, m, u) => Ty::Ref(i.clone(), *m, Box::new(self.ty(scope, rename, u)?)),
            Ty::FnPtr(ps, r) => Ty::FnPtr(
                ps.iter()
                    .map(|(m, t)| Ok((*m, self.ty(scope, rename, t)?)))
                    .collect::<Result<_>>()?,
                Box::new(self.ty(scope, rename, r)?),
            ),
            Ty::ExternFn(ps, r) => Ty::ExternFn(
                ps.iter()
                    .map(|t| self.ty(scope, rename, t))
                    .collect::<Result<_>>()?,
                Box::new(self.ty(scope, rename, r)?),
            ),
            _ => t,
        })
    }
    fn signature(&mut self, scope: &Scope, rename: &Substitution, f: &FnDecl) -> Result<FnDecl> {
        let mut f = Substitution::default().signature(f);
        for p in f.params.iter_mut().chain(&mut f.needs) {
            p.ty = self.ty(scope, rename, &p.ty)?;
        }
        for (_, t) in &mut f.gives {
            *t = self.ty(scope, rename, t)?;
        }
        f.ret = self.ty(scope, rename, &f.ret)?;
        Ok(f)
    }

    fn import_ordinary(&mut self, scope: &Scope, rename: &Substitution, name: &str) -> Result<()> {
        let Some(declaration) = self
            .ordinary
            .and_then(|ordinary| ordinary.get(name))
            .copied()
        else {
            return Ok(());
        };
        if self.imported.insert(&declaration.name) {
            let mut header = self.signature(scope, rename, declaration)?;
            // The ordinary unit checks publication and the exported definition.
            if matches!(header.linkage, Linkage::Export(_)) {
                header.linkage = Linkage::C;
            }
            self.out.program.fns.push(header);
        }
        Ok(())
    }
    fn call(
        &mut self,
        scope: &Scope,
        rename: &Substitution,
        target: &CallTarget,
    ) -> Result<String> {
        // Keyed by the renamed target: two destructures may reuse a name.
        if let Some(name) = self.instances.get(&rename.target(target)) {
            return Ok(name.clone());
        }
        let resolved = calls::resolve(&mut self.env, scope, target)?;
        if resolved.logical {
            return Err("logical functions have no runtime entry".into());
        }
        let mut f = self.signature(scope, rename, &resolved.signature)?;
        // Repeated addresses in the same evidence context have one identity;
        // distinct ordinary instances retain distinct identities.
        let identity = rename.target(target);
        let name = self.fresh();
        f.name = name.clone();
        let original = match &resolved.origin {
            calls::Origin::Function(n) => n.clone(),
            calls::Origin::AbstractMember(a, n) => format!("{}::{n}", a.name),
            calls::Origin::Implementation {
                implementation,
                member,
                ..
            } => format!("{implementation}::{member}"),
        };
        self.preserve_scope_role(&original, &name);
        self.out.program.fns.push(f);
        self.out.calls.push((name.clone(), identity, resolved));
        self.instances.insert(rename.target(target), name.clone());
        Ok(name)
    }
    fn operand(&mut self, scope: &Scope, rename: &Substitution, o: &Operand) -> Result<Operand> {
        Ok(match o {
            Operand::FnInstance(t) => {
                // gen.any.fn-address
                if !self.hidden.is_empty() {
                    let (CallTarget::Function(_, types, _) | CallTarget::Member(_, _, types, _)) =
                        rename.target(t);
                    let mut vs = BTreeSet::new();
                    if let CallTarget::Member(app, ..) = rename.target(t) {
                        super::substitute::type_variables(&app.receiver, &mut vs);
                        for t in &app.types {
                            super::substitute::type_variables(t, &mut vs);
                        }
                    }
                    for t in &types {
                        super::substitute::type_variables(t, &mut vs);
                    }
                    if vs.iter().any(|v| self.hidden.contains(v)) {
                        return Err("the address of a function instance that mentions a type introduced by a destructure (gen.any.fn-address)".into());
                    }
                }
                Operand::FnAddr(self.call(scope, rename, t)?)
            }
            Operand::FnAddr(name) => {
                self.import_ordinary(scope, rename, name)?;
                o.clone()
            }
            _ => o.clone(),
        })
    }
    fn args(&mut self, scope: &Scope, rename: &Substitution, args: &[Arg]) -> Result<Vec<Arg>> {
        args.iter()
            .map(|a| {
                Ok(match a {
                    Arg::Val(o) => Arg::Val(self.operand(scope, rename, o)?),
                    _ => a.clone(),
                })
            })
            .collect()
    }
    fn rval(&mut self, scope: &Scope, rename: &Substitution, r: &RVal) -> Result<RVal> {
        Ok(match r {
            RVal::Instance(t, args, ls, gs) => RVal::Call(
                self.call(scope, rename, t)?,
                self.args(scope, rename, args)?,
                ls.clone(),
                gs.clone(),
            ),
            RVal::Construct(t, fs) => {
                let t = self.ty(scope, rename, t)?;
                let fields = fs
                    .iter()
                    .map(|(n, o)| Ok((n.clone(), self.operand(scope, rename, o)?)))
                    .collect::<Result<_>>()?;
                match t {
                    Ty::Named(n) => RVal::Struct(n, fields),
                    t @ Ty::Indexed(..) => RVal::Construct(t, fields),
                    _ => return Err("construction requires a struct type".into()),
                }
            }
            RVal::Variant(t, v, os) => {
                let t = self.ty(scope, rename, t)?;
                let operands = os
                    .iter()
                    .map(|o| self.operand(scope, rename, o))
                    .collect::<Result<_>>()?;
                match t {
                    Ty::Named(n) => RVal::Enum(n, v.clone(), operands),
                    t @ Ty::Indexed(..) => RVal::Variant(t, v.clone(), operands),
                    _ => return Err("a generic variant requires an enum type".into()),
                }
            }
            RVal::Use(o) => RVal::Use(self.operand(scope, rename, o)?),
            RVal::ExistIntro(t, ws, o) => {
                // gen.any.construct
                self.env.well_formed(scope, t)?;
                let t = self.env.normalize(scope, t)?;
                let Ty::Exist(binders, bounds, body) = &t else {
                    return Err("the constructor of a trait value needs a trait value type".into());
                };
                if ws.len() != binders.len() {
                    return Err("a trait value is built with one witness for each binder".into());
                }
                for w in ws {
                    self.env.well_formed(scope, w)?;
                }
                let ws = ws
                    .iter()
                    .map(|w| self.env.normalize(scope, w))
                    .collect::<Result<Vec<_>>>()?;
                let witnesses = self.env.arguments(scope, binders, &ws)?;
                for b in exist_bounds(bounds) {
                    self.env.evidence(scope, &witnesses.application(&b))?;
                }
                let content = self.env.normalize(scope, &witnesses.ty(body))?;
                RVal::ExistPacked(
                    self.ty(scope, rename, &t)?,
                    self.ty(scope, rename, &content)?,
                    self.operand(scope, rename, o)?,
                )
            }
            RVal::ExistPacked(..) => return Err("a prepared trait value in unprepared core".into()),
            RVal::Unary(op, o) => RVal::Unary(*op, self.operand(scope, rename, o)?),
            RVal::Prim(n, a, b) => RVal::Prim(
                n.clone(),
                self.operand(scope, rename, a)?,
                self.operand(scope, rename, b)?,
            ),
            RVal::Call(n, args, ls, gs) => {
                self.import_ordinary(scope, rename, n)?;
                RVal::Call(
                    n.clone(),
                    self.args(scope, rename, args)?,
                    ls.clone(),
                    gs.clone(),
                )
            }
            RVal::CallPtr(o, args) => RVal::CallPtr(
                self.operand(scope, rename, o)?,
                self.args(scope, rename, args)?,
            ),
            RVal::Struct(n, fs) => RVal::Struct(
                n.clone(),
                fs.iter()
                    .map(|(n, o)| Ok((n.clone(), self.operand(scope, rename, o)?)))
                    .collect::<Result<_>>()?,
            ),
            RVal::Enum(n, v, os) => RVal::Enum(
                n.clone(),
                v.clone(),
                os.iter()
                    .map(|o| self.operand(scope, rename, o))
                    .collect::<Result<_>>()?,
            ),
            RVal::EmptyArray(t) => RVal::EmptyArray(self.ty(scope, rename, t)?),
            RVal::ArrayRepeat(o, n) => RVal::ArrayRepeat(self.operand(scope, rename, o)?, *n),
            RVal::Array(os) => RVal::Array(
                os.iter()
                    .map(|o| self.operand(scope, rename, o))
                    .collect::<Result<_>>()?,
            ),
            _ => r.clone(),
        })
    }
    fn case_arms(
        &mut self,
        scope: &Scope,
        rename: &Substitution,
        arms: &[Arm],
    ) -> Result<Vec<Arm>> {
        arms.iter()
            .map(|a| {
                Ok(Arm {
                    body: self.statement(scope, rename, &a.body)?,
                    ..a.clone()
                })
            })
            .collect::<Result<_>>()
    }

    fn statement(&mut self, scope: &Scope, rename: &Substitution, s: &Stmt) -> Result<Stmt> {
        Ok(match s {
            Stmt::Block(ss) => Stmt::Block(
                ss.iter()
                    .map(|s| self.statement(scope, rename, s))
                    .collect::<Result<_>>()?,
            ),
            Stmt::Var(n, t) => Stmt::Var(n.clone(), self.ty(scope, rename, t)?),
            Stmt::Assign(p, r) => Stmt::Assign(p.clone(), self.rval(scope, rename, r)?),
            Stmt::Ite(o, a, b) => Stmt::Ite(
                self.operand(scope, rename, o)?,
                Box::new(self.statement(scope, rename, a)?),
                Box::new(self.statement(scope, rename, b)?),
            ),
            Stmt::CaseE(o, arms) => Stmt::CaseE(
                self.operand(scope, rename, o)?,
                self.case_arms(scope, rename, arms)?,
            ),
            Stmt::CasePlace(mode, p, arms) => {
                Stmt::CasePlace(*mode, p.clone(), self.case_arms(scope, rename, arms)?)
            }
            Stmt::Loop(n, b) => Stmt::Loop(n.clone(), Box::new(self.statement(scope, rename, b)?)),
            Stmt::ReturnPlace(p, gs) => Stmt::ReturnPlace(p.clone(), gs.clone()),
            Stmt::Ret(o, gs) => Stmt::Ret(self.operand(scope, rename, o)?, gs.clone()),
            Stmt::Assert(o) => Stmt::Assert(self.operand(scope, rename, o)?),
            Stmt::Store(n, o, k) => {
                Stmt::Store(n.clone(), self.operand(scope, rename, o)?, k.clone())
            }
            Stmt::Step(name, ..) => {
                self.import_ordinary(scope, rename, name)?;
                s.clone()
            }
            Stmt::HoldCall(x, n, args, ls, gs) => {
                self.import_ordinary(scope, rename, n)?;
                Stmt::HoldCall(
                    x.clone(),
                    n.clone(),
                    self.args(scope, rename, args)?,
                    ls.clone(),
                    gs.clone(),
                )
            }
            Stmt::HoldCallInstance(name, target, args, needs, gives) => Stmt::HoldCall(
                name.clone(),
                self.call(scope, rename, target)?,
                self.args(scope, rename, args)?,
                needs.clone(),
                gives.clone(),
            ),
            Stmt::Enter(_, enter, _, _) => {
                self.import_ordinary(scope, rename, enter)?;
                if let Some((_, exit)) = self
                    .env
                    .program
                    .scopes
                    .iter()
                    .find(|(start, _)| start == enter)
                {
                    self.import_ordinary(scope, rename, exit)?;
                }
                s.clone()
            }
            Stmt::EnterInstance(value, enter, exit, place, binds) => {
                calls::check_scope_pair(self.env.program, enter, exit)?;
                let begin = self.call(scope, rename, enter)?;
                let finish = self.call(scope, rename, exit)?;
                // One enter application can be used by multiple lexical
                // scopes, each with its own key bound to its exit signature.
                let mut header = self
                    .out
                    .program
                    .fn_(&begin)
                    .ok_or("missing enter signature")?
                    .clone();
                let local_begin = self.fresh();
                header.name = local_begin.clone();
                self.out.program.fns.push(header);
                self.out.program.scopes.push((local_begin.clone(), finish));
                Stmt::Enter(value.clone(), local_begin, place.clone(), binds.clone())
            }
            Stmt::ExistOpen(t, names, x, src, body) => {
                let src = ExistSource::Value(src.clone());
                self.exist_open(scope, rename, t, names, x, &src, body)?
            }
            Stmt::ExistOpenAt(t, names, x, m, p, body) => {
                let src = ExistSource::Held(*m, p.clone());
                self.exist_open(scope, rename, t, names, x, &src, body)?
            }
            Stmt::ExistOpened(..) => return Err("a prepared destructure in unprepared core".into()),
            _ => s.clone(),
        })
    }
    /// gen.any.destructure, gen.any.destructure.fresh: the names become new
    /// abstract types bounded as the binders, for the block only. The body
    /// checker is told every prepared type that mentions them (gen.any.scope).
    #[allow(clippy::too_many_arguments)]
    fn exist_open(
        &mut self,
        scope: &Scope,
        rename: &Substitution,
        t: &Ty,
        names: &[String],
        x: &str,
        src: &ExistSource,
        body: &Stmt,
    ) -> Result<Stmt> {
        self.env.well_formed(scope, t)?;
        let t = self.env.normalize(scope, t)?;
        let Ty::Exist(binders, bounds, content) = &t else {
            return Err("a destructure needs a trait value".into());
        };
        if names.len() != binders.len() {
            return Err("a destructure names one type for each binder".into());
        }
        let mut seen = BTreeSet::new();
        if !names.iter().all(|n| seen.insert(n)) {
            return Err("a destructure introduces each name once".into());
        }
        for n in names {
            if scope.parameters.iter().any(|p| p.name == *n) {
                return Err(format!(
                    "{n} is already a type in scope; a destructure introduces new names"
                ));
            }
        }
        let opened = Substitution {
            types: binders
                .iter()
                .zip(names)
                .map(|(b, n)| (b.name.clone(), Ty::Param(n.clone())))
                .collect(),
            ..Default::default()
        };
        let parameters: Vec<_> = binders
            .iter()
            .zip(names)
            .map(|(b, n)| TypeParameter {
                name: n.clone(),
                ..b.clone()
            })
            .collect();
        let bounds: Vec<_> = bounds
            .iter()
            .map(|b| ExistBound {
                name: b.name.clone(),
                receiver: opened.ty(&b.receiver),
                types: b.types.iter().map(|t| opened.ty(t)).collect(),
            })
            .collect();
        let inner = scope.enter_exist(&parameters, &bounds);
        let mut inner_rename = rename.clone();
        let mut abstracts = Vec::with_capacity(parameters.len());
        for p in &parameters {
            let name = self.fresh();
            inner_rename
                .types
                .insert(p.name.clone(), Ty::Param(name.clone()));
            self.out.abstract_types.push(TypeParameter {
                name: name.clone(),
                ..p.clone()
            });
            abstracts.push(name);
        }
        let exist = self.ty(scope, rename, &t)?;
        let content = self.ty(&inner, &inner_rename, &opened.ty(content))?;
        let src = match src {
            ExistSource::Value(o) => ExistSource::Value(self.operand(scope, rename, o)?),
            ExistSource::Held(m, p) => ExistSource::Held(*m, p.clone()),
        };
        let added: Vec<String> = abstracts
            .iter()
            .filter(|a| self.hidden.insert((*a).clone()))
            .cloned()
            .collect();
        let body = self.statement(&inner, &inner_rename, body);
        for a in added {
            self.hidden.remove(&a);
        }
        let body = body?;
        let mentions = |identity: &Ty| {
            let mut vs = BTreeSet::new();
            super::substitute::type_variables(identity, &mut vs);
            abstracts.iter().any(|a| vs.contains(a))
        };
        let mut scoped = abstracts.clone();
        for (identity, name) in self
            .shapes
            .iter()
            .chain(&self.projections)
            .chain(&self.exists)
        {
            if mentions(identity) {
                scoped.push(name.clone());
            }
        }
        Ok(Stmt::ExistOpened(
            exist,
            content,
            scoped,
            x.to_string(),
            src,
            Box::new(body),
        ))
    }
    fn body(&mut self, parent: &Scope, m: &GenericFnDecl, original: &str) -> Result<()> {
        if m.definition.body.is_none() {
            return Ok(());
        }
        let scope = calls::member_scope(parent, m);
        let mut rename = Substitution::default();
        for p in &scope.parameters {
            let name = self.fresh();
            rename.types.insert(p.name.clone(), Ty::Param(name.clone()));
            self.out
                .abstract_types
                .push(TypeParameter { name, ..p.clone() });
        }
        let mut f = self.signature(&scope, &rename, &m.definition)?;
        f.name = self.fresh();
        self.preserve_scope_role(original, &f.name);
        f.body = m
            .definition
            .body
            .as_ref()
            .map(|s| self.statement(&scope, &rename, s))
            .transpose()?;
        self.out.program.fns.push(f);
        Ok(())
    }
}
fn shape_type(name: String, indices: &[Term]) -> Ty {
    if indices.is_empty() {
        Ty::Named(name)
    } else {
        Ty::Indexed(name, indices.to_vec())
    }
}

fn has_indices(t: &Ty) -> bool {
    match t {
        Ty::Apply(_, ts, is) => !is.is_empty() || ts.iter().any(has_indices),
        Ty::Assoc(_, s, ts, is, _, js) => {
            !is.is_empty() || !js.is_empty() || has_indices(s) || ts.iter().any(has_indices)
        }
        Ty::Indexed(_, is) => !is.is_empty(),
        Ty::Perm(..) | Ty::Ref(..) => true,
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => has_indices(t),
        Ty::FnPtr(ps, r) => has_indices(r) || ps.iter().any(|(_, t)| has_indices(t)),
        Ty::ExternFn(ps, r) => has_indices(r) || ps.iter().any(has_indices),
        _ => false,
    }
}
pub(crate) fn prepare(program: &Program) -> Result<Vec<Prepared>> {
    matching::check_coherence(&program.generics.impls)?;
    termination::check(program)?;
    super::instantiation::check(program)?;
    declarations::check(program)?;
    // Generated names use only unescaped ASCII. Reserve occurrences of that
    // spelling anywhere in the serialized input without building a JSON tree
    // or retaining unrelated identifiers.
    let serialized = serde_json::to_vec(program).map_err(|e| e.to_string())?;
    let reserved = serialized
        .split(|byte| *byte == b'"')
        .filter_map(|part| {
            let suffix = part.strip_prefix(CHECKED_NAME_PREFIX.as_bytes())?;
            std::str::from_utf8(suffix).ok()?.parse().ok()
        })
        .collect();
    drop(serialized);
    let mut ordinary = FxMap::default();
    for declaration in &program.fns {
        ordinary
            .entry(declaration.name.as_str())
            .or_insert(declaration);
    }
    let prepared = Program {
        logical_definitions: program.logical_definitions.clone(),
        generics: GenericDeclarations::default(),
        target: program.target,
        type_exports: program.type_exports.clone(),
        structs: program.structs.clone(),
        enums: program.enums.clone(),
        perms: program.perms.clone(),
        fns: vec![],
        scopes: program.scopes.clone(),
        statics: program.statics.clone(),
    };
    let mut base = Builder {
        env: Environment::new(program),
        out: Prepared {
            program: prepared,
            abstract_types: vec![],
            discard_types: vec![],
            shape_slots: BTreeMap::new(),
            calls: vec![],
            bodies: vec![],
        },
        reserved: &reserved,
        serial: 0,
        shapes: vec![],
        projections: vec![],
        exists: vec![],
        hidden: BTreeSet::new(),
        ordinary: None,
        imported: BTreeSet::new(),
        instances: FxMap::default(),
    };
    let scope = Scope::default();
    let rename = Substitution::default();
    // A closed declaration can contain a generic application. Its field and
    // every use of that field must refer to the same prepared shape.
    for (i, decl) in program.structs.iter().enumerate() {
        for (j, (_, ty)) in decl.fields.iter().enumerate() {
            let ty = base.ty(&scope, &rename, ty)?;
            base.out.program.structs[i].fields[j].1 = ty;
        }
    }
    for (i, decl) in program.enums.iter().enumerate() {
        for (j, (_, fields)) in decl.variants.iter().enumerate() {
            for (k, ty) in fields.iter().enumerate() {
                let ty = base.ty(&scope, &rename, ty)?;
                base.out.program.enums[i].variants[j].1[k] = ty;
            }
        }
    }
    // Each abstract body starts with the same closed declarations and shape
    // identities. Its abstract parameters and call evidence stay private.
    let new_builder = |ordinary| Builder {
        env: Environment::new(program),
        out: base.out.clone(),
        reserved: base.reserved,
        serial: base.serial,
        shapes: base.shapes.clone(),
        projections: base.projections.clone(),
        exists: base.exists.clone(),
        ordinary,
        imported: BTreeSet::new(),
        instances: FxMap::default(),
        hidden: BTreeSet::new(),
    };
    let mut b = new_builder(None);
    for (index, definition) in program.fns.iter().enumerate() {
        let mut f = b.signature(&scope, &rename, definition)?;
        f.body = definition
            .body
            .as_ref()
            .map(|s| b.statement(&scope, &rename, s))
            .transpose()?;
        b.out.bodies.push((
            crate::source_fact_scope::Declaration::Ordinary(index),
            b.out.program.fns.len(),
        ));
        b.out.program.fns.push(f);
    }
    let mut units = vec![b.out];
    let mut body = |parent: &Scope, m: &GenericFnDecl, original: &str, source| -> Result<()> {
        if m.definition.body.is_some() {
            let mut b = new_builder(Some(&ordinary));
            b.body(parent, m, original)?;
            b.out.bodies.push((source, b.out.program.fns.len() - 1));
            units.push(b.out);
        }
        Ok(())
    };
    use crate::source_fact_scope::Declaration;
    for (index, f) in program.generics.functions.iter().enumerate() {
        body(&scope, f, &f.definition.name, Declaration::Function(index))?;
    }
    for (declaration, t) in program.generics.traits.iter().enumerate() {
        for (member, m) in t.members.iter().enumerate() {
            body(
                &declarations::trait_scope(t),
                m,
                &format!("{}::{}", t.name, m.definition.name),
                Declaration::TraitMember {
                    declaration,
                    member,
                },
            )?;
        }
    }
    for (declaration, d) in program.generics.impls.iter().enumerate() {
        for (member, m) in d.members.iter().enumerate() {
            body(
                &declarations::impl_scope(d),
                m,
                &format!("{}::{}", d.name, m.definition.name),
                Declaration::ImplMember {
                    declaration,
                    member,
                },
            )?;
        }
    }
    Ok(units)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn a_template_prepares_each_used_signature_once() {
        let function = |name: &str, body| {
            json!({
                "name": name, "params": [], "lparams": [], "needs": [], "needs_p": [],
                "ret": "Unit", "gives": [], "gives_p": [], "body": body
            })
        };
        let ret = json!({"Ret": ["Unit", []]});
        let ordinary = json!({"Call": ["used", [], [], []]});
        let instance = json!({"Instance": [{"Function": ["callee", [], []]}, [], [], []]});
        let statements = |first, second| {
            json!({"Block": [
                {"Var": ["a", "Unit"]}, {"Assign": [{"Loc": "a"}, first]},
                {"Var": ["b", "Unit"]}, {"Assign": [{"Loc": "b"}, second]},
                ret
            ]})
        };
        let program = serde_json::from_value(json!({
            "structs": [], "enums": [], "perms": [],
            "fns": [function("used", ret.clone()), function("$checked generic 0", ret.clone())],
            "generics": {"functions": [
                {"definition": function("callee", statements(ordinary.clone(), ordinary))},
                {"definition": function("caller", statements(instance.clone(), instance))}
            ]}
        }))
        .unwrap();
        crate::check_program(&program).unwrap();
        let units = prepare(&program).unwrap();
        let callee = &units[1];
        assert_eq!(callee.program.fns.len(), 2);
        assert_eq!(callee.program.fns[0].name, "used");
        assert!(callee.program.fns[0].body.is_none());
        assert_ne!(callee.program.fns[1].name, "$checked generic 0");
        let caller = &units[2];
        assert_eq!(caller.program.fns.len(), 2);
        assert_eq!(caller.calls.len(), 1);
    }
}
