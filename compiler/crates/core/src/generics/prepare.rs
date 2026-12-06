//! Private decomposition of generic core checking. Template bodies are checked
//! once under opaque parameters; call signatures come only from validated
//! declarations. This is not the representation used for runtime compilation.
use super::environment::{Environment, Scope};
use super::substitute::{Substitution, abstract_indices, index_variables};
use super::{calls, declarations, matching, termination};
use crate::syntax::*;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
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
    names: BTreeSet<String>,
    serial: usize,
    shapes: Vec<(Ty, String)>,
    projections: Vec<(Ty, String)>,
}
impl Builder<'_> {
    fn fresh(&mut self) -> String {
        loop {
            let n = format!("$checked generic {}", self.serial);
            self.serial += 1;
            if self.names.insert(n.clone()) {
                return n;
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
        let mut f = f.clone();
        for p in f.params.iter_mut().chain(&mut f.needs) {
            p.ty = self.ty(scope, rename, &p.ty)?;
        }
        for (_, t) in &mut f.gives {
            *t = self.ty(scope, rename, t)?;
        }
        f.ret = self.ty(scope, rename, &f.ret)?;
        Ok(f)
    }
    fn call(
        &mut self,
        scope: &Scope,
        rename: &Substitution,
        target: &CallTarget,
    ) -> Result<String> {
        let resolved = calls::resolve(&mut self.env, scope, target)?;
        if resolved.logical {
            return Err("logical functions have no runtime entry".into());
        }
        let mut f = self.signature(scope, rename, &resolved.signature)?;
        f.body = None;
        // Repeated addresses in the same evidence context have one identity;
        // distinct ordinary instances retain distinct identities.
        let identity = rename.target(target);
        if let Some((name, _, _)) = self.out.calls.iter().find(|(name, t, _)| {
            *t == identity
                && self.out.program.fn_(name).is_some_and(|old| {
                    let mut f = f.clone();
                    f.name = name.clone();
                    *old == f
                })
        }) {
            return Ok(name.clone());
        }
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
        Ok(name)
    }
    fn operand(&mut self, scope: &Scope, rename: &Substitution, o: &Operand) -> Result<Operand> {
        Ok(match o {
            Operand::FnInstance(t) => Operand::FnAddr(self.call(scope, rename, t)?),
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
            RVal::Unary(op, o) => RVal::Unary(*op, self.operand(scope, rename, o)?),
            RVal::Prim(n, a, b) => RVal::Prim(
                n.clone(),
                self.operand(scope, rename, a)?,
                self.operand(scope, rename, b)?,
            ),
            RVal::Call(n, args, ls, gs) => RVal::Call(
                n.clone(),
                self.args(scope, rename, args)?,
                ls.clone(),
                gs.clone(),
            ),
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
            Stmt::HoldCall(x, n, args, ls, gs) => Stmt::HoldCall(
                x.clone(),
                n.clone(),
                self.args(scope, rename, args)?,
                ls.clone(),
                gs.clone(),
            ),
            Stmt::HoldCallInstance(name, target, args, needs, gives) => Stmt::HoldCall(
                name.clone(),
                self.call(scope, rename, target)?,
                self.args(scope, rename, args)?,
                needs.clone(),
                gives.clone(),
            ),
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
            _ => s.clone(),
        })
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
        // All signatures used by this body are interpreted in its declared
        // evidence context. Other bodies get their own independent unit.
        for declared in &self.env.program.fns {
            let mut header = self.signature(&scope, &rename, declared)?;
            header.body = None;
            // The ordinary unit checks the exported definition and its body.
            // This private callee header retains foreign signature rules but
            // is not a second request to publish a bodyless export.
            if matches!(header.linkage, Linkage::Export(_)) {
                header.linkage = Linkage::C;
            }
            self.out.program.fns.push(header);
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
    let mut names = BTreeSet::new();
    fn strings(v: serde_json::Value, names: &mut BTreeSet<String>) {
        match v {
            serde_json::Value::String(s) => {
                names.insert(s);
            }
            serde_json::Value::Array(xs) => {
                for v in xs {
                    strings(v, names);
                }
            }
            serde_json::Value::Object(xs) => {
                for (n, v) in xs {
                    names.insert(n);
                    strings(v, names);
                }
            }
            _ => {}
        }
    }
    strings(
        serde_json::to_value(program).map_err(|e| e.to_string())?,
        &mut names,
    );
    let mut prepared = program.clone();
    prepared.generics = GenericDeclarations::default();
    prepared.fns.clear();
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
        names,
        serial: 0,
        shapes: vec![],
        projections: vec![],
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
    let new_builder = || Builder {
        env: Environment::new(program),
        out: base.out.clone(),
        names: base.names.clone(),
        serial: base.serial,
        shapes: base.shapes.clone(),
        projections: base.projections.clone(),
    };
    let mut b = new_builder();
    for (index, f) in program.fns.iter().enumerate() {
        let mut f = b.signature(&scope, &rename, f)?;
        f.body = f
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
            let mut b = new_builder();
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
