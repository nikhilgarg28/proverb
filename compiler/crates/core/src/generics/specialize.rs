//! Release compilation of checked templates. The source is held immutably for
//! the lifetime of this artifact. Checker preparation headers are never used
//! as executable definitions.
use super::calls::{self, Origin};
use super::environment::{Environment, Evidence, Scope};
use super::substitute::{Substitution, abstract_indices, index_variables, term_variables};
use crate::syntax::*;
use std::collections::{BTreeSet, VecDeque};

type Result<T> = std::result::Result<T, String>;
pub struct Specialized<'p> {
    original: &'p Program,
    program: Program,
}
impl<'p> Specialized<'p> {
    pub fn original(&self) -> &'p Program {
        self.original
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn new(original: &'p Program) -> Result<Self> {
        crate::check_program(original)?;
        let program = Builder::new(original, true)?.run()?;
        // An additional invariant check, not a source-to-core preservation
        // proof. The original generic body was independently checked above.
        crate::check_program(&program)?;
        Ok(Self { original, program })
    }
}
struct Builder<'p> {
    env: Environment<'p>,
    out: Program,
    names: BTreeSet<String>,
    serial: usize,
    instances: Vec<(CallTarget, String)>,
    shapes: Vec<(Ty, String)>,
    pending: VecDeque<FnDecl>,
    recheck_bodies: bool,
    /// Trait value types, each compiled as an enum with one variant per witness.
    exists: Vec<ExistLayout>,
    /// Destructures whose arms are made once every witness is known.
    opens: Vec<OpenSite>,
}
/// gen.any.compile, as decided for this implementation: a trait value is
/// its body and the identity of its witnesses, a tag here. Each destructure
/// is specialized for every witness the program constructs; there are
/// finitely many (`mono_witness` in spikes/any-lean).
struct ExistLayout {
    identity: Ty,
    name: String,
    witnesses: Vec<(Vec<Ty>, String, Ty)>,
}
struct OpenSite {
    exist: usize,
    names: Vec<String>,
    local: String,
    body: Stmt,
    arms: Vec<Arm>,
}
const OPEN_MARKER: &str = "$open site ";
/// Shared concrete-layout interning for both compilation strategies. This is
/// a transformation utility, not a checking token; callers must check the
/// original program before erasing any of its obligations.
pub struct LayoutBuilder<'p>(Builder<'p>);
impl<'p> LayoutBuilder<'p> {
    pub fn new(program: &'p Program) -> Result<Self> {
        let mut builder = Builder::new(program, false)?;
        builder.base()?;
        Ok(Self(builder))
    }
    pub fn ty(&mut self, ty: &Ty) -> Result<Ty> {
        self.0.ty(ty)
    }
    pub fn fresh(&mut self) -> String {
        self.0.fresh()
    }
    pub fn finish(self) -> Program {
        self.0.out
    }
}
pub(super) fn indexed(t: &Ty) -> bool {
    match t {
        Ty::Apply(_, ts, is) => !is.is_empty() || ts.iter().any(indexed),
        Ty::Assoc(_, s, ts, is, _, js) => {
            !is.is_empty() || !js.is_empty() || indexed(s) || ts.iter().any(indexed)
        }
        Ty::Indexed(_, is) => !is.is_empty(),
        Ty::Perm(..) | Ty::Ref(..) => true,
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) => indexed(t),
        Ty::FnPtr(ps, r) => indexed(r) || ps.iter().any(|(_, t)| indexed(t)),
        Ty::ExternFn(ps, r) => indexed(r) || ps.iter().any(indexed),
        _ => false,
    }
}

fn check_layout_slots<'a>(
    slots: &[String],
    fields: impl Iterator<Item = &'a Ty>,
    invariants: &[Term],
) -> Result<()> {
    if slots.is_empty() {
        return Ok(());
    }
    let mut variables = BTreeSet::new();
    for field in fields.filter(|ty| matches!(ty, Ty::Perm(..))) {
        index_variables(field, &mut variables);
    }
    for invariant in invariants {
        term_variables(invariant, &mut variables);
    }
    if slots.iter().any(|slot| variables.contains(slot)) {
        Err("runtime lowering of dependent fields or invariants needs shape slots".into())
    } else {
        Ok(())
    }
}
impl<'p> Builder<'p> {
    fn new(original: &'p Program, bodies: bool) -> Result<Self> {
        fn strings(v: serde_json::Value, names: &mut BTreeSet<String>) {
            match v {
                serde_json::Value::String(s) => {
                    names.insert(s);
                }
                serde_json::Value::Array(xs) => {
                    for x in xs {
                        strings(x, names);
                    }
                }
                serde_json::Value::Object(xs) => {
                    for (k, v) in xs {
                        names.insert(k);
                        strings(v, names);
                    }
                }
                _ => {}
            }
        }
        let mut names = BTreeSet::new();
        strings(
            serde_json::to_value(original).map_err(|e| e.to_string())?,
            &mut names,
        );
        let out = Program {
            logical_definitions: original.logical_definitions.clone(),
            target: original.target,
            scopes: original.scopes.clone(),
            statics: original.statics.clone(),
            type_exports: original.type_exports.clone(),
            structs: original.structs.clone(),
            enums: original.enums.clone(),
            perms: original.perms.clone(),
            generics: GenericDeclarations::default(),
            fns: vec![],
        };
        Ok(Self {
            env: Environment::new(original),
            out,
            names,
            serial: 0,
            instances: vec![],
            shapes: vec![],
            recheck_bodies: bodies,
            pending: if bodies {
                original.fns.clone().into()
            } else {
                VecDeque::new()
            },
            exists: vec![],
            opens: vec![],
        })
    }
    fn fresh(&mut self) -> String {
        loop {
            let name = format!("$instance {}", self.serial);
            self.serial += 1;
            if self.names.insert(name.clone()) {
                return name;
            }
        }
    }
    fn shape_type(&self, name: String, indices: &[Term]) -> Ty {
        let retained = self
            .out
            .generics
            .structs
            .iter()
            .any(|s| s.definition.name == name)
            || self
                .out
                .generics
                .enums
                .iter()
                .any(|s| s.definition.name == name);
        if retained {
            return Ty::Apply(name, Vec::new(), indices.to_vec());
        }
        if self
            .out
            .struct_(&name)
            .is_some_and(|s| s.representation != StructRepresentation::Ordinary)
        {
            Ty::Indexed(name, indices.to_vec())
        } else {
            Ty::Named(name)
        }
    }
    fn ty(&mut self, t: &Ty) -> Result<Ty> {
        let t = self.env.normalize(&Scope::default(), t)?;
        Ok(match &t {
            Ty::Param(n) => {
                return Err(format!(
                    "unresolved ordinary parameter {n} in release compilation"
                ));
            }
            Ty::Assoc(..) => {
                return Err("an associated type remains abstract in release compilation".into());
            }
            Ty::Apply(n, arguments, _) => {
                let nested = arguments.iter().any(indexed);
                let (identity, bindings) = abstract_indices(&t);
                let actual = bindings
                    .iter()
                    .map(|(_, arg)| arg.clone())
                    .collect::<Vec<_>>();
                let existing = self.shapes.iter().find(|(old, _)| *old == identity);
                if existing.is_none() || !bindings.is_empty() {
                    self.env.well_formed(&Scope::default(), &t)?;
                }
                if let Some((_, name)) = existing {
                    return Ok(self.shape_type(name.clone(), &actual));
                }
                let classes = self.env.classes(&Scope::default(), &t)?;
                let name = self.fresh();
                self.shapes.push((identity.clone(), name.clone()));
                let slots = bindings.iter().map(|_| self.fresh()).collect::<Vec<_>>();
                let formal = Substitution {
                    indices: bindings
                        .iter()
                        .map(|(n, _)| n.clone())
                        .zip(slots.iter().cloned().map(Term::Var))
                        .collect(),
                    ..Default::default()
                };
                let Ty::Apply(_, arguments, indices) = formal.ty(&identity) else {
                    unreachable!()
                };
                if let Some(d) = self
                    .env
                    .program
                    .generics
                    .structs
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
                    check_layout_slots(
                        &d.indices,
                        d.definition.fields.iter().map(|(_, ty)| ty),
                        &d.definition.invariants,
                    )?;
                    let subst = Substitution {
                        types: d
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(arguments.clone())
                            .collect(),
                        indices: d.indices.iter().cloned().zip(indices.clone()).collect(),
                    };
                    let mut definition = d.definition.clone();
                    definition.name = name.clone();
                    // Model metadata is optional for layouts outside the represented
                    // proof fragment. A requested certificate still fails closed on
                    // those types; no replacement model is invented.
                    definition.model_origin = crate::runtime_model::struct_model(
                        self.env.program,
                        &Default::default(),
                        &t,
                    )
                    .ok()
                    .map(|(shape, _)| shape.origin);
                    definition.copy = classes.copy;
                    definition.plain = classes.plain;
                    let mut variables = BTreeSet::new();
                    for (_, field) in &d.definition.fields {
                        index_variables(field, &mut variables);
                    }
                    let retain = self.recheck_bodies
                        && (nested || d.indices.iter().any(|i| variables.contains(i)));
                    let index = if retain {
                        let index = self.out.generics.structs.len();
                        self.out.generics.structs.push(GenericStructDecl {
                            bounds: vec![],
                            parameters: vec![],
                            indices: slots.clone(),
                            definition: definition.clone(),
                        });
                        index
                    } else {
                        let index = self.out.structs.len();
                        self.out.structs.push(definition.clone());
                        index
                    };
                    definition.fields = d
                        .definition
                        .fields
                        .iter()
                        .map(|(n, t)| Ok((n.clone(), self.ty(&subst.ty(t))?)))
                        .collect::<Result<_>>()?;
                    if retain {
                        self.out.generics.structs[index].definition = definition;
                    } else {
                        self.out.structs[index] = definition;
                    }
                } else if let Some(d) = self
                    .env
                    .program
                    .generics
                    .enums
                    .iter()
                    .find(|d| d.definition.name == *n)
                {
                    check_layout_slots(
                        &d.indices,
                        d.definition.variants.iter().flat_map(|(_, types)| types),
                        &[],
                    )?;
                    let subst = Substitution {
                        types: d
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(arguments.clone())
                            .collect(),
                        indices: d.indices.iter().cloned().zip(indices.clone()).collect(),
                    };
                    let mut definition = d.definition.clone();
                    definition.name = name.clone();
                    definition.copy = classes.copy;
                    definition.model_origin =
                        crate::runtime_model::enum_model(self.env.program, &Default::default(), &t)
                            .ok()
                            .map(|(shape, _)| shape.origin);
                    definition.plain = classes.plain;
                    let mut variables = BTreeSet::new();
                    for (_, payload) in &d.definition.variants {
                        for field in payload {
                            index_variables(field, &mut variables);
                        }
                    }
                    let retain = self.recheck_bodies
                        && (nested || d.indices.iter().any(|i| variables.contains(i)));
                    let index = if retain {
                        let index = self.out.generics.enums.len();
                        self.out.generics.enums.push(GenericEnumDecl {
                            bounds: vec![],
                            linear: d.linear,
                            parameters: vec![],
                            indices: slots.clone(),
                            definition: definition.clone(),
                        });
                        index
                    } else {
                        let index = self.out.enums.len();
                        self.out.enums.push(definition.clone());
                        index
                    };
                    definition.variants = d
                        .definition
                        .variants
                        .iter()
                        .map(|(n, ts)| {
                            Ok((
                                n.clone(),
                                ts.iter()
                                    .map(|t| self.ty(&subst.ty(t)))
                                    .collect::<Result<_>>()?,
                            ))
                        })
                        .collect::<Result<_>>()?;
                    if retain {
                        self.out.generics.enums[index].definition = definition;
                    } else {
                        self.out.enums[index] = definition;
                    }
                } else {
                    return Err(format!("unknown generic type {n}"));
                }
                self.shape_type(name, &actual)
            }
            Ty::Exist(..) => Ty::Named(self.exist(&t)?.1),
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.ty(u)?)),
            Ty::Array(u, n) => Ty::Array(Box::new(self.ty(u)?), *n),
            Ty::Slice(u) => Ty::Slice(Box::new(self.ty(u)?)),
            Ty::Ref(i, m, u) => Ty::Ref(i.clone(), *m, Box::new(self.ty(u)?)),
            Ty::FnPtr(ps, r) => Ty::FnPtr(
                ps.iter()
                    .map(|(m, t)| Ok((*m, self.ty(t)?)))
                    .collect::<Result<_>>()?,
                Box::new(self.ty(r)?),
            ),
            Ty::ExternFn(ps, r) => Ty::ExternFn(
                ps.iter().map(|t| self.ty(t)).collect::<Result<_>>()?,
                Box::new(self.ty(r)?),
            ),
            _ => t,
        })
    }
    /// The enum standing for a closed, normalized trait value type.
    fn exist(&mut self, t: &Ty) -> Result<(usize, String)> {
        if let Some(i) = self.exists.iter().position(|e| e.identity == *t) {
            return Ok((i, self.exists[i].name.clone()));
        }
        self.env.well_formed(&Scope::default(), t)?;
        let name = self.fresh();
        self.exists.push(ExistLayout {
            identity: t.clone(),
            name: name.clone(),
            witnesses: vec![],
        });
        self.out.enums.push(EnumDecl {
            name: name.clone(),
            model_origin: None,
            linkage: Linkage::Internal,
            variants: vec![],
            copy: false,
            plain: true,
        });
        Ok((self.exists.len() - 1, name))
    }
    /// The variant for a witness list, made on first use.
    fn witness(&mut self, exist: usize, witnesses: &[Ty]) -> Result<String> {
        if let Some((_, v, _)) = self.exists[exist]
            .witnesses
            .iter()
            .find(|(w, _, _)| w == witnesses)
        {
            return Ok(v.clone());
        }
        let Ty::Exist(binders, _, body) = self.exists[exist].identity.clone() else {
            unreachable!()
        };
        let content = Substitution {
            types: binders
                .iter()
                .map(|b| b.name.clone())
                .zip(witnesses.iter().cloned())
                .collect(),
            ..Default::default()
        }
        .ty(&body);
        let content = self.ty(&content)?;
        let variant = format!("$witness {}", self.exists[exist].witnesses.len());
        self.exists[exist]
            .witnesses
            .push((witnesses.to_vec(), variant.clone(), content));
        Ok(variant)
    }
    fn definition(&mut self, target: &CallTarget) -> Result<(FnDecl, String)> {
        let resolved = calls::resolve(&mut self.env, &Scope::default(), target)?;
        if resolved.logical {
            return Err("a logical declaration has no runtime entry".into());
        }
        let original = match &resolved.origin {
            Origin::Function(n) => n.clone(),
            Origin::Implementation {
                implementation,
                member,
                ..
            } => format!("{implementation}::{member}"),
            Origin::AbstractMember(..) => {
                return Err("runtime trait dispatch has no concrete implementation".into());
            }
        };
        let f = match target {
            CallTarget::Function(n, ts, is) => {
                let f = self
                    .env
                    .program
                    .generics
                    .functions
                    .iter()
                    .find(|f| f.definition.name == *n)
                    .ok_or("unknown generic function")?;
                let mut definition =
                    super::runtime::free_arguments(f, ts, is)?.function(&f.definition);
                definition.lparams.clear();
                definition
            }
            CallTarget::Member(app, name, ts, is) => {
                if !app.indices.is_empty() || !is.is_empty() {
                    return Err(
                        "indexed trait entries need retained logical instance metadata".into(),
                    );
                }
                let Evidence::Implementation(d, mut matching) =
                    self.env.evidence(&Scope::default(), app)?
                else {
                    return Err("runtime trait dispatch is abstract".into());
                };
                if let Some(m) = d.members.iter().find(|m| m.definition.name == *name) {
                    matching
                        .substitution
                        .types
                        .extend(m.parameters.iter().map(|p| p.name.clone()).zip(ts.clone()));
                    matching.substitution.function(&m.definition)
                } else {
                    let tr = self
                        .env
                        .program
                        .generics
                        .traits
                        .iter()
                        .find(|t| t.name == app.name)
                        .ok_or("unknown trait")?;
                    let m = tr
                        .members
                        .iter()
                        .find(|m| m.definition.name == *name)
                        .ok_or("unknown member")?;
                    let mut subst = Substitution::default();
                    subst.types.insert("Self".into(), app.receiver.clone());
                    subst.types.extend(
                        tr.parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(app.types.clone()),
                    );
                    subst
                        .types
                        .extend(m.parameters.iter().map(|p| p.name.clone()).zip(ts.clone()));
                    subst.function(&m.definition)
                }
            }
        };
        if f.body.is_none() && f.intrinsic.is_none() {
            return Err("a generic primitive needs a validated runtime intrinsic binding".into());
        }
        Ok((f, original))
    }
    fn instance(&mut self, target: &CallTarget) -> Result<String> {
        if let Some((_, name)) = self.instances.iter().find(|(t, _)| t == target) {
            return Ok(name.clone());
        }
        let (mut f, original) = self.definition(target)?;
        let name = self.fresh();
        self.instances.push((target.clone(), name.clone()));
        f.name = name.clone();
        for (enter, exit) in &self.env.program.scopes {
            if *enter == original || *exit == original {
                self.out.scopes.push((
                    if *enter == original {
                        name.clone()
                    } else {
                        enter.clone()
                    },
                    if *exit == original {
                        name.clone()
                    } else {
                        exit.clone()
                    },
                ));
            }
        }
        self.pending.push_back(f);
        Ok(name)
    }
    fn operand(&mut self, o: &Operand) -> Result<Operand> {
        Ok(match o {
            Operand::FnInstance(t) => Operand::FnAddr(self.instance(t)?),
            _ => o.clone(),
        })
    }
    fn args(&mut self, args: &[Arg]) -> Result<Vec<Arg>> {
        args.iter()
            .map(|a| {
                Ok(match a {
                    Arg::Val(o) => Arg::Val(self.operand(o)?),
                    _ => a.clone(),
                })
            })
            .collect()
    }
    fn rval(&mut self, r: &RVal) -> Result<RVal> {
        Ok(match r {
            RVal::Instance(t, args, ls, gs) => {
                RVal::Call(self.instance(t)?, self.args(args)?, ls.clone(), gs.clone())
            }
            RVal::Construct(t, fs) => {
                let fields = fs
                    .iter()
                    .map(|(n, o)| Ok((n.clone(), self.operand(o)?)))
                    .collect::<Result<_>>()?;
                match self.ty(t)? {
                    Ty::Named(name) => RVal::Struct(name, fields),
                    ty @ Ty::Apply(..) => RVal::Construct(ty, fields),
                    _ => return Err("construction requires a concrete struct".into()),
                }
            }
            RVal::Variant(t, name, os) => {
                let operands = os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?;
                match self.ty(t)? {
                    Ty::Named(ty) => RVal::Enum(ty, name.clone(), operands),
                    ty @ Ty::Apply(..) => RVal::Variant(ty, name.clone(), operands),
                    _ => return Err("a variant requires a concrete enum".into()),
                }
            }
            RVal::ExistIntro(t, ws, o) => {
                let t = self.env.normalize(&Scope::default(), t)?;
                let ws = ws
                    .iter()
                    .map(|w| self.env.normalize(&Scope::default(), w))
                    .collect::<Result<Vec<_>>>()?;
                let (exist, name) = self.exist(&t)?;
                let variant = self.witness(exist, &ws)?;
                RVal::Enum(name, variant, vec![self.operand(o)?])
            }
            RVal::Use(o) => RVal::Use(self.operand(o)?),
            RVal::Unary(op, o) => RVal::Unary(*op, self.operand(o)?),
            RVal::Prim(n, a, b) => RVal::Prim(n.clone(), self.operand(a)?, self.operand(b)?),
            RVal::Call(n, args, ls, gs) => {
                RVal::Call(n.clone(), self.args(args)?, ls.clone(), gs.clone())
            }
            RVal::CallPtr(o, args) => RVal::CallPtr(self.operand(o)?, self.args(args)?),
            RVal::Struct(n, fs) => RVal::Struct(
                n.clone(),
                fs.iter()
                    .map(|(n, o)| Ok((n.clone(), self.operand(o)?)))
                    .collect::<Result<_>>()?,
            ),
            RVal::Enum(n, v, os) => RVal::Enum(
                n.clone(),
                v.clone(),
                os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?,
            ),
            RVal::EmptyArray(t) => RVal::EmptyArray(self.ty(t)?),
            RVal::ArrayRepeat(o, n) => RVal::ArrayRepeat(self.operand(o)?, *n),
            RVal::Array(os) => {
                RVal::Array(os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?)
            }
            _ => r.clone(),
        })
    }
    fn case_arms(&mut self, arms: &[Arm]) -> Result<Vec<Arm>> {
        arms.iter()
            .map(|a| {
                Ok(Arm {
                    body: self.statement(&a.body)?,
                    ..a.clone()
                })
            })
            .collect::<Result<_>>()
    }

    fn statement(&mut self, s: &Stmt) -> Result<Stmt> {
        Ok(match s {
            Stmt::Block(ss) => Stmt::Block(
                ss.iter()
                    .map(|s| self.statement(s))
                    .collect::<Result<_>>()?,
            ),
            Stmt::Var(n, t) => Stmt::Var(n.clone(), self.ty(t)?),
            Stmt::Assign(p, r) => Stmt::Assign(p.clone(), self.rval(r)?),
            Stmt::Ite(o, a, b) => Stmt::Ite(
                self.operand(o)?,
                Box::new(self.statement(a)?),
                Box::new(self.statement(b)?),
            ),
            Stmt::CaseE(o, arms) => Stmt::CaseE(self.operand(o)?, self.case_arms(arms)?),
            Stmt::CasePlace(mode, p, arms) => {
                Stmt::CasePlace(*mode, p.clone(), self.case_arms(arms)?)
            }
            Stmt::Loop(n, b) => Stmt::Loop(n.clone(), Box::new(self.statement(b)?)),
            Stmt::Ret(o, gs) => Stmt::Ret(self.operand(o)?, gs.clone()),
            Stmt::Assert(o) => Stmt::Assert(self.operand(o)?),
            Stmt::Store(n, o, k) => Stmt::Store(n.clone(), self.operand(o)?, k.clone()),
            Stmt::HoldCall(x, n, args, ls, gs) => Stmt::HoldCall(
                x.clone(),
                n.clone(),
                self.args(args)?,
                ls.clone(),
                gs.clone(),
            ),
            Stmt::HoldCallInstance(name, target, args, needs, gives) => Stmt::HoldCall(
                name.clone(),
                self.instance(target)?,
                self.args(args)?,
                needs.clone(),
                gives.clone(),
            ),
            Stmt::ExistOpen(t, names, x, src, body) => {
                let t = self.env.normalize(&Scope::default(), t)?;
                let (exist, _) = self.exist(&t)?;
                let site = self.opens.len();
                self.opens.push(OpenSite {
                    exist,
                    names: names.clone(),
                    local: x.clone(),
                    body: (**body).clone(),
                    arms: vec![],
                });
                // the arms are filled in once every witness is known
                Stmt::CaseE(
                    self.operand(src)?,
                    vec![Arm {
                        variant: format!("{OPEN_MARKER}{site}"),
                        binds: vec![],
                        body: Stmt::Skip,
                    }],
                )
            }
            Stmt::ExistOpenAt(t, names, x, m, p, body) => {
                let t = self.env.normalize(&Scope::default(), t)?;
                let (exist, _) = self.exist(&t)?;
                let site = self.opens.len();
                self.opens.push(OpenSite {
                    exist,
                    names: names.clone(),
                    local: x.clone(),
                    body: (**body).clone(),
                    arms: vec![],
                });
                // the content is bound by the mode, as a payload is
                let access = match m {
                    Mode::Mut => CaseAccess::Borrow(Mode::Mut),
                    _ => CaseAccess::ShareBound,
                };
                Stmt::CasePlace(
                    access,
                    p.clone(),
                    vec![Arm {
                        variant: format!("{OPEN_MARKER}{site}"),
                        binds: vec![],
                        body: Stmt::Skip,
                    }],
                )
            }
            Stmt::EnterInstance(value, enter, exit, place, binds) => {
                calls::check_scope_pair(self.env.program, enter, exit)?;
                let (mut begin, original) = self.definition(enter)?;
                let finish = self.instance(exit)?;
                self.out
                    .scopes
                    .retain(|(old_enter, old_exit)| *old_enter != original || *old_exit != finish);
                begin.name = self.fresh();
                let start = begin.name.clone();
                self.pending.push_back(begin);
                self.out.scopes.push((start.clone(), finish));
                Stmt::Enter(value.clone(), start, place.clone(), binds.clone())
            }
            _ => s.clone(),
        })
    }
    fn base(&mut self) -> Result<()> {
        for i in 0..self.env.program.structs.len() {
            let original = &self.env.program.structs[i];
            let fields = original
                .fields
                .iter()
                .map(|(n, t)| Ok((n.clone(), self.ty(t)?)))
                .collect::<Result<_>>()?;
            self.out.structs[i].fields = fields;
        }
        for i in 0..self.env.program.enums.len() {
            let original = &self.env.program.enums[i];
            let variants = original
                .variants
                .iter()
                .map(|(n, ts)| {
                    Ok((
                        n.clone(),
                        ts.iter().map(|t| self.ty(t)).collect::<Result<_>>()?,
                    ))
                })
                .collect::<Result<_>>()?;
            self.out.enums[i].variants = variants;
        }
        for i in 0..self.env.program.statics.len() {
            self.out.statics[i].ty = self.ty(&self.env.program.statics[i].ty)?;
        }
        self.out.type_exports = self
            .env
            .program
            .type_exports
            .iter()
            .map(|(n, t)| Ok((n.clone(), self.ty(t)?)))
            .collect::<Result<_>>()?;
        Ok(())
    }
    fn run(mut self) -> Result<Program> {
        self.base()?;
        loop {
            self.drain()?;
            if !self.open_arms()? {
                break;
            }
        }
        self.finish_exists()?;
        let functions: BTreeSet<_> = self.out.fns.iter().map(|f| &f.name).collect();
        self.out
            .scopes
            .retain(|(begin, end)| functions.contains(begin) && functions.contains(end));
        Ok(self.out)
    }
    /// Specialize each destructure for the witnesses it has not yet seen.
    /// Returns whether anything was made.
    fn open_arms(&mut self) -> Result<bool> {
        let mut made = false;
        let mut site = 0;
        while site < self.opens.len() {
            let exist = self.opens[site].exist;
            while self.opens[site].arms.len() < self.exists[exist].witnesses.len() {
                let (ws, variant, _) =
                    self.exists[exist].witnesses[self.opens[site].arms.len()].clone();
                let open = &self.opens[site];
                let witnessed = Substitution {
                    types: open.names.iter().cloned().zip(ws).collect(),
                    ..Default::default()
                }
                .statement(&open.body);
                let local = open.local.clone();
                let body = self.statement(&witnessed)?;
                self.opens[site].arms.push(Arm {
                    variant,
                    binds: vec![local],
                    body,
                });
                made = true;
            }
            site += 1;
        }
        Ok(made)
    }
    /// Give each trait value enum its variants and each destructure its arms.
    fn finish_exists(&mut self) -> Result<()> {
        // The contents are specialized types, declared in the output. A
        // trait value nested in a body is made after it: finish it first.
        for e in (0..self.exists.len()).rev() {
            let mut plain = true;
            let mut out = Environment::new(&self.out);
            for (_, _, content) in &self.exists[e].witnesses {
                plain &= out.classes(&Scope::default(), content)?.plain;
            }
            let variants = self.exists[e]
                .witnesses
                .iter()
                .map(|(_, v, content)| (v.clone(), vec![content.clone()]))
                .collect();
            let name = self.exists[e].name.clone();
            let d = self
                .out
                .enums
                .iter_mut()
                .find(|d| d.name == name)
                .expect("trait value enum");
            d.variants = variants;
            d.plain = plain;
        }
        let arms: Vec<Vec<Arm>> = self.opens.iter().map(|o| o.arms.clone()).collect();
        fn patch(s: &mut Stmt, arms: &[Vec<Arm>]) {
            match s {
                Stmt::CaseE(_, xs) => {
                    if let [only] = xs.as_slice()
                        && let Some(site) = only.variant.strip_prefix(OPEN_MARKER)
                    {
                        *xs = arms[site.parse::<usize>().expect("open site")].clone();
                    }
                    for a in xs {
                        patch(&mut a.body, arms);
                    }
                }
                Stmt::CasePlace(_, _, xs) => {
                    if let [only] = xs.as_slice()
                        && let Some(site) = only.variant.strip_prefix(OPEN_MARKER)
                    {
                        *xs = arms[site.parse::<usize>().expect("open site")].clone();
                    }
                    for a in xs {
                        patch(&mut a.body, arms);
                    }
                }
                Stmt::Block(ss) => {
                    for s in ss {
                        patch(s, arms);
                    }
                }
                Stmt::Ite(_, a, b) => {
                    patch(a, arms);
                    patch(b, arms);
                }
                Stmt::Loop(_, b) => patch(b, arms),
                _ => {}
            }
        }
        for f in &mut self.out.fns {
            if let Some(body) = &mut f.body {
                patch(body, &arms);
            }
        }
        Ok(())
    }
    fn drain(&mut self) -> Result<()> {
        while let Some(mut f) = self.pending.pop_front() {
            f.typed_postcondition = f
                .typed_postcondition
                .as_ref()
                .map(|post| crate::typed_postcondition::discharge_evidence(self.env.program, post))
                .transpose()?;
            for p in f.params.iter_mut().chain(&mut f.needs) {
                p.ty = self.ty(&p.ty)?;
            }
            f.ret = self.ty(&f.ret)?;
            for (_, t) in &mut f.gives {
                *t = self.ty(t)?;
            }
            f.body = f.body.as_ref().map(|s| self.statement(s)).transpose()?;
            self.out.fns.push(f);
        }
        Ok(())
    }
}
