//! Source declaration identities and erased evidence for logical trait families.
//! All constructed interfaces, witnesses and projections are checked terms.
//! No source method is admitted merely because its signature is a law.
use super::*;
use proverb_resolve::ItemId;

mod associated;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Receiver {
    Local(u32),
    SelfType,
    Item(ItemId),
    Applied(ItemId, Vec<Receiver>),
    Builtin(u16),
    Unit,
}
pub(super) struct MethodTarget {
    pub receiver: Receiver,
    pub owner: Option<ItemId>,
    pub function: FnId,
}
#[derive(Clone)]
pub(super) struct Member {
    pub function: Option<FnId>,
    pub name: String,
    pub ty: Term,
    pub level: u32,
}
#[derive(Clone)]
pub(super) struct Interface {
    pub self_model: bool,
    pub self_snapshot: bool,
    pub logical_carrier: bool,
    pub members: Vec<Member>,
    pub ty: Term,
}
#[derive(Clone)]
pub(super) struct Implementation {
    pub source: usize,
    pub trait_id: ItemId,
    pub receiver: Receiver,
    pub parameters: Vec<proverb_types::Generic>,
    pub bounds: Vec<(Receiver, ItemId)>,
    pub task: u32,
    members: Vec<ImplementedMember>,
}
#[derive(Clone)]
enum ImplementedMember {
    Function(u32),
    LogicalType(Term),
}
impl ImplementedMember {
    fn function(&self) -> Option<u32> {
        match self {
            Self::Function(id) => Some(*id),
            Self::LogicalType(_) => None,
        }
    }
}
#[derive(Clone)]
pub(super) struct Task {
    pub function: Option<FnId>,
    pub proposition: Option<ItemId>,
    /// A default body instantiated in this implementation.
    pub default_for: Option<usize>,
    pub witness_for: Option<usize>,
    pub file: FileId,
    pub name: String,
}
// Pure logical fields have no runtime layout. Use the same named product
// encoding as structural models, with the actual logical field types.
struct LogicalRecord {
    tail: Term,
    fields: Vec<Term>,
    names: Vec<String>,
}

fn logical_fields(checked: &Checked, adt: &proverb_types::items::AdtSig) -> Option<Vec<Term>> {
    use proverb_types::Kind;
    if !adt.logical
        || !adt.generics.is_empty()
        || adt.kind != proverb_types::items::AdtKind::Struct
        || !adt.fields.iter().any(|f| f.logical)
    {
        return None;
    }
    adt.fields
        .iter()
        .map(|f| match checked.sigs.interner.global_kind(f.ty) {
            Kind::Nat => Some(c("Nat")),
            Kind::LogicInt => Some(c("Int")),
            Kind::Bool => Some(c("Bool")),
            _ => None,
        })
        .collect()
}

pub(crate) fn pure_record(checked: &Checked, adt: &proverb_types::items::AdtSig) -> bool {
    logical_fields(checked, adt).is_some()
}

pub(super) struct Traits {
    records: crate::HashMap<ItemId, LogicalRecord>,
    /// One immutable ADT snapshot for the whole logical elaboration pass.
    /// Function bodies and certificates are not copied into this view.
    pub model_program: proverb_core::Program,
    model_names: crate::HashMap<ItemId, String>,
    pub interfaces: std::collections::HashMap<ItemId, Interface>,
    pub implementations: Vec<Implementation>,
    pub tasks: BTreeMap<u32, Task>,
    proposition_tasks: crate::HashMap<ItemId, u32>,
    pub proposition_constructors: std::collections::HashSet<(ItemId, u32)>,
}
fn tuple_type(members: &[Member]) -> Term {
    let Some((head, rest)) = members.split_first() else {
        return c("True");
    };
    let tail = tuple_type(rest);
    let level = rest.iter().map(|m| m.level).max().unwrap_or(0);
    let level = if rest.is_empty() { 0 } else { level.max(1) };
    apps(
        cu("PSigma", vec![head.level, level]),
        [head.ty.clone(), lam(head.ty.clone(), tail)],
    )
}
/// Terms in member signatures are scoped under the model (when present)
/// and the preceding members. Instantiation substitutes the complete prefix
/// simultaneously, retaining binders inside parameter/result types.
pub(super) fn instantiate(t: &Term, arguments: &[Term], depth: u32) -> Term {
    match t {
        Term::Bound { index } if *index >= depth => {
            let at = (*index - depth) as usize;
            if at < arguments.len() {
                shifted(&arguments[arguments.len() - 1 - at], depth, 0)
            } else {
                Term::Bound {
                    index: index - arguments.len() as u32,
                }
            }
        }
        Term::App { r#fn, arg } => app(
            instantiate(r#fn, arguments, depth),
            instantiate(arg, arguments, depth),
        ),
        Term::Lam { domain, body } => lam(
            instantiate(domain, arguments, depth),
            instantiate(body, arguments, depth + 1),
        ),
        Term::Pi { domain, body } => pi(
            instantiate(domain, arguments, depth),
            instantiate(body, arguments, depth + 1),
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(instantiate(r#type, arguments, depth)),
            value: Box::new(instantiate(value, arguments, depth)),
            body: Box::new(instantiate(body, arguments, depth + 1)),
        },
        _ => t.clone(),
    }
}
pub(super) fn shifted(t: &Term, amount: u32, depth: u32) -> Term {
    match t {
        Term::Bound { index } if *index >= depth => Term::Bound {
            index: index + amount,
        },
        Term::App { r#fn, arg } => app(shifted(r#fn, amount, depth), shifted(arg, amount, depth)),
        Term::Lam { domain, body } => lam(
            shifted(domain, amount, depth),
            shifted(body, amount, depth + 1),
        ),
        Term::Pi { domain, body } => pi(
            shifted(domain, amount, depth),
            shifted(body, amount, depth + 1),
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(shifted(r#type, amount, depth)),
            value: Box::new(shifted(value, amount, depth)),
            body: Box::new(shifted(body, amount, depth + 1)),
        },
        _ => t.clone(),
    }
}
pub(super) fn tuple_value(members: &[Member], values: &[Term]) -> Term {
    fn closed(t: &Term, depth: u32) -> bool {
        match t {
            Term::Bound { index } => *index < depth,
            Term::App { r#fn, arg } => closed(r#fn, depth) && closed(arg, depth),
            Term::Lam { domain, body } | Term::Pi { domain, body } => {
                closed(domain, depth) && closed(body, depth + 1)
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => closed(r#type, depth) && closed(value, depth) && closed(body, depth + 1),
            _ => true,
        }
    }
    fn closed_value(members: &[Member], values: &[Term]) -> Term {
        let Some((head, rest)) = members.split_first() else {
            return c("True.intro");
        };
        let level = rest.iter().map(|m| m.level).max().unwrap_or(0);
        let level = if rest.is_empty() { 0 } else { level.max(1) };
        apps(
            cu("PSigma.mk", vec![head.level, level]),
            [
                head.ty.clone(),
                lam(head.ty.clone(), tuple_type(rest)),
                values[0].clone(),
                closed_value(rest, &values[1..]),
            ],
        )
    }
    // Closed fields require no let telescope or substitution. Preserve the
    // smaller checked term for the common independent-law interface.
    if members.iter().all(|m| closed(&m.ty, 0)) {
        return closed_value(members, values);
    }
    fn build(members: &[Member], values: &[Term], depth: u32) -> Term {
        let Some((head, rest)) = members.split_first() else {
            return c("True.intro");
        };
        let level = rest.iter().map(|m| m.level).max().unwrap_or(0);
        let level = if rest.is_empty() { 0 } else { level.max(1) };
        let family = lam(head.ty.clone(), tuple_type(rest));
        Term::LetE {
            r#type: Box::new(head.ty.clone()),
            value: Box::new(shifted(&values[0], depth, 0)),
            body: Box::new(apps(
                cu("PSigma.mk", vec![head.level, level]),
                [
                    shifted(&head.ty, 1, 0),
                    shifted(&family, 1, 0),
                    Term::Bound { index: 0 },
                    build(rest, &values[1..], depth + 1),
                ],
            )),
        }
    }
    build(members, values, 0)
}
pub(super) fn projection(members: &[Member], at: usize, mut value: Term) -> Term {
    let mut preceding = vec![];
    for (index, head) in members.iter().enumerate().take(at + 1) {
        let rest = &members[index + 1..];
        let level = rest.iter().map(|m| m.level).max().unwrap_or(0);
        let level = if rest.is_empty() { 0 } else { level.max(1) };
        let domain = instantiate(&head.ty, &preceding, 0);
        let family = lam(
            domain.clone(),
            instantiate(&tuple_type(rest), &preceding, 1),
        );
        let first = apps(
            cu("PSigma.fst", vec![head.level, level]),
            [domain.clone(), family.clone(), value.clone()],
        );
        if index == at {
            return first;
        }
        value = apps(
            cu("PSigma.snd", vec![head.level, level]),
            [domain, family, value],
        );
        preceding.push(first);
    }
    unreachable!("validated member position")
}

/// Keep each intermediate projection bound once. Deep projections of a
/// dependent witness otherwise copy earlier projections throughout later
/// field types, including every preceding field.
fn dependent_projection(members: &[Member], at: usize, mut value: Term) -> Term {
    let mut bindings = Vec::new();
    let mut preceding = Vec::new();
    for (index, member) in members.iter().enumerate().take(at + 1) {
        let tail = &members[index + 1..];
        let universe = tail.iter().map(|m| m.level).max().unwrap_or(0);
        let universe = if tail.is_empty() { 0 } else { universe.max(1) };
        let introduced = bindings.len() as u32;
        let prefix = preceding.len() as u32;
        let domain = instantiate(&shifted(&member.ty, introduced, prefix), &preceding, 0);
        let family = lam(
            domain.clone(),
            instantiate(
                &shifted(&tuple_type(tail), introduced, prefix + 1),
                &preceding,
                1,
            ),
        );
        let first = apps(
            cu("PSigma.fst", vec![member.level, universe]),
            [domain.clone(), family.clone(), value.clone()],
        );
        if index == at {
            return bindings
                .into_iter()
                .rev()
                .fold(first, |body, (ty, value)| Term::LetE {
                    r#type: Box::new(ty),
                    value: Box::new(value),
                    body: Box::new(body),
                });
        }
        let next = apps(
            cu("PSigma.snd", vec![member.level, universe]),
            [domain.clone(), family.clone(), value],
        );
        bindings.push((domain, first));
        bindings.push((
            app(shifted(&family, 1, 0), Term::Bound { index: 0 }),
            shifted(&next, 1, 0),
        ));
        for old in &mut preceding {
            *old = shifted(old, 2, 0);
        }
        preceding.push(Term::Bound { index: 1 });
        value = Term::Bound { index: 0 };
    }
    unreachable!("validated member position")
}
impl Interface {
    fn inputs(
        &self,
        model: impl FnOnce() -> Option<Term>,
        snapshot: impl FnOnce() -> Option<Term>,
    ) -> Option<Vec<Term>> {
        let mut arguments =
            Vec::with_capacity(usize::from(self.self_model) + usize::from(self.self_snapshot));
        if self.self_model {
            arguments.push(model()?);
        }
        if self.self_snapshot {
            arguments.push(snapshot()?);
        }
        Some(arguments)
    }
    pub(super) fn inputs_at(&self, cx: &Context<'_>, receiver: &Receiver) -> Option<Vec<Term>> {
        self.inputs(|| cx.model(receiver), || cx.snapshot(receiver))
    }
    pub(super) fn members_at(&self, arguments: &[Term]) -> Vec<Member> {
        self.members
            .iter()
            .enumerate()
            .map(|(i, m)| {
                let mut m = m.clone();
                if !arguments.is_empty() {
                    m.ty = instantiate(&m.ty, arguments, i as u32);
                }
                m
            })
            .collect()
    }
    pub(super) fn type_at(&self, arguments: Vec<Term>) -> Term {
        apps(self.ty.clone(), arguments)
    }
}
fn runtime_type(
    receiver: &Receiver,
    names: &crate::HashMap<ItemId, String>,
    available: &[(Receiver, Term)],
    target: Option<proverb_target::Target>,
) -> Option<proverb_core::Ty> {
    use proverb_core::Ty;
    if let Some(index) = available.iter().position(|(r, _)| r == receiver) {
        return Some(Ty::Param(format!("$model{index}")));
    }
    Some(match receiver {
        Receiver::Item(id) => Ty::Named(names.get(id)?.clone()),
        Receiver::Unit => Ty::Unit,
        Receiver::Applied(id, args) => Ty::Apply(
            names.get(id)?.clone(),
            args.iter()
                .map(|a| runtime_type(a, names, available, target))
                .collect::<Option<Vec<_>>>()?,
            vec![],
        ),
        Receiver::Builtin(i) => match proverb_resolve::names::BUILTIN[*i as usize].0 {
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            name => {
                let signed = name.starts_with('i');
                let width = match &name[1..] {
                    "size" => target?.pointer_width.bits(),
                    n => n.parse().ok()?,
                };
                if signed {
                    Ty::SInt(width)
                } else if name.starts_with('u') {
                    Ty::Int(width)
                } else {
                    return None;
                }
            }
        },
        _ => return None,
    })
}
impl Traits {
    pub(super) fn snapshot_receiver_type(&self, receiver: &Receiver) -> Option<proverb_core::Ty> {
        runtime_type(receiver, &self.model_names, &[], self.model_program.target)
    }

    pub(super) fn snapshot(&self, receiver: &Receiver) -> Option<Term> {
        let ty = self.snapshot_receiver_type(receiver)?;
        proverb_core::runtime_model::snapshot_type(Some(&self.model_program), &ty).ok()
    }

    pub(super) fn snapshot_field(
        &self,
        receiver: &Receiver,
        value: Term,
        field: &str,
    ) -> Option<Term> {
        let ty = self.snapshot_receiver_type(receiver)?;
        let (shape, types) =
            proverb_core::runtime_model::struct_snapshot(&self.model_program, &ty).ok()?;
        let index = shape.fields.iter().position(|(name, _)| name == field)?;
        let (tail, _) = proverb_core::runtime_model::marker(&shape.origin).ok()?;
        proverb_core::runtime_model::project(&types, &tail, value, index).ok()
    }

    pub(super) fn enum_snapshot(
        &self,
        receiver: &Receiver,
    ) -> Option<(proverb_core::runtime_model::EnumShape, Vec<Vec<Term>>)> {
        let ty = self.snapshot_receiver_type(receiver)?;
        proverb_core::runtime_model::enum_snapshot(&self.model_program, &ty).ok()
    }

    fn scoped_inputs(
        &self,
        interface: &Interface,
        receiver: &Receiver,
        parameters: &[proverb_types::Generic],
        depth: usize,
    ) -> Option<Vec<Term>> {
        interface.inputs(
            || self.scoped_implementation_model(receiver, parameters, depth),
            || self.snapshot(receiver),
        )
    }
    pub(super) fn model(
        &self,
        receiver: &Receiver,
        available: &[(Receiver, Term)],
    ) -> Option<Term> {
        if let Receiver::Item(id) = receiver
            && let Some(record) = self.records.get(id)
        {
            return proverb_core::runtime_model::product_type(&record.fields, record.tail.clone())
                .ok();
        }
        let ty = runtime_type(
            receiver,
            &self.model_names,
            available,
            self.model_program.target,
        )?;
        let models = available
            .iter()
            .enumerate()
            .map(|(i, (_, t))| (format!("$model{i}"), t.clone()))
            .collect();
        proverb_core::runtime_model::model_type(Some(&self.model_program), &models, &ty).ok()
    }
    pub(super) fn field_model(
        &self,
        receiver: &Receiver,
        available: &[(Receiver, Term)],
        value: Term,
        field: &str,
    ) -> Option<Term> {
        if let Receiver::Item(id) = receiver
            && let Some(record) = self.records.get(id)
        {
            let index = record.names.iter().position(|n| n == field)?;
            return proverb_core::runtime_model::project(
                &record.fields,
                &record.tail,
                value,
                index,
            )
            .ok();
        }
        let ty = runtime_type(
            receiver,
            &self.model_names,
            available,
            self.model_program.target,
        )?;
        let models = available
            .iter()
            .enumerate()
            .map(|(i, (_, t))| (format!("$model{i}"), t.clone()))
            .collect();
        self.project_field_model(&ty, &models, value, field)
    }

    pub(super) fn project_field_model(
        &self,
        ty: &proverb_core::Ty,
        models: &std::collections::HashMap<String, Term>,
        value: Term,
        field: &str,
    ) -> Option<Term> {
        let (shape, fields) =
            proverb_core::runtime_model::struct_model(&self.model_program, models, ty).ok()?;
        let index = shape.fields.iter().position(|(n, _)| n == field)?;
        let (tail, _) = proverb_core::runtime_model::marker(&shape.origin).ok()?;
        proverb_core::runtime_model::project(&fields, &tail, value, index).ok()
    }
    fn model_with_parameters(
        &self,
        receiver: &Receiver,
        parameters: &[proverb_types::Generic],
        models: impl IntoIterator<Item = Term>,
    ) -> Option<Term> {
        let available = parameters
            .iter()
            .zip(models)
            .map(|(p, model)| (Receiver::Local(p.decl), model))
            .collect::<Vec<_>>();
        self.model(receiver, &available)
    }

    // The model parameters precede all witness parameters in the telescope.
    fn scoped_implementation_model(
        &self,
        receiver: &Receiver,
        parameters: &[proverb_types::Generic],
        depth: usize,
    ) -> Option<Term> {
        self.model_with_parameters(
            receiver,
            parameters,
            (0..parameters.len()).map(|i| Term::Bound {
                index: (depth - 1 - i) as u32,
            }),
        )
    }

    pub(super) fn enum_model(
        &self,
        receiver: &Receiver,
        available: &[(Receiver, Term)],
    ) -> Option<(proverb_core::runtime_model::EnumShape, Vec<Vec<Term>>)> {
        let ty = runtime_type(
            receiver,
            &self.model_names,
            available,
            self.model_program.target,
        )?;
        let models = available
            .iter()
            .enumerate()
            .map(|(i, (_, term))| (format!("$model{i}"), term.clone()))
            .collect();
        proverb_core::runtime_model::enum_model(&self.model_program, &models, &ty).ok()
    }
}
impl Receiver {
    // The model of a nominal runtime type is indexed by that type's
    // arguments. Keep the source receiver for field projection and for
    // selecting its relation, even when the model's fields coincide.
    fn model_carrier(
        checked: &Checked,
        view: proverb_types::View<'_>,
        ty: proverb_types::Ty,
    ) -> Option<proverb_types::Ty> {
        use proverb_types::Kind;
        if let Kind::Associated(tr, _, args) = view.kind(ty)
            && Some(tr) == checked.sigs.model_trait
            && let [carrier] = view.list(args)
            && matches!(view.kind(*carrier), Kind::Adt(id, _) if !checked.sigs.adts.get(&id)?.logical)
        {
            return Some(*carrier);
        }
        None
    }

    pub(super) fn from_type(
        checked: &Checked,
        ty: proverb_types::Ty,
        parameters: &[proverb_types::Generic],
    ) -> Option<Self> {
        let view = proverb_types::View {
            global: &checked.sigs.interner,
            local: &checked.sigs.interner,
        };
        Self::from_view(
            view,
            Self::model_carrier(checked, view, ty).unwrap_or(ty),
            parameters,
        )
    }
    pub(super) fn from_view(
        view: proverb_types::View<'_>,
        ty: proverb_types::Ty,
        parameters: &[proverb_types::Generic],
    ) -> Option<Self> {
        use proverb_types::Kind;
        let builtin = |name: &str| {
            proverb_resolve::names::BUILTIN
                .iter()
                .position(|(n, _, _)| *n == name)
                .map(|index| Self::Builtin(index as u16))
        };
        match view.kind(ty) {
            Kind::Param(i) => parameters.get(i as usize).map(|g| Self::Local(g.decl)),
            Kind::Adt(id, args) => {
                let args = view
                    .list(args)
                    .iter()
                    .map(|t| Self::from_view(view, *t, parameters))
                    .collect::<Option<Vec<_>>>()?;
                Some(if args.is_empty() {
                    Self::Item(id)
                } else {
                    Self::Applied(id, args)
                })
            }
            Kind::Int(t) => builtin(t.name()),
            Kind::Bool => builtin("bool"),
            Kind::Char => builtin("char"),
            Kind::Tuple(items) if view.list(items).is_empty() => Some(Self::Unit),
            _ => None,
        }
    }
    fn matches(
        &self,
        actual: &Self,
        parameters: &[proverb_types::Generic],
        bindings: &mut BTreeMap<u32, Self>,
    ) -> bool {
        match self {
            Self::Local(decl) if parameters.iter().any(|g| g.decl == *decl) => {
                if let Some(previous) = bindings.get(decl) {
                    previous == actual
                } else {
                    bindings.insert(*decl, actual.clone());
                    true
                }
            }
            Self::Applied(id, args) => {
                matches!(actual,Self::Applied(other,values) if id==other && args.len()==values.len() && args.iter().zip(values).all(|(a,b)|a.matches(b,parameters,bindings)))
            }
            _ => self == actual,
        }
    }
    pub(super) fn substitute(&self, bindings: &BTreeMap<u32, Self>) -> Self {
        match self {
            Self::Local(decl) => bindings.get(decl).cloned().unwrap_or_else(|| self.clone()),
            Self::Applied(id, args) => {
                Self::Applied(*id, args.iter().map(|a| a.substitute(bindings)).collect())
            }
            _ => self.clone(),
        }
    }
    fn type_in(
        &self,
        cx: &Context<'_>,
        store: &mut proverb_types::ty::Types<'_>,
        at: Node<'_>,
    ) -> Result<proverb_types::Ty> {
        let scope = cx.scope().ok_or_else(|| {
            unsupported(at, "generic class evidence in a proposition declaration")
        })?;
        Ok(match self {
            Self::Local(decl) => {
                let index = scope
                    .generics
                    .iter()
                    .position(|g| g.decl == *decl)
                    .ok_or_else(|| unsupported(at, "this logical generic class argument"))?;
                store.mk(proverb_types::Kind::Param(index as u32))
            }
            Self::SelfType => scope
                .self_ty
                .ok_or_else(|| unsupported(at, "class evidence for this Self type"))?,
            Self::Item(id) => {
                let args = store.mk_list(&[]);
                store.mk(proverb_types::Kind::Adt(*id, args))
            }
            Self::Applied(id, args) => {
                let args = args
                    .iter()
                    .map(|r| r.type_in(cx, store, at))
                    .collect::<Result<Vec<_>>>()?;
                let args = store.mk_list(&args);
                store.mk(proverb_types::Kind::Adt(*id, args))
            }
            Self::Builtin(i) => {
                let name = proverb_resolve::names::BUILTIN[*i as usize].0;
                store.mk(if name == "Nat" {
                    proverb_types::Kind::Nat
                } else if name == "Int" {
                    proverb_types::Kind::LogicInt
                } else if name == "bool" {
                    proverb_types::Kind::Bool
                } else {
                    proverb_types::Kind::Int(
                        proverb_types::IntTy::from_name(name).ok_or_else(|| {
                            unsupported(at, "this logical generic class argument")
                        })?,
                    )
                })
            }
            Self::Unit => {
                let items = store.mk_list(&[]);
                store.mk(proverb_types::Kind::Tuple(items))
            }
        })
    }
}
fn receiver_matches(
    checked: &Checked,
    ty: proverb_types::Ty,
    parameters: &[proverb_types::Generic],
    receiver: &Receiver,
) -> bool {
    Receiver::from_type(checked, ty, parameters)
        .is_some_and(|pattern| pattern.matches(receiver, parameters, &mut BTreeMap::new()))
}

impl Traits {
    pub fn function_name(&self, id: FnId, names: &Names) -> String {
        self.tasks
            .get(&id.0)
            .map(|t| t.name.clone())
            .unwrap_or_else(|| logical_name(&names.fns[&id]))
    }
    pub fn new(
        resolved: &Resolved,
        checked: &Checked,
        names: &Names,
        program: &proverb_core::Program,
        diags: &mut Vec<(FileId, Diagnostic)>,
    ) -> Self {
        let mut result = Self {
            model_program: proverb_core::Program {
                structs: program.structs.clone(),
                generics: proverb_core::GenericDeclarations {
                    structs: program.generics.structs.clone(),
                    enums: program.generics.enums.clone(),
                    ..Default::default()
                },
                logical_definitions: vec![],
                target: program.target,
                type_exports: vec![],
                enums: program.enums.clone(),
                perms: vec![],
                fns: vec![],
                scopes: vec![],
                statics: vec![],
            },
            records: checked
                .sigs
                .adts
                .iter()
                .filter_map(|(&id, adt)| {
                    let fields = logical_fields(checked, adt)?;
                    let origin = proverb_core::ModelOrigin {
                        name: names.items.get(&id)?.clone(),
                        arguments: vec![],
                    };
                    let (tail, _) = proverb_core::runtime_model::marker(&origin).ok()?;
                    Some((
                        id,
                        LogicalRecord {
                            tail,
                            fields,
                            names: adt.fields.iter().map(|f| f.name.clone()).collect(),
                        },
                    ))
                })
                .collect(),
            model_names: names.items.clone(),
            interfaces: Default::default(),
            implementations: vec![],
            tasks: Default::default(),
            proposition_tasks: Default::default(),
            proposition_constructors: Default::default(),
        };
        let mut declarations: Vec<_> = checked.sigs.traits.iter().collect();
        declarations.sort_by_key(|(id, _)| id.0);
        for (&id, tr) in declarations {
            if !names.items.contains_key(&id) {
                continue;
            }
            let methods: Vec<_> = tr
                .methods
                .iter()
                .copied()
                .filter(|id| {
                    let f = &checked.sigs.fns[id.0 as usize];
                    f.logic && !f.permission_step
                })
                .collect();
            if methods.is_empty() && !tr.associated.iter().any(|a| a.logical) {
                continue;
            }
            let file = resolved.world.file(tr.file);
            let decl = file.parsed.tree.node(tr.node);
            let logical_carrier = decl.child(K::Bounds).is_some_and(|bounds| {
                bounds.children().filter(|b| b.kind() == K::Bound).any(|bound| {
                    bound.child(K::PathType)
                        .and_then(|p| p.children().filter(|n| n.kind() == K::PathSeg).last())
                        .and_then(|s| s.child(K::Ident))
                        .is_some_and(|token| {
                            matches!(resolved_at(resolved, tr.file, token.index()), Some(Def::Builtin(i))
                                if proverb_resolve::names::BUILTIN[i as usize].0 == "Logical")
                        })
                })
            });
            fn uses_self_input(
                resolved: &Resolved,
                file: FileId,
                n: Node<'_>,
                snapshot: bool,
            ) -> bool {
                if n.kind() == K::Block {
                    return false;
                }
                fn has_self(resolved: &Resolved, file: FileId, n: Node<'_>) -> bool {
                    if n.is_token() {
                        resolved_at(resolved, file, n.index()) == Some(Def::SelfType)
                    } else {
                        n.children().any(|n| has_self(resolved, file, n))
                    }
                }
                if has_self(resolved, file, n)
                    && matches!(n.kind(), K::PathExpr | K::PathType)
                    && n.children().any(|part| {
                        part.kind() == K::PathSeg
                            && part.child(K::Ident).is_some_and(|name| {
                                match resolved_at(resolved, file, name.index()) {
                                    Some(Def::Builtin(i)) => {
                                        snapshot
                                            && proverb_resolve::names::BUILTIN[i as usize].0
                                                == "Snap"
                                    }
                                    Some(Def::Planned(i)) => {
                                        !snapshot
                                            && proverb_resolve::names::PLANNED[i as usize].0
                                                == "ModelOf"
                                    }
                                    _ => false,
                                }
                            })
                    })
                {
                    return true;
                }
                n.children()
                    .filter(|n| !n.is_token())
                    .any(|n| uses_self_input(resolved, file, n, snapshot))
            }
            let uses_input = |snapshot| {
                methods.iter().any(|fid| {
                    uses_self_input(
                        resolved,
                        tr.file,
                        file.parsed.tree.node(checked.sigs.fns[fid.0 as usize].node),
                        snapshot,
                    )
                })
            };
            let self_model = logical_carrier || uses_input(false);
            let self_snapshot = uses_input(true);
            result.interfaces.insert(
                id,
                Interface {
                    self_model,
                    self_snapshot,
                    logical_carrier,
                    members: vec![],
                    ty: c("True"),
                },
            );
            let interface = (|| -> Result<()> {
                if !tr.generics.is_empty() || !tr.bounds.is_empty() {
                    return Err(unsupported(
                        decl,
                        "a logical interface with trait parameters or supertrait bounds",
                    ));
                }
                for associated in tr.associated.iter().filter(|a| a.logical) {
                    let node = file.parsed.tree.node(associated.node);
                    let members = &mut result.interfaces.get_mut(&id).unwrap().members;
                    if members.iter().any(|m| m.name == associated.name) {
                        return Err(unsupported(node, "a duplicate logical associated type"));
                    }
                    members.push(associated::logical_member(associated, node)?);
                }
                // Signature dependencies, rather than source order, determine
                // the dependent telescope. No member value is assumed here.
                let mut pending = methods;
                while !pending.is_empty() {
                    let mut failure = None;
                    let mut ready = None;
                    for (at, fid) in pending.iter().copied().enumerate() {
                        let f = &checked.sigs.fns[fid.0 as usize];
                        let decl = file.parsed.tree.node(f.node);
                        let member = (|| -> Result<Member> {
                            if decl.child(K::Generics).is_some() {
                                return Err(unsupported(
                                    decl,
                                    "a polymorphic logical trait member",
                                ));
                            }
                            let mut cx = Context::new(
                                resolved,
                                checked,
                                names,
                                &result,
                                fid,
                                None,
                                CheckedLogicEnv::new(program.logical_definitions.clone()).map_err(
                                    |message| {
                                        Box::new(crate::codes::core_rejected(decl.span(), &message))
                                    },
                                )?,
                            );
                            cx.bind_self_inputs(&result.interfaces[&id]);
                            for (m, member) in result.interfaces[&id].members.iter().enumerate() {
                                cx.member_parameters.push((id, m, cx.parameters.len()));
                                cx.parameters.push((u32::MAX, member.ty.clone()));
                            }
                            let prefix = cx.parameters.len();
                            let (_, ty) = signature(&mut cx, decl, false)?;
                            let ty = cx.close_from(prefix, ty, false);
                            cx.parameters.truncate(prefix);
                            let inferred = cx.infer(ty.clone(), decl)?;
                            let Term::Sort { level } = inferred else {
                                return Err(cx.mismatch(decl));
                            };
                            Ok(Member {
                                function: Some(fid),
                                name: f.name.clone(),
                                ty,
                                level,
                            })
                        })();
                        match member {
                            Ok(m) => {
                                ready = Some((at, m));
                                break;
                            }
                            Err(d) => failure = Some(d),
                        }
                    }
                    let Some((at, member)) = ready else {
                        return Err(failure.unwrap());
                    };
                    pending.remove(at);
                    result.interfaces.get_mut(&id).unwrap().members.push(member);
                }
                let interface = result.interfaces.get_mut(&id).unwrap();
                let ty = tuple_type(&interface.members);
                interface.ty = (0..usize::from(self_model) + usize::from(self_snapshot))
                    .fold(ty, |body, _| lam(Term::Sort { level: 1 }, body));
                Ok(())
            })();
            if let Err(d) = interface {
                result.interfaces.remove(&id);
                diags.push((tr.file, *d));
            }
        }

        for (index, f) in checked.sigs.fns.iter().enumerate() {
            let fid = FnId(index as u32);
            if !f.logic || f.permission_step || !names.fns.contains_key(&fid) {
                continue;
            }
            let file = resolved.world.file(f.file);
            if f.trait_owner.is_some() && file.parsed.tree.node(f.node).child(K::Block).is_none() {
                continue;
            }
            let name = if let Some(owner) = f.owner {
                format!("$source logical implementation {} {}", owner.0, f.name)
            } else {
                logical_name(&names.fns[&fid])
            };
            result.tasks.insert(
                fid.0,
                Task {
                    function: Some(fid),
                    proposition: None,
                    default_for: None,
                    witness_for: None,
                    file: f.file,
                    name,
                },
            );
        }
        let mut next = checked.sigs.fns.len() as u32;
        'implementations: for (i, imp) in checked.sigs.impls.iter().enumerate() {
            if resolved.world.in_std(resolved.world.file(imp.file).module)
                && !names
                    .std_implementations
                    .contains(&proverb_types::ImplId(i as u32))
            {
                continue;
            }
            let Some((Def::Item(tr), _)) = &imp.interface else {
                continue;
            };
            let fungible = resolved.world.is_std_item(*tr, "perm", "Fungible");
            for declared in &checked.sigs.traits[tr].methods {
                let declaration = &checked.sigs.fns[declared.0 as usize];
                let Some(provided) = imp
                    .methods
                    .iter()
                    .map(|id| &checked.sigs.fns[id.0 as usize])
                    .find(|f| f.name == declaration.name)
                else {
                    continue;
                };
                if provided.logic != declaration.logic {
                    diags.push((
                        provided.file,
                        Diagnostic::new(
                            proverb_types::codes::MISMATCH,
                            "the implementation must preserve whether this method is logical",
                            provided.name_span,
                            "does not match the trait declaration",
                        )
                        .help("use the same `logic fn` or `fn` declaration as the trait"),
                    ));
                    continue 'implementations;
                }
                if fungible {
                    let source = resolved
                        .world
                        .file(provided.file)
                        .parsed
                        .tree
                        .node(provided.node);
                    if provided.receiver.is_some()
                        || provided.params.len() != 2
                        || provided
                            .params
                            .iter()
                            .any(|p| p.mode != proverb_types::Mode::Shr || p.ty != imp.self_ty)
                        || provided.ret_mode != proverb_types::Mode::Val
                        || source.child(K::TrustedNote).is_some()
                    {
                        diags.push((provided.file, *unsupported(source,
                            "this Fungible method without the borrowed Self signature and a checked body")));
                        continue 'implementations;
                    }
                }
            }
            if fungible
                && imp.methods.iter().any(|id| {
                    charter::concrete_fungible_law(
                        resolved,
                        checked,
                        &checked.sigs.fns[id.0 as usize],
                    )
                })
            {
                continue;
            }
            let Some(interface) = result.interfaces.get(tr) else {
                continue;
            };
            let Some(receiver) = Receiver::from_type(checked, imp.self_ty, &imp.generics) else {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    Diagnostic::new(
                        codes::NOT_YET,
                        "logical trait implementations for this type are not supported yet",
                        decl.span(),
                        "unsupported implementing type",
                    ),
                ));
                continue;
            };
            let fungible_unit = fungible && receiver == Receiver::Unit;
            if fungible
                && !fungible_unit
                && !matches!(&receiver, Receiver::Item(id) | Receiver::Applied(id, _)
                if checked.sigs.adts.get(id).is_some_and(|adt| adt.logical && adt.copy)
                    && !names.deed_records.contains(id))
            {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    *unsupported(decl, "a Fungible implementation outside Copy logical data"),
                ));
                continue;
            }
            if interface.logical_carrier
                && !fungible_unit
                && !(resolved.world.is_lang(*tr, "logic.partial_equiv")
                    && matches!(
                        checked.sigs.interner.global_kind(imp.self_ty),
                        proverb_types::Kind::Associated(..)
                    ))
                && !matches!(&receiver, Receiver::Item(id) | Receiver::Applied(id, _)
                    if checked.sigs.adts.get(id).is_some_and(|d| d.logical))
            {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    *unsupported(decl, "a charter carrier without a represented logical type"),
                ));
                continue;
            }
            if result
                .scoped_inputs(interface, &receiver, &imp.generics, imp.generics.len())
                .is_none()
            {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    *unsupported(
                        decl,
                        "this implementation's receiver snapshot or logical model",
                    ),
                ));
                continue;
            }
            if imp
                .generics
                .iter()
                .any(|g| g.kind != proverb_types::GenericKind::Type)
            {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    *unsupported(
                        decl,
                        "a logical implementation with logical index parameters",
                    ),
                ));
                continue;
            }
            let mut bounds = vec![];
            for bound in &imp.bounds {
                let required = crate::source_std::logical_bound(resolved, checked, bound.interface);
                if !result.interfaces.contains_key(&required) {
                    continue;
                }
                let Some(receiver) = Receiver::from_type(checked, bound.receiver, &imp.generics)
                else {
                    diags.push((
                        imp.file,
                        *unsupported(
                            resolved.world.file(imp.file).parsed.tree.node(imp.node),
                            "this logical implementation bound receiver",
                        ),
                    ));
                    continue 'implementations;
                };
                if !bound.arguments.is_empty() {
                    diags.push((
                        imp.file,
                        *unsupported(
                            resolved.world.file(imp.file).parsed.tree.node(imp.node),
                            "a logical implementation bound with trait arguments",
                        ),
                    ));
                    continue 'implementations;
                }
                if result
                    .scoped_inputs(
                        &result.interfaces[&required],
                        &receiver,
                        &imp.generics,
                        imp.generics.len(),
                    )
                    .is_none()
                {
                    diags.push((
                        imp.file,
                        *unsupported(
                            resolved.world.file(imp.file).parsed.tree.node(imp.node),
                            "this logical implementation bound's snapshot or model",
                        ),
                    ));
                    continue 'implementations;
                }
                if !bounds.contains(&(receiver.clone(), required)) {
                    bounds.push((receiver, required));
                }
            }
            if let Some(member) = interface.members.iter().find(|m| {
                m.function.is_some_and(|function| {
                    !imp.methods
                        .iter()
                        .any(|id| checked.sigs.fns[id.0 as usize].name == m.name)
                        && !result.tasks.contains_key(&function.0)
                })
            }) {
                let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
                diags.push((
                    imp.file,
                    Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        format!(
                            "this implementation does not provide required logical method `{}`",
                            member.name
                        ),
                        decl.span(),
                        "a required method has no implementation",
                    )
                    .help(
                        "define the method with the trait's signature and a checked logical body",
                    ),
                ));
                continue;
            }
            let mut members = vec![];
            for member in &interface.members {
                let Some(function) = member.function else {
                    let file = resolved.world.file(imp.file);
                    let ty = (|| -> Result<Term> {
                        let environment = CheckedLogicEnv::new(program.logical_definitions.clone())
                            .map_err(|message| {
                                Box::new(crate::codes::core_rejected(
                                    file.parsed.tree.node(imp.node).span(),
                                    &message,
                                ))
                            })?;
                        let mut cx = Context::at_file(
                            resolved,
                            checked,
                            names,
                            &result,
                            imp.file,
                            environment,
                        );
                        cx.self_impl = Some(i);
                        cx.current = imp.methods.first().copied();
                        for parameter in &imp.generics {
                            cx.bind_model(Receiver::Local(parameter.decl));
                        }
                        for (receiver, bound) in &bounds {
                            cx.bind_witness(
                                receiver.clone(),
                                *bound,
                                file.parsed.tree.node(imp.node),
                            )?;
                        }
                        associated::logical_value(&mut cx, imp, &member.name)
                    })();
                    match ty {
                        Ok(ty) => members.push(ImplementedMember::LogicalType(ty)),
                        Err(error) => {
                            diags.push((imp.file, *error));
                            continue 'implementations;
                        }
                    }
                    continue;
                };
                if let Some(id) = imp
                    .methods
                    .iter()
                    .find(|id| checked.sigs.fns[id.0 as usize].name == member.name)
                {
                    members.push(ImplementedMember::Function(id.0));
                } else {
                    let name = format!("$source logical implementation {i} {}", member.name);
                    result.tasks.insert(
                        next,
                        Task {
                            function: Some(function),
                            proposition: None,
                            default_for: Some(i),
                            witness_for: None,
                            file: imp.file,
                            name,
                        },
                    );
                    members.push(ImplementedMember::Function(next));
                    next += 1;
                }
            }
            let witness = next;
            next += 1;
            result.tasks.insert(
                witness,
                Task {
                    function: None,
                    proposition: None,
                    default_for: None,
                    witness_for: Some(i),
                    file: imp.file,
                    name: format!("$source logical witness {i}"),
                },
            );
            result.implementations.push(Implementation {
                source: i,
                trait_id: *tr,
                receiver,
                parameters: imp.generics.clone(),
                bounds,
                task: witness,
                members,
            });
        }
        for (index, item) in resolved.world.items.iter().enumerate() {
            let prop = ItemId(index as u32);
            if item.kind != proverb_resolve::ItemKind::Prop
                || (resolved.world.in_std(item.module) && !names.std_logical_props.contains(&prop))
            {
                continue;
            }
            result.proposition_tasks.insert(prop, next);
            result.tasks.insert(
                next,
                Task {
                    function: None,
                    proposition: Some(prop),
                    default_for: None,
                    witness_for: None,
                    file: item.file,
                    name: propositions::family_name(prop),
                },
            );
            next += 1;
        }
        if !result.proposition_tasks.is_empty() {
            result.proposition_constructors = resolved
                .files
                .iter()
                .flat_map(|file| &file.uses)
                .filter_map(|use_| match use_.def {
                    Def::Variant(owner, arm) if result.proposition_tasks.contains_key(&owner) => {
                        Some((owner, arm))
                    }
                    _ => None,
                })
                .collect();
        }
        result
    }
    pub fn receiver(&self, cx: &Context<'_>, n: Node<'_>) -> Result<Receiver> {
        if n.kind() == K::TupleType && children(n).is_empty() {
            return Ok(Receiver::Unit);
        }
        if n.child(K::ValueArgs).is_some() {
            return Err(unsupported(n, "this indexed logical witness receiver"));
        }
        let segments: Vec<_> = n.children().filter(|n| n.kind() == K::PathSeg).collect();
        let last = segments
            .last()
            .ok_or_else(|| unsupported(n, "this logical witness receiver"))?;
        let deed = last
            .children()
            .find(|n| matches!(n.kind(), K::Ident | K::SelfUpper))
            .ok_or_else(|| unsupported(n, "this logical witness receiver"))?;
        self.receiver_segment(cx, *last, deed)
    }
    pub(super) fn receiver_segment(
        &self,
        cx: &Context<'_>,
        segment: Node<'_>,
        token: Node<'_>,
    ) -> Result<Receiver> {
        let root = self.receiver_deed(cx, token)?;
        let Some(generics) = segment.child(K::GenericArgs) else {
            return Ok(root);
        };
        let Receiver::Item(id) = root else {
            return Err(unsupported(
                segment,
                "type arguments on this logical witness receiver",
            ));
        };
        let args = children(generics)
            .into_iter()
            .map(|n| self.receiver(cx, n))
            .collect::<Result<Vec<_>>>()?;
        if cx
            .checked
            .sigs
            .adts
            .get(&id)
            .is_none_or(|d| d.generics.len() != args.len())
        {
            return Err(unsupported(
                segment,
                "a logical receiver with mismatched type arguments",
            ));
        }
        Ok(Receiver::Applied(id, args))
    }
    pub fn receiver_deed(&self, cx: &Context<'_>, token: Node<'_>) -> Result<Receiver> {
        match resolved_at(cx.resolved, cx.file, token.index()) {
            Some(Def::Local(l)) => Ok(Receiver::Local(l.decl)),
            Some(Def::SelfType) => {
                if let Some(i) = cx
                    .self_impl
                    .or(cx.scope().and_then(|f| f.owner).map(|id| id.0 as usize))
                {
                    let imp = &cx.checked.sigs.impls[i];
                    Receiver::from_type(cx.checked, imp.self_ty, &imp.generics).ok_or_else(|| {
                        Box::new(Diagnostic::new(
                            codes::NOT_YET,
                            "the compiler cannot use this implementation of the logical trait yet",
                            token.span(),
                            "unsupported type for `Self`",
                        ))
                    })
                } else if cx.scope().is_some() {
                    Ok(Receiver::SelfType)
                } else {
                    Err(unsupported(token, "`Self` outside a logical declaration"))
                }
            }
            Some(Def::Item(id)) => Ok(Receiver::Item(id)),
            Some(Def::Builtin(i)) => Ok(Receiver::Builtin(i)),
            _ => Err(unsupported(token, "this logical witness receiver")),
        }
    }
    pub fn bound_traits(&self, cx: &Context<'_>, receiver: &Receiver) -> Vec<ItemId> {
        match receiver {
            Receiver::SelfType => {
                let Some(f) = cx.scope() else {
                    return vec![];
                };
                if let Some(id) = cx.self_impl.or(f.owner.map(|i| i.0 as usize)) {
                    return self
                        .implementations
                        .iter()
                        .filter(|i| i.source == id)
                        .map(|i| i.trait_id)
                        .collect();
                }
                f.trait_owner.into_iter().collect()
            }
            Receiver::Local(decl) => {
                let (generics, bounds) = cx.generic_signature();
                let Some(index) = generics.iter().position(|g| g.decl == *decl) else {
                    return vec![];
                };
                bounds.iter().filter(|b|self.interfaces.contains_key(&b.interface)&&b.arguments.is_empty()&&matches!(cx.checked.sigs.interner.global_kind(b.receiver),proverb_types::Kind::Param(p) if p as usize==index)).map(|b|b.interface).collect()
            }
            _ => cx
                .checked
                .sigs
                .impls
                .iter()
                .filter(|i| receiver_matches(cx.checked, i.self_ty, &i.generics, receiver))
                .filter_map(|i| match i.interface {
                    Some((Def::Item(tr), _)) => Some(tr),
                    _ => None,
                })
                .collect(),
        }
    }
    fn implementation(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        tr: ItemId,
    ) -> Option<&Implementation> {
        self.implementations.iter().find(|i| {
            i.trait_id == tr
                && if *receiver == Receiver::SelfType {
                    cx.self_impl
                        .or(cx.scope().and_then(|f| f.owner).map(|i| i.0 as usize))
                        == Some(i.source)
                } else {
                    i.receiver
                        .matches(receiver, &i.parameters, &mut BTreeMap::new())
                }
        })
    }
    fn implementation_arguments(
        &self,
        cx: &Context<'_>,
        imp: &Implementation,
        receiver: &Receiver,
        at: Node<'_>,
    ) -> Result<Vec<Term>> {
        let mut bindings = BTreeMap::new();
        let actual = if *receiver == Receiver::SelfType {
            &imp.receiver
        } else {
            receiver
        };
        if !imp.receiver.matches(actual, &imp.parameters, &mut bindings) {
            return Err(unsupported(at, "this logical implementation application"));
        }
        let mut arguments = vec![];
        for parameter in &imp.parameters {
            let actual = bindings.get(&parameter.decl).ok_or_else(|| {
                unsupported(at, "an undetermined logical implementation type parameter")
            })?;
            self.classes(cx, actual, parameter, at)?;
            arguments.push(
                cx.model(actual).ok_or_else(|| {
                    unsupported(at, "this logical implementation argument's model")
                })?,
            );
        }
        for (receiver, tr) in &imp.bounds {
            arguments.push(self.witness(cx, &receiver.substitute(&bindings), *tr, at)?);
        }
        Ok(arguments)
    }
    /// Scope used by every supplied logical member and by its sealed witness.
    fn implementation_scope(&self, imp: &Implementation) -> (Vec<Term>, Vec<Term>) {
        let mut domains = vec![Term::Sort { level: 1 }; imp.parameters.len()];
        for (receiver, tr) in &imp.bounds {
            let interface = &self.interfaces[tr];
            let inputs = self
                .scoped_inputs(interface, receiver, &imp.parameters, domains.len())
                .expect("validated implementation-bound receiver inputs");
            domains.push(interface.type_at(inputs));
        }
        let arguments = (0..domains.len())
            .map(|i| Term::Bound {
                index: (domains.len() - 1 - i) as u32,
            })
            .collect();
        (domains, arguments)
    }
    pub fn bind_implementation(&self, cx: &mut Context<'_>, at: Node<'_>) -> Result<()> {
        let Some(owner) = cx
            .self_impl
            .or(cx.scope().and_then(|f| f.owner).map(|id| id.0 as usize))
        else {
            return Ok(());
        };
        let Some(imp) = self.implementations.iter().find(|i| i.source == owner) else {
            return Ok(());
        };
        for parameter in &imp.parameters {
            cx.bind_model(Receiver::Local(parameter.decl));
        }
        for (receiver, tr) in &imp.bounds {
            cx.bind_witness(receiver.clone(), *tr, at)?;
        }
        Ok(())
    }
    pub fn classes(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        parameter: &proverb_types::Generic,
        at: Node<'_>,
    ) -> Result<()> {
        if parameter.maybe_linear && !parameter.copy {
            return Ok(());
        }
        let scope = cx.scope().ok_or_else(|| {
            unsupported(at, "generic class evidence in a proposition declaration")
        })?;
        let mut store = proverb_types::ty::Types::new(&cx.checked.sigs.interner);
        let ty = receiver.type_in(cx, &mut store, at)?;
        let (copy, discard) =
            proverb_types::class_evidence(cx.resolved, &cx.checked.sigs, &store, scope, ty)
                .map_err(|_| unsupported(at, "class evidence for this logical type argument"))?;
        let missing = if parameter.copy && !copy {
            Some("Copy")
        } else if !parameter.maybe_linear && !discard {
            Some("Discard")
        } else {
            None
        };
        if let Some(class) = missing {
            return Err(Box::new(Diagnostic::new(proverb_types::codes::GENERIC_REQUIREMENT,
                format!("`{}` does not satisfy `{class}` required by `{}`",at.text(cx.text),parameter.name),
                at.span(),format!("this type is not known to satisfy `{class}`"))
                .note(if class=="Discard" {"generic type parameters require Discard by default"} else {"the declaration requires Copy evidence"})
                .help(format!("use a type satisfying `{class}`, or change the declared bound and check the generic body again"))));
        }
        Ok(())
    }
    pub(super) fn has_law(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        tr: ItemId,
        at: Node<'_>,
    ) -> bool {
        let Some(scope) = cx.scope() else {
            return false;
        };
        let mut store = proverb_types::ty::Types::new(&cx.checked.sigs.interner);
        let Ok(ty) = receiver.type_in(cx, &mut store, at) else {
            return false;
        };
        proverb_types::has_model_relation(&cx.checked.sigs, &mut store, scope, ty, tr)
    }

    // Use one canonical operation at exact definitions, at their callers
    // and when passing the relation to a weaker generic function.
    fn exact_carrier(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        tr: ItemId,
        at: Node<'_>,
    ) -> Option<Term> {
        let w = &cx.resolved.world;
        if !w.is_lang(tr, "logic.partial_equiv")
            || matches!(receiver, Receiver::SelfType | Receiver::Builtin(_))
        {
            return None;
        }
        let exact = w.lang_item("logic.exact_equiv")?;
        self.has_law(cx, receiver, exact, at)
            .then(|| cx.model(receiver))
            .flatten()
    }
    fn direct_witness(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        tr: ItemId,
        at: Node<'_>,
    ) -> Result<Option<Term>> {
        if let Some(ty) = self.exact_carrier(cx, receiver, tr, at) {
            let relation = app(cu("Eq", vec![1]), ty.clone());
            return Ok(Some(tuple_value(
                &self.interfaces[&tr].members_at(&[ty]),
                &[relation],
            )));
        }
        if let Some((_, _, position)) = cx
            .witness_parameters
            .iter()
            .find(|(r, t, _)| r == receiver && *t == tr)
        {
            return Ok(Some(Term::Bound {
                index: (cx.parameters.len() - 1 - position) as u32,
            }));
        }
        // The scalar relation is kernel equality (logic.eq.equiv).
        // Pass the same checked operation when a generic caller needs it.
        if cx.resolved.world.is_lang(tr, "logic.partial_equiv")
            && let Receiver::Builtin(index) = receiver
            && let Some(ty) = match proverb_resolve::names::BUILTIN[*index as usize].0 {
                "Nat" => Some(c("Nat")),
                "Int" => Some(c("Int")),
                _ => cx.model(receiver),
            }
            && [c("Nat"), c("Int"), c("Bool")].contains(&ty)
        {
            let relation = app(cu("Eq", vec![1]), ty.clone());
            return Ok(Some(tuple_value(
                &self.interfaces[&tr].members_at(&[ty]),
                &[relation],
            )));
        }
        if *receiver == Receiver::SelfType
            && cx.scope().and_then(|f| f.trait_owner) == Some(tr)
            && cx.self_impl.is_none()
        {
            let values = self.interfaces[&tr]
                .members
                .iter()
                .enumerate()
                .map(|(member, _)| {
                    cx.member_parameters
                        .iter()
                        .find(|(t, m, _)| *t == tr && *m == member)
                        .map(|(_, _, pos)| Term::Bound {
                            index: (cx.parameters.len() - 1 - pos) as u32,
                        })
                        .ok_or_else(|| {
                            unsupported(at, "a default requiring its complete logical witness")
                        })
                })
                .collect::<Result<Vec<_>>>()?;
            let interface = &self.interfaces[&tr];
            let inputs = interface.inputs_at(cx, receiver).ok_or_else(|| {
                unsupported(at, "this logical witness's receiver snapshot or model")
            })?;
            return Ok(Some(tuple_value(&interface.members_at(&inputs), &values)));
        }
        Ok(None)
    }
    pub fn witness(
        &self,
        cx: &Context<'_>,
        receiver: &Receiver,
        tr: ItemId,
        at: Node<'_>,
    ) -> Result<Term> {
        #[derive(Clone)]
        enum Ref {
            Outer(Term),
            Node(usize),
        }
        impl Ref {
            fn at(&self, count: usize) -> Term {
                match self {
                    Self::Outer(t) => shifted(t, count as u32, 0),
                    Self::Node(i) => Term::Bound {
                        index: (count - 1 - i) as u32,
                    },
                }
            }
        }
        struct NodeValue {
            ty: Term,
            value: Term,
        }
        struct Builder<'a, 'c> {
            traits: &'a Traits,
            cx: &'a Context<'c>,
            nodes: Vec<NodeValue>,
            memo: Vec<(Receiver, ItemId, Ref)>,
            active: Vec<(Receiver, ItemId)>,
        }
        impl Builder<'_, '_> {
            fn resolve(&mut self, receiver: &Receiver, tr: ItemId, at: Node<'_>) -> Result<Ref> {
                if let Some(value) = self.traits.direct_witness(self.cx, receiver, tr, at)? {
                    return Ok(Ref::Outer(value));
                }
                if let Some((_, _, value)) =
                    self.memo.iter().find(|(r, t, _)| r == receiver && *t == tr)
                {
                    return Ok(value.clone());
                }
                if self.active.contains(&(receiver.clone(), tr)) {
                    return Err(unsupported(at, "cyclic logical witness selection"));
                }
                let imp = self
                    .traits
                    .implementation(self.cx, receiver, tr)
                    .ok_or_else(|| {
                        unsupported(at, "logical evidence for this trait application")
                    })?;
                self.active.push((receiver.clone(), tr));
                let mut bindings = BTreeMap::new();
                let actual = if *receiver == Receiver::SelfType {
                    &imp.receiver
                } else {
                    receiver
                };
                if !imp.receiver.matches(actual, &imp.parameters, &mut bindings) {
                    return Err(unsupported(at, "this logical implementation application"));
                }
                let mut bound_values = vec![];
                for (bound, tr) in &imp.bounds {
                    bound_values.push(self.resolve(&bound.substitute(&bindings), *tr, at)?);
                }
                let mut value = c(&self.traits.tasks[&imp.task].name);
                for parameter in &imp.parameters {
                    let actual = bindings.get(&parameter.decl).ok_or_else(|| {
                        unsupported(at, "an undetermined logical implementation type parameter")
                    })?;
                    self.traits.classes(self.cx, actual, parameter, at)?;
                    let model = self.cx.model(actual).ok_or_else(|| {
                        unsupported(at, "this logical implementation argument's model")
                    })?;
                    value = app(value, shifted(&model, self.nodes.len() as u32, 0));
                }
                for bound in &bound_values {
                    value = app(value, bound.at(self.nodes.len()));
                }
                self.active.pop();
                if imp.parameters.is_empty() && bound_values.is_empty() {
                    return Ok(Ref::Outer(value));
                }
                let interface = &self.traits.interfaces[&tr];
                let inputs = interface
                    .inputs_at(self.cx, receiver)
                    .ok_or_else(|| {
                        unsupported(at, "this logical witness's receiver snapshot or model")
                    })?
                    .into_iter()
                    .map(|term| shifted(&term, self.nodes.len() as u32, 0))
                    .collect();
                let result = Ref::Node(self.nodes.len());
                self.nodes.push(NodeValue {
                    ty: interface.type_at(inputs),
                    value,
                });
                self.memo.push((receiver.clone(), tr, result.clone()));
                Ok(result)
            }
        }
        let mut builder = Builder {
            traits: self,
            cx,
            nodes: vec![],
            memo: vec![],
            active: vec![],
        };
        let result = builder.resolve(receiver, tr, at)?.at(builder.nodes.len());
        Ok(builder
            .nodes
            .into_iter()
            .rev()
            .fold(result, |body, node| Term::LetE {
                r#type: Box::new(node.ty),
                value: Box::new(node.value),
                body: Box::new(body),
            }))
    }
    fn member_path<'a>(
        &self,
        cx: &Context<'_>,
        path: Node<'a>,
    ) -> Result<Option<(Receiver, Node<'a>, Option<ItemId>)>> {
        if path.child(K::ValueArgs).is_some() {
            return Err(unsupported(path, "this indexed logical call"));
        }
        let member = if matches!(path.kind(), K::QualifiedExpr | K::QualifiedType) {
            let parts: Vec<_> = path
                .children()
                .filter(|n| matches!(n.kind(), K::PathType | K::TupleType))
                .collect();
            let [receiver, trait_path] = parts.as_slice() else {
                return Err(unsupported(path, "this logical qualification"));
            };
            if path.child(K::GenericArgs).is_some()
                || trait_path.child(K::ValueArgs).is_some()
                || trait_path.children().any(|n| {
                    n.kind() == K::PathSeg
                        && (n.child(K::GenericArgs).is_some() || n.child(K::ValueArgs).is_some())
                })
            {
                return Err(unsupported(path, "arguments on this logical member"));
            }
            let token = trait_path
                .children()
                .filter(|n| n.kind() == K::PathSeg)
                .last()
                .and_then(|n| n.child(K::Ident))
                .ok_or_else(|| unsupported(path, "this logical qualification"))?;
            let Some(Def::Item(tr)) = resolved_at(cx.resolved, cx.file, token.index()) else {
                return Err(unsupported(path, "this logical qualification"));
            };
            (
                self.receiver(cx, *receiver)?,
                path.child(K::Ident)
                    .ok_or_else(|| unsupported(path, "this logical member"))?,
                Some(tr),
            )
        } else {
            let segments: Vec<_> = path.children().filter(|n| n.kind() == K::PathSeg).collect();
            if segments.len() != 2 {
                return Ok(None);
            }
            let Some(last) = segments[1].child(K::Ident) else {
                return Ok(None);
            };
            if resolved_at(cx.resolved, cx.file, last.index()) != Some(Def::Member) {
                return Ok(None);
            }
            if segments[1].child(K::GenericArgs).is_some()
                || segments.iter().any(|s| s.child(K::ValueArgs).is_some())
            {
                return Err(unsupported(path, "arguments on this logical member"));
            }
            let root = segments[0]
                .children()
                .find(|n| matches!(n.kind(), K::Ident | K::SelfUpper))
                .ok_or_else(|| unsupported(path, "this logical member receiver"))?;
            (self.receiver_segment(cx, segments[0], root)?, last, None)
        };
        Ok(Some(member))
    }

    pub fn method_target(&self, cx: &Context<'_>, path: Node<'_>) -> Result<Option<MethodTarget>> {
        let Some((receiver, last, qualified)) = self.member_path(cx, path)? else {
            return Ok(None);
        };
        let mut candidates: Vec<(Option<ItemId>, FnId)> = self
            .bound_traits(cx, &receiver)
            .into_iter()
            .filter(|tr| qualified.is_none_or(|q| q == *tr))
            .flat_map(|tr| {
                cx.checked.sigs.traits[&tr]
                    .methods
                    .iter()
                    .copied()
                    .map(move |f| (Some(tr), f))
            })
            .filter(|(_, f)| cx.checked.sigs.fns[f.0 as usize].name == last.text(cx.text))
            .collect();
        // Ordinary own methods and runtime members remain candidates. Logical
        // context and the desired result do not select among source names.
        if qualified.is_none() {
            for imp in &cx.checked.sigs.impls {
                if imp.interface.is_none()
                    && receiver_matches(cx.checked, imp.self_ty, &imp.generics, &receiver)
                {
                    candidates.extend(
                        imp.methods
                            .iter()
                            .filter(|f| {
                                cx.checked.sigs.fns[f.0 as usize].name == last.text(cx.text)
                            })
                            .map(|f| (None, *f)),
                    );
                }
            }
        }
        if matches!(receiver, Receiver::Local(_) | Receiver::SelfType) {
            let mut seen = vec![];
            candidates.retain(|c| {
                if seen.contains(c) {
                    false
                } else {
                    seen.push(*c);
                    true
                }
            });
        }
        let world = &cx.resolved.world;
        let visible: Vec<_> = candidates
            .iter()
            .copied()
            .filter(|(_, fid)| {
                let f = &cx.checked.sigs.fns[fid.0 as usize];
                world.visibility_permits(f.vis, f.visibility_file, cx.file)
            })
            .collect();
        if visible.is_empty() && !candidates.is_empty() {
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::MEMBER_NOT_VISIBLE,
                    format!(
                        "the trait declaring `{}` is not visible here",
                        last.text(cx.text)
                    ),
                    last.span(),
                    "used outside its visibility",
                )
                .help("expose the trait at the intended visibility, or use a public operation"),
            ));
        }
        let candidates = visible;
        if candidates.len() > 1 {
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::METHOD_CLASH,
                    format!(
                        "more than one method named `{}` is available",
                        last.text(cx.text)
                    ),
                    last.span(),
                    "the receiver and declared bounds do not select one method",
                )
                .help("write a fully qualified call naming the intended trait application"),
            ));
        }
        let [(owner, function)] = candidates.as_slice() else {
            return Err(unsupported(
                path,
                "this logical member without one represented trait",
            ));
        };
        Ok(Some(MethodTarget {
            receiver,
            owner: *owner,
            function: *function,
        }))
    }
    pub fn method(&self, cx: &Context<'_>, path: Node<'_>) -> Result<Option<Term>> {
        let Some(target) = self.method_target(cx, path)? else {
            return Ok(None);
        };
        let receiver = target.receiver;
        let fid = &target.function;
        let Some(tr) = target.owner.as_ref() else {
            if !cx.checked.sigs.fns[fid.0 as usize].logic {
                return Err(unsupported(path, "a runtime member in pure logical code"));
            }
            if !cx.names.fns.contains_key(fid) {
                return Err(unsupported(path, "this logical member's source body"));
            }
            return Ok(Some(c(&self.function_name(*fid, cx.names))));
        };
        self.logical_member(cx, path, receiver, *tr, *fid).map(Some)
    }

    pub(super) fn logical_member(
        &self,
        cx: &Context<'_>,
        path: Node<'_>,
        receiver: Receiver,
        owner: ItemId,
        function: FnId,
    ) -> Result<Term> {
        if let Some(ty) = self.exact_carrier(cx, &receiver, owner, path) {
            return Ok(app(cu("Eq", vec![1]), ty));
        }
        let tr = &owner;
        let member = self
            .interfaces
            .get(tr)
            .and_then(|t| t.members.iter().position(|m| m.function == Some(function)))
            .ok_or_else(|| {
                unsupported(
                    path,
                    "a runtime or unrepresented member in pure logical code",
                )
            })?;
        let member = &member;
        if receiver == Receiver::SelfType
            && let Some((_, _, position)) = cx
                .member_parameters
                .iter()
                .find(|(t, m, _)| t == tr && m == member)
        {
            return Ok(Term::Bound {
                index: (cx.parameters.len() - 1 - position) as u32,
            });
        }
        if !cx
            .witness_parameters
            .iter()
            .any(|(r, t, _)| r == &receiver && t == tr)
            && let Some(imp) = self.implementation(cx, &receiver, *tr)
        {
            let args = self.implementation_arguments(cx, imp, &receiver, path)?;
            return Ok(self.member_value(&imp.members[*member], &args));
        }
        let value = self.witness(cx, &receiver, *tr, path)?;
        let interface = &self.interfaces[tr];
        let inputs = interface
            .inputs_at(cx, &receiver)
            .ok_or_else(|| unsupported(path, "this logical member's receiver snapshot or model"))?;
        let members = interface.members_at(&inputs);
        Ok(if interface.logical_carrier {
            dependent_projection(&members, *member, value)
        } else {
            projection(&members, *member, value)
        })
    }
    fn member_value(&self, member: &ImplementedMember, arguments: &[Term]) -> Term {
        match member {
            ImplementedMember::Function(id) => {
                apps(c(&self.tasks[id].name), arguments.iter().cloned())
            }
            ImplementedMember::LogicalType(ty) => instantiate(ty, arguments, 0),
        }
    }
    pub fn expected_member_type(&self, id: u32) -> Option<Term> {
        self.implementations.iter().find_map(|i| {
            i.members
                .iter()
                .position(|m| m.function() == Some(id))
                .map(|m| {
                    let interface = &self.interfaces[&i.trait_id];
                    let (domains, arguments) = self.implementation_scope(i);
                    let inputs = self
                        .scoped_inputs(interface, &i.receiver, &i.parameters, domains.len())
                        .expect("validated implementation receiver inputs");
                    let members = interface.members_at(&inputs);
                    let preceding = i.members[..m]
                        .iter()
                        .map(|member| self.member_value(member, &arguments))
                        .collect::<Vec<_>>();
                    domains.into_iter().rev().fold(
                        instantiate(&members[m].ty, &preceding, 0),
                        |body, domain| pi(domain, body),
                    )
                })
        })
    }

    /// Administrative selections from one checked implementation dictionary.
    /// These pairs name the same declaration; they never expose a source body.
    pub fn selected_members(&self, witness: &Term) -> Vec<(Term, Term)> {
        let mut head = witness;
        let mut arguments = Vec::new();
        while let Term::App { r#fn, arg } = head {
            arguments.push((**arg).clone());
            head = r#fn;
        }
        arguments.reverse();
        let Some(implementation) = self
            .implementations
            .iter()
            .find(|i| head == &c(&self.tasks[&i.task].name))
        else {
            return vec![];
        };
        let interface = &self.interfaces[&implementation.trait_id];
        let Some(inputs) = interface.inputs(
            || {
                self.model_with_parameters(
                    &implementation.receiver,
                    &implementation.parameters,
                    arguments.iter().cloned(),
                )
            },
            || self.snapshot(&implementation.receiver),
        ) else {
            return vec![];
        };
        let members = interface.members_at(&inputs);
        implementation
            .members
            .iter()
            .enumerate()
            .map(|(index, member)| {
                (
                    runtime::substitute_binders(&projection(&members, index, witness.clone())),
                    self.member_value(member, &arguments),
                )
            })
            .collect()
    }

    pub fn witness_definition(&self, source: usize) -> (Definition, u32) {
        let imp = self
            .implementations
            .iter()
            .find(|i| i.source == source)
            .unwrap();
        let interface = &self.interfaces[&imp.trait_id];
        let (domains, arguments) = self.implementation_scope(imp);
        let inputs = self
            .scoped_inputs(interface, &imp.receiver, &imp.parameters, domains.len())
            .expect("validated implementation receiver inputs");
        let members = interface.members_at(&inputs);
        let values: Vec<_> = imp
            .members
            .iter()
            .map(|member| self.member_value(member, &arguments))
            .collect();
        (
            Definition {
                name: self.tasks[&imp.task].name.clone(),
                r#type: domains
                    .iter()
                    .rev()
                    .fold(interface.type_at(inputs), |body, domain| {
                        pi(domain.clone(), body)
                    }),
                value: domains
                    .iter()
                    .rev()
                    .fold(tuple_value(&members, &values), |body, domain| {
                        lam(domain.clone(), body)
                    }),
                opaque_body: false,
            },
            1,
        )
    }
}

impl Traits {
    pub fn task_file(&self, checked: &Checked, id: u32) -> FileId {
        let task = &self.tasks[&id];
        task.function
            .map(|fid| checked.sigs.fns[fid.0 as usize].file)
            .unwrap_or(task.file)
    }
    pub fn task_span(
        &self,
        resolved: &Resolved,
        checked: &Checked,
        id: u32,
    ) -> proverb_syntax::Span {
        let task = &self.tasks[&id];
        if let Some(fid) = task.function {
            checked.sigs.fns[fid.0 as usize].name_span
        } else if let Some(prop) = task.proposition {
            resolved.world.item(prop).name_span
        } else {
            let imp = &checked.sigs.impls[task.witness_for.unwrap()];
            resolved
                .world
                .file(imp.file)
                .parsed
                .tree
                .node(imp.node)
                .span()
        }
    }
    pub fn dependencies(
        &self,
        resolved: &Resolved,
        checked: &Checked,
        names: &Names,
        part: runtime::TaskPart,
        typed: &BTreeSet<u32>,
        task_names: &std::collections::HashMap<&str, u32>,
    ) -> BTreeSet<u32> {
        let id = part.id();
        let include_body = !matches!(part, runtime::TaskPart::Predicate(_));
        let task = &self.tasks[&id];
        if let Some(i) = task.witness_for {
            return self
                .implementations
                .iter()
                .find(|d| d.source == i)
                .unwrap()
                .members
                .iter()
                .filter_map(ImplementedMember::function)
                .collect();
        }
        if let Some(i) = task.default_for {
            let imp = self.implementations.iter().find(|d| d.source == i).unwrap();
            let fid = task.function.unwrap();
            return std::iter::once(fid.0)
                .chain(
                    self.default_members(resolved, checked, fid)
                        .iter()
                        .filter_map(|m| imp.members[*m].function()),
                )
                .collect();
        }
        if let Some(prop) = task.proposition {
            let item = resolved.world.item(prop);
            let file = resolved.world.file(item.file);
            let span = file.parsed.tree.node(item.node).span();
            return resolved.files[item.file.0 as usize]
                .uses
                .iter()
                .filter_map(|u| {
                    let at = file.parsed.tree.node(u.at).span();
                    if at.start < span.start || at.end > span.end {
                        return None;
                    }
                    match u.def {
                        Def::Item(i) if i == prop => None,
                        Def::Item(i) => self.proposition_tasks.get(&i).copied().or_else(|| {
                            let id = checked.sigs.fn_of_item.get(&i)?.0;
                            self.tasks.contains_key(&id).then_some(id)
                        }),
                        Def::Variant(i, _) => self.proposition_tasks.get(&i).copied(),
                        _ => None,
                    }
                })
                .collect();
        }
        let fid = task.function.unwrap();
        let f = &checked.sigs.fns[fid.0 as usize];
        let file = resolved.world.file(f.file);
        let node = file.parsed.tree.node(f.node);
        let mut cx = Context::new(
            resolved,
            checked,
            names,
            self,
            fid,
            task.default_for,
            CheckedLogicEnv::new(vec![]).unwrap(),
        );
        if task.default_for.is_none()
            && f.owner.is_none()
            && let Some(tr) = f.trait_owner
            && self.interfaces.contains_key(&tr)
        {
            cx.bind_default_members(tr);
        }
        for b in &f.bounds {
            if self.interfaces.contains_key(&b.interface)
                && b.arguments.is_empty()
                && let proverb_types::Kind::Param(i) = checked.sigs.interner.global_kind(b.receiver)
                && let Some(g) = f.generics.get(i as usize)
            {
                let _ = cx.bind_witness(Receiver::Local(g.decl), b.interface, node);
            }
        }
        let mut deps = BTreeSet::new();
        let source_end = if include_body {
            node.span().end
        } else {
            node.child(K::Block)
                .map_or(node.span().end, |body| body.span().start)
        };
        for u in &resolved.files[f.file.0 as usize].uses {
            let at = file.parsed.tree.node(u.at).span();
            if at.start < node.span().start || at.end > source_end {
                continue;
            }
            if let Def::Item(i) | Def::Variant(i, _) = u.def
                && let Some(prop) = self.proposition_tasks.get(&i)
            {
                deps.insert(*prop);
            }
            if let Def::Item(i) = u.def
                && let Some(f) = checked.sigs.fn_of_item.get(&i)
                && (checked.sigs.fns[f.0 as usize].logic || typed.contains(&f.0))
                && self.tasks.contains_key(&f.0)
            {
                deps.insert(f.0);
            }
        }
        fn refs(t: &Term, names: &std::collections::HashMap<&str, u32>, out: &mut BTreeSet<u32>) {
            match t {
                Term::Constant { name, .. } => {
                    if let Some(id) = names.get(name.as_str()) {
                        out.insert(*id);
                    }
                }
                Term::App { r#fn, arg } => {
                    refs(r#fn, names, out);
                    refs(arg, names, out);
                }
                Term::Lam { domain, body } | Term::Pi { domain, body } => {
                    refs(domain, names, out);
                    refs(body, names, out);
                }
                Term::LetE {
                    r#type,
                    value,
                    body,
                } => {
                    refs(r#type, names, out);
                    refs(value, names, out);
                    refs(body, names, out);
                }
                _ => {}
            }
        }
        fn walk(
            cx: &mut Context<'_>,
            n: Node<'_>,
            names: &std::collections::HashMap<&str, u32>,
            out: &mut BTreeSet<u32>,
        ) {
            // Operators can select a member without naming it. Derived
            // implementations in particular follow their callers in the file.
            if n.kind() == K::BinExpr
                && let Ok(t) = cx.equivalence(n)
            {
                refs(&t, names, out);
            }
            if matches!(n.kind(), K::PathExpr | K::PathType | K::QualifiedExpr)
                && let Ok(t) = cx.expr(n)
            {
                refs(&t, names, out);
            }
            for child in n.children().filter(|n| !n.is_token()) {
                walk(cx, child, names, out);
            }
        }
        if include_body {
            walk(&mut cx, node, task_names, &mut deps);
        } else {
            for child in children(node).into_iter().filter(|n| n.kind() != K::Block) {
                walk(&mut cx, child, task_names, &mut deps);
            }
        }
        deps
    }
}

impl Traits {
    /// A runtime generic call can require a concrete logical witness even when
    /// its caller's source guarantee never names the trait. Read the checked
    /// call target, including inferred type arguments, before scheduling proofs.
    pub fn runtime_dependencies(
        &self,
        program: &proverb_core::Program,
        target: runtime::Target,
        tasks: &std::collections::HashMap<&str, u32>,
    ) -> BTreeSet<u32> {
        use proverb_core::{CallTarget, RVal, Stmt};
        let (function, scope) = target.data(program);
        let bounds = scope.bounds;
        let mut pending = function.body.iter().collect::<Vec<_>>();
        let mut dependencies = BTreeSet::new();
        while let Some(statement) = pending.pop() {
            match statement {
                Stmt::Block(statements) => pending.extend(statements),
                Stmt::Ite(_, yes, no) => pending.extend([yes.as_ref(), no.as_ref()]),
                Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                    pending.extend(arms.iter().map(|a| &a.body))
                }
                Stmt::Loop(_, body) => pending.push(body),
                Stmt::Assign(_, RVal::Instance(CallTarget::Function(name, types, indices), ..)) => {
                    let Some(callee) = program
                        .generics
                        .functions
                        .iter()
                        .find(|g| &g.definition.name == name)
                    else {
                        continue;
                    };
                    let substitution = proverb_core::generics::substitute::Substitution {
                        types: callee
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(types.iter().cloned())
                            .collect(),
                        indices: callee
                            .definition
                            .lparams
                            .iter()
                            .cloned()
                            .zip(indices.iter().cloned())
                            .collect(),
                    };
                    for application in callee.bounds.iter().map(|a| substitution.application(a)) {
                        if bounds.contains(&application) {
                            continue;
                        }
                        for implementation in &program.generics.impls {
                            if implementation.application == application
                                && let Some(Term::Constant { name, .. }) =
                                    &implementation.logical_witness
                                && let Some(task) = tasks.get(name.as_str())
                            {
                                dependencies.insert(*task);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        dependencies
    }
    /// The template is checked once under exactly the member evidence its
    /// body mentions. An instance applies that checked template; it never
    /// reopens the trait file's private helper bodies.
    pub fn default_members(
        &self,
        resolved: &Resolved,
        checked: &Checked,
        fid: FnId,
    ) -> BTreeSet<usize> {
        let f = &checked.sigs.fns[fid.0 as usize];
        let Some(tr) = f.trait_owner else {
            return BTreeSet::new();
        };
        let Some(interface) = self.interfaces.get(&tr) else {
            return BTreeSet::new();
        };
        let file = resolved.world.file(f.file);
        let mut needed = BTreeSet::new();
        struct DependencyScan<'a> {
            resolved: &'a Resolved,
            file: FileId,
            owner: ItemId,
            interface: &'a Interface,
            text: &'a str,
        }
        impl DependencyScan<'_> {
            fn has_self(&self, n: Node<'_>) -> bool {
                if n.is_token() {
                    resolved_at(self.resolved, self.file, n.index()) == Some(Def::SelfType)
                } else {
                    n.children().any(|n| self.has_self(n))
                }
            }
            fn walk(&self, n: Node<'_>, needed: &mut BTreeSet<usize>) {
                // These receiver input types use their own binders. Merely
                // naming one does not consume the implementation witness.
                if matches!(n.kind(), K::PathType | K::PathExpr) {
                    let segments: Vec<_> =
                        n.children().filter(|n| n.kind() == K::PathSeg).collect();
                    if let [segment] = segments.as_slice()
                        && segment.child(K::Ident).is_some_and(|name| {
                            match resolved_at(self.resolved, self.file, name.index()) {
                                Some(Def::Planned(i)) => {
                                    proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf"
                                }
                                Some(Def::Builtin(i)) => {
                                    proverb_resolve::names::BUILTIN[i as usize].0 == "Snap"
                                }
                                _ => false,
                            }
                        })
                    {
                        return;
                    }
                }
                if n.kind() == K::GenericArgs && self.has_self(n) {
                    needed.extend(0..self.interface.members.len());
                }
                if matches!(n.kind(), K::PathExpr | K::PathType) {
                    let segments: Vec<_> =
                        n.children().filter(|n| n.kind() == K::PathSeg).collect();
                    if n.kind() == K::PathType
                        && let [segment] = segments.as_slice()
                        && let Some(name) = segment.child(K::Ident)
                        && matches!(
                            resolved_at(self.resolved, self.file, name.index()),
                            Some(Def::Local(proverb_resolve::Local {
                                kind: proverb_resolve::LocalKind::Associated,
                                type_namespace: true,
                                ..
                            }))
                        )
                        && let Some(i) =
                            self.interface.members.iter().position(|m| {
                                m.function.is_none() && m.name == name.text(self.text)
                            })
                    {
                        needed.insert(i);
                    }
                    if let [root, last] = segments.as_slice()
                        && self.has_self(*root)
                        && let Some(name) = last.child(K::Ident)
                        && let Some(i) = self.interface.members.iter().position(|m| {
                            m.function.is_none() == (n.kind() == K::PathType)
                                && m.name == name.text(self.text)
                        })
                    {
                        needed.insert(i);
                    }
                }
                if matches!(n.kind(), K::QualifiedExpr | K::QualifiedType) {
                    let paths: Vec<_> = n.children().filter(|n| n.kind() == K::PathType).collect();
                    if let [receiver, trait_path] = paths.as_slice()
                        && self.has_self(*receiver)
                        && let Some(tr) = trait_path
                            .children()
                            .filter(|n| n.kind() == K::PathSeg)
                            .last()
                            .and_then(|s| s.child(K::Ident))
                        && resolved_at(self.resolved, self.file, tr.index())
                            == Some(Def::Item(self.owner))
                        && let Some(name) = n.child(K::Ident)
                        && let Some(i) = self.interface.members.iter().position(|m| {
                            m.function.is_none() == (n.kind() == K::QualifiedType)
                                && m.name == name.text(self.text)
                        })
                    {
                        needed.insert(i);
                    }
                }
                for child in n.children().filter(|n| !n.is_token()) {
                    self.walk(child, needed);
                }
            }
        }
        DependencyScan {
            resolved,
            file: f.file,
            owner: tr,
            interface,
            text: &file.text,
        }
        .walk(file.parsed.tree.node(f.node), &mut needed);
        fn prefix_refs(t: &Term, depth: u32, member: usize, out: &mut BTreeSet<usize>) {
            match t {
                Term::Bound { index }
                    if *index >= depth && ((*index - depth) as usize) < member =>
                {
                    out.insert(member - 1 - (*index - depth) as usize);
                }
                Term::App { r#fn, arg } => {
                    prefix_refs(r#fn, depth, member, out);
                    prefix_refs(arg, depth, member, out);
                }
                Term::Lam { domain, body } | Term::Pi { domain, body } => {
                    prefix_refs(domain, depth, member, out);
                    prefix_refs(body, depth + 1, member, out);
                }
                Term::LetE {
                    r#type,
                    value,
                    body,
                } => {
                    prefix_refs(r#type, depth, member, out);
                    prefix_refs(value, depth, member, out);
                    prefix_refs(body, depth + 1, member, out);
                }
                _ => {}
            }
        }
        loop {
            let previous = needed.clone();
            for i in &previous {
                prefix_refs(&interface.members[*i].ty, 0, *i, &mut needed);
            }
            if needed == previous {
                break;
            }
        }
        needed
    }
    pub fn default_definition(
        &self,
        resolved: &Resolved,
        checked: &Checked,
        id: u32,
        source: usize,
    ) -> (Definition, u32) {
        let task = &self.tasks[&id];
        let fid = task.function.unwrap();
        let imp = self
            .implementations
            .iter()
            .find(|i| i.source == source)
            .unwrap();
        let interface = &self.interfaces[&imp.trait_id];
        let member = interface
            .members
            .iter()
            .find(|m| m.function == Some(fid))
            .unwrap();
        let (domains, prefix) = self.implementation_scope(imp);
        let mut arguments = self
            .scoped_inputs(interface, &imp.receiver, &imp.parameters, domains.len())
            .expect("validated implementation receiver inputs");
        arguments.extend(
            self.default_members(resolved, checked, fid)
                .iter()
                .map(|i| self.member_value(&imp.members[*i], &prefix))
                .collect::<Vec<_>>(),
        );
        (
            Definition {
                name: task.name.clone(),
                r#type: self.expected_member_type(id).unwrap(),
                value: domains.into_iter().rev().fold(
                    apps(c(&self.tasks[&fid.0].name), arguments),
                    |body, domain| lam(domain, body),
                ),
                opaque_body: true,
            },
            member.level,
        )
    }
}
