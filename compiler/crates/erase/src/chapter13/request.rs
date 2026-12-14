//! The item interface to Chapter 13 erasure. Requests carry their revision
//! with them. Their identities do not. Reuse across revisions also requires
//! validating the definition, target, specialization and other inputs.
use super::{Checked13, Cx, Instance, Kind, Specialization, Table, body, c, link, unsupported};
use crate::{Function, Program, Result};

/// Shared immutable environment for a checked revision. Building this
/// index computes specialization constraints, but lowers no instances.
pub struct Erasure<'p> {
    pub(super) cx: Cx<'p>,
    policy: Specialization,
}

/// Only a root or an import from another lowered item can construct one.
/// The type arguments may contain terms from this revision's store.
#[derive(Clone)]
pub struct Request<'e, 'p> {
    plan: &'e Erasure<'p>,
    instance: Instance,
}

pub struct LocalBody<'e, 'p> {
    plan: &'e Erasure<'p>,
    body: body::Lowered,
}

/// Local data slots. A witness refers to a checked bound and concrete type
/// in this revision. Its method addresses are resolved by the collector.
pub enum DataRef<'a> {
    Static(&'a str),
    Members(&'a c::Bound, &'a c::Ty),
    Record(&'a c::Ty),
}

impl<'p> Erasure<'p> {
    pub fn new(
        checked: &Checked13<'p>,
        target: proverb_target::Target,
        policy: Specialization,
    ) -> Result<Self> {
        Self::prepare(checked, target, policy, None).map(|(plan, _)| plan)
    }

    /// Live checking supplies changes only under an unchanged declaration
    /// environment. The flag invalidates old instances if their calling
    /// policy might have changed.
    pub(super) fn prepare(
        checked: &Checked13<'p>,
        target: proverb_target::Target,
        policy: Specialization,
        prior: Option<(body::Constraints, &c::check::Changes)>,
    ) -> Result<(Self, bool)> {
        if checked
            .program
            .pointer_width
            .is_some_and(|w| w != target.pointer_width.bits())
        {
            return Err(unsupported(
                "a program checked for a different pointer width",
            ));
        }
        let mut cx = Cx::new(checked.st, checked.program, target)?;
        let changed = if policy == Specialization::AlwaysSpecialize {
            false
        } else {
            let (constraints, changed) = match prior {
                Some((mut graph, edits)) => {
                    let changed = graph.update(&cx, edits.bodies.iter().map(String::as_str));
                    (graph, changed)
                }
                None => {
                    let mut graph = body::Constraints::default();
                    graph.update(&cx, cx.fns.keys().copied());
                    (graph, false)
                }
            };
            cx.constraints = constraints;
            changed
        };
        Ok((Self { cx, policy }, changed))
    }

    pub fn root(&self, name: &str) -> Option<Request<'_, 'p>> {
        let sig = self.cx.fns.get(name)?;
        if sig.erased || sig.intrinsic.is_some() || !sig.type_params.is_empty() {
            return None;
        }
        Some(Request {
            plan: self,
            instance: Instance {
                name: name.into(),
                types: vec![],
                key: (name.into(), vec![]),
                kind: Kind::Instance,
            },
        })
    }

    /// The batch consumer. This is also the full erasure validation path.
    pub fn collect(&self, threads: usize) -> Result<Program> {
        link::link(&self.cx, self.policy, threads)
    }
}

impl<'e, 'p> Request<'e, 'p> {
    /// Canonical, structured runtime identity, independent of the order
    /// in which this instance was discovered and the spelling of IR types.
    pub fn identity(&self) -> (&str, &[super::RuntimeType]) {
        (&self.instance.key.0, &self.instance.key.1)
    }
    pub fn lower(&self) -> Result<LocalBody<'e, 'p>> {
        let body = link::lower_one(&self.plan.cx, self.plan.policy, &self.instance)?;
        Ok(LocalBody {
            plan: self.plan,
            body,
        })
    }
}

impl<'e, 'p> LocalBody<'e, 'p> {
    /// TypeId, constructor, call and static operands index the local tables
    /// here. The function alone is not a linked executable.
    pub fn function(&self) -> &Function {
        &self.body.function
    }
    pub fn types(&self) -> &[super::RuntimeType] {
        &self.body.types
    }
    pub fn callees(&self) -> impl ExactSizeIterator<Item = Request<'e, 'p>> + '_ {
        self.body.callees.iter().map(|inst| Request {
            plan: self.plan,
            instance: inst.clone(),
        })
    }
    pub fn data(&self) -> impl ExactSizeIterator<Item = DataRef<'_>> {
        self.body.data.iter().map(|data| match data {
            body::Data::Static(name) => DataRef::Static(name),
            body::Data::Table(k) => match &self.body.tables[*k] {
                (Table::Members(b), t) => DataRef::Members(b, t),
                (Table::Record, t) => DataRef::Record(t),
            },
        })
    }
}

/// A data relocation pinned to the same revision as its referring body.
pub struct DataRequest<'b, 'e, 'p> {
    plan: &'e Erasure<'p>,
    item: DataRef<'b>,
}

pub struct LocalData<'e, 'p> {
    plan: &'e Erasure<'p>,
    recipe: super::data::Recipe,
}

impl<'e, 'p> LocalBody<'e, 'p> {
    /// In the order used by static operands. A data request does not
    /// require linking the caller or opening any method body.
    pub fn data_requests(&self) -> impl ExactSizeIterator<Item = DataRequest<'_, 'e, 'p>> {
        self.data().map(|item| DataRequest {
            plan: self.plan,
            item,
        })
    }
}

impl<'b, 'e, 'p> DataRequest<'b, 'e, 'p> {
    pub fn reference(&self) -> &DataRef<'b> {
        &self.item
    }
    pub fn lower(&self) -> Result<LocalData<'e, 'p>> {
        let cx = &self.plan.cx;
        let recipe = match self.item {
            DataRef::Static(name) => super::data::source(&cx.statics[cx.static_ids[name]])?,
            DataRef::Record(t) => super::data::table(cx, &Table::Record, t, cx.rty(t)?)?,
            DataRef::Members(bound, t) => {
                super::data::table(cx, &Table::Members(bound.clone()), t, cx.rty(t)?)?
            }
        };
        Ok(LocalData {
            plan: self.plan,
            recipe,
        })
    }
}

impl<'e, 'p> LocalData<'e, 'p> {
    pub fn initializer(&self) -> &crate::Static {
        &self.recipe.item
    }
    pub fn types(&self) -> &[super::RuntimeType] {
        &self.recipe.types
    }
    /// Function operands index these requests, including witness thunks
    /// and drop routines. They can be materialized in any order.
    pub fn imports(&self) -> impl ExactSizeIterator<Item = Request<'e, 'p>> + '_ {
        self.recipe.imports.iter().map(|inst| Request {
            plan: self.plan,
            instance: inst.clone(),
        })
    }
}
