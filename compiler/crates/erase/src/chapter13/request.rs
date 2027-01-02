//! The item interface to Chapter 13 erasure. Requests carry their revision
//! with them. Their identities do not. Reuse across revisions also requires
//! validating the definition, target, specialization and other inputs.
use super::{
    Checked13, Cx, Instance, InstanceKey, Key, Policy, Specialization, Table, body, c, link,
    unsupported,
};
use crate::{Function, Program, Result};
use std::collections::HashSet;

/// Shared immutable environment for a checked revision. Building this
/// index lowers no instances. Which functions must be specialized is found
/// as they are met.
pub struct Erasure<'p> {
    pub(super) cx: Cx<'p>,
    pub(super) policy: Policy,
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
    /// A member table, with the type's evidence for the bound's trait.
    Members(&'a c::Bound, &'a c::Ty, &'a [c::Ev]),
    Record(&'a c::Ty),
    /// What a shared body is told of an enum.
    Enum(&'a c::Ty),
}

impl Instance {
    pub(super) fn root(name: &str, sig: &c::FnSig) -> Option<Self> {
        if sig.erased || sig.intrinsic.is_some() || !sig.type_params.is_empty() {
            return None;
        }
        Some(Self::new(name, vec![], vec![], InstanceKey::root(name)))
    }
}

/// Concrete functions of a checked program to link it from, with what they
/// reach. They serve its later revisions too, as long as these have the
/// functions with the same signatures.
#[derive(Clone, Default)]
pub struct Roots(pub(super) std::sync::Arc<[Instance]>);

impl Checked13<'_> {
    pub fn roots<'a>(&self, names: impl IntoIterator<Item = &'a str>) -> Result<Roots> {
        let root = |name: &'a str| {
            let at = self.functions.positions(name).map(|(at, _)| at);
            let root = at.and_then(|at| Instance::root(name, &self.program.fns[at].1));
            root.ok_or_else(|| crate::Error {
                kind: crate::ErrorKind::Rejected,
                function: Some(name.into()),
                message: "expected a concrete runtime function as an erasure root".into(),
                path: vec![],
            })
        };
        let roots = names.into_iter().map(root);
        Ok(Roots(roots.collect::<Result<_>>()?))
    }
}

impl<'p> Erasure<'p> {
    pub fn new(
        checked: &Checked13<'p>,
        target: proverb_target::Target,
        policy: impl Into<Policy>,
    ) -> Result<Self> {
        Self::prepare(checked, target, policy.into(), None).map(|(plan, _)| plan)
    }

    /// Project only bodies checked for runs. Callbacks outside those bodies
    /// keep their signature and address. They may read the static being made.
    pub fn for_initializers(mut self, inputs: &'p c::check::RunInputs) -> Self {
        self.cx.initializer = Some(inputs);
        self
    }

    /// Take from a library that was translated when it was made only what
    /// the program reaches.
    pub fn beside(mut self, library: Option<&c::kernel::LibraryKernel>) -> Self {
        self.cx.prebuilt = super::link::prebuilt(self.cx.st, self.cx.p, library);
        self
    }

    /// The program uses generic Rust code. Each function is compiled once for
    /// each choice of type arguments then, since a shared body doesn't know
    /// the sizes that rustc gave.
    pub fn with_rust(mut self, rust: Option<&'p crate::Rust>) -> Self {
        self.cx.rust = rust;
        if rust.is_some() {
            self.policy.specialization = Specialization::AlwaysSpecialize;
            self.cx.specialization = Specialization::AlwaysSpecialize;
        }
        self
    }

    /// Without any specialization constraints yet.
    pub(super) fn with(
        checked: &Checked13<'p>,
        target: proverb_target::Target,
        policy: Policy,
    ) -> Result<Self> {
        let width = checked.program.pointer_width;
        if width.is_some_and(|w| w != target.pointer_width.bits()) {
            return Err(unsupported(
                "a program checked for a different pointer width",
            ));
        }
        if checked.program.scalar_align != target.scalar_align {
            return Err(unsupported(
                "a program checked for a different alignment of scalars",
            ));
        }
        let functions = checked.functions.clone();
        let mut cx = Cx::new(checked.st, checked.program, target, functions)?;
        cx.entries = policy.entries;
        cx.specialization = policy.specialization;
        Ok(Self { cx, policy })
    }

    /// Live checking supplies the changes of an edit. Return names whose
    /// sharing constraints changed, including unedited callers that depend
    /// on a shared callee.
    pub(super) fn prepare(
        checked: &Checked13<'p>,
        target: proverb_target::Target,
        policy: Policy,
        prior: Option<(body::Constraints, &c::check::Changes)>,
    ) -> Result<(Self, HashSet<String>)> {
        let Self { mut cx, policy } = Self::with(checked, target, policy)?;
        let mut changed = HashSet::new();
        if policy.specialization != Specialization::AlwaysSpecialize
            && let Some((mut graph, edits)) = prior
        {
            let bodies = edits.bodies.iter().map(String::as_str);
            let declared = edits.previous_signatures.iter().flat_map(|(i, old)| {
                let old = old.as_ref().map(|(name, _)| name.as_str());
                let new = checked.program.fns.get(*i).map(|(name, _)| name.as_str());
                old.into_iter().chain(new)
            });
            let reached = edits.retyped.iter().flat_map(|reached| &reached.signatures);
            let restated = reached.filter_map(|&i| Some(&*checked.program.fns.get(i)?.0));
            changed = graph.update(&cx, bodies, declared.chain(restated));
            cx.constraints = std::sync::Mutex::new(graph);
        }
        Ok((Self { cx, policy }, changed))
    }

    pub fn root(&self, name: &str) -> Option<Request<'_, 'p>> {
        let sig = self.cx.signature(name)?;
        Some(Request {
            plan: self,
            instance: Instance::root(name, &sig)?,
        })
    }

    /// Link these roots in their order and discover their
    /// transitive imports together. Repeated roots share a slot. A projection
    /// cannot replace admission or validation of the complete target.
    pub fn collect_roots(&self, roots: &Roots, threads: usize) -> Result<Program> {
        self.project(&roots.0, threads)
    }

    /// From these functions, or from every one that can start a program.
    pub fn collect_from(&self, only: Option<&Roots>, threads: usize) -> Result<Program> {
        match only {
            Some(roots) => self.collect_roots(roots, threads),
            None => self.collect(threads),
        }
    }

    fn project(&self, roots: &[Instance], threads: usize) -> Result<Program> {
        link::link_roots(&self.cx, link::Roots::Selected(roots), self.policy, threads)
    }

    /// The batch consumer. This is also the full erasure validation path.
    pub fn collect(&self, threads: usize) -> Result<Program> {
        link::link(&self.cx, self.policy, threads, None)
    }

    /// Collect for a source artifact, including standalone C declarations.
    pub fn collect_foreign(&self, threads: usize, foreign: &super::Foreign) -> Result<Program> {
        link::link(&self.cx, self.policy, threads, Some(foreign))
    }
}

impl<'e, 'p> Request<'e, 'p> {
    /// Canonical, structured runtime identity, independent of the order
    /// in which this instance was discovered and the spelling of IR types.
    pub fn identity(&self) -> Key {
        self.instance.key
    }
    /// Link this instance at slot zero with just its transitive imports.
    /// This is a projection of a checked revision, not the batch erasure
    /// validation gate. Consumers must still verify the resulting IR.
    pub fn collect(&self, threads: usize) -> Result<Program> {
        self.plan
            .project(std::slice::from_ref(&self.instance), threads)
    }

    pub fn lower(&self) -> Result<LocalBody<'e, 'p>> {
        let body = link::lower_one(&self.plan.cx, &self.instance)?;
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
        &self.body.slots.types
    }
    pub fn callees(&self) -> impl ExactSizeIterator<Item = Request<'e, 'p>> + '_ {
        self.body.slots.callees.iter().map(|inst| Request {
            plan: self.plan,
            instance: inst.clone(),
        })
    }
    pub fn data(&self) -> impl ExactSizeIterator<Item = DataRef<'_>> {
        self.body.slots.data.iter().map(|data| match data {
            body::Data::Static(name) => DataRef::Static(name),
            body::Data::Table(k) => match &self.body.slots.tables[*k] {
                (Table::Members(b), t, e) => DataRef::Members(b, t, e),
                (Table::Record, t, _) => DataRef::Record(t),
                (Table::Enum, t, _) => DataRef::Enum(t),
            },
        })
    }
}

/// Portable identity of runtime storage. A member table includes the
/// complete bound, since two distinct obligations can have the same
/// printed trait application. A thunk instead names the runtime method.
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize)]
pub enum DataKey {
    Static(String),
    Record(super::ClosedType),
    Enum(super::ClosedType),
    Members {
        receiver: super::ClosedType,
        bound: Vec<u8>,
    },
    /// What a member table's entries read their type arguments from.
    Arguments {
        receiver: super::ClosedType,
        bound: Vec<u8>,
        given: super::data::Given,
    },
}

impl DataKey {
    /// Stable across declaration order, dense linking and unit localization.
    pub fn symbol(&self) -> [u8; 32] {
        if let Self::Static(name) = self {
            return crate::ir::source_data_symbol(name);
        }
        super::digest("proverb generated data v1", self)
    }

    pub(super) fn members(
        st: &proverb_store::terms::Store,
        receiver: super::ClosedType,
        bound: &c::Bound,
    ) -> Result<Self> {
        let bound = Self::portable(st, bound)?;
        Ok(Self::Members { receiver, bound })
    }

    pub(super) fn arguments(
        st: &proverb_store::terms::Store,
        receiver: super::ClosedType,
        bound: &c::Bound,
        given: super::data::Given,
    ) -> Result<Self> {
        let bound = Self::portable(st, bound)?;
        Ok(Self::Arguments {
            receiver,
            bound,
            given,
        })
    }

    fn portable(st: &proverb_store::terms::Store, bound: &c::Bound) -> Result<Vec<u8>> {
        // Use the Core tree encoding, including terms inside types. Keep
        // the revision immutable. The batch linker compares bounds in one
        // store directly and computes this encoding once per linked table.
        let mut local = proverb_store::terms::Store::new();
        let mut bound = bound.clone();
        bound.ids(&mut c::ids::Moved::new(st, &mut local));
        c::terms::with_store(&mut local, || serde_json::to_vec(&bound))
            .map_err(|_| unsupported("a witness bound without a portable representation"))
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
    functions: Vec<Instance>,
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
    pub fn identity(&self) -> Result<DataKey> {
        let cx = &self.plan.cx;
        match self.item {
            DataRef::Static(name) => Ok(DataKey::Static(name.into())),
            DataRef::Record(t) => Ok(DataKey::Record(cx.closed_type(t, &[])?)),
            DataRef::Enum(t) => Ok(DataKey::Enum(cx.closed_type(t, &[])?)),
            DataRef::Members(bound, t, e) => DataKey::members(cx.st, cx.closed_type(t, e)?, bound),
        }
    }

    pub fn lower(&self) -> Result<LocalData<'e, 'p>> {
        let cx = &self.plan.cx;
        let recipe = match self.item {
            DataRef::Static(name) => super::data::source(cx, &cx.statics[cx.static_ids[name]])?,
            DataRef::Record(t) => {
                super::data::table(cx, &Table::Record, t, &[], &cx.closed_type(t, &[])?)?
            }
            DataRef::Enum(t) => {
                super::data::table(cx, &Table::Enum, t, &[], &cx.closed_type(t, &[])?)?
            }
            DataRef::Members(bound, t, e) => {
                let table = Table::Members(bound.clone().into());
                super::data::table(cx, &table, t, e, &cx.closed_type(t, e)?)?
            }
        };
        Ok(LocalData {
            plan: self.plan,
            functions: recipe.functions(cx)?,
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
    /// The addresses of statics index these requests.
    pub fn data_requests(&self) -> impl ExactSizeIterator<Item = DataRequest<'_, 'e, 'p>> {
        self.recipe.statics.iter().map(|&i| DataRequest {
            plan: self.plan,
            item: DataRef::Static(&self.plan.cx.statics[i].decl.name),
        })
    }
    /// Function operands index these requests, including witness thunks
    /// and drop routines. They can be materialized in any order.
    pub fn imports(&self) -> impl ExactSizeIterator<Item = Request<'e, 'p>> + '_ {
        self.functions.iter().map(|inst| Request {
            plan: self.plan,
            instance: inst.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::RuntimeType;
    use super::*;

    #[test]
    fn bound_identity_is_portable_and_includes_unprinted_indices() {
        let key = |pad, value| {
            let mut st = c::new_store();
            if pad {
                c::terms::mk::var(&mut st, "unrelated");
            }
            let mut bound = c::Bound::new("Trait");
            bound.indices = [c::terms::mk::nat(&mut st, value)].into();
            assert_eq!(c::print::bound(&st, &bound), "Trait");
            DataKey::members(&st, RuntimeType::bool().into(), &bound).unwrap()
        };
        assert_eq!(key(false, 9261), key(true, 9261));
        assert_ne!(key(false, 9261), key(false, 9262));
        let expected = key(false, 9261);
        assert_eq!(expected.symbol(), key(true, 9261).symbol());
        assert_ne!(expected.symbol(), key(true, 9262).symbol());
        assert_ne!(expected.symbol(), DataKey::Static("Trait".into()).symbol());
        c::terms::with_ids(&mut c::new_store(), || {
            assert_eq!(key(true, 9261), expected);
            assert!(c::terms::as_ids());
        });
    }

    #[test]
    fn generated_symbols_do_not_alias_source_or_display_names() {
        let shared = InstanceKey::Shared("f".into());
        assert_ne!(shared, InstanceKey::root("f<shared>"));
        assert_ne!(shared.symbol(), InstanceKey::root("f<shared>").symbol());
        assert_ne!(
            InstanceKey::RecordDrop(None),
            InstanceKey::root("$drop.none")
        );
        assert_ne!(
            InstanceKey::SharedNamedGlue("tuple 3".into(), vec![]),
            InstanceKey::SharedTupleGlue(3)
        );
    }
}
