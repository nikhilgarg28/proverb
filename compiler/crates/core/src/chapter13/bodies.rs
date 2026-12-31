//! The bodies of a program's functions.
//!
//! A checked library can expose the names and generic calls of its
//! ordinary functions without reconstructing statement trees. Only the
//! stamped sysroot uses this format.
//!
//! Every other body is kept as bytes, in about a twentieth of the memory
//! that its statements take. A build goes through each a few times and a
//! session keeps them all, while an edit reads only those it reaches.
use super::check::BodyFills;
use super::ids::Ids;
use super::snaps::SnapDecl;
use super::terms::{self, Packed};
use super::{Shape, Stmt, Target, Tm, Ty, const_types, exact, exactly};
use crate::generics::instances::{Ask, InstanceUse, asks};
use crate::layered::LayeredVec;
use proverb_store::{Bytes, terms::Store};
use serde::{Deserialize, Serialize};
use std::{
    ops::{Deref, Range},
    sync::{Arc, OnceLock},
};

/// An [`InstanceUse`] stored beside its body.
#[derive(Serialize, Deserialize)]
pub enum SavedUse {
    Call(Target),
    Address(String, Vec<Ty>),
    TraitValue(Ty, Vec<Ty>),
    Lends(Option<Target>, Vec<usize>),
    Pointer(Option<String>, Vec<Ty>),
}

impl From<InstanceUse<'_>> for SavedUse {
    fn from(request: InstanceUse<'_>) -> Self {
        match request {
            InstanceUse::Call(t) => Self::Call(t.clone()),
            InstanceUse::Address(g, types) => Self::Address(g.to_owned(), types.to_vec()),
            InstanceUse::TraitValue(t, types) => Self::TraitValue(t.clone(), types.to_vec()),
            InstanceUse::Lends(t, parts) => Self::Lends(t.cloned(), parts),
            InstanceUse::Pointer(x, types) => {
                Self::Pointer(x.map(str::to_owned), types.into_iter().cloned().collect())
            }
        }
    }
}

impl<'a> From<&'a SavedUse> for InstanceUse<'a> {
    fn from(request: &'a SavedUse) -> Self {
        match request {
            SavedUse::Call(t) => Self::Call(t),
            SavedUse::Address(g, types) => Self::Address(g, types),
            SavedUse::TraitValue(t, types) => Self::TraitValue(t, types),
            SavedUse::Lends(t, parts) => Self::Lends(t.as_ref(), parts.clone()),
            SavedUse::Pointer(x, types) => Self::Pointer(x.as_deref(), types.iter().collect()),
        }
    }
}

/// Whether a type is built from a declared type or an associated one.
fn names_a_type(t: &Ty) -> bool {
    match t {
        Ty::Named { .. } | Ty::Assoc { .. } => true,
        _ if const_types(t).iter().any(names_a_type) => true,
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => names_a_type(t),
        Ty::Any { body: t, .. } | Ty::Value { r#type: t, .. } => names_a_type(t),
        Ty::Tuple { elems, .. } => elems.iter().any(names_a_type),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            names_a_type(ret) || params.iter().any(names_a_type)
        }
        _ => false,
    }
}

/// A body with its name. Elaboration, the program and what a check knows of
/// the program before it hold the same ones.
#[derive(Clone)]
pub struct SharedBody(Arc<Named>);

#[derive(Clone)]
struct Named {
    name: String,
    body: Packed,
    /// Admission has nothing to look at in it ([`BodyRow::inert`]).
    inert: bool,
}

/// The statements of a body, for as long as someone reads them.
pub enum Reading<'a> {
    Row(&'a Stmt),
    Own(Box<Stmt>),
}

impl Reading<'_> {
    pub fn into_owned(self) -> Stmt {
        match self {
            Self::Row(body) => body.clone(),
            Self::Own(body) => *body,
        }
    }
}

impl Deref for Reading<'_> {
    type Target = Stmt;
    fn deref(&self) -> &Stmt {
        match self {
            Self::Row(body) => body,
            Self::Own(body) => body,
        }
    }
}

impl SharedBody {
    pub fn new(name: String, body: &Stmt) -> Self {
        let mut nodes = vec![];
        super::any::stmt_tys(body, &mut nodes);
        let inert = nodes.is_empty() && super::names::body(&name, body).is_ok();
        let body = Packed::new(body);
        Self(Arc::new(Named { name, body, inert }))
    }

    pub fn name(&self) -> &str {
        &self.0.name
    }

    pub fn read(&self) -> Reading<'static> {
        Reading::Own(self.0.body.read())
    }

    /// Change the statements of this holder alone.
    pub fn edit(&mut self, change: impl FnOnce(&mut Stmt)) {
        let mut body = self.read().into_owned();
        change(&mut body);
        *self = Self::new(self.0.name.clone(), &body);
    }

    /// Every term and shape id of the body, replaced as `m` says. They may
    /// not decide what types it writes.
    pub fn ids(&mut self, m: &mut dyn Ids) {
        Arc::make_mut(&mut self.0).body.ids(m);
    }
}

impl PartialEq for SharedBody {
    fn eq(&self, other: &Self) -> bool {
        // Evidence takes part in a comparison only inside [`exactly`]. The
        // bytes hold it in any case.
        Arc::ptr_eq(&self.0, &other.0)
            || self.name() == other.name()
                && (self.0.body == other.0.body || !exact() && *self.read() == *other.read())
    }
}
impl Eq for SharedBody {}
impl std::fmt::Debug for SharedBody {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (self.name(), &*self.read()).fmt(f)
    }
}

/// The calls and addresses of instances in a body, for as long as someone
/// reads them.
pub enum Uses<'a> {
    Saved(&'a [SavedUse]),
    Of(Reading<'a>),
}

impl Uses<'_> {
    /// In the order of a walk of the body.
    pub fn visit<'s>(&'s self, mut visit: impl FnMut(InstanceUse<'s>)) {
        self.asks(|ask| {
            if let Ask::Needs(used) = ask {
                visit(used);
            }
        })
    }

    /// The same as [`asks`] of the body.
    pub(crate) fn asks<'s>(&'s self, mut visit: impl FnMut(Ask<'s>)) {
        match self {
            Self::Saved(uses) => uses.iter().for_each(|used| visit(Ask::Needs(used.into()))),
            Self::Of(body) => asks(body, |ask, _| visit(ask)),
        }
    }
}

/// What is read of a mapped body without its statements.
#[derive(Serialize, Deserialize)]
struct Projection {
    uses: Vec<SavedUse>,
    /// The types it writes that name a declared type.
    types: Vec<Ty>,
}

pub(crate) struct Mapped {
    name: String,
    bytes: Bytes,
    range: Range<usize>,
    store: Arc<Store>,
    /// None if admission reads the statements in any case, which are
    /// there from the start then.
    projection: Option<Projection>,
    value: OnceLock<Box<Stmt>>,
}

#[derive(Clone)]
pub(crate) enum Row {
    Local(SharedBody),
    Image(Arc<Mapped>),
}

impl Row {
    fn name(&self) -> &str {
        match self {
            Self::Local(v) => v.name(),
            Self::Image(v) => &v.name,
        }
    }
    fn read(&self) -> Reading<'_> {
        match self {
            Self::Local(v) => v.read(),
            Self::Image(v) => Reading::Row(v.value.get_or_init(|| {
                let mut store = Store::over_sealed(v.store.clone());
                let body = terms::with_ids(&mut store, || {
                    postcard::from_bytes(&v.bytes[v.range.clone()])
                })
                .expect("checked toolchain body round-trips");
                Box::new(body)
            })),
        }
    }
    fn inert(&self) -> bool {
        match self {
            Self::Local(v) => v.0.inert,
            Self::Image(v) => v.projection.is_some(),
        }
    }
    fn shared(&self) -> SharedBody {
        match self {
            Self::Local(v) => v.clone(),
            Self::Image(v) => SharedBody::new(v.name.clone(), &self.read()),
        }
    }
    /// The body, as this table's own.
    fn own(&mut self) -> &mut SharedBody {
        if let Self::Image(_) = self {
            *self = Self::Local(self.shared());
        }
        let Self::Local(v) = self else { unreachable!() };
        v
    }
}
/// A row of a table of bodies.
#[derive(Clone, Copy)]
pub struct BodyRow<'a>(&'a Row);

impl<'a> BodyRow<'a> {
    pub fn name(self) -> &'a str {
        self.0.name()
    }
    pub fn read(self) -> Reading<'a> {
        self.0.read()
    }
    /// Whether the body writes no type that admission prepares or checks
    /// the form of, and binds no reserved name.
    pub(super) fn inert(self) -> bool {
        self.0.inert()
    }
}
impl std::fmt::Debug for BodyRow<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl PartialEq for BodyRow<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl PartialEq<SharedBody> for BodyRow<'_> {
    fn eq(&self, other: &SharedBody) -> bool {
        match self.0 {
            Row::Local(own) => own == other,
            row => row.name() == other.name() && *row.read() == *other.read(),
        }
    }
}

/// The body of an ordinary or an erased function of a program.
#[derive(Clone, Copy)]
pub enum BodyRef<'a> {
    Row(BodyRow<'a>),
    Erased(&'a Stmt),
}

impl<'a> BodyRef<'a> {
    /// Whether admission has nothing to look at, as far as that is known.
    pub fn inert(self) -> bool {
        matches!(self, Self::Row(row) if row.inert())
    }
    pub fn read(self) -> Reading<'a> {
        match self {
            Self::Row(row) => row.read(),
            Self::Erased(body) => Reading::Row(body),
        }
    }
}
impl PartialEq<SharedBody> for BodyRef<'_> {
    fn eq(&self, other: &SharedBody) -> bool {
        match self {
            Self::Row(row) => row == other,
            Self::Erased(body) => **body == *other.read(),
        }
    }
}
impl PartialEq for Row {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Image(a), Self::Image(b)) if Arc::ptr_eq(a, b) => true,
            (Self::Local(a), Self::Local(b)) => a == b,
            _ => self.name() == other.name() && *self.read() == *other.read(),
        }
    }
}
impl Eq for Row {}
impl std::fmt::Debug for Row {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (self.name(), &*self.read()).fmt(f)
    }
}
impl Serialize for Row {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        (self.name(), &*self.read()).serialize(s)
    }
}
impl<'de> Deserialize<'de> for Row {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (name, body) = Deserialize::deserialize(d)?;
        Ok(Self::Local(SharedBody::new(name, &body)))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Bodies(LayeredVec<Row>);

impl Bodies {
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(Row::name)
    }
    pub fn name(&self, i: usize) -> &str {
        self.0[i].name()
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn make_mut(&mut self) -> &mut Self {
        self.0.make_mut();
        self
    }
    pub fn swap(&mut self, a: usize, b: usize) {
        self.0.make_mut().swap(a, b)
    }
    pub fn clear(&mut self) {
        self.0.clear()
    }
    pub fn get(&self, i: usize) -> Option<BodyRow<'_>> {
        (i < self.len()).then(|| self.row(i))
    }
    pub fn find(&self, name: &str) -> Option<BodyRow<'_>> {
        self.iter().find(|row| row.name() == name)
    }
    pub fn row(&self, i: usize) -> BodyRow<'_> {
        BodyRow(&self.0[i])
    }
    /// The statements of the body at `i`.
    pub fn read(&self, i: usize) -> Reading<'_> {
        self.0[i].read()
    }
    /// Change the statements of the body at `i` in this table.
    pub fn edit(&mut self, i: usize, change: impl FnOnce(&mut Stmt)) {
        self.0[i].own().edit(change)
    }
    /// Give the function of the body at `i` another one.
    pub fn replace(&mut self, i: usize, body: &Stmt) {
        let name = self.name(i).to_owned();
        self.set(i, SharedBody::new(name, body));
    }
    /// Write what was found for its holes into each of these bodies.
    pub(super) fn fill(
        &mut self,
        st: &mut Store,
        snaps: &LayeredVec<SnapDecl>,
        found: &[(usize, BodyFills)],
        threads: usize,
    ) {
        #[cfg(debug_assertions)]
        let reference: Vec<_> = (found.iter())
            .map(|(i, found)| {
                let mut body = self.shared(*i);
                body.edit(|body| found.apply(st, snaps, body));
                body
            })
            .collect();
        for (i, found) in found {
            self.0[*i].own().ids(&mut found.writer(st, snaps));
        }
        // Few bodies have a place where parameters or arguments are added.
        let added: Vec<_> = found.iter().filter(|(_, found)| found.adds()).collect();
        let bodies = proverb_work::map_items(added.len(), threads, |k| {
            let (i, found) = added[k];
            let mut body = self.shared(*i);
            body.edit(|body| found.add(st, body));
            body
        });
        for ((i, _), body) in added.into_iter().zip(bodies) {
            self.set(*i, body);
        }
        #[cfg(debug_assertions)]
        for ((i, _), reference) in found.iter().zip(reference) {
            assert!(exactly(|| self.row(*i) == reference), "{}", self.name(*i));
        }
    }
    /// Every term and shape id of the bodies, replaced as `m` says.
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.0.iter_mut().for_each(|row| row.own().ids(m));
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = BodyRow<'_>> {
        self.iter_after(0)
    }
    pub(crate) fn iter_after(&self, skip: usize) -> impl DoubleEndedIterator<Item = BodyRow<'_>> {
        let (base, clients) = self.0.layers();
        base[skip.min(base.len())..]
            .iter()
            .chain(clients.skip(skip.saturating_sub(base.len())))
            .map(BodyRow)
    }
    pub fn position(&self, name: &str) -> Option<usize> {
        self.names().position(|own| own == name)
    }
    pub fn push(&mut self, (name, body): (String, Stmt)) {
        self.push_shared(SharedBody::new(name, &body))
    }
    pub fn push_shared(&mut self, body: SharedBody) {
        self.0.push(Row::Local(body))
    }
    pub fn shared(&self, i: usize) -> SharedBody {
        self.0[i].shared()
    }
    pub(crate) fn shared_after(&self, skip: usize) -> impl Iterator<Item = SharedBody> {
        (skip..self.len()).map(|i| self.shared(i))
    }
    /// Replace a row without a copy of the one that others share.
    pub fn set(&mut self, i: usize, v: SharedBody) {
        self.0[i] = Row::Local(v)
    }
    /// Take away a body that no library shares. The last one stands in its
    /// place then.
    pub fn swap_remove(&mut self, i: usize) {
        self.0.swap_remove(i);
    }
    pub fn retain(&mut self, mut f: impl FnMut(BodyRow<'_>) -> bool) {
        self.0.retain(|row| f(BodyRow(row)))
    }
    pub fn freeze(&mut self) {
        self.0.freeze()
    }
    pub fn share_clients(&mut self) {
        self.0.share_clients()
    }
    pub fn shared_clients(&self) -> bool {
        self.0.shared_clients()
    }
    /// Move each body after the shared library ones to the given place
    /// among them.
    pub fn place_clients(&mut self, to: Vec<usize>) {
        crate::layered::place(self.0.suffix_mut(), to)
    }
    /// Every position at which the tables differ, in order, with those that
    /// only the longer one has, if both are shared tables of one library.
    pub fn client_changes(&self, other: &Self) -> Option<Vec<usize>> {
        exactly(|| self.0.client_changes(&other.0))
    }
    pub(crate) fn after(self, base: &Self) -> Self {
        Self(self.0.after(&base.0))
    }
    pub(crate) fn starts_with(&self, base: &Self) -> bool {
        exactly(|| self.0.starts_with(&base.0))
    }
    pub(crate) fn suffix(self, n: usize) -> Self {
        Self(self.0.into_suffix(n).collect())
    }
    /// The bodies that admission has to look at.
    pub(crate) fn admission(&self) -> impl Iterator<Item = (usize, BodyRow<'_>)> {
        self.iter().enumerate().filter(|(_, row)| !row.inert())
    }
    /// What the body at `i` calls and takes the address of. This reads no
    /// body of the toolchain's library.
    pub fn uses(&self, i: usize) -> Uses<'_> {
        match &self.0[i] {
            Row::Local(v) => Uses::Of(v.read()),
            Row::Image(v) => match &v.projection {
                Some(projection) => Uses::Saved(&projection.uses),
                None => Uses::Of(self.read(i)),
            },
        }
    }
    /// The types a body writes that name a declared type or an associated
    /// one, in any order.
    pub fn written_types(&self, i: usize, mut visit: impl FnMut(&Ty)) {
        if let Row::Image(v) = &self.0[i]
            && let Some(projection) = &v.projection
        {
            return projection.types.iter().for_each(visit);
        }
        self.read(i).written_types(&mut |t| {
            if names_a_type(t) {
                visit(t)
            }
        })
    }
    /// This table with no more than the library's rows.
    pub(crate) fn library(&self) -> Self {
        Self(self.0.frozen_prefix())
    }
    /// Whether both have the same library, by identity.
    pub(crate) fn same_library(&self, other: &Self) -> bool {
        Arc::ptr_eq(self.0.layers().0, other.0.layers().0)
    }
    /// How many rows the library has.
    pub(crate) fn library_len(&self) -> usize {
        self.0.layers().0.len()
    }
    pub fn image_work(&self) -> (usize, usize) {
        let mut work = (0, 0);
        for row in self.0.iter() {
            if let Row::Image(v) = row
                && v.projection.is_some()
            {
                work.0 += 1;
                work.1 += usize::from(v.value.get().is_some());
            }
        }
        work
    }
}
impl Extend<(String, Stmt)> for Bodies {
    fn extend<I: IntoIterator<Item = (String, Stmt)>>(&mut self, iter: I) {
        iter.into_iter().for_each(|row| self.push(row));
    }
}
impl FromIterator<(String, Stmt)> for Bodies {
    fn from_iter<I: IntoIterator<Item = (String, Stmt)>>(it: I) -> Self {
        let mut bodies = Self::default();
        bodies.extend(it);
        bodies
    }
}
impl From<Vec<(String, Stmt)>> for Bodies {
    fn from(v: Vec<(String, Stmt)>) -> Self {
        v.into_iter().collect()
    }
}

// The eager directory covers all store-relative references, including
// those inside types. Readers also validate each id on materialization.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct References {
    terms: Vec<Tm>,
    shapes: Vec<Shape>,
}
impl Ids for References {
    fn tm(&mut self, t: Tm) -> Tm {
        self.terms.push(t);
        t
    }
    fn shape(&mut self, t: Shape) -> Shape {
        self.shapes.push(t);
        t
    }
}
#[derive(Serialize, Deserialize)]
struct Record<'a> {
    name: String,
    projection: Option<(References, Projection)>,
    // Always last. Its end is the start of the next record.
    #[serde(borrow)]
    bytes: &'a [u8],
}

impl Bodies {
    /// Part of the compiler-stamped sysroot. Call inside terms::with_ids.
    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut out = postcard::to_allocvec(&self.len())?;
        for row in self.iter() {
            let stmt = &*row.read();
            // What admission looks at is always read in full, and so is a
            // body that takes a trait value apart: what it needs then is
            // not all that is read of it.
            let mut whole = !row.inert();
            let mut uses = vec![];
            asks(stmt, |ask, _| match ask {
                Ask::Opens { .. } => whole = true,
                Ask::Needs(request) => uses.push(request.into()),
            });
            let projection = (!whole).then(|| {
                let mut ids = References::default();
                stmt.clone().ids(&mut ids);
                let mut types: Vec<Ty> = vec![];
                stmt.written_types(&mut |t| {
                    if names_a_type(t) && !exactly(|| types.contains(t)) {
                        types.push(t.clone());
                    }
                });
                (ids, Projection { uses, types })
            });
            let bytes = postcard::to_allocvec(stmt)?;
            out = postcard::to_extend(
                &Record {
                    name: row.name().to_owned(),
                    bytes: &bytes,
                    projection,
                },
                out,
            )?;
        }
        Ok(out)
    }
    /// Read only under the checked sysroot digest covering declarations,
    /// statement bytes and the projections made by this compiler.
    pub fn read_image(bytes: &Bytes, range: Range<usize>, store: &Arc<Store>) -> Option<Self> {
        let mut ids = Store::over_sealed(store.clone());
        terms::with_ids(&mut ids, || Self::read_records(bytes, range, store))
    }
    fn read_records(bytes: &Bytes, range: Range<usize>, store: &Arc<Store>) -> Option<Self> {
        let end = range.end;
        let (count, mut input) = postcard::take_from_bytes::<usize>(bytes.get(range)?).ok()?;
        let mut rows = vec![];
        while !input.is_empty() {
            let (record, tail) = postcard::take_from_bytes::<Record>(input).ok()?;
            input = tail;
            let value = OnceLock::new();
            if record.projection.is_none() {
                let body = postcard::from_bytes(record.bytes).ok()?;
                value.get_or_init(|| Box::new(body));
            }
            let stop = end - tail.len();
            let start = stop.checked_sub(record.bytes.len())?;
            rows.push(Row::Image(Arc::new(Mapped {
                name: record.name,
                bytes: bytes.clone(),
                range: start..stop,
                store: store.clone(),
                projection: record.projection.map(|(_, projection)| projection),
                value,
            })));
        }
        (rows.len() == count).then(|| Self(rows.into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{LogicalTy, Ty, terms::mk};

    #[test]
    fn what_one_holder_changes_of_a_body_is_its_own() {
        let mut st = Store::new();
        let t = mk::c(&mut st, "fact", &[]);
        let shape = mk::scalar(&mut st, t);
        let shape = mk::record_shape(&mut st, "Pair", &[("a".into(), shape)]);
        let body = |t: Tm, depth: usize| {
            (0..depth).fold(Stmt::Absurd { t }, |rest, i| Stmt::LetE {
                x: format!("v{i}"),
                ty: LogicalTy::Snap { s: shape },
                value: t,
                rest: Box::new(rest),
            })
        };
        let mut program = Bodies::from(vec![("f".into(), body(t, 3)), ("g".into(), body(t, 1))]);
        let (elaborated, last) = (program.shared(0), program.clone());
        assert_eq!(*program.read(0), body(t, 3));
        assert!(program.row(0) == elaborated && program.row(1) != elaborated);
        program.edit(0, |body| {
            let Stmt::LetE { rest, .. } = body else {
                unreachable!()
            };
            *body = std::mem::replace(rest, Stmt::Absurd { t });
        });
        assert_eq!(*program.read(0), body(t, 2));
        assert_eq!(*elaborated.read(), body(t, 3));
        assert_ne!(program, last);
        program.replace(0, &body(t, 3));
        assert_eq!(program, last);
        // Its ids can be replaced without a look at the statements.
        struct Other(Tm);
        impl Ids for Other {
            fn tm(&mut self, _: Tm) -> Tm {
                self.0
            }
            fn shape(&mut self, s: Shape) -> Shape {
                s
            }
        }
        let u = mk::c(&mut st, "other", &[]);
        program.ids(&mut Other(u));
        assert_eq!(*program.read(0), body(u, 3));
        assert_eq!(*last.read(0), body(t, 3));
        // An id has no bit to spare: this one has its highest set.
        let high = mk::hole(&mut st, 1 << 27);
        assert!(high.0.0 >> 31 == 1);
        let mut far = SharedBody::new("h".into(), &body(high, 2));
        assert_eq!(*far.read(), body(high, 2));
        far.ids(&mut Other(u));
        assert_eq!(*far.read(), body(u, 2));
    }

    #[test]
    fn image_checks_ids_and_keeps_admission_rows_eager() {
        let mut st = Store::new();
        let mut bodies = Bodies::default();
        let t = mk::c(&mut st, "payload", &[]);
        bodies.push(("lazy".into(), Stmt::Absurd { t }));
        bodies.push((
            "eager".into(),
            Stmt::Var {
                x: "v".into(),
                ty: Ty::Tuple {
                    elems: crate::chapter13::List::new(),
                    proofs: [1].into(),
                },
                rest: Box::new(Stmt::Absurd { t }),
            },
        ));
        let stored = |st: &Store| Arc::new(Store::read(&st.write()).unwrap());
        let emit = |st: &mut Store, rows: &Bodies| {
            Bytes::from(terms::with_ids(st, || rows.write_image().unwrap()))
        };
        let bytes = emit(&mut st, &bodies);
        let rows = Bodies::read_image(&bytes, 0..bytes.len(), &stored(&st)).unwrap();
        assert_eq!(rows.admission().map(|(i, _)| i).collect::<Vec<_>>(), [1]);
        assert_eq!(rows.image_work(), (1, 0));
        assert_eq!(rows, bodies);
        assert_eq!(rows.image_work(), (1, 1));
        // Only a deferred statement refers to this id. A missing term
        // must reject the image before any statement is demanded.
        let mut only_lazy = Bodies::default();
        only_lazy.push_shared(bodies.shared(0));
        let bytes = emit(&mut st, &only_lazy);
        assert!(Bodies::read_image(&bytes, 0..bytes.len(), &stored(&Store::new())).is_none());
    }
}
