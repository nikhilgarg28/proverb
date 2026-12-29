//! A checked library can expose the names and generic calls of its
//! ordinary functions without reconstructing statement trees. Only the
//! stamped sysroot uses this format. Source, Core interchange, and client
//! edits always carry the actual statements.
use super::{Shape, Stmt, Target, Tm, Ty, exactly, ids::Ids, terms};
use crate::generics::instances::{Ask, InstanceUse, asks};
use crate::layered::LayeredVec;
use proverb_store::{Bytes, terms::Store};
use serde::{Deserialize, Serialize};
use std::{
    ops::Range,
    sync::{Arc, OnceLock},
};

type Named = (String, Stmt);

/// An [`InstanceUse`] stored beside its body.
#[derive(Serialize, Deserialize)]
enum SavedUse {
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
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            names_a_type(t)
        }
        Ty::Any { body, .. } => names_a_type(body),
        Ty::Tuple { elems, .. } => elems.iter().any(names_a_type),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            names_a_type(ret) || params.iter().any(names_a_type)
        }
        _ => false,
    }
}

/// A body with its name. Elaboration, the program and what a check knows of
/// the program before it hold the same ones.
pub type SharedBody = Arc<Named>;

pub(crate) struct Mapped {
    name: String,
    bytes: Bytes,
    range: Range<usize>,
    store: Arc<Store>,
    imports: Vec<SavedUse>,
    /// The types it writes that name a declared type.
    types: Vec<Ty>,
    value: OnceLock<Box<Named>>,
}

#[derive(Clone)]
pub(crate) enum Row {
    Local(SharedBody),
    Image(Arc<Mapped>),
}

impl Row {
    fn name(&self) -> &str {
        match self {
            Self::Local(v) => &v.0,
            Self::Image(v) => &v.name,
        }
    }
    fn get(&self) -> &Named {
        match self {
            Self::Local(v) => v,
            Self::Image(v) => v.value.get_or_init(|| {
                let mut store = Store::over_sealed(v.store.clone());
                let body = terms::with_ids(&mut store, || {
                    postcard::from_bytes(&v.bytes[v.range.clone()])
                })
                .expect("checked toolchain body round-trips");
                Box::new((v.name.clone(), body))
            }),
        }
    }
    fn shared(&self) -> SharedBody {
        match self {
            Self::Local(v) => v.clone(),
            Self::Image(_) => Arc::new(self.get().clone()),
        }
    }
    fn local(&mut self) -> &mut Named {
        if let Self::Image(_) = self {
            *self = Self::Local(Arc::new(self.get().clone()));
        }
        let Self::Local(v) = self else { unreachable!() };
        Arc::make_mut(v)
    }
}
impl PartialEq for Row {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Image(a), Self::Image(b)) if Arc::ptr_eq(a, b) => true,
            (Self::Local(a), Self::Local(b)) if Arc::ptr_eq(a, b) => true,
            _ => self.get() == other.get(),
        }
    }
}
impl Eq for Row {}
impl std::fmt::Debug for Row {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.get().fmt(f)
    }
}
impl Serialize for Row {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.get().serialize(s)
    }
}
impl<'de> Deserialize<'de> for Row {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Arc::deserialize(d).map(Self::Local)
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
    pub fn get(&self, i: usize) -> Option<&Named> {
        (i < self.len()).then(|| &self[i])
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Named> {
        self.iter_after(0)
    }
    pub(crate) fn iter_after(&self, skip: usize) -> impl DoubleEndedIterator<Item = &Named> {
        let (base, clients) = self.0.layers();
        base[skip.min(base.len())..]
            .iter()
            .chain(clients.skip(skip.saturating_sub(base.len())))
            .map(Row::get)
    }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut Named> {
        self.0.iter_mut().map(Row::local)
    }
    pub fn find_mut(&mut self, mut f: impl FnMut(&Named) -> bool) -> Option<&mut Named> {
        self.0.find_mut(|r| f(r.get())).map(Row::local)
    }
    pub fn push(&mut self, v: impl Into<SharedBody>) {
        self.0.push(Row::Local(v.into()))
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
    /// Give this table its own copy of these rows, ahead of writing them.
    pub(super) fn own(&mut self, rows: &[usize], threads: usize) {
        let copies = proverb_work::map_items(rows.len(), threads, |i| {
            let row = &self.0[rows[i]];
            let owned = matches!(row, Row::Local(body) if Arc::strong_count(body) == 1);
            (!owned).then(|| Arc::new(row.get().clone()))
        });
        for (&i, copy) in rows.iter().zip(copies) {
            if let Some(copy) = copy {
                self.set(i, copy);
            }
        }
    }
    /// Take away a body that no library shares. The last one stands in its
    /// place then.
    pub fn swap_remove(&mut self, i: usize) {
        self.0.swap_remove(i);
    }
    pub fn retain(&mut self, mut f: impl FnMut(&Named) -> bool) {
        self.0.retain(|r| f(r.get()))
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
    pub(crate) fn admission(&self) -> impl Iterator<Item = (usize, &Stmt)> {
        self.0.iter().enumerate().filter_map(|(i, r)| match r {
            Row::Local(v) => Some((i, &v.1)),
            Row::Image(_) => None,
        })
    }
    /// The same calls and addresses as a walk of the stored body.
    pub fn imports<'a>(&'a self, i: usize, mut visit: impl FnMut(InstanceUse<'a>)) {
        self.asks(i, |ask| {
            if let Ask::Needs(request) = ask {
                visit(request);
            }
        })
    }
    /// The same as [`asks`] of the stored body.
    pub(crate) fn asks<'a>(&'a self, i: usize, mut visit: impl FnMut(Ask<'a>)) {
        match &self.0[i] {
            Row::Local(v) => asks(&v.1, |ask, _| visit(ask)),
            Row::Image(v) => v.imports.iter().for_each(|u| visit(Ask::Needs(u.into()))),
        }
    }
    /// The types a body writes that name a declared type or an associated
    /// one, in any order.
    pub fn written_types<'a>(&'a self, i: usize, mut visit: impl FnMut(&'a Ty)) {
        match &self.0[i] {
            Row::Local(v) => v.1.written_types(&mut |t| {
                if names_a_type(t) {
                    visit(t)
                }
            }),
            Row::Image(v) => v.types.iter().for_each(visit),
        }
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
        self.0
            .iter()
            .fold((0, 0), |(count, decoded), row| match row {
                Row::Local(_) => (count, decoded),
                Row::Image(v) => (count + 1, decoded + usize::from(v.value.get().is_some())),
            })
    }
}
impl std::ops::Index<usize> for Bodies {
    type Output = Named;
    fn index(&self, i: usize) -> &Named {
        self.0[i].get()
    }
}
impl std::ops::IndexMut<usize> for Bodies {
    fn index_mut(&mut self, i: usize) -> &mut Named {
        self.0[i].local()
    }
}
impl Extend<Named> for Bodies {
    fn extend<I: IntoIterator<Item = Named>>(&mut self, iter: I) {
        self.0
            .extend(iter.into_iter().map(|row| Row::Local(Arc::new(row))));
    }
}
impl FromIterator<Named> for Bodies {
    fn from_iter<I: IntoIterator<Item = Named>>(it: I) -> Self {
        Self(it.into_iter().map(|v| Row::Local(Arc::new(v))).collect())
    }
}
impl From<Vec<Named>> for Bodies {
    fn from(v: Vec<Named>) -> Self {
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
    projection: Option<(References, Vec<SavedUse>, Vec<Ty>)>,
    // Always last. Its end is the start of the next record.
    #[serde(borrow)]
    bytes: &'a [u8],
}

impl Bodies {
    /// Part of the compiler-stamped sysroot. Call inside terms::with_ids.
    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut out = postcard::to_allocvec(&self.len())?;
        for (name, stmt) in self.iter() {
            let mut nodes = Vec::new();
            super::any::stmt_tys(stmt, &mut nodes);
            // Types contributing to admission are always read in full, and
            // so is a body that takes a trait value apart: what it needs
            // then is not all that is read of it.
            let mut whole = !nodes.is_empty();
            let mut imports = vec![];
            asks(stmt, |ask, _| match ask {
                Ask::Opens { .. } => whole = true,
                Ask::Needs(request) => imports.push(request.into()),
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
                (ids, imports, types)
            });
            let bytes = postcard::to_allocvec(stmt)?;
            out = postcard::to_extend(
                &Record {
                    name: name.clone(),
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
            let row = match record.projection {
                None => Row::Local(Arc::new((
                    record.name,
                    postcard::from_bytes(record.bytes).ok()?,
                ))),
                Some((_, imports, types)) => {
                    let stop = end - tail.len();
                    let start = stop.checked_sub(record.bytes.len())?;
                    Row::Image(Arc::new(Mapped {
                        name: record.name,
                        bytes: bytes.clone(),
                        range: start..stop,
                        store: store.clone(),
                        imports,
                        types,
                        value: OnceLock::new(),
                    }))
                }
            };
            rows.push(row);
        }
        (rows.len() == count).then(|| Self(rows.into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{Ty, terms::mk};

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
                    elems: vec![],
                    proofs: vec![1],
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
        let only_lazy: Bodies = vec![bodies[0].clone()].into();
        let bytes = emit(&mut st, &only_lazy);
        assert!(Bodies::read_image(&bytes, 0..bytes.len(), &stored(&Store::new())).is_none());
    }
}
