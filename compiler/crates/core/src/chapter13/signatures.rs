//! A checked image can answer directory and admission queries without
//! constructing every signature. Ordinary Core and client rows stay dense.
use super::{FnSig, Ty, bodies::References, exactly, terms};
use crate::layered::LayeredVec;
use proverb_store::{
    Bytes,
    terms::{Frozen, Store},
};
use serde::{Deserialize, Serialize};
use std::{
    ops::Range,
    sync::{Arc, OnceLock},
};

type Named = (String, FnSig);

struct Entry {
    name: String,
    generic: bool,
    range: Range<usize>,
    value: OnceLock<Box<Named>>,
}
struct Image {
    bytes: Bytes,
    store: Arc<Frozen>,
    rows: Vec<Entry>,
    admission: Vec<usize>,
}
impl Image {
    fn get(&self, i: usize) -> &Named {
        let r = &self.rows[i];
        r.value.get_or_init(|| {
            let mut st = Store::over(self.store.clone());
            let sig = terms::with_ids(&mut st, || {
                postcard::from_bytes(&self.bytes[r.range.clone()])
            })
            .expect("checked toolchain signature round-trips");
            Box::new((r.name.clone(), sig))
        })
    }
}

#[derive(Serialize, Deserialize)]
struct Record<'a> {
    name: &'a str,
    generic: bool,
    // A missing projection requires full decoding at admission.
    references: Option<References>,
    #[serde(borrow)]
    bytes: &'a [u8],
}

#[derive(Clone, Default)]
pub struct Signatures {
    image: Option<Arc<Image>>,
    local: LayeredVec<Named>,
}

impl Signatures {
    /// Classify once, while writing the checked sysroot. No client or
    /// standalone Core input takes this path. Rows outside this projection
    /// still go through normal lookup, body checking, and erasure.
    fn can_defer(sig: &FnSig) -> bool {
        let mut nodes = vec![];
        super::any::collect(sig.signature_types(), &mut nodes);
        // Admission collects nested trait types and proof positions. A
        // tuple can also depend on a logical field with no proof positions.
        nodes.is_empty()
            && !sig.erased
            && !sig.c_abi
            && sig.intrinsic.is_none()
            && sig.results <= sig.gives.len()
            && !sig.type_params.iter().any(|q| q.copy && q.maybe_linear)
            && !sig
                .signature_types()
                .any(|t| matches!(t, Ty::Tuple { elems, .. } if !elems.is_empty()))
    }

    /// Write within terms::with_ids. Include references in nested types.
    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut out = postcard::to_allocvec(&self.len())?;
        for (name, sig) in self.iter() {
            let references = Self::can_defer(sig).then(|| {
                let mut ids = References::default();
                sig.clone().ids(&mut ids);
                ids
            });
            out = postcard::to_extend(
                &Record {
                    name,
                    generic: !sig.type_params.is_empty(),
                    references,
                    bytes: &postcard::to_allocvec(sig)?,
                },
                out,
            )?;
        }
        Ok(out)
    }

    /// Only for the checked, compiler-stamped sysroot, after validating the
    /// checksum covering names, projections and payloads together. The same
    /// frozen store validates numeric ids at indexing and on demand.
    pub fn read_image(bytes: &Bytes, range: Range<usize>, store: &Arc<Frozen>) -> Option<Self> {
        let mut st = Store::over(store.clone());
        terms::with_ids(&mut st, || {
            let end = range.end;
            let (count, mut input) = postcard::take_from_bytes::<usize>(bytes.get(range)?).ok()?;
            let mut rows = Vec::with_capacity(count.min(input.len() / 4));
            let mut admission = vec![];
            while !input.is_empty() {
                let (r, tail) = postcard::take_from_bytes::<Record>(input).ok()?;
                let stop = end - tail.len();
                let value = OnceLock::new();
                if r.references.is_none() {
                    admission.push(rows.len());
                    value
                        .set(Box::new((
                            r.name.to_owned(),
                            postcard::from_bytes(r.bytes).ok()?,
                        )))
                        .ok()?;
                }
                rows.push(Entry {
                    name: r.name.to_owned(),
                    generic: r.generic,
                    range: stop.checked_sub(r.bytes.len())?..stop,
                    value,
                });
                input = tail;
            }
            (rows.len() == count).then(|| Self {
                image: Some(Arc::new(Image {
                    bytes: bytes.clone(),
                    store: store.clone(),
                    rows,
                    admission,
                })),
                local: Default::default(),
            })
        })
    }
    /// Total image rows, rows needed for admission, and rows opened
    /// including admission. Only requested for timing diagnostics.
    pub fn image_work(&self) -> (usize, usize, usize) {
        self.image.as_ref().map_or((0, 0, 0), |m| {
            (
                m.rows.len(),
                m.admission.len(),
                m.rows.iter().filter(|r| r.value.get().is_some()).count(),
            )
        })
    }
    fn offset(&self) -> usize {
        self.image.as_ref().map_or(0, |m| m.rows.len())
    }
    fn same(&self, other: &Self) -> bool {
        match (&self.image, &other.image) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        }
    }
    pub fn len(&self) -> usize {
        self.offset() + self.local.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(super) fn erased(&self, i: usize) -> bool {
        if i < self.offset() {
            let m = self.image.as_ref().unwrap();
            return m.admission.binary_search(&i).is_ok() && m.get(i).1.erased;
        }
        self[i].1.erased
    }
    pub fn name(&self, i: usize) -> &String {
        match i.checked_sub(self.offset()) {
            Some(j) => &self.local[j].0,
            None => &self.image.as_ref().unwrap().rows[i].name,
        }
    }
    pub fn names(&self) -> impl Iterator<Item = &String> {
        (0..self.len()).map(|i| self.name(i))
    }
    pub fn generic_names(&self) -> impl Iterator<Item = &String> {
        self.image
            .iter()
            .flat_map(|m| m.rows.iter().filter(|r| r.generic).map(|r| &r.name))
            .chain(
                self.local
                    .iter()
                    .filter(|r| !r.1.type_params.is_empty())
                    .map(|r| &r.0),
            )
    }
    pub(super) fn admission(&self) -> impl Iterator<Item = (usize, &Named)> {
        let offset = self.offset();
        self.image
            .iter()
            .flat_map(|m| m.admission.iter().map(|&i| (i, m.get(i))))
            .chain(
                self.local
                    .iter()
                    .enumerate()
                    .map(move |(i, row)| (offset + i, row)),
            )
    }
    /// The first row of this name. No other row is decoded.
    pub fn named(&self, name: &str) -> Option<&Named> {
        self.get(self.names().position(|n| n == name)?)
    }
    pub fn get(&self, i: usize) -> Option<&Named> {
        match i.checked_sub(self.offset()) {
            Some(j) => self.local.get(j),
            None => Some(self.image.as_ref()?.get(i)),
        }
    }
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, Named> {
        self.make_mut().iter_mut()
    }
    pub fn iter(&self) -> Iter<'_> {
        self.into_iter()
    }
    /// Editing a library row invalidates all saved projections. Client
    /// edits instead detach only the affected client page.
    pub fn make_mut(&mut self) -> &mut Vec<Named> {
        if self.image.is_some() {
            *self = self.iter().cloned().collect();
        }
        self.local.make_mut()
    }
    pub fn push(&mut self, row: Named) {
        self.local.push(row)
    }
    pub fn set(&mut self, i: usize, row: Named) {
        self[i] = row
    }
    /// Take away a row that no library shares. The last one stands in its
    /// place then.
    pub fn swap_remove(&mut self, i: usize) {
        let i = i.checked_sub(self.offset());
        self.local
            .swap_remove(i.expect("a row after the library's"));
    }
    pub fn find_mut(&mut self, mut f: impl FnMut(&Named) -> bool) -> Option<&mut Named> {
        let i = self.iter().position(&mut f)?;
        Some(&mut self[i])
    }
    pub fn retain(&mut self, keep: impl FnMut(&Named) -> bool) {
        if self.image.is_some() {
            self.make_mut().retain(keep)
        } else {
            self.local.retain(keep)
        }
    }
    pub fn clear(&mut self) {
        *self = Self::default()
    }
    pub fn freeze(&mut self) {
        self.local.freeze()
    }
    pub fn share_clients(&mut self) {
        self.local.share_clients()
    }
    pub fn shared_clients(&self) -> bool {
        self.local.shared_clients()
    }
    /// The rows after the shared library ones, to change in place.
    pub fn clients_mut(&mut self) -> &mut [Named] {
        self.local.suffix_mut()
    }
    pub fn client_changes(&self, other: &Self) -> Option<Vec<usize>> {
        if !self.same(other) {
            return None;
        }
        let mut changes = exactly(|| self.local.client_changes(&other.local))?;
        for i in &mut changes {
            *i += self.offset()
        }
        Some(changes)
    }
    /// Every position at which the tables differ, in order, with those that
    /// only the longer one has.
    pub fn changed_positions(&self, other: &Self) -> Vec<usize> {
        if !self.same(other) {
            return (0..self.len().max(other.len()))
                .filter(|&i| exactly(|| self.get(i) != other.get(i)))
                .collect();
        }
        let mut changes = exactly(|| self.local.changed_positions(&other.local));
        for i in &mut changes {
            *i += self.offset()
        }
        changes
    }
    /// This table with no more than the library's rows.
    pub(crate) fn library(&self) -> Self {
        Self {
            image: self.image.clone(),
            local: self.local.frozen_prefix(),
        }
    }
    /// Whether both have the same library, by identity.
    pub(crate) fn same_library(&self, other: &Self) -> bool {
        self.same(other) && Arc::ptr_eq(self.local.layers().0, other.local.layers().0)
    }
    /// How many rows the library has.
    pub(crate) fn library_len(&self) -> usize {
        self.offset() + self.local.layers().0.len()
    }
    pub(super) fn after(self, first: &Self) -> Self {
        if self.image.is_some() {
            return first.iter().chain(self.iter()).cloned().collect();
        }
        Self {
            image: first.image.clone(),
            local: self.local.after(&first.local),
        }
    }
    pub(super) fn starts_with(&self, first: &Self) -> bool {
        exactly(|| {
            if self.same(first) {
                self.local.starts_with(&first.local)
            } else {
                self.iter().take(first.len()).eq(first.iter())
            }
        })
    }
    pub(super) fn suffix(self, n: usize) -> Self {
        if let Some(n) = n.checked_sub(self.offset()) {
            self.local.into_suffix(n).collect()
        } else {
            self.iter().skip(n).cloned().collect()
        }
    }
}
impl PartialEq for Signatures {
    fn eq(&self, o: &Self) -> bool {
        if self.same(o) {
            self.local == o.local
        } else {
            self.iter().eq(o.iter())
        }
    }
}
impl Eq for Signatures {}
impl std::fmt::Debug for Signatures {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}
impl Serialize for Signatures {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(self.iter())
    }
}
impl<'de> Deserialize<'de> for Signatures {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Self {
            image: None,
            local: LayeredVec::deserialize(d)?,
        })
    }
}
impl std::ops::Index<usize> for Signatures {
    type Output = Named;
    fn index(&self, i: usize) -> &Named {
        self.get(i).unwrap()
    }
}
impl std::ops::IndexMut<usize> for Signatures {
    fn index_mut(&mut self, i: usize) -> &mut Named {
        match i.checked_sub(self.offset()) {
            Some(j) => &mut self.local[j],
            None => &mut self.make_mut()[i],
        }
    }
}
impl From<Vec<Named>> for Signatures {
    fn from(v: Vec<Named>) -> Self {
        Self {
            image: None,
            local: v.into(),
        }
    }
}
impl FromIterator<Named> for Signatures {
    fn from_iter<I: IntoIterator<Item = Named>>(it: I) -> Self {
        Vec::from_iter(it).into()
    }
}
impl Extend<Named> for Signatures {
    fn extend<I: IntoIterator<Item = Named>>(&mut self, it: I) {
        self.local.extend(it)
    }
}

pub struct Iter<'a> {
    signatures: &'a Signatures,
    range: Range<usize>,
}
impl<'a> Iterator for Iter<'a> {
    type Item = &'a Named;
    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.range.nth(n).map(|i| &self.signatures[i])
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
}
impl ExactSizeIterator for Iter<'_> {}
impl DoubleEndedIterator for Iter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.range.next_back().map(|i| &self.signatures[i])
    }
}
impl<'a> IntoIterator for &'a Signatures {
    type Item = &'a Named;
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        Iter {
            signatures: self,
            range: 0..self.len(),
        }
    }
}
impl<'a> IntoIterator for &'a mut Signatures {
    type Item = &'a mut Named;
    type IntoIter = std::slice::IterMut<'a, Named>;
    fn into_iter(self) -> Self::IntoIter {
        self.make_mut().iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{FnResult, Program, Ty, check::check_program, terms::mk};

    fn signature(ty: Ty) -> FnSig {
        FnSig {
            type_params: vec![],
            generic: vec![],
            params: vec![],
            needs: vec![],
            ret: FnResult::Owned { ty },
            result: "r".into(),
            gives: vec![],
            results: 0,
            c_abi: false,
            drop_def: false,
            erased: false,
            intrinsic: None,
            closed: vec![],
            module: None,
        }
    }
    fn frozen(st: &Store) -> Arc<Frozen> {
        let bytes = Bytes::from(st.write());
        let len = bytes.len();
        Arc::new(Frozen::open(bytes, 0..len).unwrap())
    }
    fn encode(st: &mut Store, rows: &Signatures) -> Bytes {
        Bytes::from(terms::with_ids(st, || rows.write_image().unwrap()))
    }

    #[test]
    fn mapped_signatures_validate_ids_before_first_use_and_detach_on_edit() {
        let mut st = Store::new();
        let term = mk::c(&mut st, "index", &[]);
        let table: Signatures = vec![(
            "f".into(),
            signature(Ty::Named {
                name: "T".into(),
                args: crate::chapter13::List::new(),
                indices: [term].into(),
                evidence: Default::default(),
            }),
        )]
        .into();
        let bytes = encode(&mut st, &table);
        assert!(Signatures::read_image(&bytes, 0..bytes.len(), &frozen(&Store::new())).is_none());
        let base = frozen(&st);
        assert!(Signatures::read_image(&bytes, 0..bytes.len() - 1, &base).is_none());
        let image = Signatures::read_image(&bytes, 0..bytes.len(), &base).unwrap();
        assert_eq!(image.names().collect::<Vec<_>>(), ["f"]);
        let mut before = Signatures::from(vec![("g".into(), signature(Ty::Bool))]).after(&image);
        before.share_clients();
        let mut next = before.clone();
        next[1].1.results = 1;
        assert_eq!(next.client_changes(&before), Some(vec![1]));
        assert!(next.starts_with(&image));
        assert_eq!(next.iter().nth(1).unwrap().0, "g");
        assert_eq!(image.image_work(), (1, 0, 0));
        next[0].1.results = 1;
        assert!(!next.starts_with(&image));
        assert_eq!(next.client_changes(&before), None);
        assert_eq!(image, table);
        assert_eq!(image.image_work(), (1, 0, 1));
    }

    #[test]
    fn mapped_and_dense_signatures_agree_on_rejection_and_recovery() {
        let mut st = crate::chapter13::new_store();
        let mut bad = signature(Ty::Bool);
        bad.results = 1;
        let mut dense = Program::default();
        dense.fns.push(("ok".into(), signature(Ty::Bool)));
        dense.fns.push(("bad".into(), bad));
        let mut plain = Store::new();
        let bytes = encode(&mut plain, &dense.fns);
        let mut mapped = Program {
            fns: Signatures::read_image(&bytes, 0..bytes.len(), &frozen(&plain)).unwrap(),
            ..Default::default()
        };
        let expected = check_program(&mut st, &dense).unwrap_err();
        assert_eq!(expected.detail, "more logical results than gives");
        assert_eq!(check_program(&mut st, &mapped).unwrap_err(), expected);
        // that a signature binds each name once is asked of both
        assert_eq!(mapped.fns.image_work(), (2, 1, 2));
        mapped.fns[1].1.results = 0;
        check_program(&mut st, &mapped).unwrap();
    }
}
