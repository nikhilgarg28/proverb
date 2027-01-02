//! Function headers are immutable across a validated body revision.
//! Resolve declaration-relative positions when a caller asks for the
//! signature. Bulk iteration and serialization still see current spans.
use crate::items::FnSig;
use crate::record::{Dep, FnKey, Table, record};
use proverb_resolve::FileId;
use proverb_resolve::positions::{Anchored, Positions};
use proverb_syntax::{Span, Tree, hash::FastSet};
use std::ops::{Index, IndexMut};

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

type Rows = Table<FnSig, FnKey>;

#[derive(Clone, Default, serde::Deserialize)]
#[serde(transparent)]
pub struct Functions {
    rows: Rows,
    #[serde(skip)]
    image: Option<Arc<Image>>,
    #[serde(skip)]
    view: Option<Arc<View>>,
    /// The numbers of functions that a live session has seen go. No other
    /// function is given one of these.
    #[serde(skip)]
    gone: FastSet<usize>,
}

struct View {
    positions: Positions<FnSig>,
    /// Whether someone went through all functions.
    read: AtomicBool,
}
impl Anchored for FnSig {
    fn location(&self) -> (FileId, u32) {
        (self.file, self.node)
    }
    fn translate(&mut self, shift: impl Fn(Span) -> Span) {
        self.name_span = shift(self.name_span);
        self.ret_span = self.ret_span.map(&shift);
        for p in &mut self.params {
            p.span = shift(p.span);
        }
        for n in &mut self.needs {
            n.span = shift(n.span);
        }
    }
}

// Only the checked standard image supplies a prefix. Project shards and
// ordinary serde clients always use the flat sequence of signatures.
struct Image {
    bytes: bytes::Bytes,
    entries: Vec<Entry>,
    reads: AtomicUsize,
}

struct Entry {
    name: std::ops::Range<usize>,
    location: (FileId, u32),
    body: std::ops::Range<usize>,
    value: OnceLock<Box<FnSig>>,
}

impl Image {
    fn read(&self, i: usize) -> &FnSig {
        let e = &self.entries[i];
        e.value.get_or_init(|| {
            let f = postcard::from_bytes(&self.bytes[e.body.clone()])
                .expect("checked toolchain function signature round-trips");
            self.reads.fetch_add(1, Relaxed);
            Box::new(f)
        })
    }
}

impl Functions {
    pub(crate) fn write_image(&self, out: &mut Vec<u8>) -> Result<(), postcard::Error> {
        out.extend_from_slice(&(self.len() as u64).to_le_bytes());
        for f in self.iter() {
            out.extend(postcard::to_allocvec(&(
                &f.name,
                f.location(),
                postcard::to_allocvec(f)?,
            ))?);
        }
        Ok(())
    }

    pub(crate) fn open(bytes: bytes::Bytes) -> Option<Self> {
        let (n, mut rest) = bytes.split_at_checked(8)?;
        let n = usize::try_from(u64::from_le_bytes(n.try_into().ok()?)).ok()?;
        if n > rest.len() / 4 {
            return None;
        }
        let mut entries = Vec::with_capacity(n);
        for _ in 0..n {
            let ((name, location, body), tail) =
                postcard::take_from_bytes::<(&str, (FileId, u32), &[u8])>(rest).ok()?;
            if body.is_empty() {
                return None;
            }
            let range = |slice: &[u8]| {
                let start = slice.as_ptr() as usize - bytes.as_ptr() as usize;
                start..start + slice.len()
            };
            entries.push(Entry {
                name: range(name.as_bytes()),
                location,
                body: range(body),
                value: OnceLock::new(),
            });
            rest = tail;
        }
        if !rest.is_empty() {
            return None;
        }
        Some(Self {
            image: Some(Arc::new(Image {
                bytes,
                entries,
                reads: Default::default(),
            })),
            ..Default::default()
        })
    }

    pub(crate) fn image_work(&self) -> (usize, usize) {
        self.image
            .as_ref()
            .map_or((0, 0), |p| (p.entries.len(), p.reads.load(Relaxed)))
    }

    fn prefix(&self) -> usize {
        self.image.as_ref().map_or(0, |p| p.entries.len())
    }

    /// Inspect names and declaration nodes without decoding mapped signatures.
    pub fn headers(&self) -> impl Iterator<Item = (crate::FnId, &str, FileId, u32)> {
        record(Dep::Whole);
        self.locations()
            .map(|(id, (file, node))| (id, self.name(id.0 as usize), file, node))
    }

    /// The same unshifted location as `original`, without decoding a
    /// library signature. Revision keys use only the declaration's identity.
    pub(crate) fn original_location(&self, i: usize) -> Option<(FileId, u32)> {
        if let Some(p) = &self.image
            && let Some(e) = p.entries.get(i)
        {
            return Some(e.location);
        }
        self.original(i).map(Anchored::location)
    }

    pub(crate) fn locations(&self) -> impl Iterator<Item = (crate::FnId, (FileId, u32))> {
        self.image
            .iter()
            .flat_map(|p| p.entries.iter().map(|e| e.location))
            .chain(self.rows.unrecorded().iter().map(Anchored::location))
            .enumerate()
            .filter(|(i, _)| self.lives(*i))
            .map(|(i, at)| (crate::FnId(i as u32), at))
    }

    pub(crate) fn lives(&self, i: usize) -> bool {
        self.gone.is_empty() || !self.gone.contains(&i)
    }

    pub(crate) fn name(&self, i: usize) -> &str {
        if let Some(p) = &self.image
            && let Some(e) = p.entries.get(i)
        {
            record(Dep::Fn(crate::FnId(i as u32)));
            return std::str::from_utf8(&p.bytes[e.name.clone()]).expect("validated name");
        }
        &self[i].name
    }

    /// A row as it was collected, for a caller that reads no position in it.
    /// This is still there when the function is gone, for what the last
    /// revision says of it.
    pub fn original(&self, i: usize) -> Option<&FnSig> {
        match i.checked_sub(self.prefix()) {
            None => Some(self.image.as_ref()?.read(i)),
            Some(j) => self.rows.unrecorded().get(j),
        }
    }

    /// A row as it was collected, for what does not follow the function's
    /// own position.
    pub(crate) fn original_mut(&mut self, i: usize) -> Option<&mut FnSig> {
        let prefix = self.prefix();
        self.rows.get_mut(i.checked_sub(prefix)?)
    }

    /// Change some functions and number others, with every other row as it
    /// is. Each is one that has a number, or a new one. The positions of all
    /// rows have to follow at once ([`Functions::advance`]).
    pub(crate) fn revise(
        &mut self,
        gone: impl IntoIterator<Item = usize>,
        now: impl IntoIterator<Item = (Option<usize>, FnSig)>,
    ) -> Vec<usize> {
        self.gone.extend(gone);
        let prefix = self.prefix();
        let place = |(i, f): (Option<usize>, FnSig)| match i {
            Some(i) => {
                self.rows[i - prefix] = f;
                i
            }
            None => {
                self.rows.push(f);
                prefix + self.rows.unrecorded().len() - 1
            }
        };
        now.into_iter().map(place).collect()
    }

    /// Read the positions of the functions of `moved` files from their trees.
    pub(crate) fn advance(
        &mut self,
        anchors: Arc<Vec<u32>>,
        moved: impl IntoIterator<Item = (FileId, Tree)>,
    ) {
        let prior = self.view.as_ref().map(|v| &v.positions);
        self.view = Some(Arc::new(View {
            positions: Positions::advance(prior, anchors, moved),
            read: AtomicBool::new(false),
        }));
    }

    /// Counters for the live work gate. A bulk read is significant
    /// even if every declaration happened to keep its old position.
    pub fn position_work(&self) -> (usize, bool) {
        self.view.as_ref().map_or((0, false), |v| {
            (v.positions.translated(), v.read.load(Relaxed))
        })
    }

    /// One more than the last number, for a table by number.
    pub fn len(&self) -> usize {
        self.prefix() + self.rows.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(crate) fn get_mut(&mut self, i: usize) -> Option<&mut FnSig> {
        (i < self.prefix() + self.rows.unrecorded().len()).then(|| &mut self[i])
    }
    pub fn get(&self, i: usize) -> Option<&FnSig> {
        record(Dep::Fn(crate::FnId(i as u32)));
        self.lives(i).then(|| self.placed(i))?
    }

    /// A row with its present positions.
    fn placed(&self, i: usize) -> Option<&FnSig> {
        let f = self.original(i)?;
        Some(match &self.view {
            Some(v) if i >= self.prefix() => v.positions.get(i, f),
            _ => f,
        })
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &FnSig> {
        self.indexed_from(0).map(|(_, f)| f)
    }

    /// Every function with its number.
    pub fn numbered(&self) -> impl DoubleEndedIterator<Item = (crate::FnId, &FnSig)> {
        self.indexed_from(0)
            .map(|(i, f)| (crate::FnId(i as u32), f))
    }

    /// The functions that no loaded library image holds, with their
    /// numbers. This decodes nothing of the library.
    pub fn beside_image(&self) -> impl DoubleEndedIterator<Item = (crate::FnId, &FnSig)> {
        self.indexed_from(self.prefix())
            .map(|(i, f)| (crate::FnId(i as u32), f))
    }

    // Start the range before mapping. Calling skip on a mapped iterator
    // would still run the decoder for every skipped function.
    pub(crate) fn indexed_from(
        &self,
        first: usize,
    ) -> impl DoubleEndedIterator<Item = (usize, &FnSig)> {
        record(Dep::Whole);
        if let Some(v) = &self.view {
            v.read.store(true, Relaxed);
        }
        (first..self.prefix() + self.rows.unrecorded().len())
            .filter(|i| self.lives(*i))
            .filter_map(|i| Some((i, self.placed(i)?)))
    }

    fn edit(&mut self) -> &mut Rows {
        if let Some(v) = self.view.take() {
            let prefix = self.prefix();
            for i in prefix..prefix + self.rows.unrecorded().len() {
                let f = &self.rows.unrecorded()[i - prefix];
                if self.lives(i) {
                    let moved = v.positions.get(i, f);
                    if !std::ptr::eq(f, moved) {
                        self.rows[i - prefix] = moved.clone();
                    }
                }
            }
        }
        &mut self.rows
    }
    fn flatten(&mut self) -> &mut Rows {
        assert!(self.gone.is_empty(), "a live table keeps its numbers");
        if self.image.is_some() {
            self.rows = self.iter().cloned().collect::<Vec<_>>().into();
            self.image = None;
            self.view = None;
        }
        self.edit()
    }
    /// Allocating a declaration number is not a query on all signatures.
    /// Keep it outside the signature shard's recorded dependencies.
    pub(crate) fn next_id(&self) -> crate::FnId {
        crate::FnId((self.prefix() + self.rows.unrecorded().len()) as u32)
    }
    pub(crate) fn push(&mut self, f: FnSig) -> crate::FnId {
        let id = self.next_id();
        self.edit().push(f);
        id
    }
    pub(crate) fn extend(&mut self, f: impl IntoIterator<Item = FnSig>) {
        self.edit().extend(f)
    }
    pub(crate) fn freeze(&mut self) {
        self.edit().freeze()
    }
    pub(crate) fn clients_mut(&mut self) -> std::slice::IterMut<'_, FnSig> {
        self.edit().clients_mut()
    }
}

impl Index<usize> for Functions {
    type Output = FnSig;
    fn index(&self, i: usize) -> &FnSig {
        self.get(i).expect("function index")
    }
}
impl IndexMut<usize> for Functions {
    fn index_mut(&mut self, i: usize) -> &mut FnSig {
        match i.checked_sub(self.prefix()) {
            Some(j) => &mut self.edit()[j],
            None => &mut self.flatten()[i],
        }
    }
}
impl serde::Serialize for Functions {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        assert!(self.gone.is_empty(), "a table that no session changed");
        // An iterator that can pass over rows does not know its length.
        let mut rows = s.serialize_seq(Some(self.len()))?;
        for f in self.iter() {
            rows.serialize_element(f)?;
        }
        rows.end()
    }
}
impl<'a> IntoIterator for &'a mut Functions {
    type Item = &'a mut FnSig;
    type IntoIter = <&'a mut Rows as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        self.flatten().into_iter()
    }
}
impl IntoIterator for Functions {
    type Item = FnSig;
    type IntoIter = <Rows as IntoIterator>::IntoIter;
    fn into_iter(mut self) -> Self::IntoIter {
        self.flatten();
        self.rows.into_iter()
    }
}
