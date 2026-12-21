//! Only the small page directory is mutable. A reader pins one generation
//! by its directory digest. A replaced, partial or damaged page is a miss.
#[cfg(any(feature = "kv", test))]
use std::sync::Arc;
use std::sync::OnceLock;

// At most one 4 KiB block of child hashes per level. The span of a
// child is determined by the total length, never by untrusted offsets.
const FANOUT: usize = 128;
const PAGE: usize = 8 * 1024;
type Digest = [u8; 32];
#[cfg(feature = "kv")]
type Page = jitter_store::GravelView;
#[cfg(not(feature = "kv"))]
type Page = std::sync::Arc<[u8]>;
type Fetch = dyn Fn(Digest) -> Option<Page> + Send + Sync;
pub(crate) struct Archive {
    pub len: usize,
    pub closed_library: bool,
    root: Directory,
    fetch: Box<Fetch>,
    sibling: std::sync::Weak<Self>,
    shared_bytes: std::sync::atomic::AtomicUsize,
}

struct Directory {
    span: usize,
    entries: Vec<Entry>,
}
struct Entry {
    key: Digest,
    value: OnceLock<Value>,
}
enum Value {
    Page(Page),
    Branch(Directory),
}

impl Directory {
    fn decode(bytes: &[u8], span: usize, count: usize) -> Option<Self> {
        let (keys, tail) = bytes.as_chunks::<32>();
        if !tail.is_empty() || keys.len() != count.div_ceil(span) {
            return None;
        }
        let entries = keys
            .iter()
            .map(|&key| Entry {
                key,
                value: OnceLock::new(),
            })
            .collect();
        Some(Self { span, entries })
    }

    fn bytes_read(&self) -> usize {
        self.entries.len() * 32
            + self
                .entries
                .iter()
                .filter_map(|e| e.value.get())
                .map(|value| match value {
                    Value::Page(bytes) => bytes.len(),
                    Value::Branch(dir) => dir.bytes_read(),
                })
                .sum::<usize>()
    }
}
impl Entry {
    fn load(&self, fetch: &Fetch, len: usize) -> Option<Page> {
        let bytes = fetch(self.key)?;
        (bytes.len() == len && blake3::hash(&bytes).as_bytes() == &self.key).then_some(bytes)
    }
}

#[cfg(any(feature = "kv", test))]
pub(crate) fn pack(
    key: Digest,
    data: &[u8],
    revision: Digest,
    closed_library: bool,
) -> Vec<(Digest, Vec<u8>)> {
    let mut head = (data.len() as u64).to_le_bytes().to_vec();
    let mut puts = Vec::new();
    let mut level = Vec::new();
    for bytes in data.chunks(PAGE) {
        let digest = *blake3::hash(bytes).as_bytes();
        level.extend(digest);
        puts.push((digest, bytes.to_vec()));
    }
    while level.len() > FANOUT * 32 {
        let mut parent = Vec::new();
        for bytes in level.chunks(FANOUT * 32) {
            let key = *blake3::hash(bytes).as_bytes();
            parent.extend(key);
            puts.push((key, bytes.to_vec()));
        }
        level = parent;
    }
    head.extend(level);
    head.push(u8::from(closed_library));
    head.extend(revision);
    head.extend(blake3::keyed_hash(&key, &head).as_bytes());
    puts.push((key, head));
    puts
}

impl Archive {
    #[cfg(any(feature = "kv", test))]
    pub fn open(
        key: Digest,
        head: &[u8],
        expected: Option<&str>,
        sibling: Option<&Arc<Self>>,
        fetch: impl Fn(Digest) -> Option<Page> + Send + Sync + 'static,
    ) -> Option<Arc<Self>> {
        let (bytes, sum) = head.split_last_chunk::<32>()?;
        if blake3::keyed_hash(&key, bytes).as_bytes() != sum {
            return None;
        }
        let (bytes, id) = bytes.split_last_chunk::<32>()?;
        if let Some(id_str) = expected
            && blake3::Hash::from_hex(id_str).ok()?.as_bytes() != id
        {
            return None;
        }
        let (&flag, bytes) = bytes.split_last()?;
        let closed_library = match flag {
            0 => false,
            1 => true,
            _ => return None,
        };
        let (len, rest) = bytes.split_first_chunk::<8>()?;
        let len = usize::try_from(u64::from_le_bytes(*len)).ok()?;
        let count = len.div_ceil(PAGE);
        let mut span = 1;
        while count.div_ceil(span) > FANOUT {
            span = span.checked_mul(FANOUT)?;
        }
        Some(Arc::new(Self {
            len,
            closed_library,
            root: Directory::decode(rest, span, count)?,
            fetch: Box::new(fetch),
            sibling: sibling.map(Arc::downgrade).unwrap_or_default(),
            shared_bytes: Default::default(),
        }))
    }
    pub fn bytes_read(&self) -> usize {
        73 + self.root.bytes_read()
    }

    pub fn shared_bytes(&self) -> usize {
        self.shared_bytes.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn entry(&self, mut index: usize, fetch: bool) -> Option<&Entry> {
        let mut dir = &self.root;
        let mut count = self.len.div_ceil(PAGE);
        loop {
            let slot = index / dir.span;
            let entry = dir.entries.get(slot)?;
            if dir.span == 1 {
                return Some(entry);
            }
            index %= dir.span;
            count = dir.span.min(count.checked_sub(slot * dir.span)?);
            if entry.value.get().is_none() {
                if !fetch {
                    return None;
                }
                let span = dir.span / FANOUT;
                let bytes = entry.load(&self.fetch, count.div_ceil(span) * 32)?;
                let child = Directory::decode(&bytes, span, count)?;
                let _ = entry.value.set(Value::Branch(child));
            }
            let Value::Branch(child) = entry.value.get()? else {
                return None;
            };
            dir = child;
        }
    }

    // Never fault in a sibling branch. The slot is only a hint. Both
    // archives independently validate their directories, and only a
    // checked leaf with the exact requested digest and length can match.
    fn resident(&self, index: usize, key: Digest, len: usize) -> Option<Page> {
        let entry = self.entry(index, false)?;
        let Value::Page(bytes) = entry.value.get()? else {
            return None;
        };
        (entry.key == key && bytes.len() == len).then(|| bytes.clone())
    }

    fn page(&self, index: usize) -> Option<&[u8]> {
        let entry = self.entry(index, true)?;
        if entry.value.get().is_none() {
            let len = PAGE.min(self.len - index * PAGE);
            if let Some(bytes) = self
                .sibling
                .upgrade()
                .and_then(|old| old.resident(index, entry.key, len))
            {
                if entry.value.set(Value::Page(bytes)).is_ok() {
                    self.shared_bytes
                        .fetch_add(len, std::sync::atomic::Ordering::Relaxed);
                }
            } else {
                let bytes = entry.load(&self.fetch, len)?;
                let _ = entry.value.set(Value::Page(bytes));
            }
        }
        let Value::Page(bytes) = entry.value.get()? else {
            return None;
        };
        Some(bytes)
    }

    // Plain disk requests must validate the actual bytes. Use the
    // directory digest for aligned pages and fetch only partial pages
    // and the first mismatching page to locate the changed declaration.
    pub fn common_prefix(&self, at: usize, bytes: &[u8]) -> Option<usize> {
        if at.checked_add(bytes.len())? > self.len {
            return None;
        }
        let mut done = 0;
        while done < bytes.len() {
            let pos = at + done;
            let n = (PAGE - pos % PAGE).min(bytes.len() - done);
            let part = &bytes[done..done + n];
            if n != PAGE || *blake3::hash(part).as_bytes() != self.entry(pos / PAGE, true)?.key {
                let stored = self.read(pos, n)?;
                if let Some(diff) = stored.iter().zip(part).position(|(a, b)| a != b) {
                    return Some(done + diff);
                }
            }
            done += n;
        }
        Some(done)
    }
    pub fn read(&self, mut at: usize, len: usize) -> Option<std::borrow::Cow<'_, [u8]>> {
        use std::borrow::Cow;
        let end = at.checked_add(len)?;
        if end > self.len {
            return None;
        }
        if len == 0 {
            return Some(Cow::Borrowed(&[]));
        }
        let offset = at % PAGE;
        if len <= PAGE - offset {
            return Some(Cow::Borrowed(&self.page(at / PAGE)?[offset..offset + len]));
        }
        let mut data = Vec::with_capacity(len);
        while at < end {
            let i = at / PAGE;
            let n = (end - at).min(PAGE - at % PAGE);
            data.extend_from_slice(&self.page(i)?[at % PAGE..at % PAGE + n]);
            at += n;
        }
        Some(Cow::Owned(data))
    }
    pub fn array<const N: usize>(&self, at: usize) -> Option<[u8; N]> {
        self.read(at, N)?.as_ref().try_into().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sibling_reuses_only_resident_matching_leaves() {
        let key = [7; 32];
        let mut a = vec![1; PAGE * (FANOUT + 1)];
        a[PAGE] = 2;
        let mut parts = pack(key, &a, [1; 32], true);
        let head = parts.pop().unwrap().1;
        let first = Archive::open(key, &head, None, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        assert_eq!(first.array::<1>(0), Some([1]));
        assert_eq!(first.array::<1>(PAGE), Some([2]));
        let before = first.bytes_read();
        a[PAGE] = 3;
        let other = [8; 32];
        let mut parts = pack(other, &a, [2; 32], false);
        let head = parts.pop().unwrap().1;
        let second = Archive::open(other, &head, None, Some(&first), move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        assert!(first.closed_library && !second.closed_library);
        assert_eq!(second.array::<1>(0), Some([1]));
        assert_eq!(
            second.page(0).unwrap().as_ptr(),
            first.page(0).unwrap().as_ptr()
        );
        assert_eq!(second.array::<1>(PAGE), Some([3]));
        assert_eq!(second.array::<1>(FANOUT * PAGE), Some([1]));
        assert_eq!(first.bytes_read(), before);
        assert_eq!(second.shared_bytes(), PAGE);
        drop(first);
        assert_eq!(second.array::<1>(0), Some([1]));
        assert_eq!(second.array::<1>(2 * PAGE), Some([1]));
        assert_eq!(second.shared_bytes(), PAGE);
    }

    #[test]
    fn opens_only_the_requested_hash_branches() {
        let key = [9; 32];
        let mut data = vec![1; PAGE * FANOUT * 2 + 3];
        data[0] = 8;
        let mut parts = pack(key, &data, *blake3::hash(&data).as_bytes(), false);
        let header = parts.pop().unwrap().1;
        assert_eq!(header.len(), 73 + 3 * 32);
        let mut changed = header.clone();
        changed[header.len() - 65] = 1;
        assert!(Archive::open(key, &changed, None, None, |_| None).is_none());
        // Withhold the first branch. The final partial branch and the
        // adjacent interior page must remain readable independently.
        let missing = &header[8..40];
        parts.retain(|(k, _)| k != missing);
        let snapshot = Archive::open(key, &header, None, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        assert_eq!(snapshot.bytes_read(), header.len());
        assert!(matches!(
            snapshot.read(data.len() - 3, 3),
            Some(std::borrow::Cow::Borrowed([1, 1, 1]))
        ));
        assert_eq!(snapshot.bytes_read(), header.len() + 32 + 3);
        assert!(
            matches!(snapshot.read(data.len() - 4, 4), Some(std::borrow::Cow::Owned(bytes)) if bytes == [1;4])
        );
        assert_eq!(snapshot.read(data.len(), 0).unwrap().len(), 0);
        assert!(snapshot.read(0, 1).is_none());
    }
    #[test]
    fn validates_pinned_pages_and_skips_matching_interiors() {
        let mut data = vec![1; PAGE * 5 + 11];
        data[PAGE * 2] = 2;
        let key = [7; 32];
        let mut parts = pack(key, &data, *blake3::hash(&data).as_bytes(), false);
        let header = parts.pop().unwrap().1;
        let id = blake3::hash(&data).to_hex();
        let snapshot = Archive::open(key, &header, Some(&id), None, {
            let parts = parts.clone();
            move |id| {
                parts
                    .iter()
                    .find(|(k, _)| *k == id)
                    .map(|(_, bytes)| bytes.clone().into())
            }
        })
        .unwrap();
        assert_eq!(snapshot.common_prefix(0, &data), Some(data.len()));
        assert!(snapshot.bytes_read() < PAGE);
        data[2 * PAGE + 3] = 9;
        assert_eq!(snapshot.common_prefix(0, &data), Some(2 * PAGE + 3));
        assert_eq!(snapshot.array::<3>(2 * PAGE - 1), Some([1, 2, 1]));
        assert!(
            Archive::open(
                key,
                &header,
                Some(&blake3::hash(&data).to_hex()),
                None,
                |_| None
            )
            .is_none()
        );
        assert!(Archive::open([9; 32], &header, None, None, |_| None).is_none());
        let bad = Archive::open(key, &header, None, None, |_| Some(vec![0; PAGE].into())).unwrap();
        assert!(bad.array::<1>(0).is_none());
    }
}
