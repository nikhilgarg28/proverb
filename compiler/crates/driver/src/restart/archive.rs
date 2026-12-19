//! Only the small page directory is mutable. A reader pins one generation
//! by its directory digest. A replaced, partial or damaged page is a miss.
#[cfg(any(feature = "kv", test))]
use std::sync::Arc;
use std::sync::OnceLock;

const PAGE: usize = 16 * 1024;
type Digest = [u8; 32];
type Fetch = dyn Fn(Digest) -> Option<Vec<u8>> + Send + Sync;
pub(crate) struct Archive {
    pub len: usize,
    keys: Vec<Digest>,
    pages: Vec<OnceLock<Vec<u8>>>,
    fetch: Box<Fetch>,
}

#[cfg(any(feature = "kv", test))]
pub(crate) fn pack(key: Digest, data: &[u8]) -> Vec<(Digest, Vec<u8>)> {
    let mut head = (data.len() as u64).to_le_bytes().to_vec();
    let mut puts = Vec::new();
    for bytes in data.chunks(PAGE) {
        let digest = *blake3::hash(bytes).as_bytes();
        head.extend(digest);
        puts.push((digest, bytes.to_vec()));
    }
    head.extend(blake3::hash(data).as_bytes());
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
        fetch: impl Fn(Digest) -> Option<Vec<u8>> + Send + Sync + 'static,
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
        let (len, rest) = bytes.split_first_chunk::<8>()?;
        let len = usize::try_from(u64::from_le_bytes(*len)).ok()?;
        let (keys, tail) = rest.as_chunks::<32>();
        if !tail.is_empty() || keys.len() != len.div_ceil(PAGE) {
            return None;
        }
        Some(Arc::new(Self {
            len,
            keys: keys.to_vec(),
            pages: keys.iter().map(|_| OnceLock::new()).collect(),
            fetch: Box::new(fetch),
        }))
    }
    pub fn bytes_read(&self) -> usize {
        72 + self.keys.len() * 32
            + self
                .pages
                .iter()
                .filter_map(|p| p.get())
                .map(Vec::len)
                .sum::<usize>()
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
            if n != PAGE || *blake3::hash(part).as_bytes() != self.keys[pos / PAGE] {
                let stored = self.read(pos, n)?;
                if let Some(diff) = stored.iter().zip(part).position(|(a, b)| a != b) {
                    return Some(done + diff);
                }
            }
            done += n;
        }
        Some(done)
    }
    pub fn read(&self, mut at: usize, len: usize) -> Option<Vec<u8>> {
        let end = at.checked_add(len)?;
        if end > self.len {
            return None;
        }
        let mut data = Vec::with_capacity(len);
        while at < end {
            let i = at / PAGE;
            let page = self.pages.get(i)?;
            if page.get().is_none() {
                let bytes = (self.fetch)(self.keys[i])?;
                if bytes.len() != PAGE.min(self.len - i * PAGE)
                    || blake3::hash(&bytes).as_bytes() != &self.keys[i]
                {
                    return None;
                }
                let _ = page.set(bytes);
            }
            let n = (end - at).min(PAGE - at % PAGE);
            data.extend_from_slice(&page.get()?[at % PAGE..at % PAGE + n]);
            at += n;
        }
        Some(data)
    }
    pub fn array<const N: usize>(&self, at: usize) -> Option<[u8; N]> {
        self.read(at, N)?.try_into().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn validates_pinned_pages_and_skips_matching_interiors() {
        let mut data = vec![1; PAGE * 5 + 11];
        data[PAGE * 2] = 2;
        let key = [7; 32];
        let mut parts = pack(key, &data);
        let header = parts.pop().unwrap().1;
        let id = blake3::hash(&data).to_hex();
        let snapshot = Archive::open(key, &header, Some(&id), {
            let parts = parts.clone();
            move |id| {
                parts
                    .iter()
                    .find(|(k, _)| *k == id)
                    .map(|(_, bytes)| bytes.clone())
            }
        })
        .unwrap();
        assert_eq!(snapshot.common_prefix(0, &data), Some(data.len()));
        assert!(snapshot.bytes_read() < PAGE);
        data[2 * PAGE + 3] = 9;
        assert_eq!(snapshot.common_prefix(0, &data), Some(2 * PAGE + 3));
        assert_eq!(snapshot.array::<3>(2 * PAGE - 1), Some([1, 2, 1]));
        assert!(
            Archive::open(key, &header, Some(&blake3::hash(&data).to_hex()), |_| None).is_none()
        );
        assert!(Archive::open([9; 32], &header, None, |_| None).is_none());
        let bad = Archive::open(key, &header, None, |_| Some(vec![0; PAGE])).unwrap();
        assert!(bad.array::<1>(0).is_none());
    }
}
