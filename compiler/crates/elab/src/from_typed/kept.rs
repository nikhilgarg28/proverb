//! A term that a library read back from its file decodes on first use.
//!
//! A build opens few of the standard library's logic definitions, and
//! their values are most of elaboration's stored view, so reading that
//! view keeps each value as the bytes it was stored as.

use proverb_core::chapter13::TmTree;
use serde::de::{Deserialize, Deserializer, Error, Visitor};
use serde::ser::{Serialize, Serializer};
use std::sync::OnceLock;

/// A term, read through [`std::ops::Deref`]. The stored form is the term's
/// postcard encoding as one byte string. One of `tree` and `stored` is
/// always present.
#[derive(Clone)]
pub struct Kept {
    tree: OnceLock<TmTree>,
    stored: Option<Box<[u8]>>,
}

impl From<TmTree> for Kept {
    fn from(t: TmTree) -> Kept {
        Kept {
            tree: t.into(),
            stored: None,
        }
    }
}

impl std::ops::Deref for Kept {
    type Target = TmTree;

    fn deref(&self) -> &TmTree {
        self.tree.get_or_init(|| {
            let bytes = self.stored.as_deref().expect("a kept term has a form");
            postcard::from_bytes(bytes).expect("the stored standard library is damaged")
        })
    }
}

impl std::fmt::Debug for Kept {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

impl PartialEq for Kept {
    fn eq(&self, other: &Kept) -> bool {
        **self == **other
    }
}

impl Eq for Kept {}

impl Serialize for Kept {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match &self.stored {
            Some(bytes) => s.serialize_bytes(bytes),
            None => {
                let bytes = postcard::to_allocvec(&**self).map_err(serde::ser::Error::custom)?;
                s.serialize_bytes(&bytes)
            }
        }
    }
}

impl<'de> Deserialize<'de> for Kept {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Kept, D::Error> {
        struct Bytes;
        impl Visitor<'_> for Bytes {
            type Value = Box<[u8]>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("the bytes of a term")
            }

            fn visit_bytes<E: Error>(self, bytes: &[u8]) -> Result<Box<[u8]>, E> {
                Ok(bytes.into())
            }
        }
        Ok(Kept {
            tree: OnceLock::new(),
            stored: Some(d.deserialize_bytes(Bytes)?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_core::chapter13::tree::{app, c, lam};

    #[test]
    fn a_kept_term_reads_back_and_is_stored_alike_before_and_after_its_use() {
        let term = lam(c("Nat", &[]), app(c("f", &[1]), TmTree::Bound { i: 0 }));
        let bytes = postcard::to_allocvec(&Kept::from(term.clone())).unwrap();
        let back: Kept = postcard::from_bytes(&bytes).unwrap();
        assert!(back.tree.get().is_none());
        assert_eq!(postcard::to_allocvec(&back).unwrap(), bytes);
        assert_eq!(*back, term);
        assert_eq!(postcard::to_allocvec(&back).unwrap(), bytes);
    }
}
