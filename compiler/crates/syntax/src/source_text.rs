//! Immutable source revisions. A piece owns its backing allocation, never
//! the preceding revision. Edits replace the enclosing function so tokens
//! and local spans remain borrowable even after many edits.
use std::{
    ops::{Deref, Range},
    sync::{Arc, OnceLock, Weak},
};

#[derive(Clone)]
struct Piece {
    text: Arc<String>,
    offset: usize,
    end: usize,
}

struct Original {
    offsets: Vec<(u32, u32)>,
    load: Box<dyn Fn() -> Option<String> + Send + Sync>,
    text: OnceLock<Option<String>>,
}

struct Revision {
    original: Option<Original>,
    pieces: Vec<Piece>,
    flat: OnceLock<String>,
    copied: usize,
    parent: Option<(Weak<Revision>, Range<usize>)>,
}

struct Generated {
    text: String,
    flat: OnceLock<String>,
}

/// Generated test suffixes are separate from the physical source. They
/// must agree before a physical edit also certifies the expanded text.
#[derive(Clone)]
pub struct SourceText {
    /// The physical source of a file as it was read, one pointer away for
    /// every name lookup of a clean build. An edited revision has none.
    whole: Option<Arc<String>>,
    raw: Arc<Revision>,
    generated: Option<Arc<Generated>>,
}

impl SourceText {
    /// A view of independently parsed items. Positions in the compiler
    /// refer to the compact view. Diagnostics and subsequent physical edits
    /// translate through the same immutable source revision.
    pub fn projected(
        text: String,
        offsets: Vec<(u32, u32)>,
        load: impl Fn() -> Option<String> + Send + Sync + 'static,
    ) -> Self {
        let mut source = Self::from(text);
        Arc::get_mut(&mut source.raw).unwrap().original = Some(Original {
            offsets,
            load: Box::new(load),
            text: OnceLock::new(),
        });
        source
    }
    pub fn physical(&self) -> Option<&str> {
        match &self.raw.original {
            Some(o) => o.text.get_or_init(|| (o.load)()).as_deref(),
            None => Some(self),
        }
    }
    pub fn physical_loaded(&self) -> bool {
        self.raw
            .original
            .as_ref()
            .is_some_and(|o| o.text.get().is_some())
    }
    pub fn diagnostic_source<'a>(
        &'a self,
        path: &'a str,
        expansion: Option<&'a crate::Expansion>,
    ) -> crate::Source<'a> {
        match &self.raw.original {
            Some(o) => match self.physical() {
                Some(text) => crate::Source::projected(path, text, expansion, &o.offsets),
                None => crate::Source::expanded(
                    "<saved source unavailable, selected declarations>",
                    self,
                    expansion,
                ),
            },
            None => crate::Source::expanded(path, self, expansion),
        }
    }
    fn suffix(&self) -> &str {
        self.generated.as_ref().map_or("", |g| g.text.as_str())
    }
    pub fn len(&self) -> usize {
        self.raw.pieces.last().unwrap().end + self.suffix().len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.raw, &other.raw) && self.suffix() == other.suffix()
    }
    pub fn change_since(&self, prior: &Self) -> Option<Range<usize>> {
        let (parent, range) = self.raw.parent.as_ref()?;
        (Arc::ptr_eq(&parent.upgrade()?, &prior.raw) && self.suffix() == prior.suffix())
            .then(|| range.clone())
    }
    pub fn splice_work(&self) -> Option<(usize, usize, bool)> {
        self.raw.parent.as_ref()?;
        Some((self.raw.copied, self.raw.pieces.len(), self.flattened()))
    }
    pub fn flattened(&self) -> bool {
        self.raw.flat.get().is_some()
            || self
                .generated
                .as_ref()
                .is_some_and(|g| g.flat.get().is_some())
    }
    pub fn append_generated(&mut self, suffix: &str) {
        assert!(self.suffix().is_empty());
        if !suffix.is_empty() {
            self.generated = Some(Arc::new(Generated {
                text: suffix.into(),
                flat: OnceLock::new(),
            }));
        }
    }
    #[inline]
    pub fn slice(&self, r: Range<usize>) -> Option<&str> {
        if let Some(whole) = &self.whole
            && let Some(text) = whole.get(r.clone())
        {
            return Some(text);
        }
        self.slice_revision(r)
    }
    #[cold]
    #[inline(never)]
    fn slice_revision(&self, r: Range<usize>) -> Option<&str> {
        if r.start > r.end || r.end > self.len() {
            return None;
        }
        let pieces = &self.raw.pieces;
        let i = pieces.partition_point(|p| p.end <= r.start);
        let base = if i == 0 { 0 } else { pieces[i - 1].end };
        let Some(p) = pieces.get(i) else {
            return self.suffix().get(r.start - base..r.end - base);
        };
        if r.end <= p.end {
            return p
                .text
                .get(p.offset + (r.start - base)..p.offset + (r.end - base));
        }
        self.deref().get(r)
    }
    pub fn splice(&self, tree: &crate::Tree, r: Range<usize>, replacement: &str) -> Option<Self> {
        if !self.suffix().is_empty() || r.start > r.end || r.end > self.len() {
            return None;
        }
        let span = tree
            .function_at(u32::try_from(r.start).ok()?)
            .map(|(f, _)| f.span());
        let scope = span
            .map(|s| s.start as usize..s.end as usize)
            .filter(|s| s.start <= r.start && r.end <= s.end)
            .unwrap_or(0..self.len());
        let text = [
            self.slice(scope.start..r.start)?,
            replacement,
            self.slice(r.end..scope.end)?,
        ]
        .concat();
        let mut pieces = Vec::new();
        let mut base = 0;
        let end = scope.start + text.len();
        for p in &self.raw.pieces {
            if base < scope.start {
                pieces.push(Piece {
                    end: p.end.min(scope.start),
                    ..p.clone()
                })
            }
            base = p.end;
        }
        pieces.push(Piece {
            text: Arc::new(text),
            offset: 0,
            end,
        });
        base = 0;
        for p in &self.raw.pieces {
            if p.end > scope.end {
                pieces.push(Piece {
                    text: p.text.clone(),
                    offset: p.offset + scope.end.saturating_sub(base),
                    end: end + (p.end - scope.end),
                })
            }
            base = p.end;
        }
        Some(Self {
            whole: None,
            raw: Arc::new(Revision {
                original: None,
                pieces,
                copied: end - scope.start,
                parent: Some((Arc::downgrade(&self.raw), r)),
                flat: OnceLock::new(),
            }),
            generated: None,
        })
    }
}
impl From<String> for SourceText {
    fn from(s: String) -> Self {
        let text = Arc::new(s);
        let piece = Piece {
            end: text.len(),
            text: text.clone(),
            offset: 0,
        };
        Self {
            whole: Some(text),
            raw: Arc::new(Revision {
                original: None,
                pieces: vec![piece],
                copied: 0,
                flat: OnceLock::new(),
                parent: None,
            }),
            generated: None,
        }
    }
}
impl From<&str> for SourceText {
    fn from(s: &str) -> Self {
        s.to_owned().into()
    }
}
impl Default for SourceText {
    fn default() -> Self {
        String::new().into()
    }
}
impl Deref for SourceText {
    type Target = String;
    fn deref(&self) -> &String {
        let raw = if self.raw.pieces.len() == 1 {
            &*self.raw.pieces[0].text
        } else {
            self.raw.flat.get_or_init(|| {
                let mut out = String::with_capacity(self.len());
                for p in &self.raw.pieces {
                    out.push_str(&p.text[p.offset..p.offset + (p.end - out.len())]);
                }
                out
            })
        };
        match &self.generated {
            None => raw,
            Some(g) => g.flat.get_or_init(|| format!("{raw}{}", g.text)),
        }
    }
}
impl PartialEq for SourceText {
    fn eq(&self, b: &Self) -> bool {
        self.same(b) || self.deref() == b.deref()
    }
}
impl Eq for SourceText {}
impl std::fmt::Debug for SourceText {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.deref().fmt(f)
    }
}
impl serde::Serialize for SourceText {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self)
    }
}
impl PartialEq<&str> for SourceText {
    fn eq(&self, b: &&str) -> bool {
        self.deref() == *b
    }
}
impl SourceText {
    pub fn edit_string<R>(&mut self, edit: impl FnOnce(&mut String) -> R) -> R {
        let mut text = self.to_string();
        let result = edit(&mut text);
        *self = text.into();
        result
    }
}
impl std::ops::Index<Range<usize>> for SourceText {
    type Output = str;
    fn index(&self, r: Range<usize>) -> &str {
        self.slice(r).expect("source range")
    }
}
impl SourceText {
    pub fn visit(&self, r: Range<usize>, mut f: impl FnMut(&str)) {
        assert!(r.start <= r.end && r.end <= self.len());
        let mut start = r.start;
        let pieces = &self.raw.pieces;
        let i = pieces.partition_point(|p| p.end <= start);
        for p in &pieces[i..] {
            if start >= r.end {
                return;
            }
            let stop = p.end.min(r.end);
            f(&self[start..stop]);
            start = stop;
        }
        if start < r.end {
            f(&self[start..r.end]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_module, reparse_revision};

    #[test]
    fn distant_edits_share_text_and_only_certify_the_direct_parent() {
        let mut text =
            "fn a() -> u32 { // β\n 1u32 } fn b() -> u32 { 2u32 } fn c() -> u32 { 3u32 }"
                .to_owned();
        let mut parsed = parse_module(&text);
        let original = SourceText::from(text.clone());
        let mut source = original.clone();
        let invalid = text.find('β').unwrap() + 1;
        assert!(source.splice(&parsed.tree, invalid..invalid, "").is_none());
        assert!(source.splice(&parsed.tree, 0..text.len() + 1, "").is_none());
        for (i, (from, to)) in [
            ("1u32", "111u32"),
            ("3u32", "a()"),
            ("2u32", "11u32"),
            ("111u32", "b()"),
            ("11u32", "4u32"),
        ]
        .into_iter()
        .enumerate()
        {
            let start = text.find(from).unwrap();
            let r = start..start + from.len();
            let next = source.splice(&parsed.tree, r.clone(), to).unwrap();
            assert_eq!(next.change_since(&source), Some(r.clone()));
            if i > 0 {
                assert!(next.change_since(&original).is_none())
            }
            text.replace_range(r, to);
            let prior = parsed.tree.clone();
            parsed = reparse_revision(&source, &parsed, &next)
                .unwrap_or_else(|| panic!("{i} {text} {:?}", parsed.diags));
            assert!(
                !prior.region_work().1,
                "flattened old syntax during edit {i}"
            );
            assert!(
                parsed
                    .tree
                    .all()
                    .map(|n| (n.kind(), n.span(), n.end_index()))
                    .eq(parse_module(&text).tree.all().map(|n| (
                        n.kind(),
                        n.span(),
                        n.end_index()
                    )))
            );
            let mut contents = String::new();
            next.visit(0..next.len(), |s| contents.push_str(s));
            assert_eq!(contents, text);
            assert!(!next.flattened());
            assert!(next.raw.pieces.len() <= 5);
            source = next;
        }
        assert_eq!(source.as_str(), text);
        assert!(original.contains("1u32"));
    }

    #[test]
    fn generated_suffixes_and_cross_boundary_changes_require_revalidation() {
        let mut original = SourceText::from("fn a() { } fn b() { }");
        let parsed = parse_module(&original);
        let mut next = original.splice(&parsed.tree, 9..14, "} fn c").unwrap();
        assert!(reparse_revision(&original, &parsed, &next).is_none());
        original.append_generated(" // one");
        next.append_generated(" // two");
        assert!(next.change_since(&original).is_none());
        assert!(next.ends_with(" // two"));
    }
}
