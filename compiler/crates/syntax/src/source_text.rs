//! Immutable source revisions. A piece owns its backing allocation, never
//! the preceding revision. Edits replace the enclosing function so tokens
//! and local spans remain borrowable even after many edits.
use crate::diag::{Growth, Invented, SourceMap, Span};
use std::{
    borrow::Cow,
    ops::{Deref, Range},
    sync::{Arc, OnceLock, Weak},
};

#[derive(Clone)]
struct Piece {
    text: Arc<String>,
    offset: usize,
    end: usize,
}

/// The file that a text was made from.
struct Original {
    map: Arc<SourceMap>,
    /// What the map does not know of yet, and the map that does.
    growth: Growth,
    grown: OnceLock<SourceMap>,
    written: Written,
}

impl Original {
    fn new(map: SourceMap, written: Written) -> Self {
        Self {
            map: Arc::new(map),
            growth: Growth::default(),
            grown: OnceLock::new(),
            written,
        }
    }

    fn map(&self) -> &SourceMap {
        if self.growth.is_empty() {
            return &self.map;
        }
        self.grown.get_or_init(|| self.growth.applied(&self.map))
    }
}

#[derive(Clone)]
enum Written {
    Text(SourceText),
    Stored(Arc<Stored>),
}

/// A source that only a diagnostic or a later edit reads.
struct Stored {
    load: Box<dyn Fn() -> Option<String> + Send + Sync>,
    text: OnceLock<Option<String>>,
}

impl Written {
    fn text(&self) -> Option<&str> {
        match self {
            Self::Text(text) => Some(text),
            Self::Stored(stored) => stored.text.get_or_init(|| (stored.load)()).as_deref(),
        }
    }
}

struct Revision {
    original: Option<Arc<Original>>,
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
    /// A view of independently parsed items, from where each starts in the
    /// view and in the file. Positions in the compiler refer to the compact
    /// view. Diagnostics and subsequent physical edits translate through the
    /// same immutable source revision.
    pub fn projected(
        text: String,
        offsets: &[(u32, u32)],
        load: impl Fn() -> Option<String> + Send + Sync + 'static,
    ) -> Self {
        let map = SourceMap::of_pieces(offsets, text.len() as u32);
        let written = Written::Stored(Arc::new(Stored {
            load: Box::new(load),
            text: OnceLock::new(),
        }));
        Self::from(text).made_from(Original::new(map, written))
    }

    /// This text rewritten to `text`, where `map` leads back to it.
    pub fn rewritten(&self, text: String, map: SourceMap) -> Self {
        let original = match &self.raw.original {
            Some(o) => Original::new(map.after(o.map()), o.written.clone()),
            None => Original::new(map, Written::Text(self.clone())),
        };
        Self::from(text).made_from(original)
    }

    fn made_from(mut self, original: Original) -> Self {
        let raw = Arc::get_mut(&mut self.raw).expect("a new text is not shared");
        raw.original = Some(Arc::new(original));
        self
    }

    /// For a rewritten text, how it leads back to the file.
    pub fn map(&self) -> Option<&SourceMap> {
        self.raw.original.as_ref().map(|o| o.map())
    }

    pub fn physical(&self) -> Option<&str> {
        match &self.raw.original {
            Some(o) => o.written.text(),
            None => Some(self),
        }
    }
    pub fn physical_loaded(&self) -> bool {
        self.raw.original.as_ref().is_some_and(
            |o| matches!(&o.written, Written::Stored(s) if s.text.get().is_some_and(Option::is_some)),
        )
    }
    pub fn diagnostic_source<'a>(
        &'a self,
        path: &'a str,
        expansion: Option<&'a crate::Expansion>,
    ) -> crate::Source<'a> {
        match &self.raw.original {
            Some(o) => match self.physical() {
                Some(text) => crate::Source::rewritten(path, text, expansion, o.map()),
                None => crate::Source::expanded(
                    "<saved source unavailable, selected declarations>",
                    self,
                    expansion,
                ),
            },
            None => crate::Source::expanded(path, self, expansion),
        }
    }

    /// The source that a name the compiler made up in this file stands for.
    pub fn invented(&self, name: &str) -> Option<String> {
        let mut names = self.map()?.names().iter();
        let spelled = |n: &&Invented| self[n.at.start as usize..n.at.end as usize] == *name;
        Some(names.find(spelled)?.quoted(self.physical()?))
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
        match self.within_piece(r.clone())? {
            Ok(text) => Some(text),
            Err(_) => self.deref().get(r),
        }
    }
    /// A range that can reach over several edits, as what stands between
    /// two functions does. It is copied if so, and never the whole text.
    pub fn part(&self, r: Range<usize>) -> Option<Cow<'_, str>> {
        Some(match self.within_piece(r)? {
            Ok(text) => Cow::Borrowed(text),
            Err(r) => {
                let mut text = String::with_capacity(r.len());
                self.visit(r, |part| text.push_str(part));
                Cow::Owned(text)
            }
        })
    }
    /// The text of a range that one piece holds, or else the range. None if
    /// it is no range of the text.
    fn within_piece(&self, r: Range<usize>) -> Option<Result<&str, Range<usize>>> {
        if r.start > r.end || r.end > self.len() {
            return None;
        }
        let pieces = &self.raw.pieces;
        let i = pieces.partition_point(|p| p.end <= r.start);
        let base = if i == 0 { 0 } else { pieces[i - 1].end };
        let Some(p) = pieces.get(i) else {
            return self.suffix().get(r.start - base..r.end - base).map(Ok);
        };
        if r.end > p.end {
            return Some(Err(r));
        }
        let inside = p.offset + (r.start - base)..p.offset + (r.end - base);
        p.text.get(inside).map(Ok)
    }
    /// The file of this text as it reads now. Its difference from this text
    /// is kept when it is inside one function, so that later stages look at
    /// that function only, as for an edit that arrives as a range.
    pub fn reread(&self, tree: &crate::Tree, now: String) -> Self {
        let (old, new) = (self.len(), now.len());
        let mut first = 0;
        for piece in self.pieces() {
            let n = common_start(piece, &now.as_bytes()[first..]);
            first += n;
            if n < piece.len() {
                break;
            }
        }
        if first == old && old == new {
            return self.clone();
        }
        // The two ends may not claim the same bytes, as in `aa` to `aaa`.
        let mut last = 0;
        let limit = old.min(new) - first;
        for piece in self.pieces().rev() {
            let n = common_end(piece, &now.as_bytes()[..new - last]);
            last += n;
            if n < piece.len() || last >= limit {
                break;
            }
        }
        last = last.min(limit);
        // Both texts agree outside the edit, so they share its boundaries.
        while !now.is_char_boundary(first) {
            first -= 1;
        }
        while !now.is_char_boundary(new - last) {
            last -= 1;
        }
        let edit = first..old - last;
        if self.function(tree, &edit).is_some()
            && let Some(text) = self.splice(tree, edit, &now[first..new - last])
        {
            return text;
        }
        now.into()
    }
    /// The physical source in order.
    fn pieces(&self) -> impl DoubleEndedIterator<Item = &[u8]> {
        let starts = std::iter::once(0).chain(self.raw.pieces.iter().map(|p| p.end));
        let starts: Vec<_> = starts.collect();
        (0..self.raw.pieces.len()).map(move |i| {
            let p = &self.raw.pieces[i];
            &p.text.as_bytes()[p.offset..p.offset + (p.end - starts[i])]
        })
    }
    /// The extent of the function that has the whole edit inside it.
    fn function(&self, tree: &crate::Tree, edit: &Range<usize>) -> Option<Range<usize>> {
        let (function, _) = tree.function_at(u32::try_from(edit.start).ok()?)?;
        let span = function.span();
        let span = span.start as usize..span.end as usize;
        (span.start <= edit.start && edit.end <= span.end).then_some(span)
    }
    /// The same edit in a rewritten text and in `written`, the new revision
    /// of its file. The edit is inside source that the rewriting copied.
    pub fn splice_rewritten(
        &self,
        tree: &crate::Tree,
        r: Range<usize>,
        replacement: &str,
        written: &Self,
    ) -> Option<Self> {
        let original = self.raw.original.as_ref()?;
        if written.raw.original.is_some() {
            return None;
        }
        let [start, end, new] = [r.start, r.end, replacement.len()].map(|n| u32::try_from(n).ok());
        let mut growth = original.growth.clone();
        growth.add(&original.map, Span::new(start?, end?), new?)?;
        let text = self.splice(tree, r, replacement)?;
        Some(text.made_from(Original {
            map: original.map.clone(),
            growth,
            grown: OnceLock::new(),
            written: Written::Text(written.clone()),
        }))
    }
    pub fn splice(&self, tree: &crate::Tree, r: Range<usize>, replacement: &str) -> Option<Self> {
        if !self.suffix().is_empty() || r.start > r.end || r.end > self.len() {
            return None;
        }
        let scope = self.function(tree, &r).unwrap_or(0..self.len());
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

/// How many leading bytes agree. Whole blocks compare at memory speed.
fn common_start(a: &[u8], b: &[u8]) -> usize {
    let equal = |(a, b): &(&[u8], &[u8])| a == b;
    let blocks = a.chunks(4096).zip(b.chunks(4096));
    let start = 4096 * blocks.take_while(equal).count();
    let start = start.min(a.len()).min(b.len());
    let rest = a[start..].iter().zip(&b[start..]);
    start + rest.take_while(|(a, b)| a == b).count()
}

/// How many trailing bytes agree.
fn common_end(a: &[u8], b: &[u8]) -> usize {
    let equal = |(a, b): &(&[u8], &[u8])| a == b;
    let blocks = a.rchunks(4096).zip(b.rchunks(4096));
    let end = 4096 * blocks.take_while(equal).count();
    let end = end.min(a.len()).min(b.len());
    let rest = a[..a.len() - end]
        .iter()
        .rev()
        .zip(b[..b.len() - end].iter().rev());
    end + rest.take_while(|(a, b)| a == b).count()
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
    /// Add generated items after the text. What was there keeps its place.
    pub fn extend<R>(&mut self, extend: impl FnOnce(&mut String) -> R) -> R {
        let mut text = self.to_string();
        let result = extend(&mut text);
        debug_assert!(text.starts_with(self.as_str()));
        let original = self.raw.original.clone();
        *self = text.into();
        Arc::get_mut(&mut self.raw)
            .expect("a new text is not shared")
            .original = original;
        result
    }
}
impl std::ops::Index<Range<usize>> for SourceText {
    type Output = str;
    #[inline]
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
    fn a_reread_file_keeps_an_edit_inside_one_function() {
        let filler = |n: usize| {
            (0..n)
                .map(|i| format!("fn x{i}() {{}}\n"))
                .collect::<String>()
        };
        let (before, after) = (filler(700), filler(900));
        let whole = |body: &str| format!("{before}fn a() {{ {body} }}\n{after}");
        let mut text = whole("aa");
        let mut parsed = parse_module(&text);
        let mut source = SourceText::from(text.clone());
        assert!(source.reread(&parsed.tree, text.clone()).same(&source));
        // Repeated letters, characters that share a byte, both ends of the
        // body, and nothing left of it.
        for body in [
            "aaa", "aa", "\"β\"", "\"γ\"", "\"xγ\"", "", "a", "aba", "aa",
        ] {
            let next = whole(body);
            let now = source.reread(&parsed.tree, next.clone());
            let edit = now.change_since(&source).expect(body);
            assert!(edit.len() <= 6, "{body} {edit:?}");
            assert_eq!(now.len(), next.len());
            assert!(!source.flattened() && !now.flattened());
            let after = parse_module(&next);
            if let Some(patch) = reparse_revision(&source, &parsed, &now) {
                assert_eq!(patch.encode_clean(), after.encode_clean(), "{body}");
                parsed = patch;
            } else {
                parsed = after;
            }
            let mut contents = String::new();
            now.visit(0..now.len(), |s| contents.push_str(s));
            assert_eq!(contents, next);
            (source, text) = (now, next);
        }
        // Items that change around the functions need a whole parse.
        for next in [
            text.replace("fn a", "fn b"),
            format!("{text}fn last() {{}}"),
            format!("fn first() {{}}{text}"),
            text.replace("x3()", "y3()").replace("aa", "bb"),
            String::new(),
        ] {
            let now = source.reread(&parsed.tree, next.clone());
            assert_eq!(now.as_str(), next);
            assert!(reparse_revision(&source, &parsed, &now).is_none(), "{next}");
        }
    }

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
            let all = 0..next.len();
            assert!(matches!(next.part(all.clone()), Some(Cow::Owned(s)) if s == text));
            let brace = next.len() - 1..next.len();
            assert!(matches!(next.part(brace), Some(Cow::Borrowed("}"))));
            assert_eq!(next.part(1..next.len() + 1), None);
            let mut contents = String::new();
            next.visit(all, |s| contents.push_str(s));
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
