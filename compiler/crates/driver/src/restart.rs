//! Checked source revisions for closed libraries. A runtime caller observes
//! the declared signature of a monomorphic function. Following the outgoing
//! references of reachable declarations is sufficient when only a body
//! changed. Keep types, implementations, module declarations, annotated
//! functions and generic functions in the active environment. Conservatively
//! demand every homonym across modules, including shadowed bindings.
use proverb_syntax::{Kind, Parsed, SourceText, parse_module, reparse_module};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn supported(parsed: &Parsed, text: &str) -> bool {
    parsed.diags.is_empty()
        && parsed.tree.all().all(|node| match node.kind() {
            Kind::Attr => node
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == "test"),
            Kind::FnItem => node.declarations().next().is_none(),
            Kind::ImplItem => {
                node.child(Kind::For).is_none()
                    && node
                        .declarations()
                        .all(|child| child.kind() == Kind::FnItem)
            }
            Kind::Bounds => node.child(Kind::Hash).is_none(),
            Kind::DeriveArgs
            | Kind::Logic
            | Kind::Trusted
            | Kind::Export
            | Kind::Extern
            | Kind::Static
            | Kind::Use
            | Kind::CfgExpr
            | Kind::BangExpr
            | Kind::FormatLit => false,
            _ => true,
        })
}

type Inputs = BTreeMap<PathBuf, (SourceText, Parsed)>;

#[derive(Serialize, Deserialize)]
struct Module {
    path: PathBuf,
    first: usize,
    end: usize,
    source: usize,
    len: usize,
}

#[derive(Serialize, Deserialize)]
struct Directory {
    modules: Vec<Module>,
    roots: Vec<usize>,
    names: usize,
    edges: usize,
    count: usize,
}

// Both ordered tables use fixed-width rows. The interface and body
// intervals refer to the same immutable source revision. A declaration
// slot is private to that revision and never becomes a compiler identity.
const ITEM: usize = 16;
const NAME: usize = 12;

// A binary search across the entire sorted table would touch unrelated
// pages even for absent names. Partition by the high end of the hash
// product so that equal hashes always stay in the same search interval.
fn buckets(names: usize) -> usize {
    names.div_ceil(128)
}
fn bucket(hash: u64, names: usize) -> usize {
    ((hash as u128 * buckets(names) as u128) >> 64) as usize
}

// The new body and the publication pass use exactly the same conservative
// candidate rule. The declaration's own binding is not a reference.
fn references(node: proverb_syntax::Node<'_>, text: &str) -> BTreeSet<u64> {
    let own = node
        .child(Kind::Ident)
        .filter(|_| node.kind() == Kind::FnItem)
        .map(|n| n.span());
    node.subtree()
        .filter(|n| n.kind() == Kind::Ident && Some(n.span()) != own)
        .map(|token| name_key(token.text(text)))
        .collect()
}

fn name_key(name: &str) -> u64 {
    u64::from_le_bytes(
        blake3::hash(name.as_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

#[derive(Default)]
pub(crate) struct Builder(pub Vec<(PathBuf, (SourceText, Parsed))>);
impl Builder {
    pub fn record(self) -> Option<Vec<u8>> {
        let mut dir = Directory {
            modules: vec![],
            roots: vec![],
            names: 0,
            edges: 0,
            count: 0,
        };
        let mut names = Vec::new();
        let mut data = Vec::new();
        let mut sources = Vec::new();
        let mut paths = BTreeSet::new();
        for (path, (text, parsed)) in &self.0 {
            if !paths.insert(path) {
                return None;
            }
            if !supported(parsed, text) {
                return None;
            }
            let first = dir.count;
            for item in parsed.tree.root().children() {
                let slot = dir.count;
                let s = item.span();
                let mut body = s.end;
                match item.kind() {
                    Kind::FnItem
                        if item.child(Kind::Attr).is_none()
                            && item.child(Kind::Generics).is_none() =>
                    {
                        body = item.child(Kind::Block)?.span().start;
                        names.push((
                            name_key(item.child(Kind::Ident)?.text(text)),
                            u32::try_from(slot).ok()?,
                        ));
                    }
                    Kind::ModItem if item.child(Kind::ItemList).is_none() => dir.roots.push(slot),
                    Kind::ImplItem | Kind::EnumItem | Kind::StructItem | Kind::FnItem => {
                        dir.roots.push(slot)
                    }
                    _ => return None,
                }
                for value in [s.start, body, s.end] {
                    data.extend(value.to_le_bytes())
                }
                data.extend(0u32.to_le_bytes());
                dir.count += 1;
            }
            dir.modules.push(Module {
                path: path.clone(),
                first,
                end: dir.count,
                source: sources.len(),
                len: text.len(),
            });
            sources.extend_from_slice(text.as_bytes());
        }
        if names.is_empty() {
            return None;
        }
        names.sort_unstable();
        dir.names = names.len();
        // Persist target slots only within this immutable generation.
        // Empty adjacency lists need no payload or read on restart.
        let mut edges = Vec::new();
        let mut slot = 0;
        for (_, (text, parsed)) in self.0 {
            for item in parsed.tree.root().children() {
                let mut targets = BTreeSet::new();
                for hash in references(item, &text) {
                    let first = names.partition_point(|&(key, _)| key < hash);
                    for &(key, target) in &names[first..] {
                        if key != hash {
                            break;
                        }
                        targets.insert(target);
                    }
                }
                if !targets.is_empty() {
                    let offset = u32::try_from(edges.len() + 1).ok()?;
                    data[slot * ITEM + 12..(slot + 1) * ITEM]
                        .copy_from_slice(&offset.to_le_bytes());
                    edges.extend(u32::try_from(targets.len()).ok()?.to_le_bytes());
                    for target in targets {
                        edges.extend(target.to_le_bytes());
                    }
                }
                slot += 1;
            }
        }
        dir.edges = edges.len();
        data.extend(edges);
        let mut cursor = 0;
        for bin in 0..=buckets(dir.names) {
            while cursor < dir.names && bucket(names[cursor].0, dir.names) < bin {
                cursor += 1;
            }
            data.extend(u32::try_from(cursor).ok()?.to_le_bytes());
        }
        for (key, slot) in names {
            data.extend(key.to_le_bytes());
            data.extend(slot.to_le_bytes())
        }
        let mut out = Vec::new();
        let meta = serde_json::to_vec(&dir).ok()?;
        out.extend(u32::try_from(meta.len()).ok()?.to_le_bytes());
        out.extend(meta);
        out.extend(data);
        out.extend(sources);
        Some(out)
    }
}

pub(crate) struct Projection {
    pub files: Inputs,
    pub order: Vec<PathBuf>,
    pub restored: usize,
    pub omitted: usize,
    pub lookups: usize,
}
pub(crate) mod archive;
use crate::pipeline::SourceEdit;
use archive::Archive;
use std::sync::Arc;

struct Index {
    dir: Directory,
    archive: Arc<Archive>,
    items: usize,
    edges: usize,
    bins: usize,
    names: usize,
    sources: usize,
}
fn word(bytes: &[u8]) -> usize {
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}
impl Index {
    fn decode(archive: Arc<Archive>) -> Option<Self> {
        let len = word(&archive.array::<4>(0)?);
        let dir: Directory = serde_json::from_slice(&archive.read(4, len)?).ok()?;
        let items = 4 + len;
        let edges = items.checked_add(dir.count.checked_mul(ITEM)?)?;
        let bins = edges.checked_add(dir.edges)?;
        let names = bins.checked_add((buckets(dir.names) + 1) * 4)?;
        let sources = names.checked_add(dir.names.checked_mul(NAME)?)?;
        let last = dir.modules.last()?;
        if sources.checked_add(last.source)?.checked_add(last.len)? != archive.len {
            return None;
        }
        Some(Self {
            dir,
            archive,
            items,
            edges,
            bins,
            names,
            sources,
        })
    }
    fn row(&self, i: usize) -> Option<[usize; 4]> {
        if i >= self.dir.count {
            return None;
        }
        let r = self.archive.array::<ITEM>(self.items + i * ITEM)?;
        Some([
            word(&r[..4]),
            word(&r[4..8]),
            word(&r[8..12]),
            word(&r[12..]),
        ])
    }
    fn follow(&self, offset: usize, pending: &mut BTreeSet<usize>) -> Option<()> {
        if offset == 0 {
            return Some(());
        }
        let at = self.edges.checked_add(offset - 1)?;
        let len = word(&self.archive.array::<4>(at)?).checked_mul(4)?;
        let start = at.checked_add(4)?;
        if start.checked_add(len)? > self.bins {
            return None;
        }
        pending.extend(
            self.archive
                .read(start, len)?
                .as_chunks::<4>()
                .0
                .iter()
                .map(|slot| word(slot)),
        );
        Some(())
    }

    fn demand(&self, hash: u64, pending: &mut BTreeSet<usize>) -> Option<()> {
        let key = |i| {
            Some(u64::from_le_bytes(
                self.archive.array(self.names + i * NAME)?,
            ))
        };
        let bin = bucket(hash, self.dir.names);
        let pair = self.archive.array::<8>(self.bins + bin * 4)?;
        let (first, end) = (word(&pair[..4]), word(&pair[4..]));
        if first > end || end > self.dir.names {
            return None;
        }
        let mut at = lower_bound(first, end, |i| Some(key(i)? < hash))?;
        while at < end && key(at)? == hash {
            pending.insert(word(&self.archive.array::<4>(self.names + at * NAME + 8)?));
            at += 1;
        }
        Some(())
    }
    fn source(&self, module: &Module, start: usize, end: usize) -> Option<String> {
        if end > module.len {
            return None;
        }
        String::from_utf8(self.archive.read(
            self.sources + module.source + start,
            end.checked_sub(start)?,
        )?)
        .ok()
    }
}

fn lower_bound(
    mut start: usize,
    mut end: usize,
    mut pred: impl FnMut(usize) -> Option<bool>,
) -> Option<usize> {
    while start < end {
        let mid = start + (end - start) / 2;
        if pred(mid)? {
            start = mid + 1
        } else {
            end = mid
        }
    }
    Some(start)
}

pub(crate) fn restore(
    record: Arc<Archive>,
    pinned: Option<&SourceEdit>,
    mut read: impl FnMut(&Path) -> Option<SourceText>,
) -> Option<Projection> {
    let index = Index::decode(record)?;
    let dir = &index.dir;
    let mut files = Inputs::new();
    let mut edit = None;
    for module in &dir.modules {
        let mut text = SourceText::default();
        let at = index.sources + module.source;
        let first = if let Some(e) = pinned {
            (e.path == module.path).then_some(e.start)
        } else {
            text = read(&module.path)?;
            let n = module.len.min(text.len());
            let common = index.archive.common_prefix(at, &text.as_bytes()[..n])?;
            (common != module.len || text.len() != module.len).then_some(common)
        };
        if let Some(first) = first {
            if edit.is_some() {
                return None;
            }
            let changed = lower_bound(module.first, module.end, |i| {
                Some(index.row(i)?[0] <= first)
            })?
            .checked_sub(1)?;
            if changed < module.first {
                return None;
            }
            let [start, header, stop, _] = index.row(changed)?;
            if first >= stop || (header < stop && first <= header) {
                return None;
            }
            let old = index.source(module, start, stop)?;
            let after = if let Some(e) = pinned {
                if e.start > e.end || e.end >= stop {
                    return None;
                }
                let range = e.start.checked_sub(start)?..e.end.checked_sub(start)?;
                old.get(range.clone())?;
                let mut after = old.clone();
                after.replace_range(range, &e.text);
                after
            } else {
                let suffix = module.len.checked_sub(stop)?;
                let end = text.len().checked_sub(suffix)?;
                if index
                    .archive
                    .common_prefix(at + stop, &text.as_bytes()[end..])?
                    != suffix
                {
                    return None;
                }
                text.get(start..end)?.to_owned()
            };
            let delta = isize::try_from(after.len()).ok()? - isize::try_from(old.len()).ok()?;
            u32::try_from(module.len.checked_add_signed(delta)?).ok()?;
            let new = reparse_module(&old, &parse_module(&old), &after)?;
            if !supported(&new, &after) {
                return None;
            }
            edit = Some((changed, delta, (new, after)));
        }
        files.insert(module.path.clone(), (text, parse_module("")));
    }
    let (changed, delta, edited) = edit?;
    let mut pending: BTreeSet<_> = dir.roots.iter().copied().collect();
    pending.insert(changed);
    let mut active = BTreeMap::new();
    let mut lookups = 0;
    let mut edited = Some(edited);
    while let Some(slot) = pending.pop_first() {
        if active.contains_key(&slot) {
            continue;
        }
        let module = dir
            .modules
            .get(dir.modules.partition_point(|m| m.end <= slot))?;
        let [a, _, b, edges] = index.row(slot)?;
        let shift = if module.first <= changed && changed < module.end {
            delta
        } else {
            0
        };
        let start = if slot > changed {
            a.checked_add_signed(shift)?
        } else {
            a
        };
        let (item, source) = if slot == changed {
            edited.take()?
        } else {
            let source = index.source(module, a, b)?;
            (parse_module(&source), source)
        };
        if !item.diags.is_empty() || item.tree.root().children().count() != 1 {
            return None;
        }
        if slot == changed {
            for hash in references(item.tree.root().children().next()?, &source) {
                lookups += 1;
                index.demand(hash, &mut pending)?;
            }
        } else {
            index.follow(edges, &mut pending)?;
        }
        active.insert(slot, (&module.path, start as u32, item, source));
    }
    let restored = active.len();
    let omitted = dir.count.checked_sub(restored)?;
    if omitted == 0 && pinned.is_none() {
        return None;
    }
    let mut segments = BTreeMap::<_, (String, Vec<_>)>::new();
    for (path, offset, item, source) in active.into_values() {
        let offset = if pinned.is_some() {
            let (text, offsets) = segments.entry(path).or_default();
            if !text.is_empty() {
                text.push('\n');
            }
            let start = u32::try_from(text.len()).ok()?;
            offsets.push((start, offset));
            text.push_str(&source);
            u32::try_from(text.len()).ok()?;
            start
        } else {
            offset
        };
        let parsed = &mut files.get_mut(path)?.1;
        parsed.tree.append_items(&item.tree, offset);
        parsed
            .comments
            .extend(item.comments.into_iter().map(|mut s| {
                s.start += offset;
                s.end += offset;
                s
            }));
    }
    if let Some(edit) = pinned {
        for module in &dir.modules {
            let changed = module.path == edit.path;
            let archive = index.archive.clone();
            let at = index.sources + module.source;
            let old_len = module.len;
            let replacement = changed.then(|| (edit.start..edit.end, edit.text.clone()));
            let (text, offsets) = segments.remove(&module.path).unwrap_or_default();
            files.get_mut(&module.path)?.0 = SourceText::projected(text, offsets, move || {
                let mut text = String::from_utf8(archive.read(at, old_len)?).ok()?;
                if let Some((range, value)) = &replacement {
                    text.replace_range(range.clone(), value)
                }
                Some(text)
            });
        }
    }
    Some(Projection {
        order: dir.modules.iter().map(|m| m.path.clone()).collect(),
        files,
        omitted,
        restored,
        lookups,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    fn index(parsed: &Parsed, text: &str) -> Option<Vec<u8>> {
        Builder(Vec::from([(
            PathBuf::from("lib"),
            (text.into(), parsed.clone()),
        )]))
        .record()
    }
    fn restore(record: &[u8], text: &str) -> Option<Projection> {
        let key = [1; 32];
        let mut parts = archive::pack(key, record);
        let head = parts.pop()?.1;
        let input = Archive::open(key, &head, None, move |id| {
            parts.iter().find(|(k, _)| *k == id).map(|(_, v)| v.clone())
        })?;
        super::restore(input, None, |_| Some(text.into()))
    }

    #[test]
    fn activates_transitive_calls_and_preserves_source_positions() {
        let base = "fn first() { second() } fn detached() {} fn second() {} fn edit() {} #[test] fn test_it() { edit() }";
        let record = index(&parse_module(base), base).unwrap();
        let text = base.replace("edit() {}", "edit() { // λ\n first() }");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 1);
        assert_eq!(slice.lookups, 1);
        let items = slice
            .files
            .values()
            .next()
            .unwrap()
            .1
            .tree
            .root()
            .children()
            .map(|n| n.text(text.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(
            items,
            [
                "fn first() { second() }",
                "fn second() {}",
                "fn edit() { // λ\n first() }",
                "#[test] fn test_it() { edit() }"
            ]
        );
        for end in 0..record.len() {
            assert!(restore(&record[..end], &text).is_none());
        }
    }

    #[test]
    fn bucket_boundaries_preserve_all_homonyms() {
        let text: String = (0..521).map(|i| format!("fn f{i}() {{}}\n")).collect();
        let mut builder = Builder::default();
        for path in ["left", "right"] {
            builder
                .0
                .push((path.into(), (text.as_str().into(), parse_module(&text))));
        }
        let key = [3; 32];
        let mut parts = archive::pack(key, &builder.record().unwrap());
        let head = parts.pop().unwrap().1;
        let archive = Archive::open(key, &head, None, move |id| {
            parts.iter().find(|(k, _)| *k == id).map(|(_, v)| v.clone())
        })
        .unwrap();
        let index = Index::decode(archive).unwrap();
        for i in 0..521 {
            let mut pending = BTreeSet::new();
            index
                .demand(name_key(&format!("f{i}")), &mut pending)
                .unwrap();
            assert_eq!(pending, BTreeSet::from([i, i + 521]));
        }
    }

    #[test]
    fn refuses_non_body_changes_and_global_effects() {
        let base = "fn a() {} fn b() {} fn c() {}";
        let record = index(&parse_module(base), base).unwrap();
        for next in [
            "fn a(x:u32) {} fn b() {} fn c() {}",
            "fn a() { } fn b() { } fn c() {}",
            "fn a() {} fn d() {} fn b() {} fn c() {}",
            "fn a() { fn local() {} } fn b() {} fn c() {}",
            "fn a() { /* } fn b() {} fn c() {}",
        ] {
            assert!(restore(&record, next).is_none(), "{next}");
        }
        for prefix in [
            "logic fn zero() -> Nat { 0 }",
            "#[cfg(test)]",
            "#[derive(Copy)] struct S {}",
            "impl T for S {}",
        ] {
            let source = format!("{prefix} {base}");
            assert!(index(&parse_module(&source), &source).is_none(), "{prefix}");
        }
    }
}
