//! Checked source revisions for closed libraries. A runtime caller observes
//! the declared signature of a monomorphic function. Following the outgoing
//! references of reachable declarations is sufficient when only a body
//! changed. Keep types, implementations, annotated functions and generic
//! functions in the active environment. Follow resolved edges for unchanged
//! uses and conservatively demand homonyms for new or indirect references.
use proverb_syntax::{Kind, Node, Parsed, SourceText, parse_direct_captures, reparse_module};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

// A direct std import always selects from the same checked prefix. Keep
// the binding in every projection, even if it is unused in that slice.
fn direct_std_import(item: Node<'_>, text: &str) -> bool {
    item.children()
        .map(|n| n.kind())
        .eq([Kind::Use, Kind::UseTree, Kind::Semi])
        && item.child(Kind::UseTree).is_some_and(|path| {
            path.children()
                .next()
                .is_some_and(|n| n.kind() == Kind::Ident && n.text(text) == "std")
                && path.child(Kind::ColonColon).is_some()
                && path
                    .children()
                    .all(|n| matches!(n.kind(), Kind::Ident | Kind::ColonColon))
        })
}

fn supported(parsed: &Parsed, text: &str) -> bool {
    parsed.diags.is_empty()
        && parsed.tree.all().all(|node| match node.kind() {
            Kind::Attr => node
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == "test"),
            Kind::FnItem => node.declarations().next().is_none(),
            Kind::MacroItem => {
                node.child(Kind::Attr).is_none() && node.declarations().next().is_none()
            }
            Kind::UseItem => direct_std_import(node, text),
            // Calls of fixed templates have an ordinary resolved callee.
            Kind::BangExpr => node.child(Kind::PathExpr).is_some(),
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
            | Kind::CfgExpr
            | Kind::LeftOut
            | Kind::FormatLit
            // Expansion rewrites these before resolution, for the whole
            // package at once.
            | Kind::ClosureExpr
            | Kind::ClosureType => false,
            _ => true,
        })
}

/// Each file with its text and its tree.
pub(crate) type Files = BTreeMap<PathBuf, (SourceText, Parsed)>;

#[derive(Serialize, Deserialize)]
struct Module {
    parent: Option<usize>,
    path: PathBuf,
    first: usize,
    end: usize,
    source: usize,
    len: usize,
}

#[derive(Serialize, Deserialize)]
struct Directory {
    modules: usize,
    directory: usize,
    roots: Vec<usize>,
    names: usize,
    // Exact results from this generation's conservative name index.
    // A missing key still goes through the full index.
    inline_names: Vec<(u64, Option<u32>)>,
    source_bytes: usize,
    count: usize,
}

// Both ordered tables use fixed-width rows. The interface and body
// intervals refer to the same immutable source revision. A declaration
// slot is private to that revision and never becomes a compiler identity.
const ITEM: usize = 16;
// Sample one start per 4 KiB of item rows. The samples cover 524,288
// slots per 8 KiB page. Offsets restart at each module's first slot.
const STRIDE: usize = 256;
// Parallel fixed-width tables in loader, path-hash and parent-slot order.
// Large packages read the keys they search plus the selected path records.
const MODULE: usize = 32;
fn path_key(path: &Path) -> u64 {
    u64::from_le_bytes(
        blake3::hash(path.as_os_str().as_encoded_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

fn module_table(modules: &[Module]) -> Option<Vec<u8>> {
    let mut paths = Vec::new();
    let mut children = Vec::new();
    let mut data = Vec::new();
    let mut rows = Vec::new();
    for (id, module) in modules.iter().enumerate() {
        let id = u32::try_from(id).ok()?;
        paths.push((path_key(&module.path), id));
        children.push((
            match module.parent {
                Some(slot) => u32::try_from(slot).ok()?,
                None => u32::MAX,
            },
            id,
        ));
        let at = data.len();
        serde_json::to_writer(&mut data, module).ok()?;
        rows.push([module.end, at, data.len()]);
    }
    paths.sort_unstable();
    children.sort_unstable();
    let mut out = Vec::new();
    for ((row, (hash, id)), (parent, child)) in rows.into_iter().zip(paths).zip(children) {
        for n in row {
            out.extend(u32::try_from(n).ok()?.to_le_bytes());
        }
        out.extend(hash.to_le_bytes());
        for n in [id, parent, child] {
            out.extend(n.to_le_bytes());
        }
    }
    out.extend(data);
    Some(out)
}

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

// A declaration's own binding is not a reference.
fn references(node: proverb_syntax::Node<'_>) -> impl Iterator<Item = proverb_syntax::Node<'_>> {
    let own = node
        .child(Kind::Ident)
        .filter(|_| matches!(node.kind(), Kind::FnItem | Kind::MacroItem))
        .map(|n| n.span());
    node.subtree()
        .filter(move |n| n.kind() == Kind::Ident && Some(n.span()) != own)
}

fn name_key(name: &str) -> u64 {
    u64::from_le_bytes(
        blake3::hash(name.as_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

// Translate checked resolution answers back into this snapshot's declaration
// slots. Generated wrappers and type-directed members without a direct binding
// still use the conservative candidate table. Never persist FileId or ItemId.
fn answers(
    resolved: Option<&proverb_resolve::Resolved>,
    file: usize,
    modules: &[Module],
    bindings: &BTreeMap<(usize, u32), u32>,
) -> BTreeMap<u32, u32> {
    let mut results = BTreeMap::new();
    let Some(r) = resolved else {
        return results;
    };
    let world = &r.world;
    let base = world.files.len() - modules.len();
    let input = &world.files[base + file];
    for usage in &r.files[base + file].uses {
        let target = match usage.def {
            proverb_resolve::Def::Item(id) => {
                let item = world.item(id);
                (item.file.0 as usize)
                    .checked_sub(base)
                    .and_then(|f| bindings.get(&(f, item.name_span.start)).copied())
            }
            proverb_resolve::Def::Module(id) => world
                .module(id)
                .files
                .first()
                .and_then(|f| (f.0 as usize).checked_sub(base))
                .and_then(|f| modules.get(f)?.parent)
                .and_then(|n| u32::try_from(n).ok()),
            _ => None,
        };
        if let Some(target) = target {
            let token = input.parsed.tree.node(usage.at);
            results.insert(token.span().start, target);
        }
    }
    results
}

pub(crate) struct Plan {
    pub key: [u8; 32],
    pub builder: Builder,
    pub parents: Vec<Option<(usize, proverb_syntax::Span)>>,
}
impl Plan {
    pub fn finish(
        self,
        resolved: &proverb_resolve::Resolved,
        tests: bool,
    ) -> Option<([u8; 32], [u8; 32], Vec<u8>)> {
        // Configuration selects different edges from the very same sources.
        // The public id pins ordered paths and bytes. The target-specific
        // archive checksum separately binds all resolution data to that id.
        let mut revision = blake3::Hasher::new();
        revision.update(b"proverb-source-revision-v1");
        if resolved.world.files.len() < self.builder.0.len() {
            return None;
        }
        for (path, (text, _)) in &self.builder.0 {
            for part in [path.as_os_str().as_encoded_bytes(), text.as_bytes()] {
                revision.update(&(part.len() as u64).to_le_bytes());
                revision.update(part);
            }
        }
        let bytes = self.builder.record(&self.parents, Some(resolved), tests)?;
        Some((self.key, *revision.finalize().as_bytes(), bytes))
    }
}

#[derive(Default)]
pub(crate) struct Builder(pub Vec<(PathBuf, (SourceText, Parsed))>);
impl Builder {
    pub fn record(
        self,
        parents: &[Option<(usize, proverb_syntax::Span)>],
        resolved: Option<&proverb_resolve::Resolved>,
        tests: bool,
    ) -> Option<Vec<u8>> {
        let mut modules = Vec::new();
        let mut declarations = BTreeMap::new();
        let mut bindings = BTreeMap::new();
        let mut dir = Directory {
            modules: self.0.len(),
            directory: 0,
            roots: vec![],
            names: 0,
            inline_names: Vec::new(),
            source_bytes: 0,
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
            let file = modules.len();
            let first = dir.count;
            for item in parsed.tree.root().children() {
                let slot = dir.count;
                let s = item.span();
                let mut body = s.end;
                match item.kind() {
                    Kind::FnItem | Kind::MacroItem
                        if item.child(Kind::Attr).is_none()
                            && (item.kind() == Kind::MacroItem
                                || item.child(Kind::Generics).is_none()) =>
                    {
                        bindings.insert(
                            (file, item.child(Kind::Ident)?.span().start),
                            u32::try_from(slot).ok()?,
                        );
                        // A template has no runtime interface independent
                        // of its body. Only a use can be edited in isolation.
                        if item.kind() == Kind::FnItem {
                            body = item.child(Kind::Block)?.span().start;
                        }
                        names.push((
                            name_key(item.child(Kind::Ident)?.text(text)),
                            u32::try_from(slot).ok()?,
                        ));
                    }
                    Kind::ModItem if item.child(Kind::ItemList).is_none() => {
                        let name = item.children().filter(|n| n.kind() == Kind::Ident).last()?;
                        declarations.insert((file, name.span().start), slot);
                        names.push((name_key(name.text(text)), u32::try_from(slot).ok()?));
                    }
                    Kind::UseItem
                    | Kind::ImplItem
                    | Kind::EnumItem
                    | Kind::StructItem
                    | Kind::FnItem => dir.roots.push(slot),
                    _ => return None,
                }
                for value in [s.start, body, s.end] {
                    data.extend(value.to_le_bytes())
                }
                data.extend(0u32.to_le_bytes());
                dir.count += 1;
            }
            let parent = match parents.get(file).copied().flatten() {
                Some((outer, span)) => Some(*declarations.get(&(outer, span.start))?),
                None => None,
            };
            modules.push(Module {
                parent,
                path: path.clone(),
                first,
                end: dir.count,
                source: sources.len(),
                len: text.len(),
            });
            sources.extend_from_slice(text.as_bytes());
        }
        if declarations.len() != modules.iter().filter(|m| m.parent.is_some()).count() {
            return None;
        }
        let table = module_table(&modules)?;
        dir.directory = table.len();
        if names.is_empty() {
            return None;
        }
        names.sort_unstable();
        dir.names = names.len();
        // Cache the first few reference queries from editable bodies.
        // Bound extra hashing, even if a name repeats. Both targets
        // sample ordinary declarations so their page offsets agree.
        const SAMPLE: usize = 64;
        let mut sample = Vec::new();
        // Persist target slots only within this immutable generation.
        // Empty adjacency lists need no payload or read on restart.
        let mut edges = Vec::new();
        let mut slot = 0;
        for (file, (_, (text, parsed))) in self.0.into_iter().enumerate() {
            let answers = answers(resolved, file, &modules, &bindings);
            for item in parsed.tree.root().children() {
                let mut targets = BTreeSet::new();
                let mut unresolved = BTreeSet::new();
                // The only supported attribute is #[test]. Its declaration
                // is removed by configuration in production, before lookup.
                let ordinary = item.child(Kind::Attr).is_none();
                if item.kind() != Kind::ModItem && (tests || ordinary) {
                    let editable = ordinary && matches!(item.kind(), Kind::ImplItem | Kind::FnItem);
                    for token in references(item) {
                        let binding = answers.get(&token.span().start);
                        if let Some(&target) = binding {
                            targets.insert(target);
                        }
                        let remember = editable && sample.len() < SAMPLE;
                        if binding.is_none() || remember {
                            let hash = name_key(token.text(&text));
                            if remember {
                                sample.push(hash);
                            }
                            if binding.is_none() {
                                unresolved.insert(hash);
                            }
                        }
                    }
                }
                for hash in unresolved {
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
        sample.sort_unstable();
        sample.dedup();
        for hash in sample {
            let first = names.partition_point(|&(key, _)| key < hash);
            let mut slots = names[first..].iter().take_while(|(key, _)| *key == hash);
            let target = slots.next().map(|&(_, slot)| slot);
            // Collisions and homonyms must still demand every candidate.
            if slots.next().is_none() {
                dir.inline_names.push((hash, target));
            }
        }
        // Configuration can change edge counts. Put edges after sources so this
        // cannot shift the shared name index or source pages.
        dir.source_bytes = sources.len();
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
        out.extend(table);
        let items = out.len();
        out.extend(data);
        out.extend(sources);
        out.extend(edges);
        // Keep the original page boundaries for all other lookups.
        // Slot zero never splits a module's search interval.
        for slot in (STRIDE..dir.count).step_by(STRIDE) {
            let at = items + slot * ITEM;
            out.extend_from_within(at..at + 4);
        }
        Some(out)
    }
}

pub(crate) struct Projection {
    pub files: Files,
    pub order: Vec<PathBuf>,
    pub restored: usize,
    pub omitted: usize,
    pub lookups: usize,
    pub name_probes: usize,
    pub available: usize,
    pub decoded: usize,
}
pub(crate) mod archive;
use crate::pipeline::SourceEdit;
use archive::Archive;
use std::sync::Arc;

struct Index {
    dir: Directory,
    archive: Arc<Archive>,
    decoded: std::cell::Cell<usize>,
    table: usize,
    samples: usize,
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
        let table = 4 + len;
        let items = table.checked_add(dir.directory)?;
        let blocks = dir.count.saturating_sub(1) / STRIDE;
        let samples = archive.len.checked_sub(blocks.checked_mul(4)?)?;
        let bins = items.checked_add(dir.count.checked_mul(ITEM)?)?;
        let names = bins.checked_add((buckets(dir.names) + 1) * 4)?;
        let sources = names.checked_add(dir.names.checked_mul(NAME)?)?;
        let edges = sources.checked_add(dir.source_bytes)?;
        if edges > samples || dir.modules.checked_mul(MODULE)? > dir.directory {
            return None;
        }
        Some(Self {
            dir,
            archive,
            decoded: std::cell::Cell::new(0),
            table,
            samples,
            items,
            edges,
            bins,
            names,
            sources,
        })
    }
    fn cell(&self, id: usize, col: usize) -> Option<usize> {
        if id >= self.dir.modules {
            return None;
        }
        Some(word(
            &self.archive.array::<4>(self.table + id * MODULE + col)?,
        ))
    }
    fn module(&self, id: usize) -> Option<Module> {
        self.decoded.set(self.decoded.get() + 1);
        let start = self.cell(id, 4)?;
        let end = self.cell(id, 8)?;
        let at = self.table + self.dir.modules * MODULE;
        if at.checked_add(end)? > self.items {
            return None;
        }
        let module: Module =
            serde_json::from_slice(&self.archive.read(at + start, end.checked_sub(start)?)?)
                .ok()?;
        (module.source.checked_add(module.len)? <= self.dir.source_bytes).then_some(module)
    }
    fn by_path(&self, path: &Path) -> Option<usize> {
        let hash = path_key(path);
        let key = |i| {
            Some(u64::from_le_bytes(
                self.archive.array(self.table + i * MODULE + 12)?,
            ))
        };
        let mut i = lower_bound(0, self.dir.modules, |i| Some(key(i)? < hash))?;
        while i < self.dir.modules && key(i)? == hash {
            let id = self.cell(i, 20)?;
            if self.module(id)?.path == path {
                return Some(id);
            }
            i += 1;
        }
        None
    }
    fn child(&self, slot: usize) -> Option<usize> {
        let i = lower_bound(0, self.dir.modules, |i| Some(self.cell(i, 24)? < slot))?;
        (self.cell(i, 24)? == slot).then_some(())?;
        self.cell(i, 28)
    }
    // Only compare samples strictly inside this module. The first
    // partial block may start in a different file. A probe into it must
    // still stay within the module, including on a miss before item zero.
    fn preceding_start(&self, module: &Module, offset: usize) -> Option<usize> {
        if module.first >= module.end || module.end > self.dir.count {
            return None;
        }
        let after = lower_bound(
            module.first / STRIDE + 1,
            module.end.div_ceil(STRIDE),
            |block| {
                let at = self.samples + (block - 1) * 4;
                Some(word(&self.archive.array::<4>(at)?) <= offset)
            },
        )?;
        let start = module.first.max((after - 1) * STRIDE);
        let end = module.end.min(after * STRIDE);
        let next = lower_bound(start, end, |i| Some(self.row(i)?[0] <= offset))?;
        (next > start).then(|| next - 1)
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
        if start.checked_add(len)? > self.samples {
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
        String::from_utf8(
            self.archive
                .read(
                    self.sources + module.source + start,
                    end.checked_sub(start)?,
                )?
                .into_owned(),
        )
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
    let mut files = Files::new();
    let mut edit = None;
    let mut selected = BTreeMap::new();
    let range = if let Some(e) = pinned {
        let id = index.by_path(&e.path)?;
        id..id + 1
    } else {
        0..dir.modules
    };
    for id in range {
        let module = index.module(id)?;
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
            let changed = index.preceding_start(&module, first)?;
            let [start, header, stop, _] = index.row(changed)?;
            if first >= stop || (header < stop && first <= header) {
                return None;
            }
            let old = index.source(&module, start, stop)?;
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
            let parsed = parse_direct_captures(&old);
            // Even callers that were omitted can gain errors when the
            // template changes. Recheck the full source in that case.
            if parsed.tree.root().child(Kind::MacroItem).is_some() {
                return None;
            }
            let new = reparse_module(&old, &parsed, &after)?;
            if !supported(&new, &after) {
                return None;
            }
            edit = Some((changed, delta, (new, after)));
        }
        files.insert(module.path.clone(), (text, parse_direct_captures("")));
        selected.insert(id, module);
    }
    let (changed, delta, edited) = edit?;
    let mut pending: BTreeSet<_> = dir.roots.iter().copied().collect();
    pending.insert(changed);
    if pinned.is_none() {
        // A disk request must revalidate the complete current topology.
        pending.extend(selected.values().filter_map(|m| m.parent));
    } else if let std::collections::btree_map::Entry::Vacant(e) = selected.entry(0) {
        e.insert(index.module(0)?);
    }
    let mut active = BTreeMap::new();
    let mut lookups = 0;
    let mut name_probes = 0;
    let mut edited = Some(edited);
    while let Some(slot) = pending.pop_first() {
        if active.contains_key(&slot) {
            continue;
        }
        let id = lower_bound(0, dir.modules, |i| Some(index.cell(i, 0)? <= slot))?;
        let module = match selected.entry(id) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => e.insert(index.module(id)?),
        };
        if let Some(parent) = module.parent {
            pending.insert(parent);
        }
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
            (parse_direct_captures(&source), source)
        };
        if !item.diags.is_empty() || item.tree.root().children().count() != 1 {
            return None;
        }
        if slot == changed {
            let names: BTreeSet<_> = references(item.tree.root().children().next()?)
                .map(|token| name_key(token.text(&source)))
                .collect();
            for hash in names {
                lookups += 1;
                if let Ok(i) = dir
                    .inline_names
                    .binary_search_by_key(&hash, |&(key, _)| key)
                {
                    if let Some(slot) = dir.inline_names[i].1 {
                        pending.insert(slot as usize);
                    }
                } else {
                    name_probes += 1;
                    index.demand(hash, &mut pending)?;
                }
            }
        } else {
            index.follow(edges, &mut pending)?;
        }
        if pinned.is_some() && item.tree.root().children().next()?.kind() == Kind::ModItem {
            let child = index.child(slot)?;
            if let std::collections::btree_map::Entry::Vacant(e) = selected.entry(child) {
                e.insert(index.module(child)?);
            }
        }
        active.insert(slot, (id, start as u32, item, source));
    }
    let restored = active.len();
    let omitted = dir.count.checked_sub(restored)?;
    if omitted == 0 && pinned.is_none() {
        return None;
    }
    let mut segments = BTreeMap::<_, (String, Vec<_>)>::new();
    let mut items = BTreeMap::<_, Vec<_>>::new();
    for module in selected.values() {
        files
            .entry(module.path.clone())
            .or_insert_with(|| (SourceText::default(), parse_direct_captures("")));
    }
    for (id, offset, item, source) in active.into_values() {
        let path = &selected.get(&id)?.path;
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
        parsed
            .comments
            .extend(item.comments.into_iter().map(|mut s| {
                s.start += offset;
                s.end += offset;
                s
            }));
        items.entry(path).or_default().push((item.tree, offset));
    }
    for (path, items) in items {
        let items: Vec<_> = items.iter().map(|(tree, offset)| (tree, *offset)).collect();
        files.get_mut(path)?.1.tree.append_all(&items);
    }
    if let Some(edit) = pinned {
        for module in selected.values() {
            let changed = module.path == edit.path;
            let archive = index.archive.clone();
            let at = index.sources + module.source;
            let old_len = module.len;
            let replacement = changed.then(|| (edit.start..edit.end, edit.text.clone()));
            let (text, offsets) = segments.remove(&module.path).unwrap_or_default();
            files.get_mut(&module.path)?.0 = SourceText::projected(text, &offsets, move || {
                let mut text = String::from_utf8(archive.read(at, old_len)?.into_owned()).ok()?;
                if let Some((range, value)) = &replacement {
                    text.replace_range(range.clone(), value)
                }
                Some(text)
            });
        }
    }
    Some(Projection {
        available: dir.modules,
        decoded: index.decoded.get(),
        order: selected.values().map(|m| m.path.clone()).collect(),
        files,
        omitted,
        restored,
        lookups,
        name_probes,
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
        .record(&[], None, true)
    }
    fn restore(record: &[u8], text: &str) -> Option<Projection> {
        let key = [1; 32];
        let mut parts = archive::pack(key, record, [0; 32]);
        let head = parts.pop()?.1;
        let input = Archive::open(key, &head, None, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })?;
        super::restore(input, None, |_| Some(text.into()))
    }

    #[test]
    fn activates_transitive_calls_and_preserves_source_positions() {
        let base = "fn first() { second() } fn detached() {} fn second() {} fn edit() {} #[test] fn test_it() { edit() }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let text = base.replace("edit() {}", "edit() { // λ\n first() }");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 1);
        assert_eq!(slice.lookups, 1);
        assert_eq!(slice.name_probes, 1);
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
    fn demand_follows_templates_and_their_definition_site_helpers() {
        let base = "use std::macros::Expr; fn helper(x:u32) -> u32 { x } \
            macro fn inner(x:Expr<u32>) -> Expr<u32> { `helper($x)` } \
            macro fn outer(x:Expr<u32>) -> Expr<u32> { `inner!($x)` } \
            fn marker() -> u32 { outer!(1u32) } fn leaf() -> u32 { 2u32 } \
            fn unrelated() -> u32 { 3u32 }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        for (expr, want) in [
            ("4u32", vec![Kind::UseItem, Kind::FnItem]),
            (
                "outer!(4u32)",
                vec![
                    Kind::UseItem,
                    Kind::FnItem,
                    Kind::MacroItem,
                    Kind::MacroItem,
                    Kind::FnItem,
                ],
            ),
            (
                "marker()",
                vec![
                    Kind::UseItem,
                    Kind::FnItem,
                    Kind::MacroItem,
                    Kind::MacroItem,
                    Kind::FnItem,
                    Kind::FnItem,
                ],
            ),
        ] {
            let text = base.replace("2u32", expr);
            let slice = restore(&record, &text).unwrap();
            let file = &slice.files.values().next().unwrap().1;
            assert_eq!(slice.omitted, 7 - want.len());
            assert!(file.tree.root().children().map(|n| n.kind()).eq(want));
        }
        assert!(restore(&record, &base.replace("helper($x)", "missing($x)")).is_none());
    }

    #[test]
    fn inline_name_answers_belong_to_one_complete_snapshot() {
        for (extra, expected) in [("", 1), ("fn local() {} ", 2)] {
            let base = format!(
                "{extra}fn unused() {{}} fn helper() {{}} fn edit() {{ let local = helper(); }}"
            );
            let record = index(&parse_direct_captures(&base), &base).unwrap();
            let edited = base.replace("= helper();", "= helper(); helper();");
            let slice = restore(&record, &edited).unwrap();
            assert_eq!(slice.lookups, 2);
            assert_eq!(slice.name_probes, 0);
            assert_eq!(slice.restored, expected + 1);
        }
    }

    #[test]
    fn offset_search_reads_only_the_selected_block() {
        let text: String = (0..8193).map(|i| format!("fn f{i}() {{}}\n")).collect();
        let data = index(&parse_direct_captures(&text), &text).unwrap();
        let key = [7; 32];
        let mut parts = archive::pack(key, &data, [0; 32]);
        let head = parts.pop().unwrap().1;
        let archive = Archive::open(key, &head, None, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        let index = Index::decode(archive).unwrap();
        let module = index.module(0).unwrap();
        let before = index.archive.bytes_read();
        let offset = text.find("fn f7300(").unwrap();
        assert_eq!(index.preceding_start(&module, offset), Some(7300));
        // One page for samples and at most two for the selected block.
        assert!(index.archive.bytes_read() - before <= 3 * 8192);
    }

    #[test]
    fn bucket_boundaries_preserve_all_homonyms() {
        let text: String = (0..521)
            .map(|i| format!("fn f{i}() {{ f0() }}\n"))
            .collect();
        let mut builder = Builder::default();
        for path in ["left", "right"] {
            builder.0.push((
                path.into(),
                (text.as_str().into(), parse_direct_captures(&text)),
            ));
        }
        let key = [3; 32];
        let mut parts = archive::pack(key, &builder.record(&[], None, true).unwrap(), [0; 32]);
        let head = parts.pop().unwrap().1;
        let archive = Archive::open(key, &head, None, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        let index = Index::decode(archive).unwrap();
        assert!(
            index.dir.inline_names.is_empty(),
            "a homonym is not a single target"
        );
        for id in 0..2 {
            let module = index.module(id).unwrap();
            for i in module.first..module.end {
                let start = index.row(i).unwrap()[0];
                assert_eq!(index.preceding_start(&module, start), Some(i));
                if start > 0 {
                    assert_eq!(index.preceding_start(&module, start - 1), Some(i - 1));
                }
            }
        }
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
        let record = index(&parse_direct_captures(base), base).unwrap();
        for next in [
            "fn a(x:u32) {} fn b() {} fn c() {}",
            "fn a() { } fn b() { } fn c() {}",
            "fn a() {} fn d() {} fn b() {} fn c() {}",
            "fn a() { fn local() {} } fn b() {} fn c() {}",
            "fn a() { [&x] |y| x } fn b() {} fn c() {}",
            "fn a() { /* } fn b() {} fn c() {}",
        ] {
            assert!(restore(&record, next).is_none(), "{next}");
        }
        for prefix in [
            "logic fn zero() -> Nat { 0 }",
            "#[cfg(test)]",
            "#[derive(Copy)] struct S {}",
            "impl T for S {}",
            "use self::other;",
            "use std::macros::*;",
            "use std::macros::Expr as Code;",
            "pub use std::macros::Expr;",
            "fn call(f: |u32| -> u32) {}",
            "fn make() { [&x] |y| x }",
        ] {
            let source = format!("{prefix} {base}");
            assert!(
                index(&parse_direct_captures(&source), &source).is_none(),
                "{prefix}"
            );
        }
    }
}
