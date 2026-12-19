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
    count: usize,
}

// Both ordered tables use fixed-width rows. The interface and body
// intervals refer to the same immutable source revision. A declaration
// slot is private to that revision and never becomes a compiler identity.
const WIDTH: usize = 12;
fn name_key(name: &str) -> u64 {
    u64::from_le_bytes(
        blake3::hash(name.as_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

#[derive(Default)]
pub(crate) struct Builder(pub Inputs);
impl Builder {
    pub fn record(self) -> Option<Vec<u8>> {
        let mut dir = Directory {
            modules: vec![],
            roots: vec![],
            names: 0,
            count: 0,
        };
        let mut names = Vec::new();
        let mut data = Vec::new();
        let mut sources = Vec::new();
        for (path, (text, parsed)) in self.0 {
            if !supported(&parsed, &text) {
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
                            name_key(item.child(Kind::Ident)?.text(&text)),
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
                dir.count += 1;
            }
            dir.modules.push(Module {
                path,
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
    pub restored: usize,
    pub omitted: usize,
    pub lookups: usize,
}
struct Index<'a> {
    dir: Directory,
    items: &'a [[u8; WIDTH]],
    names: &'a [[u8; WIDTH]],
    sources: &'a [u8],
}
fn word(bytes: &[u8]) -> usize {
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}
fn key(row: &[u8; WIDTH]) -> u64 {
    u64::from_le_bytes(row[..8].try_into().unwrap())
}
impl<'a> Index<'a> {
    fn decode(record: &'a [u8]) -> Option<Self> {
        let (len, rest) = record.split_first_chunk::<4>()?;
        let (meta, data) = rest.split_at_checked(word(len))?;
        let dir: Directory = serde_json::from_slice(meta).ok()?;
        let (table, sources) =
            data.split_at_checked(dir.count.checked_add(dir.names)?.checked_mul(WIDTH)?)?;
        let (items, names) = table.as_chunks::<WIDTH>().0.split_at_checked(dir.count)?;
        let last = dir.modules.last()?;
        if last.source.checked_add(last.len)? != sources.len() {
            return None;
        }
        Some(Self {
            dir,
            items,
            names,
            sources,
        })
    }
    fn row(&self, i: usize) -> Option<[usize; 3]> {
        let r = self.items.get(i)?;
        Some([word(&r[..4]), word(&r[4..8]), word(&r[8..])])
    }
    fn demand(&self, name: &str, pending: &mut BTreeSet<usize>) {
        let hash = name_key(name);
        let first = self.names.partition_point(|r| key(r) < hash);
        for row in self.names[first..].iter().take_while(|r| key(r) == hash) {
            pending.insert(word(&row[8..]));
        }
    }
}

pub(crate) fn restore(
    record: &[u8],
    mut read: impl FnMut(&Path) -> Option<SourceText>,
) -> Option<Projection> {
    let index = Index::decode(record)?;
    let dir = &index.dir;
    let mut files = Inputs::new();
    let mut edit = None;
    for module in &dir.modules {
        let text = read(&module.path)?;
        u32::try_from(text.len()).ok()?;
        let old = index
            .sources
            .get(module.source..module.source.checked_add(module.len)?)?;
        if old != text.as_bytes() {
            if edit.is_some() {
                return None;
            }
            let first = old.iter().zip(text.as_bytes()).position(|(a, b)| a != b)?;
            let rows = index.items.get(module.first..module.end)?;
            let changed = module.first
                + rows
                    .partition_point(|r| word(&r[..4]) <= first)
                    .checked_sub(1)?;
            let [start, header, stop] = index.row(changed)?;
            let delta = isize::try_from(text.len()).ok()? - isize::try_from(module.len).ok()?;
            let end = stop.checked_add_signed(delta)?;
            if old.get(stop..)? != text.as_bytes().get(end..)? || (header < stop && first <= header)
            {
                return None;
            }
            let before = std::str::from_utf8(old.get(start..stop)?).ok()?;
            let after = text.get(start..end)?;
            let new = reparse_module(before, &parse_module(before), after)?;
            if !supported(&new, after) {
                return None;
            }
            edit = Some((changed, delta, new));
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
        let [a, _, b] = index.row(slot)?;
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
        let end = if slot >= changed {
            b.checked_add_signed(shift)?
        } else {
            b
        };
        let source = files.get(&module.path)?.0.get(start..end)?;
        let item = if slot == changed {
            edited.take()?
        } else {
            parse_module(source)
        };
        if !item.diags.is_empty() || item.tree.root().children().count() != 1 {
            return None;
        }
        // A declaration's own identifier is not a dependency on its
        // homonyms. All other occurrences, including header uses, count.
        let node = item.tree.root().children().next()?;
        let own = node
            .child(Kind::Ident)
            .filter(|_| node.kind() == Kind::FnItem)
            .map(|n| n.span());
        for token in item
            .tree
            .all()
            .filter(|n| n.kind() == Kind::Ident && Some(n.span()) != own)
        {
            lookups += 1;
            index.demand(token.text(source), &mut pending);
        }
        active.insert(slot, (&module.path, start as u32, item));
    }
    let restored = active.len();
    let omitted = dir.count.checked_sub(restored)?;
    if omitted == 0 {
        return None;
    }
    for (path, offset, item) in active.into_values() {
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
    Some(Projection {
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
        Builder(BTreeMap::from([(
            PathBuf::from("lib"),
            (text.into(), parsed.clone()),
        )]))
        .record()
    }
    fn restore(record: &[u8], text: &str) -> Option<Projection> {
        super::restore(record, |_| Some(text.into()))
    }

    #[test]
    fn activates_transitive_calls_and_preserves_source_positions() {
        let base = "fn first() { second() } fn detached() {} fn second() {} fn edit() {} #[test] fn test_it() { edit() }";
        let record = index(&parse_module(base), base).unwrap();
        let text = base.replace("edit() {}", "edit() { // λ\n first() }");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 1);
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
