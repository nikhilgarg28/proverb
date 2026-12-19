//! Reuse disconnected parts of an already checked, closed library.
//!
//! A private free runtime function with no attributes introduces only its
//! explicit name. Keep *every* other declaration in the root component.
//! Join a private function to every item containing its identifier, even
//! in patterns, types and shadowing bindings. Thus no edge crosses the cut
//! in either direction. Shared types and method tables remain in view and
//! cannot change on a body edit. New references activate their entire old
//! component. No cached addresses, terms or evidence enter the new check.
use proverb_syntax::{Kind, Parsed, parse_module, reparse_module};
use std::collections::{BTreeMap, BTreeSet};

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

// Each component is a circular list of source rows. Row zero is the
// synthetic root. The second table maps sorted identifier spans to rows.
// Both tables stay packed during lookup, even for a very large module.
type Row = [u32; 3];

fn find(parent: &mut [u32], mut i: u32) -> u32 {
    while parent[i as usize] != i {
        parent[i as usize] = parent[parent[i as usize] as usize];
        i = parent[i as usize];
    }
    i
}

pub(super) fn index(parsed: &Parsed, text: &str) -> Option<Vec<u8>> {
    if !supported(parsed, text) {
        return None;
    }
    let mut names = BTreeMap::new();
    // Calls into the retained environment can carry generic obligations
    // in either direction. Count homonyms as edges, even field accesses.
    let mut retained = BTreeSet::new();
    let mut rows = vec![[0, 0, 0]];
    let mut parent = vec![0];
    for item in parsed.tree.root().children() {
        let id = u32::try_from(rows.len()).ok()?;
        let s = item.span();
        rows.push([s.start, s.end, id]);
        let private = match item.kind() {
            Kind::FnItem => item.child(Kind::Vis).is_none() && item.child(Kind::Attr).is_none(),
            Kind::StructItem | Kind::EnumItem | Kind::ImplItem => false,
            _ => return None,
        };
        if private {
            let name = item.child(Kind::Ident)?;
            let s = name.span();
            if names
                .insert(name.text(text), [s.start, s.end, id])
                .is_some()
            {
                return None;
            }
        } else if item.kind() == Kind::ImplItem {
            for method in item.declarations() {
                retained.insert(method.child(Kind::Ident)?.text(text));
            }
        } else if item.kind() == Kind::FnItem {
            retained.insert(item.child(Kind::Ident)?.text(text));
        }
        parent.push(if private { id } else { 0 });
    }
    if names.is_empty() {
        return None;
    }
    for (i, item) in parsed.tree.root().children().enumerate() {
        for node in item.subtree() {
            if node.kind() != Kind::Ident {
                continue;
            }
            let name = node.text(text);
            let to = if retained.contains(name) {
                0
            } else if let Some(&[_, _, to]) = names.get(name) {
                to
            } else {
                continue;
            };
            let a = find(&mut parent, i as u32 + 1);
            let b = find(&mut parent, to);
            parent[a.max(b) as usize] = a.min(b);
        }
    }
    for i in 1..rows.len() {
        let group = find(&mut parent, i as u32) as usize;
        if group != i {
            rows[i][2] = rows[group][2];
            rows[group][2] = i as u32;
        }
    }
    let mut out = Vec::new();
    out.extend(u32::try_from(text.len()).ok()?.to_le_bytes());
    out.extend(text.as_bytes());
    out.extend((rows.len() as u32).to_le_bytes());
    out.extend((names.len() as u32).to_le_bytes());
    for row in rows.into_iter().chain(names.into_values()) {
        for field in row {
            out.extend(field.to_le_bytes());
        }
    }
    Some(out)
}

fn row(bytes: &[u8; 12]) -> Row {
    bytes
        .as_chunks::<4>()
        .0
        .try_into()
        .map(|fields: [[u8; 4]; 3]| fields.map(u32::from_le_bytes))
        .unwrap()
}

pub(super) struct Projection {
    pub parsed: Parsed,
    pub omitted: usize,
    pub restored: usize,
}

pub(super) fn restore(bytes: &[u8], text: &str) -> Option<Projection> {
    u32::try_from(text.len()).ok()?;
    let (len, rest) = bytes.split_first_chunk::<4>()?;
    let (source, rest) = rest.split_at_checked(u32::from_le_bytes(*len) as usize)?;
    let before = std::str::from_utf8(source).ok()?;
    let (count, rest) = rest.split_first_chunk::<4>()?;
    let (name_count, rest) = rest.split_first_chunk::<4>()?;
    let (table, tail) = rest.as_chunks::<12>();
    if !tail.is_empty() {
        return None;
    }
    let (rows, names) = table.split_at_checked(u32::from_le_bytes(*count) as usize)?;
    if names.len() != u32::from_le_bytes(*name_count) as usize {
        return None;
    }
    let first = source
        .iter()
        .zip(text.as_bytes())
        .position(|(a, b)| a != b)?;
    let changed = rows
        .partition_point(|r| row(r)[0] as usize <= first)
        .checked_sub(1)?;
    let [lo, hi, _] = row(rows.get(changed)?);
    let delta = isize::try_from(text.len()).ok()? - isize::try_from(before.len()).ok()?;
    let shift = |offset: u32| (offset as usize).checked_add_signed(delta);
    let end = shift(hi)?;
    if before.get(hi as usize..)? != text.get(end..)? {
        return None;
    }
    let old = before.get(lo as usize..hi as usize)?;
    let new = text.get(lo as usize..end)?;
    let edited = reparse_module(old, &parse_module(old), new)?;
    if !supported(&edited, new) {
        return None;
    }

    let mut active = BTreeSet::new();
    let mut activate = |mut i: usize| -> Option<()> {
        while active.insert(i) {
            i = row(rows.get(i)?)[2] as usize;
        }
        Some(())
    };
    activate(0)?;
    activate(changed)?;
    for token in edited.tree.tokens().filter(|t| t.kind == Kind::Ident) {
        let name = new.get(token.start as usize..token.end as usize)?;
        if let Ok(i) = names.binary_search_by(|r| {
            let [a, b, _] = row(r);
            before.get(a as usize..b as usize).cmp(&Some(name))
        }) {
            activate(row(&names[i])[2] as usize)?;
        }
    }
    let omitted = rows.len() - active.len();
    if omitted == 0 {
        return None;
    }
    active.remove(&0);
    let restored = active.len();
    let mut parsed = parse_module("");
    let mut edited = Some(edited);
    for i in active {
        let [a, b, _] = row(&rows[i]);
        let start = if i > changed { shift(a)? } else { a as usize };
        let stop = if i >= changed { shift(b)? } else { b as usize };
        let item = if i == changed {
            edited.take()?
        } else {
            parse_module(text.get(start..stop)?)
        };
        if !item.diags.is_empty() || item.tree.root().children().count() != 1 {
            return None;
        }
        let offset = u32::try_from(start).ok()?;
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
        parsed,
        omitted,
        restored,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn activates_transitive_calls_and_preserves_source_positions() {
        let base = "fn first() { second() } fn detached() {} fn second() {} fn edit() {} #[test] fn test_it() { edit() }";
        let record = index(&parse_module(base), base).unwrap();
        let text = base.replace("edit() {}", "edit() { // λ\n first() }");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 1);
        let items = slice
            .parsed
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
