//! The linked runner depends on the spelling of every selected item.
//! Keep that key identical for live and one-shot builds. A shared layout
//! certifies structure only, so also compare the exact covered bytes.
use proverb_syntax::{Span, Tree};

const GROUP: usize = 128;

struct Group {
    first: u32,
    stop: u32,
    covered: Span,
    hash: blake3::Hash,
}

impl Group {
    fn read(tree: &Tree, text: &str, first: u32) -> Self {
        let mut hash = blake3::Hasher::new();
        let mut covered = tree.node(first).span();
        let mut stop = first;
        for _ in 0..GROUP {
            if stop == tree.root().end_index() {
                break;
            }
            let item = tree.node(stop);
            let bytes = item.text(text).as_bytes();
            hash.update(&[item.kind() as u8]);
            hash.update(&(bytes.len() as u64).to_le_bytes());
            hash.update(bytes);
            covered.start = covered.start.min(item.span().start);
            covered.end = covered.end.max(item.span().end);
            stop = item.end_index();
        }
        Self {
            first,
            stop,
            covered,
            hash: hash.finalize(),
        }
    }
}

#[derive(Default)]
pub(super) struct SelectedFile {
    layout: Option<Tree>,
    source: String,
    groups: Vec<Group>,
}

impl SelectedFile {
    pub(super) fn len(&self) -> usize {
        self.groups.len()
    }

    pub(super) fn update(&mut self, tree: &Tree, text: &str, output: &mut blake3::Hasher) -> usize {
        let body = self.layout.as_ref().and_then(|old| tree.body_since(old));
        let edit = self
            .layout
            .as_ref()
            .and_then(|old| tree.edit_since(old))
            .or_else(|| body.map(|b| b.bytes()));
        let mut reads = 0;
        if edit.is_some()
            || self
                .layout
                .as_ref()
                .is_some_and(|old| tree.shares_layout(old))
        {
            for group in &mut self.groups {
                if let Some(body) = body {
                    group.first = body.index(group.first);
                    group.stop = body.index(group.stop);
                }
                let old = group.covered;
                let moved = edit.map_or(old, |e| e.span(old));
                // A group spanning the edit may have different internal
                // offsets. Always rebuild it, even for repeated source bytes.
                if edit.is_some_and(|e| old.start < e.old().end && old.end > e.old().start)
                    || self.source.as_bytes()[old.start as usize..old.end as usize]
                        != text.as_bytes()[moved.start as usize..moved.end as usize]
                {
                    *group = Group::read(tree, text, group.first);
                    reads += 1;
                } else {
                    group.covered = moved;
                }
            }
        } else {
            self.groups.clear();
            let mut first = 1;
            while first < tree.root().end_index() {
                let group = Group::read(tree, text, first);
                first = group.stop;
                self.groups.push(group);
            }
            reads = self.groups.len();
        }
        self.layout = Some(tree.clone());
        text.clone_into(&mut self.source);
        output.update(&(self.groups.len() as u64).to_le_bytes());
        for group in &self.groups {
            output.update(group.hash.as_bytes());
        }
        reads
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_syntax::{parse_module, reparse_module};

    #[test]
    fn shifted_groups_match_a_fresh_key_even_after_skipping_a_revision() {
        let mut before: String = (0..300)
            .map(|n| format!("fn f{n}() -> u32 {{ {n}u32 }}\n"))
            .collect();
        let mut parsed = parse_module(&before);
        let mut index = SelectedFile::default();
        let mut initial = blake3::Hasher::new();
        assert_eq!(index.update(&parsed.tree, &before, &mut initial), 3);
        let mut prior = initial.finalize();
        for (from, to, reads) in [
            ("{ 1u32 }", "{ 12345u32 }", 1),
            ("{ 129u32 }", "{ 130u32 }", 1),
            ("{ 299u32 }", "{ 298u32 }", 0),
            ("{ 12345u32 }", "{ 2u32 }", 2),
            ("{ 2u32 }", "{ let x = 3u32; x }", 1),
            ("{ 130u32 }", "{ f1() }", 1),
            ("{ let x = 3u32; x }", "{ 4u32 }", 1),
        ] {
            let next = before.replacen(from, to, 1);
            assert_ne!(next, before);
            parsed = reparse_module(&before, &parsed, &next).unwrap();
            before = next;
            if reads == 0 {
                continue;
            }
            let mut warm = blake3::Hasher::new();
            assert_eq!(index.update(&parsed.tree, &before, &mut warm), reads);
            let mut fresh = blake3::Hasher::new();
            SelectedFile::default().update(&parse_module(&before).tree, &before, &mut fresh);
            let key = warm.finalize();
            assert_eq!(key, fresh.finalize());
            assert_ne!(prior, key);
            prior = key;
        }
    }
}
