//! The linked runner depends on the spelling of every selected item.
//! Keep that key identical for live and one-shot builds. A shared layout
//! certifies structure only, so also compare the exact covered bytes.
use proverb_resolve::organization::FileInput;
use proverb_syntax::{SourceText, Span, Tree};
use std::sync::Arc;

const GROUP: usize = 128;

struct Group {
    first: u32,
    stop: u32,
    covered: Span,
    hash: blake3::Hash,
}

impl Group {
    fn read(tree: &Tree, text: &SourceText, first: u32) -> Self {
        let mut hash = blake3::Hasher::new();
        let mut covered = tree.node(first).span();
        let mut stop = first;
        for _ in 0..GROUP {
            if stop == tree.root().end_index() {
                break;
            }
            let item = tree.node(stop);
            let bytes = item.span().start as usize..item.span().end as usize;
            hash.update(&[item.kind() as u8]);
            hash.update(&(bytes.len() as u64).to_le_bytes());
            text.visit(bytes, |part| {
                hash.update(part.as_bytes());
            });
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
    /// the file, and the key of all that it says
    last: Option<(Arc<FileInput>, blake3::Hash)>,
    layout: Option<Tree>,
    source: SourceText,
    groups: Vec<Group>,
}

impl SelectedFile {
    pub(super) fn len(&self) -> usize {
        self.groups.len()
    }

    /// The key of the next revision, and how many groups were read for it.
    pub(super) fn update(&mut self, file: &Arc<FileInput>) -> (blake3::Hash, usize) {
        if let Some((last, key)) = &self.last
            && Arc::ptr_eq(last, file)
        {
            return (*key, 0);
        }
        let mut hash = blake3::Hasher::new();
        let module = &file.module;
        crate::cache::encode(
            &mut hash,
            &(
                &file.path,
                &module.logical_path,
                module.physical_path.as_os_str().as_encoded_bytes(),
                format_args!("{:?}", module.visibility).to_string(),
            ),
        );
        let reads = self.regroup(&file.parsed.tree, &file.text, &mut hash);
        let key = hash.finalize();
        self.last = Some((file.clone(), key));
        (key, reads)
    }

    fn regroup(&mut self, tree: &Tree, text: &SourceText, output: &mut blake3::Hasher) -> usize {
        let body = self.layout.as_ref().and_then(|old| tree.body_since(old));
        let edit = self
            .layout
            .as_ref()
            .and_then(|old| tree.edit_since(old))
            .or_else(|| body.map(|b| b.bytes()));
        let range = text.change_since(&self.source);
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
                    || if let Some(r) = &range {
                        old.start as usize <= r.end && old.end as usize >= r.start
                    } else {
                        !text.same(&self.source)
                            && self.source[old.start as usize..old.end as usize]
                                != text[moved.start as usize..moved.end as usize]
                    }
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
        self.source = text.clone();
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
    fn ranges_hash_an_enclosing_impl_and_preserve_distant_groups() {
        let mut text =
            String::from("struct S {} impl S { fn a() -> u32 { 8u32 } fn b() -> u32 { 9u32 } }\n");
        for i in 0..300 {
            text.push_str(&format!("fn f{i}() -> u32 {{ {i}u32 }}\n"));
        }
        let mut source = SourceText::from(text.clone());
        let mut parsed = parse_module(&text);
        let mut selected = SelectedFile::default();
        selected.regroup(&parsed.tree, &source, &mut blake3::Hasher::new());
        for (old, new) in [
            ("8u32", "S::b()"),
            ("299u32", "7u32"),
            ("9u32", "90u32"),
            ("S::b()", "0u32"),
        ] {
            let i = text.find(old).unwrap();
            let range = i..i + old.len();
            let changed = source.splice(&parsed.tree, range.clone(), new).unwrap();
            parsed = proverb_syntax::reparse_revision(&source, &parsed, &changed).unwrap();
            text.replace_range(range, new);
            let mut warm = blake3::Hasher::new();
            assert_eq!(selected.regroup(&parsed.tree, &changed, &mut warm), 1);
            let mut fresh = blake3::Hasher::new();
            SelectedFile::default().regroup(
                &parse_module(&text).tree,
                &text.clone().into(),
                &mut fresh,
            );
            assert_eq!(warm.finalize(), fresh.finalize());
            assert!(!changed.flattened());
            source = changed;
        }
    }

    #[test]
    fn shifted_groups_match_a_fresh_key_even_after_skipping_a_revision() {
        let mut before: String = (0..300)
            .map(|n| format!("fn f{n}() -> u32 {{ {n}u32 }}\n"))
            .collect();
        let mut parsed = parse_module(&before);
        let mut index = SelectedFile::default();
        let mut initial = blake3::Hasher::new();
        assert_eq!(
            index.regroup(&parsed.tree, &before.clone().into(), &mut initial),
            3
        );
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
            assert_eq!(
                index.regroup(&parsed.tree, &before.clone().into(), &mut warm),
                reads
            );
            let mut fresh = blake3::Hasher::new();
            SelectedFile::default().regroup(
                &parse_module(&before).tree,
                &before.clone().into(),
                &mut fresh,
            );
            let key = warm.finalize();
            assert_eq!(key, fresh.finalize());
            assert_ne!(prior, key);
            prior = key;
        }
    }
}
