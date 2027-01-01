//! What tells a declaration apart from its siblings in stored results
//! (RFC 0056, Identities): its kind, its head, and an ordinal among the
//! siblings with the same kind and head. The ordinal is counted in the
//! parsed file before `cfg` selection, so gating one declaration in or out
//! never renumbers another.

use crate::{Kind, Node, Tree};
use std::borrow::Cow;
use std::collections::HashMap;

/// The declarations that carry an identity.
pub fn is_declaration(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::ModItem
            | Kind::FnItem
            | Kind::MacroItem
            | Kind::DeriveItem
            | Kind::StructItem
            | Kind::EnumItem
            | Kind::UnionItem
            | Kind::TraitItem
            | Kind::ImplItem
            | Kind::TypeItem
            | Kind::ConstItem
            | Kind::StaticItem
            | Kind::PropItem
            | Kind::PermItem
            | Kind::ForeignBlock
    )
}

/// The head of a declaration: its name, or for one with no name (an
/// implementation, a foreign block) the tokens written before its items,
/// one space apart. Declarations with a name are told apart by it alone.
pub fn head<'a>(node: Node<'a>, text: &'a str) -> Cow<'a, str> {
    if !matches!(node.kind(), Kind::ImplItem | Kind::ForeignBlock)
        && let Some(name) = node.child(Kind::Ident)
    {
        return Cow::Borrowed(name.text(text));
    }
    fn tokens(node: Node<'_>, text: &str, out: &mut String) {
        for child in node.children() {
            if child.is_token() {
                if !out.is_empty() {
                    out.push(' ');
                }
                out.push_str(child.text(text));
            } else {
                tokens(child, text, out);
            }
        }
    }
    let mut out = String::new();
    for child in node.children() {
        match child.kind() {
            Kind::ItemList => break,
            _ if child.is_token() => {
                if !out.is_empty() {
                    out.push(' ');
                }
                out.push_str(child.text(text));
            }
            _ => tokens(child, text, &mut out),
        }
    }
    Cow::Owned(out)
}

/// The ordinal of every declaration whose ordinal is not 0, by the start
/// of its span, in order of the start. The start identifies a declaration
/// both in the parsed tree and in any tree selected from it.
pub fn ordinals(tree: &Tree, text: &str) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    walk(tree.root(), text, &mut out);
    out.sort_unstable();
    out
}

/// Count, among the declarations whose nearest enclosing declaration is
/// `parent`'s, those with the same kind and head.
fn walk(parent: Node<'_>, text: &str, out: &mut Vec<(u32, u32)>) {
    // Source order determines the ordinals. Only look up the current head,
    // never iterate the map or scan unrelated siblings.
    let mut seen = HashMap::new();
    for node in parent.declarations() {
        let next = seen.entry((node.kind(), head(node, text))).or_insert(0);
        if *next != 0 {
            out.push((node.span().start, *next));
        }
        *next += 1;
        walk(node, text, out);
    }
}

/// The ordinal of the declaration that starts at `start`, from a table
/// made by [`ordinals`].
pub fn ordinal(table: &[(u32, u32)], start: u32) -> u32 {
    table
        .binary_search_by_key(&start, |&(at, _)| at)
        .map_or(0, |i| table[i].1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(source: &str) -> Vec<(String, u32)> {
        let parsed = crate::parse(source);
        let ordinals = ordinals(&parsed.tree, source);
        parsed
            .tree
            .all()
            .filter(|n| is_declaration(n.kind()))
            .map(|n| {
                (
                    head(n, source).into_owned(),
                    ordinal(&ordinals, n.span().start),
                )
            })
            .collect()
    }

    #[test]
    fn blocks_share_their_parents_ordinals_but_nested_functions_do_not() {
        let source = "fn f() { { fn f() { fn f() {} } } { fn f() {} } } fn f() {}";
        let got = table(source);
        assert_eq!(
            got.iter().map(|(_, n)| *n).collect::<Vec<_>>(),
            [0, 0, 0, 1, 1]
        );
    }

    #[test]
    fn interleaved_siblings_count_only_the_same_kind_and_head() {
        let mut source = String::from("fn same() {}\nstruct same {}\n");
        for i in 0..1024 {
            source.push_str(&format!("fn sibling_{i}() {{}}\n"));
        }
        source.push_str("fn same() {}\nstruct same {}\nfn same() {}\n");
        let got = table(&source);
        assert_eq!(got.len(), 1029);
        assert!(got[..1026].iter().all(|(_, n)| *n == 0));
        assert_eq!(
            got[1026..].iter().map(|(_, n)| *n).collect::<Vec<_>>(),
            [1, 1, 2]
        );
    }

    #[test]
    fn identical_heads_get_successive_ordinals() {
        let got = table(
            "struct S {}\n\
             impl S { fn len(self) -> u8 { 0 } }\n\
             impl S { fn len2(self) -> u8 { 0 } }\n\
             impl Tr<u8> for S { fn len(self) -> u8 { 0 } }\n\
             impl Tr<u16> for S { fn len(self) -> u8 { 0 } }\n",
        );
        let impls: Vec<_> = got.iter().filter(|(h, _)| h.starts_with("impl")).collect();
        assert_eq!(
            impls,
            [
                &("impl S".to_owned(), 0),
                &("impl S".to_owned(), 1),
                &("impl Tr < u8 > for S".to_owned(), 0),
                &("impl Tr < u16 > for S".to_owned(), 0),
            ]
        );
        // each `len` is counted among its own implementation's members
        assert!(got.iter().filter(|(h, _)| h == "len").all(|(_, o)| *o == 0));
    }
}
