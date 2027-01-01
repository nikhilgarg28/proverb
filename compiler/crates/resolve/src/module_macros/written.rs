//! Resolve entry and request identities before examining producer bodies.
//! Keep declaration order, including references to later definitions.
//! No generated declaration is in scope while building this index.
use super::*;

pub(super) struct Entry {
    pub id: ItemId,
    pub result: ResultKind,
    pub fallible: bool,
}

pub(super) struct Request {
    pub site: u32,
    pub entry: Option<ItemId>,
    pub subject: Option<ItemId>,
}

pub(super) struct Written {
    pub names: Uses,
    pub entries: Vec<Entry>,
    pub requests: Vec<Request>,
}

fn declared(w: &World, file: FileId, n: Node<'_>) -> Option<ItemId> {
    let f = w.file(file);
    let name = n.child(K::Ident)?.text(&f.text);
    w.module(f.module)
        .names
        .get(name)?
        .iter()
        .copied()
        .find(|&id| {
            let decl = w.item(id);
            decl.file == file && decl.node == n.index()
        })
}

pub(super) fn discover(w: &World, done: usize) -> BTreeMap<FileId, Written> {
    let mut files = BTreeMap::new();
    for i in done..w.files.len() {
        let file = FileId(i as u32);
        let f = w.file(file);
        let root = f.parsed.tree.root();
        if !f.parsed.diags.is_empty()
            || !root
                .children()
                .any(|n| candidate(n, &f.text) || n.child(K::Bounds).is_some())
        {
            continue;
        }
        let names = crate::resolve::module_bindings(w, file);
        let mut entries = Vec::new();
        let mut requests = Vec::new();
        for n in root.children() {
            match n.kind() {
                K::MacroItem if candidate(n, &f.text) => {
                    if let Some(ret) = n.child(K::Ret).and_then(one)
                        && let Some((result, fallible)) = fallible::result(w, &names, ret)
                        && let Some(id) = declared(w, file, n)
                    {
                        entries.push(Entry {
                            id,
                            result,
                            fallible,
                        });
                    }
                }
                K::MacroInvocation => {
                    if let Some(path) = n
                        .child(K::BangExpr)
                        .and_then(|call| call.child(K::PathExpr))
                    {
                        requests.push(Request {
                            site: n.index(),
                            entry: item(&names, path),
                            subject: None,
                        });
                    }
                }
                K::StructItem | K::EnumItem => {
                    let Some(list) = n.child(K::Bounds) else {
                        continue;
                    };
                    let Some(subject) = declared(w, file, n) else {
                        continue;
                    };
                    for bound in list.children().filter(|b| b.kind() == K::Bound) {
                        if let Some(entry) =
                            bound.child(K::PathType).and_then(|path| item(&names, path))
                        {
                            requests.push(Request {
                                site: bound.index(),
                                entry: Some(entry),
                                subject: Some(subject),
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        files.insert(
            file,
            Written {
                names,
                entries,
                requests,
            },
        );
    }
    files
}

#[test]
fn requests_are_resolved_before_running_the_producer() {
    let sources = crate::with_std(crate::PackageSource::from_example(
        r#"// file: tools/lib.prvb
use std::macros::{Struct, Items, concat};
pub macro fn containers<T>(s: Struct<T>) -> Items { build(s) }
fn build<U>(s: Struct<U>) -> Items {
    `struct $(concat(s.name, "Box")) { inner: U }`
}
// file: app/main.prvb
use tools::containers;
fn earlier(b: PBox) {}
#[derive(containers)] struct P {}
#[derive(containers)] struct Q {}
"#,
    ));
    let parsed = crate::parse_all(&sources, 1);
    let world = World::new(sources, parsed);
    let plans = discover(&world, 0);
    let entry = world.by_name["containers"][0];
    let producer = &plans[&world.item(entry).file];
    assert!(
        producer
            .entries
            .iter()
            .any(|e| e.id == entry && e.result == ResultKind::Items)
    );
    let p = world.by_name["P"][0];
    let q = world.by_name["Q"][0];
    let app = &plans[&world.item(p).file];
    let subjects: Vec<_> = app
        .requests
        .iter()
        .filter(|r| r.entry == Some(entry))
        .map(|r| r.subject)
        .collect();
    assert_eq!(subjects, [Some(p), Some(q)]);
    assert!(!world.by_name.contains_key("PBox"));
}
