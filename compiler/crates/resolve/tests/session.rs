//! A live session resolves only the functions an edit changed. In debug
//! builds the session itself compares each such result with a fresh one.
use proverb_resolve::organization::read_crate;
use proverb_resolve::{CrateEdges, FileId, ResolutionSession, Resolved, StdPrefix};
use proverb_syntax::configuration::{Atom, Configuration};
use std::{fs, path::Path, path::PathBuf, sync::Arc};

struct Crate {
    dir: PathBuf,
    std: StdPrefix,
    session: ResolutionSession,
}

impl Crate {
    fn new(name: &str) -> Self {
        let name = format!("proverb-session-{name}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        fs::create_dir_all(&dir).unwrap();
        Self {
            dir,
            std: StdPrefix::organized(proverb_target::Target::host(), 0),
            session: ResolutionSession::default(),
        }
    }

    /// Resolve these files, and say whether the last revision was followed.
    fn resolve(&mut self, files: &[(&str, &str)]) -> (Arc<Resolved>, bool) {
        for (path, text) in files {
            fs::write(self.dir.join(path), text).unwrap();
        }
        let test = Atom::Flag("test".into());
        let cfg = Configuration {
            declared: [test.clone()].into(),
            enabled: [test].into(),
        };
        let root = Path::new("lib.prvb");
        let read = read_crate(&self.dir, root, "root", &cfg).unwrap();
        let edges = CrateEdges {
            library: true,
            ..Default::default()
        };
        let modules = read.modules.into_iter().map(Some).collect();
        let sources = vec![read.source];
        (self.session).resolve(&self.std, sources, read.parsed, modules, vec![edges], 1)
    }
}

impl Drop for Crate {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.dir).unwrap();
    }
}

const ROOT: &str = "\
use std::cmp::Ordering;
use std::iter::Iterator;
mod helpers;
use self::helpers::{Shape, area};

const LIMIT: u32 = 10u32;
static NAME: &str = \"name\";

#[derive(PartialEq, Copy)]
struct Point { x: u32, y: u32 }

trait Measure {
    fn measure(&self) -> u32;
    fn twice(&self) -> u32 { let n = self.measure(); n }
}

impl Measure for Point {
    fn measure(&self) -> u32 { self.x }
}

fn first(n: u32) -> u32 {
    fn inner(m: u32) -> u32 { m }
    let unused = n;
    inner(LIMIT)
}

fn second(p: &Point, o: Ordering) -> u32 {
    use std::IntoIterator;
    let m = p.x;
    area(m)
}

mod tests {
    use super::{Point, second};
    fn check() -> u32 { let p = Point { x: 1u32, y: 2u32 }; p.x }
}
";

const HELPERS: &str = "\
pub struct Shape { pub side: u32 }
pub fn area(side: u32) -> u32 { side }
pub fn other() -> u32 { area(3u32) }
";

fn at<'a>(edits: &[(&'a str, &'a str)], text: &str) -> String {
    edits.iter().fold(text.to_owned(), |text, (from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from}");
        text.replace(from, to)
    })
}

#[test]
fn edits_inside_functions_follow_in_every_kind_of_file() {
    let mut package = Crate::new("follow");
    let (resolved, _) = package.resolve(&[("lib.prvb", ROOT), ("helpers.prvb", HELPERS)]);
    let shown: Vec<_> = (resolved.files.iter())
        .flat_map(|file| &file.diags)
        .map(|d| d.message.clone())
        .collect();
    assert_eq!(resolved.errors(), 0, "{shown:#?}");
    drop(resolved);
    let mut text = ROOT.to_owned();
    // Each builds on the one before, and changes this many functions.
    for (edits, changed) in [
        // a body that keeps its length, one that does not, and a new name
        (&[("self.x }", "self.y }")][..], 1),
        (&[("self.y }", "let a = self.y; a }")], 1),
        (&[("let m = p.x;", "let m = LIMIT;")], 1),
        // a default method and a method, each around other declarations
        (&[("let n = self.measure(); n", "self.measure()")], 1),
        // several functions, one of them in an inline module
        (
            &[
                ("area(m)", "area(area(m))"),
                ("{ let a = self.y; a }", "{ 3u32 }"),
                ("p.x }\n}", "p.y }\n}"),
            ],
            3,
        ),
        // text between declarations
        (&[("#[derive", "// a point\n#[derive")], 0),
        (&[("\nmod tests", "\n\n\n// checks\nmod tests")], 0),
        // both, before and after an import that a block has
        (
            &[
                ("// a point", "// a point of the plane"),
                (
                    "use std::IntoIterator;",
                    "let k = 1u32; use std::IntoIterator;",
                ),
            ],
            1,
        ),
        (&[("use std::IntoIterator;", "")], 1),
        (&[("let k = 1u32;", "use std::iter::Iterator;")], 1),
        // text inside a function that is around another
        (
            &[("let p = Point { x: 1u32", "let p = Point { x: 100u32")],
            1,
        ),
    ] {
        text = at(edits, &text);
        let before = package.resolve(&[]).0.body_revision().unwrap().clone();
        let (resolved, followed) = package.resolve(&[("lib.prvb", &text)]);
        assert!(followed, "{edits:?}");
        let revision = resolved.body_revision().unwrap();
        let edited = revision.changes_since(&before).unwrap();
        assert_eq!(edited.len(), changed, "{edits:?}");
    }
    // Two files at once.
    text = at(&[("area(area(m))", "area(m)")], &text);
    let helpers = at(
        &[("area(3u32)", "let s = Shape { side: 4u32 }; area(s.side)")],
        HELPERS,
    );
    let (_, followed) = package.resolve(&[("lib.prvb", &text), ("helpers.prvb", &helpers)]);
    assert!(followed);
}

#[test]
fn edits_that_reach_further_resolve_the_target_again() {
    let mut package = Crate::new("reach");
    let start = [("lib.prvb", ROOT), ("helpers.prvb", HELPERS)];
    for edits in [
        // a function that declares another, before or after
        &[(
            "fn inner(m: u32) -> u32 { m }",
            "fn inner(m: u32) -> u32 { n }",
        )][..],
        &[("let m = p.x;", "fn g() -> u32 { 1u32 } let m = g();")],
        // an error
        &[("self.x }", "missing }")],
        // the last use of an import, and the first of one
        &[("Point { x: 1u32, y: 2u32 }; p.x }", "4u32; p }")],
        &[("let p = Point {", "let q = second; let p = Point {")],
        // declarations
        &[("fn first(n: u32)", "fn first(n: u64)")],
        &[("const LIMIT: u32 = 10u32", "const LIMIT: u32 = 11u32")],
        &[("struct Point { x: u32", "struct Point { x: u64")],
        &[("#[derive(PartialEq, Copy)]", "#[derive(PartialEq)]")],
        &[("fn second", "fn added() {}\nfn second")],
        // text inside a header, whose positions no longer move as one
        &[("struct Point { x", "struct Point { // across\nx")],
        &[(
            "use self::helpers::{Shape, area};",
            "use self::helpers::area;",
        )],
    ] {
        assert_eq!(package.resolve(&start).0.errors(), 0);
        assert!(package.resolve(&start).1);
        let text = at(edits, ROOT);
        assert!(!package.resolve(&[("lib.prvb", &text)]).1, "{edits:?}");
    }
    // The last revision without errors is still there to follow.
    package.resolve(&start);
    assert_ne!(package.resolve(&[("lib.prvb", "fn")]).0.errors(), 0);
}

/// The declarations of a list, each by its name, or its text up to a brace
/// if it has none.
fn shown(resolved: &Resolved, list: &[(FileId, u32)]) -> Vec<String> {
    let name = |&(file, at): &(FileId, u32)| {
        let file = resolved.world.file(file);
        let node = file.parsed.tree.node(at);
        let name = node.child(proverb_syntax::Kind::Ident);
        let text = name.unwrap_or(node).text(&file.text);
        text.split('{').next().unwrap().trim().to_owned()
    };
    list.iter().map(name).collect()
}

/// Each item by its name and number.
fn items(resolved: &Resolved) -> Vec<(String, u32)> {
    let items = resolved.world.items.iter();
    items.map(|(id, item)| (item.name.clone(), id.0)).collect()
}

#[test]
fn an_edit_to_declarations_tells_which_ones_it_changed() {
    let mut package = Crate::new("declarations");
    let start = [("lib.prvb", ROOT), ("helpers.prvb", HELPERS)];
    for (edits, [added, removed, changed, bodies]) in [
        (
            &[("fn second", "fn added() {}\nfn second")][..],
            [&["added"][..], &[], &[], &[]],
        ),
        (
            &[("fn first(n: u32)", "fn first(n: u64)")],
            [&[], &[], &["first"], &[]],
        ),
        (
            &[("LIMIT: u32 = 10u32", "LIMIT: u32 = 11u32")],
            [&[], &[], &["LIMIT"], &[]],
        ),
        // a local function that takes the place of the one that a body calls
        (
            &[
                ("fn first(n", "fn area(n: u32) -> u32 { n }\nfn first(n"),
                ("::{Shape, area}", "::Shape"),
            ],
            [
                &["use self::helpers::Shape;", "area"],
                &["use self::helpers::"],
                &[],
                &["second"],
            ],
        ),
        // another type of the name that a header has
        (
            &[
                ("fn first(n", "struct Ordering {}\nfn first(n"),
                ("use std::cmp::Ordering;", ""),
            ],
            [
                &["Ordering"],
                &["use std::cmp::Ordering;"],
                &["second"],
                &[],
            ],
        ),
        // a member, and what a derive makes of a field
        (
            &[
                ("fn twice(&self)", "fn more(&self) -> u32;\nfn twice(&self)"),
                ("{ self.x }", "{ self.x } fn more(&self) -> u32 { 1u32 }"),
            ],
            [&["more", "more"], &[], &[], &[]],
        ),
        (
            &[
                ("struct Point { x: u32", "struct Point { x: u64"),
                ("{ self.x }", "{ self.y }"),
                ("p.x }\n}", "p.y }\n}"),
                ("let m = p.x", "let m = p.y"),
                ("x: 1u32", "x: 1u64"),
            ],
            [&[], &[], &["Point"], &["measure", "second", "check"]],
        ),
    ] {
        package.resolve(&start);
        let (old, _) = package.resolve(&start);
        assert_eq!(old.errors(), 0);
        let text = at(edits, ROOT);
        let (new, followed) = package.resolve(&[("lib.prvb", &text)]);
        assert_eq!(new.errors(), 0);
        assert!(!followed);
        let since = old.body_revision().unwrap();
        let found = (new.body_revision().unwrap())
            .declarations_since(since)
            .unwrap();
        assert_eq!(shown(&new, &found.added), added);
        assert_eq!(shown(&old, &found.removed), removed);
        assert_eq!(shown(&new, &found.changed), changed);
        assert_eq!(shown(&new, &found.bodies), bodies);
        // Every item that both have has one number, and no number is two.
        let (old, new) = (items(&old), items(&new));
        let kept = new.iter().filter(|item| old.contains(item)).count();
        assert_eq!(kept, old.iter().filter(|item| new.contains(item)).count());
        for item in &new {
            assert!(
                old.contains(item) || old.iter().all(|old| old.1 != item.1),
                "{item:?}"
            );
        }
    }
    // An error between two revisions is no revision.
    let (old, _) = package.resolve(&start);
    assert_ne!(package.resolve(&[("lib.prvb", "fn")]).0.errors(), 0);
    let text = at(&[("fn second", "fn added() {}\nfn second")], ROOT);
    let (new, _) = package.resolve(&[("lib.prvb", &text)]);
    let since = old.body_revision().unwrap();
    let revision = new.body_revision().unwrap();
    assert_eq!(revision.declarations_since(since).unwrap().added.len(), 1);
}
