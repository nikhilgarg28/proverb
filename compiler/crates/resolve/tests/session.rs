//! A live session resolves only the functions an edit changed. In debug
//! builds the session itself compares each such result with a fresh one.
use proverb_resolve::organization::read_crate;
use proverb_resolve::{CrateEdges, FileId, Inputs, ResolutionSession, Resolved, StdPrefix};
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
        let mut inputs = Inputs::default();
        inputs.push("root".into(), read.into_rows().1.into());
        inputs.edges.push(edges);
        self.session.resolve(&self.std, inputs, 1)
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
fn edits_that_reach_further_are_followed_too() {
    let mut package = Crate::new("reach");
    let start = [("lib.prvb", ROOT), ("helpers.prvb", HELPERS)];
    for edits in [
        // a function that declares another
        &[("let m = p.x;", "fn g() -> u32 { 1u32 } let m = g();")][..],
        // the last use of an import, and the first of one
        &[("Point { x: 1u32, y: 2u32 }; p.x }", "4u32; p }")],
        &[("let p = Point {", "let q = second; let p = Point {")],
        // declarations
        &[("fn first(n: u32)", "fn first(n: u64)")],
        &[("const LIMIT: u32 = 10u32", "const LIMIT: u32 = 11u32")],
        &[("struct Point { x: u32", "struct Point { x: u64")],
        &[("#[derive(PartialEq, Copy)]", "#[derive(PartialEq)]")],
        &[("#[derive(PartialEq, Copy)]", "#[derive(Copy)]")],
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
        let (resolved, followed) = package.resolve(&[("lib.prvb", &text)]);
        assert_eq!(resolved.errors(), 0, "{edits:?}");
        assert!(followed, "{edits:?}");
    }
}

/// Constants and statics of a block are items, so an edit of a function that
/// has one before or after it resolves the package as a whole.
#[test]
fn an_edit_beside_a_constant_of_a_block_is_not_followed() {
    let mut package = Crate::new("block-constants");
    package.resolve(&[("lib.prvb", ROOT), ("helpers.prvb", HELPERS)]);
    let mut text = ROOT.to_string();
    for edit in [
        ("let m = p.x;", "const M: u32 = 1u32; let m = M;"),
        ("const M: u32 = 1u32;", "static M: u32 = 2u32;"),
        ("let m = M;", "let m = M; let k = 1u32;"),
        ("static M: u32 = 2u32; let m = M;", "let m = p.x;"),
    ] {
        text = at(&[edit], &text);
        let (resolved, followed) = package.resolve(&[("lib.prvb", &text)]);
        assert_eq!(resolved.errors(), 0, "{edit:?}");
        assert!(!followed, "{edit:?}");
    }
}

#[test]
fn an_edit_with_an_error_leaves_the_last_revision_to_follow() {
    let mut package = Crate::new("errors");
    let start = [("lib.prvb", ROOT), ("helpers.prvb", HELPERS)];
    package.resolve(&start);
    for (follows, lib, helpers) in [
        // a name that nothing declares
        (true, &[("self.x }", "missing }")][..], &[][..]),
        // the errors are in the other file
        (true, &[], &[("pub fn area(side: u32) -> u32 { side }", "")]),
        (true, &[], &[("pub fn area", "fn area")]),
        (true, &[], &[("pub struct Shape", "pub struct Form")]),
        // two items of one name, and an item with the name of an import
        (false, &[("fn second", "fn first() {}\nfn second")], &[]),
        (false, &[("fn second", "fn area() {}\nfn second")], &[]),
        (
            true,
            &[("use std::iter::Iterator;", "use std::iter::Iterators;")],
            &[],
        ),
        // after changes that are undone
        (
            true,
            &[
                ("fn second", "struct Added {}\nfn other"),
                ("struct Point", "struct Place"),
            ],
            &[],
        ),
        // text that is not a program
        (false, &[("mod helpers;", "mod helpers; fn")], &[]),
    ] {
        let texts = [at(lib, ROOT), at(helpers, HELPERS)];
        let edit = [("lib.prvb", &texts[0][..]), ("helpers.prvb", &texts[1][..])];
        let (resolved, followed) = package.resolve(&edit);
        assert_ne!(resolved.errors(), 0, "{lib:?} {helpers:?}");
        assert_eq!(followed, follows, "{lib:?} {helpers:?}");
        drop(resolved);
        let (resolved, followed) = package.resolve(&start);
        assert_eq!(resolved.errors(), 0);
        assert!(followed, "{lib:?} {helpers:?}");
    }
}

/// Texts that a file is put together from, at random: one of each list.
type Choices<'a> = &'a [&'a [&'a str]];

/// What modules can say of each other: names that they declare or import
/// under other names, and what is known of a declaration only through the
/// ones that it mentions.
const MODULES: [(&str, Choices<'static>); 4] = [
    (
        "lib.prvb",
        &[
            &["mod shapes; mod names; mod users;"],
            &[
                "",
                "pub use self::shapes::Shape;",
                "pub use self::names::Shape as Shape;",
            ],
            &["", "fn free() -> u32 { 1u32 }", "const free: u32 = 1u32;"],
            &["", "struct Local { x: u32 }", "pub struct Local(u32);"],
            &["", "// a comment\n", "\n\n"],
            &["use self::shapes::total as own;", ""],
            &[
                "pub fn top() -> u32 { 2u32 }",
                "pub fn top(x: u32) -> u32 { x }",
            ],
        ],
    ),
    (
        "shapes.prvb",
        &[
            &["", "use std::cmp::Ordering;"],
            &[
                "pub struct Shape { pub side: u32 }",
                "#[derive(PartialEq)]\npub struct Shape { pub side: u32 }",
                "#[derive(Logical)]\npub struct Shape { pub side: u32 }",
                "pub enum Shape { Round, Square }",
                "pub trait Shape { fn side(&self) -> u32; }",
                "pub type Shape = u32;",
            ],
            &[
                "",
                "pub enum Kind { Round, Square(u32) }",
                "pub enum Kind { Square, Round }",
            ],
            &[
                "",
                "pub fn area(side: u32) -> u32 { side }",
                "fn area(side: u32) -> u32 { side }",
            ],
            &["", "fn compare(o: Ordering) -> Ordering { o }"],
            &[
                "pub fn total() -> u32 { 1u32 }",
                "pub fn total<T>(t: T) -> T { t }",
            ],
            &[
                "pub use std::cmp::PartialEq as Same;",
                "pub use std::cmp::Eq as Same;",
                "pub trait Same {}",
            ],
        ],
    ),
    (
        "names.prvb",
        &[
            &[
                "pub use super::shapes::Shape;",
                "pub use super::shapes::Shape as Form; pub use super::shapes::Shape;",
                "pub struct Shape { pub side: u32 }",
                "use super::shapes::Shape as Inner; pub type Shape = Inner;",
            ],
            &[
                "",
                "pub use super::shapes::area;",
                "pub use super::shapes::total as area;",
            ],
            &["", "pub struct Holder<T: Shape> { pub value: u32 }"],
            &[
                "",
                "pub use super::shapes::Kind::{Round, Square};",
                "pub use super::shapes::Kind;",
            ],
            &["", "pub fn Round() -> u32 { 3u32 }"],
            &[
                "pub use super::shapes::Same;",
                "pub use super::shapes::Same as Same;",
            ],
        ],
    ),
    (
        "users.prvb",
        &[
            &[
                "use super::names::Shape;",
                "use super::Shape;",
                "use super::shapes::Shape;",
                "",
            ],
            &["", "use super::names::area;", "use super::shapes::area;"],
            &[
                "",
                "use super::names::Round;",
                "use super::names::{Kind, Round};",
            ],
            &["", "use super::names::Holder;"],
            &["", "fn takes(s: &Shape) {}", "fn takes<T: Shape>(t: T) {}"],
            &[
                "",
                "fn uses() -> u32 { area(1u32) }",
                "fn uses() -> u32 { super::top() }",
                "fn uses() -> u32 { missing(1u32) }",
            ],
            // text that is not a program
            &[
                "",
                "",
                "",
                "fn half( -> u32 { 1u32 }",
                "struct Half { x: u32",
            ],
            &["", "", "use super::names::Missing;"],
            &["", "fn picks(n: u32) -> u32 { match n { Round => 1u32 } }"],
            // a name that is a type and a function, as an argument
            &["struct Both { x: u32 } fn Both() -> u32 { 1u32 }"],
            &[
                "",
                "fn holds(h: &Holder<Both>) {}",
                "fn holds<x: Shape>(h: &Holder<x>) {}",
            ],
            &["", "fn total() -> u32 { super::shapes::total() }"],
            &[
                "",
                "#[derive(PartialEq)]\nstruct Own { x: u32 }",
                "struct Own { x: u32 }",
            ],
            &["", "trait PartialEq {}"],
            &[
                "use super::names::Same;\n#[derive(Same)]\nstruct Like { x: u32 }",
                "",
            ],
            &[
                "",
                "fn reads() -> u32 { super::own() }",
                "fn reads() -> u32 { 5u32 }",
            ],
            &[
                "",
                "fn calls() -> u32 { crate::free() }",
                "fn calls() -> u32 { crate::free }",
            ],
            // constants of a block, which hide those of the module
            &[
                "",
                "fn holds_one() -> u32 { const free: u32 = 1u32; free }",
                "fn holds_one() -> u32 { const free: u32 = 2u32; free }",
                "fn holds_one() -> u32 { static own: u32 = 1u32; const free: u32 = 2u32; free }",
                "fn holds_one() -> u32 { let n = { const free: u32 = 1u32; free }; free(n) }",
            ],
        ],
    ),
];

/// What a spec and its implementation can say of the files around them. The
/// module `inner` stands in the implementation and sees what is private there.
const SPECS: [(&str, Choices<'static>); 3] = [
    (
        "lib.prvb",
        &[
            &["mod near;\n"],
            &[
                "",
                "// above\n",
                "fn above() {}\n",
                "fn above(x: u32) -> u32 { x }\n",
            ],
            &["spec mod shut {\npub fn size(x: u32) -> u32;\n\
                 pub struct Part { x: super::near::Word }\n"],
            &[
                "",
                "pub logic fn opened(n: Nat) -> Nat { unfold!(base(n)) }",
                "pub logic fn opened(n: Nat) -> Nat { unfold!(super::near::far(n)) }",
                "pub logic fn base(n: Nat) -> Nat { n }\npub logic fn opened(n: Nat) -> Nat { unfold!(base(n)) }",
                "pub fn more(x: u32) -> u32;",
            ],
            &[
                "}\nimpl mod shut {\nmod inner;\nfn size(x: u32) -> u32 { x }\nlogic fn hidden(n: Nat) -> Nat { n }\n",
            ],
            &["", "", "fn more(x: u32) -> u32 { super::near::least(x) }"],
            &["}\n"],
            &["", "", "fn beside(p: &self::shut::Part) -> u32 { 1u32 }"],
            &["", "", "fn after() -> u32 { self::shut::size(2u32) }"],
        ],
    ),
    (
        "near.prvb",
        &[
            &["pub struct Word { x: u32 }", "pub struct Word { x: u64 }"],
            &[
                "pub fn least(x: u32) -> u32 { x }",
                "pub fn least(x: u32) -> u32 { added(x) }",
                "pub fn least(x: u32, y: u32) -> u32 { x }",
            ],
            &[
                "fn added(x: u32) -> u32 { x }",
                "fn added(x: u32) -> u32 { 1u32 }",
            ],
            &[
                "pub logic fn far(n: Nat) -> Nat { n }",
                "pub logic fn far(n: Nat) -> Nat { further(n) }",
            ],
            &["logic fn further(n: Nat) -> Nat { n }"],
            &["", "fn uses() -> u32 { crate::shut::size(1u32) }"],
            &["", "fn other() {}"],
        ],
    ),
    (
        "shut/inner.prvb",
        &[
            &[
                "pub logic fn base(n: Nat) -> Nat { n }",
                "pub logic fn base(n: Nat) -> Nat { kept(n) }",
                "pub logic fn base(n: Nat) -> Nat { super::hidden(n) }",
            ],
            &["logic fn kept(n: Nat) -> Nat { n }"],
            &["", "fn other() {}"],
        ],
    ),
];

#[test]
fn edits_beside_a_spec_are_followed() {
    let mut package = Crate::new("beside");
    fs::create_dir_all(package.dir.join("shut")).unwrap();
    let mut texts = SPECS.map(|(path, parts)| {
        let first = parts.iter().map(|list| format!("{}\n", list[0]));
        (path, first.collect::<String>())
    });
    let mut resolve = |texts: &[(&str, String)]| {
        let files: Vec<_> = texts
            .iter()
            .map(|(path, text)| (*path, &text[..]))
            .collect();
        let (resolved, followed) = package.resolve(&files);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        followed
    };
    resolve(&texts);
    for (file, added, follows) in [
        (1, "fn new(x: u32) -> u32 { least(x) }\n", true),
        (1, "struct New { x: u32 }\n", true),
        // it sees what is private in the implementation
        (2, "fn new() {}\n", false),
        // above the spec in its file, and a change that the spec can see
        (0, "fn new() {}\n", true),
        (0, "struct Newer { x: u32 }\n", true),
    ] {
        texts[file].1.insert_str(0, added);
        assert_eq!(resolve(&texts), follows, "{added}");
    }
}

#[test]
fn random_edits_mean_the_same_as_a_fresh_resolution() {
    random_edits("random", &MODULES, 3000, 9);
}

#[test]
fn random_edits_beside_a_spec_mean_the_same() {
    random_edits("specs", &SPECS, 500, 6);
}

/// At least `tenths` of the edits are followed.
fn random_edits<const N: usize>(
    name: &str,
    modules: &[(&str, Choices<'_>); N],
    rounds: usize,
    tenths: usize,
) {
    let mut package = Crate::new(name);
    fs::create_dir_all(package.dir.join("shut")).unwrap();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let mut chosen = modules.map(|(_, choices)| vec![0; choices.len()]);
    let text = |file: usize, chosen: &[usize]| -> String {
        let parts = modules[file].1.iter().zip(chosen);
        parts.map(|(list, &i)| format!("{}\n", list[i])).collect()
    };
    let texts: Vec<_> = (0..modules.len()).map(|i| text(i, &chosen[i])).collect();
    let files = modules.iter().zip(&texts);
    let files: Vec<_> = files.map(|((path, _), text)| (*path, &text[..])).collect();
    let (resolved, _) = package.resolve(&files);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    drop(resolved);
    let (mut clean, mut followed) = (0, 0);
    let rounds = std::env::var("PROVERB_ROUNDS").map_or(rounds, |n| n.parse().unwrap());
    for _ in 0..rounds {
        let last = chosen.clone();
        for _ in 0..=random(3) {
            let file = random(modules.len());
            let part = random(chosen[file].len());
            chosen[file][part] = random(modules[file].1[part].len());
        }
        let texts: Vec<_> = (0..modules.len()).map(|i| text(i, &chosen[i])).collect();
        let files = modules.iter().zip(&texts);
        let files: Vec<_> = files.map(|((path, _), text)| (*path, &text[..])).collect();
        // The session compares what it follows with a fresh resolution.
        let (resolved, was_followed) = package.resolve(&files);
        followed += usize::from(was_followed);
        if resolved.errors() == 0 {
            clean += 1;
        } else {
            chosen = last;
        }
    }
    println!("{clean} of {rounds} without errors, {followed} followed");
    assert!(followed * 10 > rounds * tenths && clean * 4 > rounds);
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
fn function_generator_tracks_an_added_target_across_renumbering() {
    let mut package = Crate::new("generator-target");
    let initial = r#"use std::macros::{Fn, Name};
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
fn seed() -> u32 { 1u32 }
forward!("copy", seed);
fn call() -> u32 { copy() }
"#;
    let added = initial.replace(", seed);", ", other);") + "fn other() -> u32 { 7u32 }\n";
    for (text, target) in [
        (initial, "seed"),
        (added.as_str(), "other"),
        (initial, "seed"),
    ] {
        let (resolved, _) = package.resolve(&[("lib.prvb", text)]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let names = resolved.dump();
        // Both the written path and the generated call name this declaration.
        let binding = format!("{target} = function root::{target}");
        assert_eq!(names.matches(&binding).count(), 2, "{names}");
    }
}

#[test]
fn fixed_macro_binding_follows_edits_and_recovers() {
    let mut package = Crate::new("macro-binding");
    let source = "struct Expr<T> {}\n\
        macro fn id(e: Expr<u32>) -> Expr<u32> { `$e` }\n\
        fn caller(x: u32) -> u32 { id!(x) }\n\
        fn leaf() -> u32 { 0u32 }\n";
    for (old, new, name) in [
        ("0u32", "123u32", "leaf"),
        ("id!(x)", "id!(1u32)", "caller"),
    ] {
        let (start, _) = package.resolve(&[("lib.prvb", source)]);
        assert_eq!(start.errors(), 0, "{}", start.render());
        let before = start.body_revision().unwrap().clone();
        drop(start);
        let changed = source.replace(old, new);
        let (resolved, followed) = package.resolve(&[("lib.prvb", &changed)]);
        assert!(followed, "{name}");
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let revision = resolved.body_revision().unwrap();
        let bodies = revision.changes_since(&before).unwrap();
        assert_eq!(shown(&resolved, bodies), [name]);
    }
    for (old, new) in [("$e", "$missing"), ("id!(x)", "id!(missing)")] {
        let bad = source.replace(old, new);
        let (invalid, _) = package.resolve(&[("lib.prvb", &bad)]);
        assert_eq!(invalid.errors(), 1, "{}", invalid.render());
        assert!(invalid.render().contains("missing"));
        drop(invalid);
        let (restored, _) = package.resolve(&[("lib.prvb", source)]);
        assert_eq!(restored.errors(), 0, "{}", restored.render());
    }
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
        // A session that still shows the last revision resolves every name.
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
