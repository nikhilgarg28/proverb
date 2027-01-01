use proverb_resolve::organization::{
    CrateSession, FileSystem, OrganizedCrate, Rows, Sources, read_crate,
};
use proverb_syntax::configuration::{Atom, Configuration};
use proverb_syntax::{Parsed, SourceText, parse_module, reparse_module};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::{fs, io, sync::Arc};

/// Both hold the same modules.
fn assert_same(loaded: &Rows, fresh: OrganizedCrate) {
    let fresh = fresh.into_rows().1;
    assert_eq!(loaded.len(), fresh.len());
    for (a, b) in loaded.iter().zip(&fresh) {
        assert_eq!((&a.path, &a.text), (&b.path, &b.text));
        assert!(a.module == b.module, "{}", a.path);
        assert_eq!(a.parsed.ordinals, b.parsed.ordinals);
        assert_eq!(a.parsed.diags, b.parsed.diags);
        assert_eq!(a.parsed.tree.dump(&a.text), b.parsed.tree.dump(&b.text));
        let nodes = |parsed: &Parsed| {
            let nodes = parsed.tree.all();
            nodes.map(|n| (n.span(), n.end_index())).collect::<Vec<_>>()
        };
        assert_eq!(nodes(&a.parsed), nodes(&b.parsed));
    }
}

#[test]
fn configuration_and_filesystem_remain_inputs_to_a_reused_root() {
    let path = std::env::temp_dir().join(format!("proverb-projection-{}", std::process::id()));
    fs::create_dir_all(path.join("src")).unwrap();
    let root = Path::new("src/lib.prvb");
    let mut prior = None;
    let mut session = CrateSession::default();
    let mut parser = |_: &Path, text: &SourceText| {
        let tree = prior
            .as_ref()
            .and_then(|(source, tree): &(String, _)| reparse_module(source, tree, text))
            .unwrap_or_else(|| parse_module(text));
        prior = Some((text.to_string(), tree.clone()));
        tree
    };
    let flag = Atom::Flag("test".into());
    let mut cfg = Configuration {
        declared: [flag.clone()].into(),
        enabled: Default::default(),
    };
    let text = "#[cfg(test)] fn a() -> u32 { 10u32 } fn a() -> u32 { 20u32 }";
    for (enabled, value, hit) in [
        (false, "10u32", false),
        (false, "11u32", true),
        (true, "11u32", false),
        (true, "12u32", true),
        (true, "121u32", true),
        (true, "let x = 4u32; x", true),
        (true, "a()", true),
        (true, "pub(self) use self::a; a()", false),
        (true, "a()", false),
        (true, "fn inner() -> u32 { 3u32 } inner()", false),
        (true, "1u32", false),
        (false, "1234u32", false),
        (false, "1u32", true),
    ] {
        cfg.enabled = if enabled {
            [flag.clone()].into()
        } else {
            Default::default()
        };
        fs::write(path.join(root), text.replace("10u32", value)).unwrap();
        let sources = &mut FileSystem::new(&mut parser);
        let loaded = session.load(&path, root, &cfg, sources, 1).unwrap();
        assert_eq!(session.work().root, hit, "{enabled} {value}");
        assert_same(&loaded, read_crate(&path, root, "root", &cfg).unwrap());
    }
    fs::write(path.join("src/Proverb.toml"), "").unwrap();
    let sources = &mut FileSystem::new(&mut parser);
    assert!(session.load(&path, root, &cfg, sources, 1).is_err());
    assert!(!session.work().root);
    fs::remove_dir_all(path).unwrap();
}

#[test]
fn external_projection_tracks_contents_configuration_and_module_context() {
    let dir = std::env::temp_dir().join(format!(
        "proverb-external-projection-{}",
        std::process::id()
    ));
    let root = Path::new("lib.prvb");
    let leaf = dir.join("helpers.prvb");
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join(root), "mod helpers;").unwrap();
    let text = "#[cfg(test)] pub fn gated() {} pub fn helper() -> u32 { 10u32 }";
    fs::write(&leaf, text).unwrap();
    let mut session = CrateSession::default();
    let mut trees = std::collections::BTreeMap::new();
    let mut parser = |_: &Path, text: &SourceText| {
        trees
            .entry(text.to_string())
            .or_insert_with(|| parse_module(text))
            .clone()
    };
    let flag = Atom::Flag("test".into());
    let mut cfg = Configuration {
        declared: [flag.clone()].into(),
        enabled: Default::default(),
    };
    let mut previous = None;
    for (step, hit) in [false, true, false, true, false, true, false, true]
        .into_iter()
        .enumerate()
    {
        match step {
            1 => fs::write(dir.join(root), "  pub mod helpers;").unwrap(),
            2 => {
                cfg.enabled.insert(flag.clone());
            }
            4 => fs::write(&leaf, text.replace("10u32", "11u32")).unwrap(),
            6 => fs::write(dir.join(root), "#[path = \"helpers.prvb\"] mod renamed;").unwrap(),
            _ => {}
        }
        let sources = &mut FileSystem::new(&mut parser);
        let loaded = session.load(&dir, root, &cfg, sources, 1).unwrap();
        let work = session.work();
        let expected = (usize::from(hit), usize::from(!hit));
        assert_eq!((work.same, work.changed), expected, "step {step}");
        assert_same(&loaded, read_crate(&dir, root, "root", &cfg).unwrap());
        let selected = &loaded[1].parsed;
        let ordinals = selected.ordinals.as_ref().unwrap();
        if hit {
            assert!(Arc::ptr_eq(previous.as_ref().unwrap(), ordinals));
        }
        previous = Some(ordinals.clone());
    }

    fs::write(
        dir.join(root),
        "#[path = \"helpers.prvb\"] mod renamed; #[path = \"helpers.prvb\"] mod renamed;",
    )
    .unwrap();
    let mut load = || {
        let sources = &mut FileSystem::new(&mut parser);
        session.load(&dir, root, &cfg, sources, 1)
    };
    assert!(load().is_err());
    fs::write(dir.join(root), "mod helpers;").unwrap();
    fs::write(&leaf, "mod nested;").unwrap();
    fs::create_dir_all(dir.join("helpers")).unwrap();
    let nested = dir.join("helpers/nested.prvb");
    fs::write(&nested, "pub fn f() {}").unwrap();
    assert_eq!(load().unwrap().len(), 3);
    fs::remove_file(nested).unwrap();
    assert!(load().is_err());
    fs::remove_dir_all(dir).unwrap();
}

/// Texts in memory that say when a path begins to mean something else.
#[derive(Default)]
struct Watched {
    texts: BTreeMap<PathBuf, SourceText>,
    parsed: BTreeMap<PathBuf, (SourceText, Parsed)>,
    answers: u64,
    asked: usize,
    /// The files in the order of their new texts, for a source that keeps
    /// track of them.
    written: Option<Vec<PathBuf>>,
}

impl Watched {
    fn write(&mut self, path: PathBuf, text: &str) {
        let old = self.parsed.get(&path);
        let text = match old {
            Some((old, parsed)) => old.reread(&parsed.tree, text.into()),
            None => text.into(),
        };
        if let Some(written) = &mut self.written {
            written.push(path.clone());
        }
        let known = self.texts.insert(path, text).is_some();
        self.answers += u64::from(!known);
    }
}

impl Sources for Watched {
    fn canonical(&mut self, path: &Path) -> io::Result<PathBuf> {
        self.asked += 1;
        let missing = || io::Error::from(io::ErrorKind::NotFound);
        let known = self.texts.contains_key(path);
        known.then(|| path.to_owned()).ok_or_else(missing)
    }
    fn exists(&mut self, path: &Path) -> io::Result<bool> {
        self.asked += 1;
        Ok(self.texts.contains_key(path))
    }
    fn read(&mut self, file: &Path) -> io::Result<SourceText> {
        Ok(self.texts[file].clone())
    }
    fn parse(&mut self, file: &Path, text: &SourceText) -> Parsed {
        let old = self.parsed.get(file);
        let parsed = old
            .and_then(|(old, parsed)| proverb_syntax::reparse_revision(old, parsed, text))
            .unwrap_or_else(|| parse_module(text));
        if parsed.diags.is_empty() {
            let revision = (text.clone(), parsed.clone());
            self.parsed.insert(file.to_owned(), revision);
        }
        parsed
    }
    fn answers(&mut self) -> Option<u64> {
        Some(self.answers)
    }
    fn texts(&mut self) -> Option<u64> {
        self.written.as_ref().map(|files| files.len() as u64)
    }
    fn changed(&mut self, since: u64) -> Option<Vec<PathBuf>> {
        Some(self.written.as_ref()?[since as usize..].to_vec())
    }
}

/// Write one file after the other in a crate and load it each time: what it
/// holds, how many modules that replaces, and whether it asks for paths.
fn assert_edits(name: &str, edits: &[(&str, &str, usize, bool)]) {
    assert_edits_from(name, edits, Watched::default());
    let written = Some(Vec::new());
    let sources = Watched {
        written,
        ..Watched::default()
    };
    assert_edits_from(name, edits, sources);
}

fn assert_edits_from(name: &str, edits: &[(&str, &str, usize, bool)], mut sources: Watched) {
    let dir = std::env::temp_dir().join(format!("proverb-{name}-{}", std::process::id()));
    fs::create_dir_all(dir.join("shapes")).unwrap();
    let dir = dir.canonicalize().unwrap();
    let (cfg, root) = (Configuration::default(), Path::new("lib.prvb"));
    let mut session = CrateSession::default();
    let mut last: Option<Rows> = None;
    for &(file, text, replaced, asks) in edits {
        fs::write(dir.join(file), text).unwrap();
        sources.write(dir.join(file), text);
        if !dir.join(root).exists() {
            continue;
        }
        sources.asked = 0;
        let loaded = session.load(&dir, root, &cfg, &mut sources, 1).unwrap();
        let fresh = read_crate(&dir, root, "root", &cfg).unwrap();
        assert_same(&loaded, fresh);
        assert_eq!(sources.asked > 0, asks, "{file}: {text}");
        let same = |row| (last.iter().flat_map(|last| &**last)).any(|old| Arc::ptr_eq(old, row));
        let new = loaded.iter().filter(|row| !same(row)).count();
        assert_eq!(new, replaced, "{file}: {text}");
        last = Some(loaded);
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_edit_replaces_only_the_modules_of_its_file() {
    let lib = "mod plain; pub mod shapes; fn main() -> u32 { 1u32 }";
    let shapes =
        "mod round; mod inner { pub fn f() {} mod deep { fn g() {} } } fn h() -> u32 { 2u32 }";
    let edits = [
        ("plain.prvb", "fn one() -> u32 { 1u32 }", 1, true),
        (
            "shapes/round.prvb",
            "pub fn area() -> u32 { 3u32 }",
            1,
            true,
        ),
        ("shapes.prvb", shapes, 3, true),
        ("lib.prvb", lib, 6, true),
        ("plain.prvb", "fn one() -> u32 { 100u32 }", 1, false),
        (
            "plain.prvb",
            "fn one() -> u32 { 100u32 } fn two() {}",
            1,
            false,
        ),
        // the modules that a file declares move with their declarations
        ("lib.prvb", &format!("// {lib}\n{lib}"), 3, false),
        ("lib.prvb", &lib.replace("1u32", "17u32"), 3, false),
        ("shapes.prvb", &shapes.replace("2u32", "20u32"), 3, false),
        ("shapes.prvb", &format!("fn k() {{}} {shapes}"), 4, false),
        // an error, another one, and the end of both
        ("plain.prvb", "fn one( -> u32 { 100u32 }", 1, false),
        (
            "shapes/round.prvb",
            "pub fn area() -> u32 { 4u32 }",
            2,
            false,
        ),
        ("plain.prvb", "fn one() -> u32 { 100u32 }", 1, false),
        // other modules, or the same ones seen elsewhere
        ("lib.prvb", &lib.replace("pub mod", "mod"), 2, true),
        ("shapes/flat.prvb", "fn flat() {}", 0, true),
        (
            "shapes.prvb",
            &shapes.replace("mod inner", "mod flat; mod inner"),
            5,
            true,
        ),
        ("shapes.prvb", shapes, 3, true),
    ];
    assert_edits("watched", &edits);
}

#[test]
fn an_edit_beside_a_spec_replaces_only_the_modules_of_its_file() {
    // Two of its blocks are not loaded: one has no spec, one comes second.
    let lib = "mod plain; spec mod s; impl mod s { fn f() {} mod deep { fn g() {} } } \
               impl mod t { fn t() {} } impl mod s { fn again() {} } fn main() -> u32 { 1u32 }";
    // The block that names the file of its spec is not loaded.
    let twice = "mod plain; spec mod s; #[path = \"s.prvb\"] impl mod s; fn main() -> u32 { 1u32 }";
    let edits = [
        ("plain.prvb", "fn one() -> u32 { 1u32 }", 1, true),
        ("s.prvb", "fn f();", 1, true),
        ("lib.prvb", lib, 7, true),
        ("s.prvb", "// f\nfn f();", 1, false),
        ("lib.prvb", &lib.replace("1u32", "17u32"), 5, false),
        ("lib.prvb", &format!("// {lib}\n{lib}"), 7, false),
        ("lib.prvb", lib, 7, false),
        // an error, another edit, and the end of the error
        ("s.prvb", "fn f(;", 1, false),
        ("plain.prvb", "fn one() -> u32 { 2u32 }", 2, false),
        ("s.prvb", "fn f();", 1, false),
        // other blocks
        (
            "lib.prvb",
            &lib.replace("impl mod t", "spec mod t"),
            5,
            true,
        ),
        ("lib.prvb", &lib.replace("spec mod s; ", ""), 4, true),
        ("lib.prvb", twice, 3, true),
        ("lib.prvb", &twice.replace("1u32", "17u32"), 2, false),
        ("lib.prvb", &format!("// {twice}\n{twice}"), 4, false),
        ("s.prvb", "// f\nfn f();", 1, false),
    ];
    assert_edits("watched-spec", &edits);
}

#[test]
fn a_load_that_looks_ahead_gives_the_same_modules_and_errors() {
    let name = format!("proverb-ahead-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    fs::create_dir_all(dir.join("a/deep")).unwrap();
    let write = |file: &str, text: &str| fs::write(dir.join(file), text).unwrap();
    let lib = "mod a; mod b { mod c; #[path = \"d.prvb\"] mod d; } \
               #[path = \"shared.prvb\"] mod one; #[path = \"shared.prvb\"] mod two; \
               spec mod s; impl mod s { fn f() {} } fn main() {}";
    write("lib.prvb", lib);
    write("a.prvb", "mod deep; pub fn a() {}");
    write("a/deep/mod.prvb", "mod last;");
    write("a/deep/last.prvb", "fn last() {}");
    fs::create_dir_all(dir.join("b")).unwrap();
    write("b/c.prvb", "fn c() {}");
    write("b/d.prvb", "fn d() {}");
    write("shared.prvb", "fn shared() {}");
    write("s.prvb", "fn f();");
    let (cfg, root) = (Configuration::default(), Path::new("lib.prvb"));
    let mut parsed: Vec<PathBuf> = vec![];
    let mut load = |threads| {
        parsed.clear();
        let sources = &mut FileSystem::new(|file: &Path, text: &SourceText| {
            parsed.push(file.to_owned());
            parse_module(text)
        });
        let rows = CrateSession::default().load(&dir, root, &cfg, sources, threads);
        (rows.map_err(|e| e.to_string()), parsed.clone())
    };
    let fresh = || read_crate(&dir, root, "root", &cfg);
    let (rows, files) = load(4);
    assert_same(&rows.unwrap(), fresh().unwrap());
    // The file of two modules is selected for each of them.
    let mut files = files;
    files.sort();
    let twice = files.windows(2).filter(|two| two[0] == two[1]);
    assert_eq!(twice.count(), 1, "{files:?}");
    assert_eq!(files.len(), 9);

    // What is wrong is found in order, whatever a later file says.
    for (file, text) in [
        ("lib.prvb", lib.replace("mod a;", "mod a; mod gone;")),
        ("lib.prvb", lib.replace("mod a;", "mod a; mod a;")),
        ("a.prvb", "mod deep; mod gone;".into()),
        (
            "a/deep/last.prvb",
            "#[path = \"../deep/mod.prvb\"] mod again;".into(),
        ),
        (
            "a/deep/last.prvb",
            "#[path = \"/x.prvb\"] mod again;".into(),
        ),
        (
            "shared.prvb",
            "#[path = \"../../outside.prvb\"] mod outside;".into(),
        ),
        ("s.prvb", "#[path = \"s.prvb\"] mod inner;".into()),
    ] {
        let before = fs::read_to_string(dir.join(file)).unwrap();
        write(file, &text);
        let expected = fresh().err().expect(&text).to_string();
        for threads in [1, 4] {
            assert_eq!(load(threads).0.err().as_ref(), Some(&expected), "{text}");
        }
        write(file, &before);
    }
    fs::remove_dir_all(dir).unwrap();
}
