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
        let loaded = session.load(&path, root, &cfg, sources).unwrap();
        assert_eq!(session.work().root, hit, "{enabled} {value}");
        assert_same(&loaded, read_crate(&path, root, "root", &cfg).unwrap());
    }
    fs::write(path.join("src/Proverb.toml"), "").unwrap();
    let sources = &mut FileSystem::new(&mut parser);
    assert!(session.load(&path, root, &cfg, sources).is_err());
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
        let loaded = session.load(&dir, root, &cfg, sources).unwrap();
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
        session.load(&dir, root, &cfg, sources)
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
}

impl Watched {
    fn write(&mut self, path: PathBuf, text: &str) {
        let old = self.parsed.get(&path);
        let text = match old {
            Some((old, parsed)) => old.reread(&parsed.tree, text.into()),
            None => text.into(),
        };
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
}

#[test]
fn an_edit_replaces_only_the_modules_of_its_file() {
    let name = format!("proverb-watched-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    fs::create_dir_all(dir.join("shapes")).unwrap();
    let dir = dir.canonicalize().unwrap();
    let (cfg, root) = (Configuration::default(), Path::new("lib.prvb"));
    let mut sources = Watched::default();
    let mut session = CrateSession::default();
    let lib = "mod plain; pub mod shapes; fn main() -> u32 { 1u32 }";
    let shapes =
        "mod round; mod inner { pub fn f() {} mod deep { fn g() {} } } fn h() -> u32 { 2u32 }";
    let mut last: Option<Rows> = None;
    // Each edit, how many modules it replaces, and whether it asks for paths.
    for (file, text, replaced, asks) in [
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
    ] {
        fs::write(dir.join(file), text).unwrap();
        sources.write(dir.join(file), text);
        if !dir.join(root).exists() {
            continue;
        }
        sources.asked = 0;
        let loaded = session.load(&dir, root, &cfg, &mut sources).unwrap();
        assert_eq!(sources.asked > 0, asks, "{file}: {text}");
        let same = |row| (last.iter().flat_map(|last| &**last)).any(|old| Arc::ptr_eq(old, row));
        let new = loaded.iter().filter(|row| !same(row)).count();
        assert_eq!(new, replaced, "{file}: {text}");
        assert_same(&loaded, read_crate(&dir, root, "root", &cfg).unwrap());
        last = Some(loaded);
    }
    fs::remove_dir_all(dir).unwrap();
}
