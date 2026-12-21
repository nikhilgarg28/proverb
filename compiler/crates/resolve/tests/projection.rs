use proverb_resolve::organization::{RootProjection, read_crate};
use proverb_syntax::configuration::{Atom, Configuration};
use proverb_syntax::{parse_module, reparse_module};
use std::{fs, path::Path};

#[test]
fn configuration_and_filesystem_remain_inputs_to_a_reused_root() {
    let path = std::env::temp_dir().join(format!("proverb-projection-{}", std::process::id()));
    fs::create_dir_all(path.join("src")).unwrap();
    let root = Path::new("src/lib.prvb");
    let mut prior = None;
    let mut session = RootProjection::default();
    let mut parser = |_: &Path, text: &str| {
        let tree = prior
            .as_ref()
            .and_then(|(source, tree): &(String, _)| reparse_module(source, tree, text))
            .unwrap_or_else(|| parse_module(text));
        prior = Some((text.to_owned(), tree.clone()));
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
        let a = session
            .read(&path, root, "root", &cfg, &mut parser)
            .unwrap();
        assert_eq!(session.reused(), hit, "{enabled} {value}");
        let b = read_crate(&path, root, "root", &cfg).unwrap();
        assert_eq!(a.source.files, b.source.files);
        assert!(a.modules == b.modules);
        for (left, right) in a.parsed.iter().zip(b.parsed.iter()) {
            assert!(left.diags.is_empty() && right.diags.is_empty());
            assert_eq!(left.ordinals, right.ordinals);
            let source = &a.source.files[0].1;
            assert_eq!(left.tree.dump(source), right.tree.dump(source));
            assert!(
                left.tree
                    .all()
                    .map(|n| (n.span(), n.end_index()))
                    .eq(right.tree.all().map(|n| (n.span(), n.end_index())))
            );
        }
    }
    fs::write(path.join("src/Proverb.toml"), "").unwrap();
    assert!(
        session
            .read(&path, root, "root", &cfg, &mut parser)
            .is_err()
    );
    assert!(!session.reused());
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
    let mut session = RootProjection::default();
    let mut trees = std::collections::BTreeMap::new();
    let mut parser = |_: &Path, text: &str| {
        trees
            .entry(text.to_owned())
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
        let actual = session.read(&dir, root, "root", &cfg, &mut parser).unwrap();
        let clean = read_crate(&dir, root, "root", &cfg).unwrap();
        assert_eq!(
            session.external_work(),
            (usize::from(hit), usize::from(!hit)),
            "step {step}"
        );
        assert!(actual.modules == clean.modules);
        assert_eq!(actual.source.files, clean.source.files);
        let selected = &actual.parsed[1];
        assert!(selected.diags.is_empty());
        assert_eq!(selected.ordinals, clean.parsed[1].ordinals);
        let source = &actual.source.files[1].1;
        assert_eq!(
            selected.tree.dump(source),
            clean.parsed[1].tree.dump(source)
        );
        let ordinals = selected.ordinals.as_ref().unwrap();
        if hit {
            assert!(std::sync::Arc::ptr_eq(previous.as_ref().unwrap(), ordinals));
        }
        previous = Some(ordinals.clone());
    }

    fs::write(
        dir.join(root),
        "#[path = \"helpers.prvb\"] mod renamed; #[path = \"helpers.prvb\"] mod renamed;",
    )
    .unwrap();
    assert!(session.read(&dir, root, "root", &cfg, &mut parser).is_err());
    fs::write(dir.join(root), "mod helpers;").unwrap();
    fs::write(&leaf, "mod nested;").unwrap();
    fs::create_dir_all(dir.join("helpers")).unwrap();
    let nested = dir.join("helpers/nested.prvb");
    fs::write(&nested, "pub fn f() {}").unwrap();
    let loaded = session.read(&dir, root, "root", &cfg, &mut parser).unwrap();
    assert_eq!(loaded.modules.len(), 3);
    fs::remove_file(nested).unwrap();
    assert!(session.read(&dir, root, "root", &cfg, &mut parser).is_err());
    fs::remove_dir_all(dir).unwrap();
}
