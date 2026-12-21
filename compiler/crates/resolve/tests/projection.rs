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
