use proverb_resolve::{PackageSource, resolve, with_std};
use proverb_testkit::package_fixture::materialize;
use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

fn scratch(label: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "proverb-fixture-{label}-{}-{nonce}",
        std::process::id()
    ))
}

#[test]
fn virtual_tree_can_feed_the_existing_resolver() {
    let dir = scratch("resolve");
    let mut files = BTreeMap::from([
        (
            "app/src/main.prvb".into(),
            "fn main() { missing(); }\n".into(),
        ),
        (
            "app/scenario.txt".into(),
            "This is fixture metadata.\n".into(),
        ),
    ]);
    let entry = materialize(&dir, "app", &files).unwrap();
    let failed = resolve(with_std(vec![
        PackageSource::read_files(&entry, "app", &["src/main.prvb"]).unwrap(),
    ]));
    assert!(failed.errors() > 0 && failed.render().contains("missing"));
    assert_eq!(
        fs::read_to_string(entry.join("scenario.txt")).unwrap(),
        files["app/scenario.txt"]
    );
    assert_eq!(
        materialize(&dir, "app", &files).unwrap_err().kind(),
        ErrorKind::AlreadyExists
    );
    fs::remove_dir_all(&dir).unwrap();

    files.insert("app/src/main.prvb".into(), "fn main() {}\n".into());
    let entry = materialize(&dir, "app", &files).unwrap();
    let resolved = resolve(with_std(vec![
        PackageSource::read_files(&entry, "app", &["src/main.prvb"]).unwrap(),
    ]));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn invalid_inputs_are_rejected_before_creating_a_tree() {
    let dir = scratch("invalid");
    for bad in [
        "app/../escaped",
        "app//escaped",
        "app/a:native",
        "app/source.prvb/file",
    ] {
        let files = BTreeMap::from([
            ("app/source.prvb".into(), "fn main() {}".into()),
            (bad.into(), String::new()),
        ]);
        assert_eq!(
            materialize(&dir, "app", &files).unwrap_err().kind(),
            ErrorKind::InvalidInput,
            "{bad}"
        );
        assert!(!dir.exists());
    }
}
