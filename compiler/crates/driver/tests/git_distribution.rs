#![cfg(unix)]
//! Real repositories with hermetic URL transport. The CLI still authorizes
//! the production HTTPS addresses and exercises Git and the on-disk lock.
use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use toml::{Table, Value};

struct Fixture {
    root: PathBuf,
    repo: PathBuf,
    app: PathBuf,
    path: OsString,
    git: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "proverb-distribution-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&root).unwrap();
        let repo = root.join("upstream");
        let app = root.join("app");
        let bin = root.join("bin");
        fs::create_dir(&repo).unwrap();
        fs::create_dir(&app).unwrap();
        fs::create_dir(&bin).unwrap();
        let system = std::env::var_os("PATH").unwrap();
        let git = std::env::split_paths(&system)
            .map(|path| path.join("git"))
            .find(|path| path.is_file())
            .unwrap();
        write(
            &bin,
            "git",
            r#"#!/bin/bash
args=()
for arg; do
  case "$arg" in
    https://github.com/acme/toolkit.git|https://source.example.test/toolkit.git)
      if [[ "$PROVERB_TEST_OFFLINE" == 1 ]]; then
        printf 'Git network requested in an offline test\n' >&2
        exit 97
      fi
      printf '%s\n' "$arg" >> "$PROVERB_TEST_NET_LOG"
      args+=("$PROVERB_TEST_REPO")
      ;;
    *) args+=("$arg");;
  esac
done
exec "$PROVERB_TEST_GIT" -c protocol.file.allow=always "${args[@]}"
"#,
        );
        write(
            &bin,
            "curl",
            r#"#!/bin/bash
if [[ "$PROVERB_TEST_OFFLINE" == 1 ]]; then
  printf 'Discovery requested in an offline test\n' >&2
  exit 97
fi
printf '%s\n' "${!#}" >> "$PROVERB_TEST_NET_LOG"
cat "$PROVERB_TEST_DISCOVERY"
printf '\n200'
"#,
        );
        for wrapper in ["git", "curl"] {
            fs::set_permissions(bin.join(wrapper), fs::Permissions::from_mode(0o755)).unwrap();
        }
        let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(&system)))
            .unwrap();
        let fixture = Self {
            root,
            repo,
            app,
            path,
            git,
        };
        fixture.git(&["init", "--quiet", "--initial-branch=main"]);
        fixture
    }

    fn git(&self, args: &[&str]) -> String {
        let output = Command::new(&self.git)
            .current_dir(&self.repo)
            .args([
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.test",
            ])
            .args(args)
            .output()
            .unwrap();
        String::from_utf8(ok(output).stdout)
            .unwrap()
            .trim()
            .to_owned()
    }

    fn commit(&self) -> String {
        self.git(&["add", "."]);
        self.git(&["commit", "--quiet", "-m", "release fixture"]);
        self.git(&["rev-parse", "HEAD"])
    }

    fn release(&self, identity: &str, version: &str, number: u32, sibling: bool) -> String {
        let deps = if sibling {
            "[dependencies]\nbase = { path = \"../base\" }\n"
        } else {
            ""
        };
        let answer = if sibling {
            "base::value()".into()
        } else {
            format!("{number}u32")
        };
        write(
            &self.repo,
            "codec/Proverb.toml",
            format!(
                "[package]\nname = \"codec\"\nidentity = {identity:?}\nversion = {version:?}\n{deps}",
            ),
        );
        write(
            &self.repo,
            "codec/src/lib.prvb",
            format!("pub fn value() -> u32 {{ {answer} }}"),
        );
        if sibling {
            write(
                &self.repo,
                "base/Proverb.toml",
                "[package]\nname = \"base\"\nidentity = \"github.com/acme/toolkit/base\"\nversion = \"1.0.0\"\n",
            );
            write(
                &self.repo,
                "base/src/lib.prvb",
                format!("pub fn value() -> u32 {{ {number}u32 }}"),
            );
        }
        self.commit()
    }

    fn run(&self, args: &[&str], offline: bool) -> Output {
        Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(&self.app)
            .env("PATH", &self.path)
            .env("PROVERB_TEST_GIT", &self.git)
            .env("PROVERB_TEST_REPO", &self.repo)
            .env("PROVERB_TEST_DISCOVERY", self.root.join("discovery.toml"))
            .env("PROVERB_TEST_NET_LOG", self.root.join("network"))
            .env("PROVERB_TEST_OFFLINE", if offline { "1" } else { "0" })
            .args(args)
            .output()
            .unwrap()
    }

    fn manifest(&self, dependencies: &str) {
        write(
            &self.app,
            "Proverb.toml",
            format!("[package]\nname = \"app\"\n[dependencies]\n{dependencies}\n"),
        );
    }

    fn lock(&self) -> String {
        fs::read_to_string(self.app.join("Proverb.lock")).unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = fs::remove_dir_all(&self.root);
        } else {
            eprintln!("kept Git distribution fixture at {}", self.root.display());
        }
    }
}

fn write(root: &Path, file: &str, value: impl AsRef<[u8]>) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, value).unwrap();
}

fn ok(output: Output) -> Output {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn fails(output: Output, expected: &str) {
    assert!(!output.status.success(), "unexpected success");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(expected),
        "wanted {expected:?}, got {stderr}"
    );
}

const CODEC: &str = "github.com/acme/toolkit/codec";

#[test]
fn locks_a_nested_release_and_its_sibling_across_moved_tags() {
    let w = Fixture::new();
    let commit = w.release(CODEC, "1.2.3", 17, true);
    w.git(&["tag", "-a", "codec/v1.2.3", "-m", "nested release"]);
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1\" }}"
    ));
    write(
        &w.app,
        "src/main.prvb",
        "fn main() -> u32 { if codec::value() == 17u32 { 0u32 } else { 1u32 } }",
    );
    fails(
        w.run(&["check", "--locked"], true),
        "--locked needs an existing Proverb.lock",
    );
    ok(w.run(&["run", "--backend", "c"], false));
    let lock = w.lock();
    assert!(lock.contains("version = 1"));
    assert!(lock.contains(&format!("git+https://github.com/acme/toolkit.git#{commit}")));
    assert!(lock.contains("subdirectory = \"base\""));
    assert!(lock.contains("subdirectory = \"codec\""));
    assert!(lock.contains("checksum = \"sha256:"));
    assert!(!lock.contains(&*w.root.to_string_lossy()));

    w.release(CODEC, "1.2.3", 99, true);
    w.git(&["tag", "-f", "codec/v1.2.3"]);
    let network = fs::read(w.root.join("network")).unwrap();
    ok(w.run(&["run", "--frozen", "--backend", "c"], true));
    ok(w.run(&["run", "--locked", "--backend", "c"], true));
    assert_eq!(network, fs::read(w.root.join("network")).unwrap());
    assert_eq!(lock, w.lock());

    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^2\" }}"
    ));
    fails(
        w.run(&["check", "--frozen"], true),
        "Proverb.lock needs to change",
    );
    assert_eq!(lock, w.lock());
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1\" }}"
    ));

    let mut corrupt: Table = lock.parse().unwrap();
    for package in corrupt.get_mut("package").unwrap().as_array_mut().unwrap() {
        if package.get("subdirectory").and_then(Value::as_str) == Some("codec") {
            package.as_table_mut().unwrap().insert(
                "checksum".into(),
                Value::String(format!("sha256:{}", "0".repeat(64))),
            );
        }
    }
    write(&w.app, "Proverb.lock", corrupt.to_string());
    fails(
        w.run(&["check", "--frozen"], true),
        "Git source checksum mismatch",
    );
    write(&w.app, "Proverb.lock", &lock);

    let locator = "https://github.com/acme/toolkit.git";
    let cache_key = proverb_package::sha256(locator.as_bytes()).replace(':', "-");
    let checkout = w
        .app
        .join("target/proverb-cache/git/snapshots")
        .join(cache_key)
        .join(commit);
    write(&checkout, "codec/src/injected.prvb", "fn extra() {}");
    fails(
        w.run(&["check", "--frozen"], true),
        "cached Git snapshot differs",
    );
}

#[test]
fn resolution_is_portable_and_covers_inactive_edges() {
    let mut w = Fixture::new();
    let first = w.release(CODEC, "1.0.0", 10, false);
    w.git(&["tag", "codec/v1.0.0"]);
    let next = w.release(CODEC, "2.0.0", 20, false);
    w.git(&["tag", "codec/v2.0.0"]);
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn answer() -> u32 { one::value() }",
    );
    let manifest = format!(
        "[package]\nname = \"app\"\n[dependencies]\none = {{ package = {CODEC:?}, version = \"^1\" }}\n         [target.'cfg(any())'.dependencies]\nother = {{ package = {CODEC:?}, version = \"^2\" }}\n",
    );
    write(&w.app, "Proverb.toml", &manifest);
    ok(w.run(&["check"], false));
    let lock = w.lock();
    assert!(lock.contains(&first) && lock.contains(&next) && lock.contains("cfg(any())"));
    let moved = w.root.join("relocated");
    fs::rename(&w.app, &moved).unwrap();
    w.app = moved;
    ok(w.run(&["check", "--frozen"], true));
    assert_eq!(lock, w.lock());

    write(&w.app, "Proverb.toml", manifest.replace("^2", "^1"));
    fails(
        w.run(&["check", "--locked"], true),
        "Proverb.lock needs to change",
    );
    assert_eq!(lock, w.lock());
    write(&w.app, "Proverb.toml", &manifest);
    fs::remove_file(w.app.join("Proverb.lock")).unwrap();
    ok(w.run(&["check", "--offline"], true));
    assert_eq!(lock, w.lock());

    write(
        &w.app,
        "Proverb.lock",
        lock.replace("version = 1", "version = 999"),
    );
    fails(
        w.run(&["check", "--frozen"], true),
        "unsupported Proverb.lock version",
    );
}

#[test]
fn update_refreshes_the_root_lock_without_compiling() {
    let w = Fixture::new();
    let first = w.release(CODEC, "1.0.0", 10, false);
    w.git(&["tag", "codec/v1.0.0"]);
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1\" }}"
    ));
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn read() -> u32 { codec::value() }",
    );
    ok(w.run(&["check"], false));
    let before = w.lock();
    assert!(before.contains(&first));
    let newer = w.release(CODEC, "1.1.0", 11, false);
    w.git(&["tag", "codec/v1.1.0"]);
    ok(w.run(&["check"], true));
    assert_eq!(before, w.lock());

    write(
        &w.app,
        "src/lib.prvb",
        "this source is deliberately incomplete",
    );
    ok(w.run(&["update"], false));
    let after = w.lock();
    assert!(after.contains(&newer) && !after.contains(&first));
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn read() -> u32 { codec::value() }",
    );
    ok(w.run(&["check", "--frozen"], true));
    assert_eq!(after, w.lock());
}

#[test]
fn independent_domain_discovery_has_exact_identity_and_locator() {
    let w = Fixture::new();
    let identity = "owner.example.test/codec";
    let commit = w.release(identity, "1.0.0", 27, false);
    let record = format!(
        "version = 1\nidentity = {identity:?}\ngit = \"https://source.example.test/toolkit.git\"\nsubdirectory = \"codec\"\n"
    );
    write(
        &w.root,
        "discovery.toml",
        record.replace(identity, "owner.example.test/other"),
    );
    w.manifest(&format!(
        "selected = {{ package = {identity:?}, branch = \"main\" }}"
    ));
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn read() -> u32 { selected::value() }",
    );
    fails(
        w.run(&["check"], false),
        "discovery must authorize the exact package identity",
    );
    assert!(!w.app.join("Proverb.lock").exists());
    write(&w.root, "discovery.toml", &record);
    ok(w.run(&["check"], false));
    assert!(w.lock().contains(&format!(
        "git+https://source.example.test/toolkit.git#{commit}"
    )));
    assert!(
        fs::read_to_string(w.root.join("network"))
            .unwrap()
            .contains("https://owner.example.test/.well-known/proverb/v1/codec.toml")
    );
    fs::remove_file(w.root.join("discovery.toml")).unwrap();
    ok(w.run(&["check", "--frozen"], true));
    w.manifest(&format!("selected = {{ package = {identity:?}, git = \"https://wrong.example.test/codec.git\", branch = \"main\" }}"));
    fails(
        w.run(&["check", "--offline"], true),
        "explicit Git locator disagrees",
    );
}
