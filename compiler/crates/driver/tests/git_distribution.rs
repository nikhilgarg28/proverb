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

    fn command(&self, args: &[&str], offline: bool) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
        command
            .current_dir(&self.app)
            .env("PATH", &self.path)
            .env("PROVERB_TEST_GIT", &self.git)
            .env("PROVERB_TEST_REPO", &self.repo)
            .env("PROVERB_TEST_DISCOVERY", self.root.join("discovery.toml"))
            .env("PROVERB_TEST_NET_LOG", self.root.join("network"))
            .env("PROVERB_TEST_OFFLINE", if offline { "1" } else { "0" })
            .args(args);
        command
    }

    fn run(&self, args: &[&str], offline: bool) -> Output {
        self.command(args, offline).output().unwrap()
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
fn simultaneous_checkouts_share_the_first_published_source_selection() {
    let w = Fixture::new();
    let commit = w.release(CODEC, "1.0.0", 17, false);
    w.git(&["tag", "codec/v1.0.0"]);
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1\" }}"
    ));
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn value() -> u32 { codec::value() }",
    );
    let start = || {
        w.command(&["check", "--threads", "1"], false)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap()
    };
    let one = start();
    let two = start();
    ok(one.wait_with_output().unwrap());
    ok(two.wait_with_output().unwrap());
    assert!(w.lock().contains(&commit));
    // One ref inventory and one commit transfer, even with two resolvers.
    assert_eq!(
        fs::read_to_string(w.root.join("network"))
            .unwrap()
            .lines()
            .count(),
        2
    );
}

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

    // A clean checkout may get the pinned commit online, but frozen replay
    // must never use the network to fill an empty cache.
    fs::remove_dir_all(w.app.join("target/proverb-cache/git")).unwrap();
    fails(w.run(&["check", "--frozen"], true), "offline cache");
    assert_eq!(network, fs::read(w.root.join("network")).unwrap());
    ok(w.run(&["run", "--locked", "--backend", "c"], false));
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

#[test]
fn patches_are_root_candidates_and_do_not_replace_snapshots() {
    let w = Fixture::new();
    let first = w.release(CODEC, "1.0.0", 10, false);
    w.git(&["tag", "codec/v1.0.0"]);
    let requirements = format!(
        "release = {{ package = {CODEC:?}, version = \"^1\" }}\n         fixed = {{ package = {CODEC:?}, rev = {first:?} }}",
    );
    w.manifest(&requirements);
    write(
        &w.app,
        "src/main.prvb",
        "fn main() -> u32 { if release::value() == fixed::value() { 0u32 } else { 1u32 } }",
    );
    ok(w.run(&["check"], false));
    let before = w.lock();
    write(
        &w.root,
        "fork/Proverb.toml",
        format!("[package]\nname = \"fork\"\nidentity = {CODEC:?}\nversion = \"1.5.0\"\n",),
    );
    write(
        &w.root,
        "fork/src/lib.prvb",
        "pub fn value() -> u32 { 15u32 }",
    );
    let patched = format!(
        "{requirements}\n[patch.\"https://github.com/acme/toolkit.git\"]\n         candidate = {{ package = {CODEC:?}, path = \"../fork\" }}",
    );
    w.manifest(&patched);
    let output = ok(w.run(&["check", "--frozen"], true));
    assert!(String::from_utf8_lossy(&output.stderr).contains("patch `candidate`"));
    assert_eq!(before, w.lock());

    ok(w.run(&["update"], false));
    let after = w.lock();
    assert!(
        after.contains(&first)
            && after.contains("../fork/Proverb.toml")
            && after.contains("label = \"candidate\"")
    );
    write(
        &w.app,
        "src/main.prvb",
        "fn main() -> u32 { if release::value() == 15u32 && fixed::value() == 10u32 { 0u32 } else { 1u32 } }",
    );
    ok(w.run(&["run", "--frozen", "--backend", "c"], true));
    assert_eq!(after, w.lock());

    write(
        &w.root,
        "fork/Proverb.toml",
        "[package]\nname = \"fork\"\nidentity = \"foreign.example.test/other\"\nversion = \"1.5.0\"\n",
    );
    fails(
        w.run(&["check", "--locked"], true),
        "patch must declare identity",
    );
    assert_eq!(after, w.lock());
}

#[test]
fn git_patch_asserts_its_snapshot_version_and_retains_the_old_commit() {
    let w = Fixture::new();
    let original = w.release(CODEC, "1.0.0", 10, false);
    w.git(&["tag", "codec/v1.0.0"]);
    let replacement = w.release(CODEC, "1.0.0", 42, false);
    w.git(&["branch", "replacement"]);
    w.manifest(&format!(
        "release = {{ package = {CODEC:?}, version = \"^1\" }}\n         [patch.\"https://github.com/acme/toolkit.git\"]\n         fix = {{ package = {CODEC:?}, git = \"https://source.example.test/toolkit.git\",                   subdirectory = \"codec\", branch = \"replacement\", version = \"^1\" }}",
    ));
    write(
        &w.app,
        "src/main.prvb",
        "fn main() -> u32 { if release::value() == 42u32 { 0u32 } else { 1u32 } }",
    );
    ok(w.run(&["run", "--backend", "c"], false));
    let lock = w.lock();
    assert!(lock.contains(&replacement) && !lock.contains(&original));
    assert!(lock.contains("repository = \"https://github.com/acme/toolkit.git\""));
    w.git(&["branch", "-f", "replacement", &original]);
    ok(w.run(&["run", "--frozen", "--backend", "c"], true));
    assert_eq!(lock, w.lock());
}

#[test]
fn resolver_backtracks_when_a_newer_releases_transitive_pin_conflicts() {
    let w = Fixture::new();
    let base = "github.com/acme/toolkit/base";
    for version in ["1.0.0", "1.1.0"] {
        write(
            &w.repo,
            "base/Proverb.toml",
            format!("[package]\nname = \"base\"\nidentity = {base:?}\nversion = {version:?}\n",),
        );
        write(
            &w.repo,
            "base/src/lib.prvb",
            "pub fn value() -> u32 { 10u32 }",
        );
        w.commit();
        w.git(&["tag", &format!("base/v{version}")]);
    }
    let mut codec = Vec::new();
    for version in ["1.0.0", "1.1.0"] {
        write(
            &w.repo,
            "codec/Proverb.toml",
            format!(
                "[package]\nname = \"codec\"\nidentity = {CODEC:?}\nversion = {version:?}\n             [dependencies]\nbase = {{ package = {base:?}, version = \"={version}\" }}",
            ),
        );
        write(
            &w.repo,
            "codec/src/lib.prvb",
            "pub fn value() -> u32 { base::value() }",
        );
        codec.push(w.commit());
        w.git(&["tag", &format!("codec/v{version}")]);
    }
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1\" }}\n         base = {{ package = {base:?}, version = \"=1.0.0\" }}",
    ));
    write(
        &w.app,
        "src/main.prvb",
        "fn main() -> u32 { if codec::value() == base::value() { 0u32 } else { 1u32 } }",
    );
    ok(w.run(&["run", "--backend", "c"], false));
    let lock = w.lock();
    assert!(lock.contains(&codec[0]) && !lock.contains(&codec[1]));
    ok(w.run(&["run", "--frozen", "--backend", "c"], true));
}

#[test]
fn fetched_source_cannot_read_untracked_paths_or_links() {
    let w = Fixture::new();
    w.release(CODEC, "1.0.0", 10, false);
    write(
        &w.repo,
        "codec/Proverb.toml",
        format!(
            "[package]\nname = \"codec\"\nidentity = {CODEC:?}\nversion = \"1.0.0\"\n\
         [dependencies]\nexternal = {{ path = \"../../outside\" }}",
        ),
    );
    w.commit();
    w.manifest(&format!(
        "codec = {{ package = {CODEC:?}, branch = \"main\" }}"
    ));
    write(
        &w.app,
        "src/lib.prvb",
        "pub fn value() -> u32 { codec::value() }",
    );
    fails(
        w.run(&["check"], false),
        "tracked package in the same Git snapshot",
    );
    assert!(!w.app.join("Proverb.lock").exists());

    std::os::unix::fs::symlink("../../outside", w.repo.join("codec/link")).unwrap();
    w.commit();
    fails(
        w.run(&["check"], false),
        "unsupported tracked link or submodule",
    );
    assert!(!w.app.join("Proverb.lock").exists());
}

#[test]
fn dependency_editor_resolves_git_packages_and_keeps_existing_locks_on_failure() {
    let f = Fixture::new();
    let selected = f.release(CODEC, "1.0.0", 42, false);
    f.git(&["tag", "codec/v1.0.0"]);
    f.manifest("");
    write(
        &f.app,
        "src/lib.prvb",
        "pub fn answer() -> u32 { wire::value() }",
    );
    ok(f.run(&["add", &format!("{CODEC}@1"), "--rename", "wire"], false));
    let manifest = fs::read_to_string(f.app.join("Proverb.toml")).unwrap();
    assert!(manifest.contains(&format!("package = {CODEC:?}")));
    assert!(manifest.contains("version = \"1\""));
    let lock = f.lock();
    assert!(lock.contains(&selected));
    ok(f.run(&["check", "--frozen"], true));
    let failed = f.run(&["add", "wire@99", "--offline"], true);
    assert!(!failed.status.success());
    assert_eq!(f.lock(), lock);
    assert_eq!(
        fs::read_to_string(f.app.join("Proverb.toml")).unwrap(),
        manifest
    );
}

#[test]
fn a_git_release_approval_checks_the_selected_version_even_with_a_lock() {
    let f = Fixture::new();
    f.release(CODEC, "1.4.2", 42, false);
    write(
        &f.repo,
        "codec/src/lib.prvb",
        r#"
import c "time.h" { trusted "matches the documented clock interface" fn clock() -> i64; }
pub fn value() -> u32 { 42u32 }
"#,
    );
    f.commit();
    f.git(&["tag", "codec/v1.4.2"]);
    f.manifest(&format!(
        "codec = {{ package = {CODEC:?}, version = \"^1.4\", trusted = \"=1.4.2\" }}"
    ));
    write(
        &f.app,
        "src/lib.prvb",
        "pub fn value() -> u32 { codec::value() }",
    );
    ok(f.run(&["check"], false));
    ok(f.run(&["check", "--frozen"], true));

    write(
        &f.repo,
        "codec/Proverb.toml",
        format!("[package]\nname = \"codec\"\nidentity = {CODEC:?}\nversion = \"1.4.3\"\n"),
    );
    f.commit();
    f.git(&["tag", "codec/v1.4.3"]);
    ok(f.run(&["update"], false));
    fails(
        f.run(&["check", "--frozen"], true),
        "does not cover resolved version 1.4.3",
    );
    ok(f.run(&["add", "codec", "--trusted", "^1.4", "--offline"], true));
    ok(f.run(&["check", "--frozen"], true));
}
