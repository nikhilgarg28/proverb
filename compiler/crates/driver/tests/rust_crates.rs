//! Rust crates listed in `Proverb.toml` (RFC 0228). Every crate here is a
//! folder of the test, so Cargo needs no network.

use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LOCK: &str = "app/Proverb.lock";

struct Fixture(tempfile::TempDir);

impl Fixture {
    fn new(dependencies: &str) -> Self {
        let fixture = Self(tempfile::tempdir().unwrap());
        fixture.package("app", dependencies);
        fixture
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.path().join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn read(&self, file: &str) -> String {
        fs::read_to_string(self.0.path().join(file)).unwrap()
    }

    /// A Proverb package.
    fn package(&self, name: &str, dependencies: &str) {
        let manifest = format!("[package]\nname = \"{name}\"\n\n{dependencies}");
        self.write(&format!("{name}/Proverb.toml"), &manifest);
        self.write(
            &format!("{name}/src/lib.prvb"),
            "pub fn one() -> u32 { 1 }\n",
        );
    }

    /// A Rust crate in a folder of its own.
    fn rust(&self, folder: &str, name: &str, more: &str) {
        let manifest = format!(
            "[package]\nname = \"{name}\"\nversion = \"1.2.0\"\nedition = \"2024\"\n{more}"
        );
        self.write(&format!("{folder}/Cargo.toml"), &manifest);
        self.write(&format!("{folder}/src/lib.rs"), "");
    }

    fn check(&self, flags: &[&str]) -> Output {
        self.command(flags)
            .env("PROVERB_RUST", sysroot())
            .output()
            .unwrap()
    }

    fn command(&self, flags: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
        command
            .args(["check", "--lib"])
            .args(flags)
            .current_dir(self.0.path().join("app"))
            .env("CARGO_NET_OFFLINE", "true");
        command
    }

    fn accepts(&self, flags: &[&str]) {
        let output = self.check(flags);
        assert!(output.status.success(), "{}", said(&output));
    }

    fn refuses(&self, flags: &[&str], why: &str) {
        let output = self.check(flags);
        assert!(!output.status.success(), "accepted, but expected: {why}");
        assert!(
            said(&output).contains(why),
            "expected {why:?} in:\n{}",
            said(&output)
        );
    }
}

fn said(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr)
}

fn sysroot() -> String {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(rustc)
        .args(["--print", "sysroot"])
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")))
        .output()
        .unwrap();
    String::from_utf8(output.stdout).unwrap().trim().into()
}

#[test]
fn a_listed_crate_is_locked_in_proverb_lock() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    f.accepts(&[]);
    let lock = f.read(LOCK);
    assert!(
        lock.contains("name = \"helpers\"\nversion = \"1.2.0\""),
        "{lock}"
    );
    assert!(
        !lock.contains(f.0.path().to_str().unwrap()),
        "a path of this computer: {lock}"
    );
    // The second build changes nothing, and so may be locked.
    f.accepts(&["--frozen"]);
    assert_eq!(f.read(LOCK), lock);
}

#[test]
fn locked_forbids_a_change() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    f.accepts(&[]);
    let lock = f.read(LOCK);
    // As an older Proverb would have left it: the rest is right.
    let (proverb, _) = lock.split_once("[cargo]").unwrap();
    f.write(LOCK, proverb);
    f.refuses(&["--locked"], "Proverb.lock has no Rust crates yet");
    f.accepts(&[]);
    assert_eq!(f.read(LOCK), lock);
    // A change in the Rust crate alone.
    f.rust(
        "app/rust",
        "helpers",
        "\n[dependencies]\nother = { path = \"../other\" }\n",
    );
    f.rust("app/other", "other", "");
    f.refuses(&["--locked"], "--locked forbids a change");
    assert_eq!(f.read(LOCK), lock);
    f.accepts(&[]);
    assert!(f.read(LOCK).contains("name = \"other\""));
    // Without Rust crates nothing of Cargo's stays.
    f.package("app", "");
    f.accepts(&[]);
    assert!(!f.read(LOCK).contains("cargo"));
}

#[test]
fn every_scope_may_list_crates() {
    let f = Fixture::new(
        "[dependencies.rust]\nshared = { path = \"shared\" }\n\
         [dev-dependencies.rust]\ntests-only = { path = \"tests-only\" }\n\
         [target.'cfg(windows)'.dependencies.rust]\nwindows-only = { path = \"windows-only\" }\n\
         [[bin]]\nname = \"tool\"\npath = \"src/tool.prvb\"\n\
         [bin.dependencies.rust]\ntool-only = { path = \"tool-only\" }\n",
    );
    f.write("app/src/tool.prvb", "fn main() -> u32 { 0 }\n");
    let names = ["shared", "tests-only", "windows-only", "tool-only"];
    for name in names {
        f.rust(&format!("app/{name}"), name, "");
    }
    f.accepts(&[]);
    for name in names {
        assert!(
            f.read(LOCK).contains(&format!("name = \"{name}\"")),
            "{name}"
        );
    }
    let member = |name: &str| f.read(&format!("app/target/proverb-cache/rust/{name}/Cargo.toml"));
    assert!(member("proverb-app").contains("[dev-dependencies.tests-only]"));
    assert!(member("proverb-app").contains("[target.\"cfg(windows)\".dependencies.windows-only]"));
    assert!(!member("proverb-app").contains("tool-only"));
    assert!(member("proverb-app-bin-tool").contains("[dependencies.tool-only]"));
}

#[test]
fn a_crate_is_listed_once_for_one_target() {
    let f = Fixture::new(
        "[dependencies.rust]\nhelpers = { path = \"rust\" }\n\
         [lib.dependencies.rust]\nhelpers = { path = \"rust\" }\n",
    );
    f.rust("app/rust", "helpers", "");
    f.refuses(
        &[],
        "Rust crate `helpers` occurs in both unconditional tables",
    );
}

#[test]
fn packages_share_one_resolution() {
    let f = Fixture::new(
        "[dependencies]\nnear = { path = \"../near\", trusted = \"1\" }\n\
         [dependencies.rust]\nhelpers = { path = \"../helpers\" }\n",
    );
    f.package(
        "near",
        "version = \"1.0.0\"\n[dependencies.rust]\nhelpers = { path = \"../helpers\", version = \"1\" }\n",
    );
    f.rust("helpers", "helpers", "");
    f.accepts(&[]);
    assert_eq!(f.read(LOCK).matches("name = \"helpers\"").count(), 1);
    assert!(!f.0.path().join("near/Proverb.lock").exists());

    f.package(
        "near",
        "version = \"1.0.0\"\n[dependencies.rust]\nhelpers = { path = \"../helpers\", version = \"2\" }\n",
    );
    let output = f.check(&[]);
    assert!(!output.status.success());
    // Cargo's own words name the package that asked.
    assert!(
        said(&output).contains("helpers") && said(&output).contains("proverb-near"),
        "{}",
        said(&output)
    );
}

#[test]
fn a_workspace_may_define_the_crate() {
    let f = Fixture::new("");
    f.rust(
        "app/rust",
        "helpers",
        "\n[features]\nfast = []\nsmall = []\n",
    );
    f.write(
        "app/Proverb.toml",
        "[workspace]\nmembers = [\"inner\"]\n\
         [workspace.dependencies.rust]\nhelpers = { path = \"rust\", features = [\"fast\"] }\n",
    );
    f.package("app/inner", "");
    f.write(
        "app/inner/Proverb.toml",
        "[package]\nname = \"inner\"\n\
         [dependencies.rust]\nhelpers = { workspace = true, features = [\"small\"] }\n",
    );
    f.accepts(&["--package", "inner"]);
    let member = f.read("app/target/proverb-cache/rust/proverb-inner/Cargo.toml");
    assert!(
        member.contains("features = [\"fast\", \"small\"]"),
        "{member}"
    );
    assert!(!f.0.path().join("app/inner/Proverb.lock").exists());
}

#[test]
fn crates_that_cannot_be_used_are_refused() {
    let listed = "[dependencies.rust]\nhelpers = { path = \"rust\" }\n";
    let f = Fixture::new(listed);
    f.rust("app/rust", "helpers", "rust-version = \"1.9999\"\n");
    f.refuses(&[], "the Rust crate `helpers` needs Rust 1.9999");
    f.rust("app/rust", "helpers", "rust-version = \"1.85\"\n");
    f.accepts(&[]);

    f.rust(
        "app/rust",
        "helpers",
        "\n[dependencies]\nfar = { path = \"../far\" }\n",
    );
    f.rust("app/far", "far", "rust-version = \"1.9999\"\n");
    f.refuses(&[], "`helpers` needs Rust 1.9999 through `far`");

    f.rust("app/rust", "helpers", "\n[lib]\nproc-macro = true\n");
    f.refuses(&[], "the Rust crate `helpers` has only macros");

    f.rust("app/rust", "helpers", "");
    fs::rename(
        f.0.path().join("app/rust/src/lib.rs"),
        f.0.path().join("app/rust/src/main.rs"),
    )
    .unwrap();
    f.refuses(&[], "the Rust crate `helpers` has no library");
}

#[test]
fn a_mistake_in_an_entry_is_named() {
    let entry = |text: &str| Fixture::new(&format!("[dependencies.rust]\nhelpers = {text}\n"));
    entry("{ path = \"none\" }").refuses(&[], "the Rust crate `helpers`: ");
    entry("{ path = \"/none\" }").refuses(&[], "must be relative to its manifest");
    entry("1").refuses(&[], "needs a version or a table, as in Cargo.toml");
    entry("{ version = \"1\", optional = true }").refuses(&[], "`optional`");
    entry("{ workspace = true }").refuses(&[], "dependency inheritance needs a workspace");
    Fixture::new("[dependencies]\nrust = \"1\"\n").refuses(&[], "is a table of Rust crates");
}

#[test]
fn the_version_of_rust_is_checked() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    let empty = tempfile::tempdir().unwrap();
    let without = |arguments: &[&str]| {
        let mut command = f.command(arguments);
        command.env_remove("PROVERB_RUST");
        command.env("PROVERB_CACHE_DIR", empty.path());
        command.output().unwrap()
    };
    let output = without(&["--offline"]);
    assert!(!output.status.success());
    assert!(
        said(&output).contains("--offline forbids its download"),
        "{}",
        said(&output)
    );
    let mut other = f.command(&[]);
    let output = other.env("PROVERB_RUST", empty.path()).output().unwrap();
    assert!(!output.status.success());
    assert!(
        said(&output).contains("PROVERB_RUST is not a folder with Rust 1."),
        "{}",
        said(&output)
    );
    // A program without Rust crates needs no Rust.
    f.package("app", "");
    let output = without(&[]);
    assert!(output.status.success(), "{}", said(&output));
}

#[test]
fn rust_is_built_for_the_target_of_the_program() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    // The installed Rust, with the standard library for this machine only.
    let ours = tempfile::tempdir().unwrap();
    let from = PathBuf::from(sysroot());
    let host = Command::new(from.join("bin/rustc"))
        .arg("-vV")
        .output()
        .unwrap();
    let host = String::from_utf8(host.stdout).unwrap();
    let host = host.lines().find_map(|line| line.strip_prefix("host: "));
    let std = Path::new("lib/rustlib").join(host.unwrap());
    fs::create_dir_all(ours.path().join("lib/rustlib")).unwrap();
    for part in [Path::new("bin"), &std] {
        symlink(from.join(part), ours.path().join(part)).unwrap();
    }
    let run = |options: &[&str]| {
        let mut command = f.command(options);
        command.env("PROVERB_RUST", ours.path()).output().unwrap()
    };
    let output = run(&[]);
    assert!(output.status.success(), "{}", said(&output));
    for (options, why) in [
        (
            ["--target", "riscv64gc-unknown-linux-gnu"],
            "has no standard library for riscv64gc-unknown-linux-gnu",
        ),
        (["--pointer-width", "32"], "without --pointer-width"),
    ] {
        let output = run(&options);
        let said = said(&output);
        assert!(!output.status.success(), "{options:?} was accepted: {said}");
        assert!(said.contains(why), "{said}");
    }
}

#[test]
fn cargo_runs_on_the_crates_of_the_program() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    let cargo = |arguments: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
        command.arg("cargo").args(arguments);
        command.current_dir(f.0.path().join("app"));
        command.env("PROVERB_RUST", sysroot());
        command.env("CARGO_NET_OFFLINE", "true").output().unwrap()
    };
    let tree = cargo(&["tree", "--prefix", "none"]);
    assert!(tree.status.success(), "{}", said(&tree));
    assert!(said(&tree).contains("helpers v"), "{}", said(&tree));

    // Cargo's lock file is the newer one after this, and Proverb.lock follows.
    let before = f.read(LOCK);
    f.rust("app/below", "below", "");
    let manifest = "app/rust/Cargo.toml";
    f.write(
        manifest,
        &format!(
            "{}\n[dependencies]\nbelow = {{ path = \"../below\" }}\n",
            f.read(manifest)
        ),
    );
    let update = cargo(&["update"]);
    assert!(update.status.success(), "{}", said(&update));
    assert!(!before.contains("\"below\"") && f.read(LOCK).contains("\"below\""));
    f.accepts(&["--locked"]);

    // Cargo's own refusal, and commands that aren't for this.
    assert_eq!(cargo(&["update", "--nonsense"]).status.code(), Some(1));
    let build = cargo(&["build"]);
    assert_eq!(build.status.code(), Some(2));
    assert!(
        said(&build).contains("takes `tree` or `update`"),
        "{}",
        said(&build)
    );
}

#[test]
fn std_is_a_switch_and_does_not_change_the_lock() {
    let f = Fixture::new("");
    f.accepts(&[]);
    let before = f.read(LOCK);
    f.package("app", "[dependencies.rust]\nstd = true\n");
    f.accepts(&["--frozen"]);
    assert_eq!(f.read(LOCK), before);
    assert!(
        !f.0.path()
            .join("app/target/proverb-cache/rust/Cargo.toml")
            .exists()
    );
    f.package(
        "app",
        "[dependencies.rust]\nstd = true\n[lib.dependencies.rust]\nstd = true\n",
    );
    f.accepts(&["--frozen"]);
    f.package(
        "app",
        "[target.'cfg(unix)'.dev-dependencies.rust]\nstd = true\n",
    );
    f.accepts(&["--frozen"]);
    assert_eq!(f.read(LOCK), before);
    for value in [
        "false",
        "\"1\"",
        "{ workspace = true }",
        "{ package = \"helpers\" }",
    ] {
        f.package("app", &format!("[dependencies.rust]\nstd = {value}\n"));
        f.refuses(&[], "std = true");
    }
}

#[test]
fn std_and_a_listed_crate_can_share_a_table() {
    let f = Fixture::new("[dependencies.rust]\nhelpers = { path = \"rust\" }\n");
    f.rust("app/rust", "helpers", "");
    f.accepts(&[]);
    let before = f.read(LOCK);
    f.package(
        "app",
        "[dependencies.rust]\nhelpers = { path = \"rust\" }\nstd = true\n",
    );
    f.accepts(&["--frozen"]);
    assert_eq!(f.read(LOCK), before);
}

#[test]
fn only_an_active_std_switch_needs_rust() {
    let f = Fixture::new(
        "[dev-dependencies.rust]\nstd = true\n\
        [target.'cfg(windows)'.dependencies.rust]\nstd = true\n",
    );
    let without_rust = || {
        f.command(&["--offline"])
            .env("PROVERB_RUST", f.0.path())
            .output()
            .unwrap()
    };
    let output = without_rust();
    assert!(output.status.success(), "{}", said(&output));
    for text in [
        "use rust::std::vec::Vec;",
        "pub type Bytes = rust::std::vec::Vec<u8>;",
    ] {
        f.write("app/src/lib.prvb", text);
        let output = without_rust();
        let why = said(&output);
        assert!(!output.status.success());
        for expected in [
            "std = true",
            "[dependencies.rust]",
            "[dev-dependencies.rust]",
        ] {
            assert!(why.contains(expected), "{why}");
        }
        assert!(!why.contains("PROVERB_RUST"), "{why}");
    }
    f.package("app", "[dependencies.rust]\nstd = true\n");
    let output = without_rust();
    assert!(
        !output.status.success() && said(&output).contains("PROVERB_RUST"),
        "{}",
        said(&output)
    );
    f.package(
        "app",
        "[target.thumbv7em-none-eabi.dependencies.rust]\nstd = true\n",
    );
    let output = without_rust();
    assert!(output.status.success(), "{}", said(&output));
    f.refuses(
        &["--target", "thumbv7em-none-eabi"],
        "Rust has no standard library for thumbv7em-none-eabi",
    );
}

#[test]
fn approving_std_does_not_turn_it_on_for_the_caller() {
    let f = Fixture::new("[dependencies]\nnear = { path = \"../near\" }\n");
    f.package(
        "near",
        "version = \"1.0.0\"\n[dependencies.rust]\nstd = true\n",
    );
    f.refuses(&[], "needs a `trusted` approval for version 1.0.0");
    f.package(
        "app",
        "[dependencies]\nnear = { path = \"../near\", trusted = \"=1.0.0\" }\n",
    );
    f.accepts(&[]);
    f.write("app/src/lib.prvb", "pub use rust::std::vec::Vec;\n");
    f.refuses(&[], "std = true");
}

/// Exercise Cargo, both generated packages and name resolution on machines
/// without rustc-dev. Only rustc's description of the requested item is fixed.
#[test]
fn a_std_only_view_exports_the_prelude_and_keeps_proverbs_std() {
    use std::os::unix::fs::PermissionsExt;
    let f = Fixture::new("[dependencies.rust]\nstd = true\n");
    f.write(
        "app/src/lib.prvb",
        "pub use rust::std::time::Stamp;\npub use rust::prelude::Rust;\n",
    );
    let wrapper = f.0.path().join("describe");
    f.write(
        "describe",
        r#"#!/bin/sh
set -eu
case "$*" in
  *"--crate-name proverb_rust_names"*)
    grep -qx 'use std::time::Stamp' "$PROVERB_BRIDGE_USED"
    root="$PROVERB_BRIDGE_TO/proverb/src"
    mkdir -p "$root/rust_std"
    printf 'pub mod rust_std;\nuse std::perm::Abort;\npub type Rust = Abort;\n' > "$root/lib.prvb"
    echo 'pub mod time;' > "$root/rust_std/mod.prvb"
    echo 'pub struct Stamp {}' > "$root/rust_std/time.prvb"
    : > "$PROVERB_BRIDGE_TO/generic.txt"
    ;;
esac
exec "$@"
"#,
    );
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    let run = || {
        f.command(&["--offline"])
            .env("PROVERB_RUST", sysroot())
            .env("PROVERB_RUST_BRIDGE", &wrapper)
            .output()
            .unwrap()
    };
    let output = run();
    assert!(output.status.success(), "{}", said(&output));
    f.write(
        "app/src/lib.prvb",
        "pub use rust::std::time::Stamp;\npub use rust::rust_std::time::Stamp as Old;\n",
    );
    let output = run();
    assert!(
        !output.status.success() && said(&output).contains("rust_std"),
        "{}",
        said(&output)
    );
}
