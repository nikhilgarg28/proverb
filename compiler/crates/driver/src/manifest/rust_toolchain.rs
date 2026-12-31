//! Proverb's own Rust (`rust.toolchain`): the one version that this release
//! uses, downloaded when a program first needs it, into a folder of the
//! per-user cache. No other installed Rust is used or changed.

use super::{bad, script::cache_home};
use crate::pipeline::Result;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The one version of Rust that this release of Proverb uses.
pub const VERSION: &str = "1.101.0";
/// The folder of that version on Rust's own server.
const FROM: &str = "https://static.rust-lang.org/dist/2026-12-24";
const PARTS: [&str; 3] = ["rustc", "cargo", "rust-std"];
/// The SHA-256 of the archive of each part, from Rust's
/// `channel-rust-1.101.0.toml`. They change with `VERSION`.
const HASHES: [(&str, [&str; 3]); 4] = [
    (
        "aarch64-apple-darwin",
        [
            "0c596470f1666ff106db0f1b62d4b1e5dc7e98d4be8f021fafdbcd7844c1b6b1",
            "2ad3d4c41d9fef6d9624deae449940bfe8a4506e295bac6ede68b630a43235a6",
            "8a3fc16199a2e813da225c32db97f95b532933fadd78172784fc2fb8fda4d879",
        ],
    ),
    (
        "x86_64-apple-darwin",
        [
            "8d91e7adbff6cbdbdbe5e6a6520f1b6ac6296ed39e4bcb3d3372d6058b5111e3",
            "f53800a4532f73440b9371528cdc75131ba66f878b5e085f999d21bab70cb794",
            "bba247a662899582e62bef41e59aaa21d2d2bac51f23143add845464de280b6c",
        ],
    ),
    (
        "x86_64-unknown-linux-gnu",
        [
            "497c0839ffd7eefce34383e5f49b4eaed0d5b628f07dbf2d83949973210fae56",
            "ce12b77796b5b23e6acde90bf349c5b60784eafedbcbfbcf49c45de8b8335cdc",
            "fe004d41e7f51c02ab140c5f1e0ce0fbed7a35d616a5161db7d412411ac8e639",
        ],
    ),
    (
        "aarch64-unknown-linux-gnu",
        [
            "2a86197efb0e64a15d660a7ac3b0cd9692ce587dde46b312fa382ced6e815a80",
            "c7dba92f269b2f21f8fb0d3448c1eb2dbc09c00e898c4eada52cf97b3fe965db",
            "d6bdb326c46870974f3fdadc990a6ee6aeba72214a9c640d9a4b1025a5f8d9ee",
        ],
    ),
];

/// The folder of the Rust to use, and the platform that it runs on.
pub fn find(root: &Path, offline: bool) -> Result<(PathBuf, String)> {
    if let Some(folder) = std::env::var_os("PROVERB_RUST") {
        let folder = PathBuf::from(folder);
        let host = check(&folder).map_err(|why| {
            let mut failure = bad(
                root,
                format!("PROVERB_RUST is not a folder with Rust {VERSION}: {why}"),
            );
            failure.help = format!(
                "Without PROVERB_RUST, Proverb downloads its own Rust {VERSION}. To use an installed \
                 one, set it to what `rustc --print sysroot` prints."
            );
            failure
        })?;
        return Ok((folder, host));
    }
    let platform = format!(
        "{}-{}",
        std::env::consts::ARCH,
        match std::env::consts::OS {
            "macos" => "apple-darwin",
            "linux" => "unknown-linux-gnu",
            other => other,
        }
    );
    let home = cache_home(root)?.join("rust");
    let folder = home.join(format!("{VERSION}-{platform}"));
    if !folder.is_dir() {
        let refused = |why: &str| {
            let mut failure = bad(
                root,
                format!("this program uses Rust crates, which need Rust {VERSION}, and {why}"),
            );
            failure.help = "Set PROVERB_RUST to the folder of an installed one, which \
                            `rustc --print sysroot` prints."
                .into();
            failure
        };
        let Some((_, hashes)) = HASHES.iter().find(|(name, _)| *name == platform) else {
            return Err(refused(&format!("Proverb has no download for {platform}")));
        };
        if offline {
            return Err(refused("--offline forbids its download"));
        }
        eprintln!("Downloading Rust {VERSION} for the Rust crates of this program");
        install(&home, &folder, &platform, hashes, download)
            .map_err(|why| refused(&format!("its download failed: {why}")))?;
    }
    check(&folder).map_err(|why| {
        let mut failure = bad(&folder, format!("Proverb's own Rust doesn't run: {why}"));
        failure.help = "Remove this folder, and Proverb downloads it again.".into();
        failure
    })?;
    Ok((folder, platform))
}

/// The platform of the Rust in this folder, if it has the right version.
fn check(folder: &Path) -> std::result::Result<String, String> {
    let rustc = folder.join("bin/rustc");
    let output = Command::new(&rustc)
        .arg("-vV")
        .output()
        .map_err(|error| format!("{} doesn't run: {error}", rustc.display()))?;
    let said = String::from_utf8_lossy(&output.stdout);
    if said.split(' ').nth(1) != Some(VERSION) {
        let first = said.lines().next().unwrap_or("it says nothing");
        return Err(format!("{} is {first:?}", rustc.display()));
    }
    let host = said.lines().find_map(|line| line.strip_prefix("host: "));
    host.map(str::to_owned)
        .ok_or_else(|| "rustc names no host".into())
}

/// Put the parts together beside `folder`, and move them there at the end, so
/// that `folder` is never half made. Another process may do the same.
fn install(
    home: &Path,
    folder: &Path,
    platform: &str,
    hashes: &[&str; 3],
    get: impl Fn(&str, &Path) -> std::result::Result<(), String> + Sync,
) -> std::result::Result<(), String> {
    let said = |error: std::io::Error| error.to_string();
    fs::create_dir_all(home).map_err(said)?;
    let work = tempfile::Builder::new()
        .prefix(".download-")
        .tempdir_in(home)
        .map_err(said)?;
    let made = work.path().join("rust");
    fs::create_dir(&made).map_err(said)?;
    let name = |part: &str| format!("{part}-{VERSION}-{platform}.tar.gz");
    std::thread::scope(|scope| {
        let parts = PARTS.map(|part| {
            let archive = work.path().join(name(part));
            let get = &get;
            scope.spawn(move || get(&name(part), &archive))
        });
        parts
            .into_iter()
            .try_for_each(|part| part.join().expect("a download doesn't panic"))
    })?;
    // Nothing is unpacked before all of it is known to be right.
    for (part, hash) in PARTS.iter().zip(hashes) {
        let file = File::open(work.path().join(name(part))).map_err(said)?;
        let found = proverb_package::sha256_reader(file).map_err(said)?;
        if found != format!("sha256:{hash}") {
            return Err(format!("{} has {found}, not sha256:{hash}", name(part)));
        }
    }
    for part in PARTS {
        // An archive has `<name>/<component>/bin/..`, beside an installer.
        let output = Command::new("tar")
            .arg("-xzf")
            .arg(work.path().join(name(part)))
            .args(["--strip-components", "2", "-C"])
            .arg(&made)
            .stdin(Stdio::null())
            .output()
            .map_err(|error| format!("tar doesn't run: {error}"))?;
        if !output.status.success() {
            let why = String::from_utf8_lossy(&output.stderr);
            return Err(format!("tar can't unpack {}: {}", name(part), why.trim()));
        }
    }
    match fs::rename(&made, folder) {
        Err(error) if !folder.is_dir() => Err(error.to_string()),
        _ => Ok(()),
    }
}

fn download(name: &str, to: &Path) -> std::result::Result<(), String> {
    let output = Command::new("curl")
        .args(["-q", "--globoff", "--fail", "--silent", "--show-error"])
        .args([
            "--proto",
            "=https",
            "--retry",
            "3",
            "--connect-timeout",
            "30",
        ])
        // Give up when nearly nothing arrives for a minute.
        .args(["--speed-limit", "1000", "--speed-time", "60", "--output"])
        .arg(to)
        .args(["--", &format!("{FROM}/{name}")])
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("curl doesn't run: {error}"))?;
    if output.status.success() {
        return Ok(());
    }
    Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Archives as Rust's, each with one file, and their hashes.
    fn archives(folder: &Path) -> [String; 3] {
        PARTS.map(|part| {
            let top = format!("{part}-{VERSION}-here");
            let inside = folder.join(&top).join(part).join("bin");
            fs::create_dir_all(&inside).unwrap();
            fs::write(inside.join(part), part).unwrap();
            fs::write(folder.join(&top).join("install.sh"), "").unwrap();
            let archive = folder.join(format!("{top}.tar.gz"));
            let tar = Command::new("tar")
                .arg("-czf")
                .arg(&archive)
                .arg("-C")
                .args([folder, Path::new(&top)])
                .status()
                .unwrap();
            assert!(tar.success());
            let hash = proverb_package::sha256_reader(File::open(archive).unwrap()).unwrap();
            hash.trim_start_matches("sha256:").into()
        })
    }

    #[test]
    fn the_parts_come_together_only_if_all_are_right() {
        let from = tempfile::tempdir().unwrap();
        let hashes = archives(from.path());
        let home = tempfile::tempdir().unwrap();
        let folder = home.path().join("made");
        let copy = |name: &str, to: &Path| {
            let copied = fs::copy(from.path().join(name), to);
            copied.map(drop).map_err(|error| error.to_string())
        };
        let good = [&*hashes[0], &*hashes[1], &*hashes[2]];
        let bad = [good[0], good[1], good[0]];
        let why = install(home.path(), &folder, "here", &bad, copy).unwrap_err();
        assert!(
            why.contains("rust-std-") && why.contains("not sha256:"),
            "{why}"
        );
        let why = install(home.path(), &folder, "there", &good, copy).unwrap_err();
        assert!(why.contains("No such file"), "{why}");
        // Nothing stays of what failed.
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 0);

        install(home.path(), &folder, "here", &good, copy).unwrap();
        for part in PARTS {
            let file = folder.join("bin").join(part);
            assert_eq!(fs::read_to_string(file).unwrap(), part);
        }
        assert!(!folder.join("install.sh").exists());
        // A second process that comes later changes nothing.
        install(home.path(), &folder, "here", &good, copy).unwrap();
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 1);
    }

    #[test]
    fn every_hash_is_one() {
        for hash in HASHES.iter().flat_map(|(_, hashes)| hashes) {
            assert!(hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()));
        }
    }
}
