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
/// The SHA-256 of the archives of rustc and Cargo, from Rust's
/// `channel-rust-1.101.0.toml`, for the platforms that Proverb runs on.
/// They change with `VERSION`.
const HASHES: [(&str, [&str; 2]); 4] = [
    (
        "aarch64-apple-darwin",
        [
            "0c596470f1666ff106db0f1b62d4b1e5dc7e98d4be8f021fafdbcd7844c1b6b1",
            "2ad3d4c41d9fef6d9624deae449940bfe8a4506e295bac6ede68b630a43235a6",
        ],
    ),
    (
        "x86_64-apple-darwin",
        [
            "8d91e7adbff6cbdbdbe5e6a6520f1b6ac6296ed39e4bcb3d3372d6058b5111e3",
            "f53800a4532f73440b9371528cdc75131ba66f878b5e085f999d21bab70cb794",
        ],
    ),
    (
        "x86_64-unknown-linux-gnu",
        [
            "497c0839ffd7eefce34383e5f49b4eaed0d5b628f07dbf2d83949973210fae56",
            "ce12b77796b5b23e6acde90bf349c5b60784eafedbcbfbcf49c45de8b8335cdc",
        ],
    ),
    (
        "aarch64-unknown-linux-gnu",
        [
            "2a86197efb0e64a15d660a7ac3b0cd9692ce587dde46b312fa382ced6e815a80",
            "c7dba92f269b2f21f8fb0d3448c1eb2dbc09c00e898c4eada52cf97b3fe965db",
        ],
    ),
];
/// The same of `rust-std`, for every platform that it exists for.
const STD: &str = include_str!("rust_std.txt");

fn std_hash(platform: &str) -> Option<&'static str> {
    let mut lines = STD.lines().filter_map(|line| line.split_once(' '));
    lines
        .find(|(name, _)| *name == platform)
        .map(|(_, hash)| hash)
}

/// The folder of the Rust to use, and the platform that it runs on.
/// It has the standard library for `target` too.
pub fn find(root: &Path, target: &str, offline: bool) -> Result<(PathBuf, String)> {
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
        if !has_std(&folder, target) {
            let mut failure = bad(
                root,
                format!("the Rust in PROVERB_RUST has no standard library for {target}"),
            );
            failure.help = format!(
                "`rustup target add {target}` adds it, or unset PROVERB_RUST and Proverb downloads its own."
            );
            return Err(failure);
        }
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
    let no_std = |target: &str| refused(&format!("Rust has no standard library for {target}"));
    let get = |parts: &[(&str, &str, &str)], add: &dyn Fn(&Path) -> std::io::Result<()>| {
        if offline {
            return Err(refused("--offline forbids its download"));
        }
        install(&home, parts, add, download)
            .map_err(|why| refused(&format!("its download failed: {why}")))
    };
    if !folder.is_dir() {
        let Some((_, [rustc, cargo])) = HASHES.iter().find(|(name, _)| *name == platform) else {
            return Err(refused(&format!("Proverb has no download for {platform}")));
        };
        let std = std_hash(&platform).ok_or_else(|| no_std(&platform))?;
        let parts = [rustc, cargo, std];
        let parts: Vec<_> = PARTS.iter().zip(parts).collect();
        let parts: Vec<_> = parts
            .iter()
            .map(|(part, hash)| (**part, &*platform, *hash))
            .collect();
        if !offline {
            eprintln!("Downloading Rust {VERSION} for the Rust crates of this program");
        }
        get(&parts, &|made| place(made, &folder))?;
    }
    if !has_std(&folder, target) {
        let hash = std_hash(target).ok_or_else(|| no_std(target))?;
        if !offline {
            eprintln!("Downloading Rust's standard library for {target}");
        }
        let inside = Path::new("lib/rustlib").join(target);
        get(&[("rust-std", target, hash)], &|made| {
            place(&made.join(&inside), &folder.join(&inside))
        })?;
    }
    check(&folder).map_err(|why| {
        let mut failure = bad(&folder, format!("Proverb's own Rust doesn't run: {why}"));
        failure.help = "Remove this folder, and Proverb downloads it again.".into();
        failure
    })?;
    Ok((folder, platform))
}

/// Only source output needs rustfmt. An explicit installation is read-only.
/// The hashes are the rustfmt-preview tar.gz entries of the same manifest.
pub fn for_output(root: &Path, target: &str, offline: bool) -> Result<PathBuf> {
    let (folder, host) = find(root, target, offline)?;
    let formatter = folder.join("bin/rustfmt");
    if formatter.is_file() {
        return Ok(folder);
    }
    let failure = |why: &str| {
        crate::pipeline::Failure::new(
            903,
            format!(
                "Rust {VERSION} in {} has no rustfmt: {why}",
                folder.display()
            ),
            "Set PROVERB_RUST to the matching toolchain with rustfmt. Use `rustc --print sysroot` to find its folder.",
        )
    };
    if std::env::var_os("PROVERB_RUST").is_some() {
        return Err(failure("Proverb leaves PROVERB_RUST unchanged"));
    }
    if offline {
        return Err(failure("--offline forbids its download"));
    }
    let hash = match host.as_str() {
        "aarch64-apple-darwin" => {
            "3a0967deb1adb34069cd307fbc5245bf7fbe1db02f46600b40677190ff1ed557"
        }
        "x86_64-apple-darwin" => "c64d061650360b68f9f73da80880abc637af5a08ab2b239af0f9caf43dc69500",
        "aarch64-unknown-linux-gnu" => {
            "2380c97a2469c7425f60dc1b8152387a2e7ffa7da122c601475b6eeed2b3c5ae"
        }
        "x86_64-unknown-linux-gnu" => {
            "9f5b985781dcd828f56d578375a1fd236c29d2b409b1aea447ca553dd5f5b2cd"
        }
        _ => return Err(failure("no download for this host")),
    };
    install(
        &folder,
        &[("rustfmt", &host, hash)],
        |made| fs::rename(made.join("bin/rustfmt"), &formatter),
        download,
    )
    .map_err(|why| failure(&why))?;
    Ok(folder)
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

fn has_std(folder: &Path, target: &str) -> bool {
    folder.join("lib/rustlib").join(target).is_dir()
}

/// Move what is made to where it belongs, unless another process was faster.
fn place(made: &Path, to: &Path) -> std::io::Result<()> {
    match fs::rename(made, to) {
        Err(error) if !to.is_dir() => Err(error),
        _ => Ok(()),
    }
}

/// Unpack parts, each with its platform and hash, into one new folder below
/// `home`, and give that to `add`, so that nothing is ever half made.
fn install(
    home: &Path,
    parts: &[(&str, &str, &str)],
    add: impl Fn(&Path) -> std::io::Result<()>,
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
    let name =
        |(part, platform, _): &(&str, &str, &str)| format!("{part}-{VERSION}-{platform}.tar.gz");
    std::thread::scope(|scope| {
        let threads: Vec<_> = parts
            .iter()
            .map(|part| {
                let (name, get) = (name(part), &get);
                let archive = work.path().join(&name);
                scope.spawn(move || get(&name, &archive))
            })
            .collect();
        threads
            .into_iter()
            .try_for_each(|part| part.join().expect("a download doesn't panic"))
    })?;
    // Nothing is unpacked before all of it is known to be right.
    for part in parts {
        let hash = part.2;
        let file = File::open(work.path().join(name(part))).map_err(said)?;
        let found = proverb_package::sha256_reader(file).map_err(said)?;
        if found != format!("sha256:{hash}") {
            return Err(format!("{} has {found}, not sha256:{hash}", name(part)));
        }
    }
    for part in parts {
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
    add(&made).map_err(said)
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
        let sums = archives(from.path());
        let home = tempfile::tempdir().unwrap();
        let folder = home.path().join("made");
        let copy = |name: &str, to: &Path| {
            let copied = fs::copy(from.path().join(name), to);
            copied.map(drop).map_err(|error| error.to_string())
        };
        let parts = |platform, hashes: [usize; 3]| {
            let hashes = hashes.map(|i| &*sums[i]);
            [0, 1, 2].map(|i| (PARTS[i], platform, hashes[i]))
        };
        let add = |made: &Path| place(made, &folder);
        let why = install(home.path(), &parts("here", [0, 1, 0]), add, copy).unwrap_err();
        assert!(
            why.contains("rust-std-") && why.contains("not sha256:"),
            "{why}"
        );
        let why = install(home.path(), &parts("there", [0, 1, 2]), add, copy).unwrap_err();
        assert!(why.contains("No such file"), "{why}");
        // Nothing stays of what failed.
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 0);

        install(home.path(), &parts("here", [0, 1, 2]), add, copy).unwrap();
        for part in PARTS {
            let file = folder.join("bin").join(part);
            assert_eq!(fs::read_to_string(file).unwrap(), part);
        }
        assert!(!folder.join("install.sh").exists());
        // A second process that comes later changes nothing.
        install(home.path(), &parts("here", [0, 1, 2]), add, copy).unwrap();
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 1);
    }

    #[test]
    fn every_hash_is_one() {
        let own = HASHES.iter().flat_map(|(_, hashes)| hashes.iter().copied());
        let all: Vec<_> = own
            .chain(STD.lines().filter_map(|l| Some(l.split_once(' ')?.1)))
            .collect();
        assert_eq!(all.len(), 2 * HASHES.len() + STD.lines().count());
        for hash in all {
            assert!(hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()));
        }
        assert!(
            HASHES
                .iter()
                .all(|(platform, _)| std_hash(platform).is_some())
        );
    }
}
