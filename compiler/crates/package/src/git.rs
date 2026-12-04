use crate::{Commit, References, Snapshot};
use std::fs;
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Git object storage for one already authorized repository locator.
/// Reference names are resolved before a fetch. Objects are read by ID.
pub struct Repository {
    locator: String,
    storage: PathBuf,
    offline: bool,
    protocol: &'static str,
}

#[derive(Debug, PartialEq, Eq)]
pub enum TreeMode {
    File,
    Executable,
    Link,
    Submodule,
}

#[derive(Debug, PartialEq, Eq)]
pub struct TreeEntry {
    pub path: Vec<u8>,
    pub mode: TreeMode,
    pub object: Commit,
}

impl Repository {
    pub fn https(locator: &str, storage: &Path, offline: bool) -> io::Result<Self> {
        let url = locator.strip_prefix("https://").ok_or_else(|| {
            io::Error::new(ErrorKind::InvalidInput, "Git repository must use HTTPS")
        })?;
        if url
            .split_once('/')
            .is_none_or(|(host, path)| host.is_empty() || path.is_empty())
            || url
                .bytes()
                .any(|b| b.is_ascii_control() || b.is_ascii_whitespace())
            || url.contains(['@', '?', '#', '\\', '%'])
        {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "invalid Git HTTPS locator",
            ));
        }
        Ok(Self::new(
            locator.into(),
            &std::path::absolute(storage)?,
            offline,
            "https",
        ))
    }

    fn new(locator: String, cache: &Path, offline: bool, protocol: &'static str) -> Self {
        let key = blake3::hash(locator.as_bytes()).to_hex();
        Self {
            locator,
            storage: cache.join(key.as_str()),
            offline,
            protocol,
        }
    }

    pub fn references(&self) -> io::Result<References> {
        let saved = self.storage.join("references");
        if self.offline {
            let inventory = fs::read_to_string(saved).map_err(|error| {
                io::Error::new(error.kind(), format!("read offline Git refs: {error}"))
            })?;
            return References::parse(&inventory);
        }
        let mut git = self.command(&self.storage);
        let output = checked(
            git.args([
                "ls-remote",
                "--",
                &self.locator,
                "HEAD",
                "refs/heads/*",
                "refs/tags/*",
            ]),
            "list refs",
        )?;
        let references = References::parse(std::str::from_utf8(&output).map_err(invalid_data)?)?;
        let staging = Staging::create(&self.storage)?;
        fs::write(staging.0.join("references"), output)?;
        fs::rename(staging.0.join("references"), saved)?;
        Ok(references)
    }

    /// Resolve a fresh snapshot selection. Locked builds use the recorded
    /// commit directly through `fetch` and bypass this reference lookup.
    pub fn select(&self, selector: &Snapshot<'_>) -> io::Result<Commit> {
        if let Snapshot::Revision(spelling) = selector {
            return self.revision(spelling);
        }
        let refs = self.references()?;
        let selected = match selector {
            Snapshot::Branch(name) => refs.branch(name),
            Snapshot::Tag(name) => refs.tag(name),
            Snapshot::DefaultBranch => refs.head(),
            Snapshot::Revision(_) => unreachable!(),
        }
        .ok_or_else(|| {
            io::Error::new(
                ErrorKind::NotFound,
                "requested Git reference was not advertised",
            )
        })?;
        self.fetch(selected)?;
        Ok(selected.clone())
    }

    /// Obtain a full commit selected by a reference, lock, or full revision.
    /// A cached object is checked even in offline mode.
    pub fn fetch(&self, commit: &Commit) -> io::Result<()> {
        let dir = self.store(commit);
        if self.is_commit(&dir, commit)? {
            return Ok(());
        }
        self.require_online()?;
        self.initialize_store(&dir, commit.object_format())?;
        checked(
            self.command(&dir).args([
                "fetch",
                "--no-tags",
                "--no-write-fetch-head",
                "--no-auto-gc",
                "--depth=1",
                "--",
                &self.locator,
                commit.as_str(),
            ]),
            "fetch commit",
        )?;
        if !self.is_commit(&dir, commit)? {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "selected Git object is not a commit",
            ));
        }
        Ok(())
    }

    /// Resolve a user-written Git revision to a full commit. Short IDs need
    /// the advertised history, since a shallow cache cannot establish uniqueness.
    pub fn revision(&self, spelling: &str) -> io::Result<Commit> {
        let complete = spelling.parse::<Commit>().ok();
        if let Some(id) = &complete
            && (id.as_str().len() == 64 || self.offline || self.is_commit(&self.store(id), id)?)
        {
            self.fetch(id)?;
            return Ok(id.clone());
        }
        if !(4..=64).contains(&spelling.len()) || !spelling.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "expected a Git commit ID or hexadecimal abbreviation",
            ));
        }
        self.require_online()?;
        let refs = self.references()?;
        let example = refs.any_commit().ok_or_else(|| {
            io::Error::new(
                ErrorKind::NotFound,
                "the Git repository advertises no commits",
            )
        })?;
        if let Some(id) = complete
            && id.object_format() == example.object_format()
        {
            self.fetch(&id)?;
            return Ok(id);
        }
        // Use a dedicated bare repository for the inventory, so extra old
        // objects left by earlier fetches cannot change the result.
        let inventory = Staging::create(&self.storage)?;
        checked(
            self.command(&inventory.0)
                .args(["init", "--bare", "--quiet", "--template="])
                .arg(format!("--object-format={}", example.object_format()))
                .arg(&inventory.0),
            "initialize revision inventory",
        )?;
        checked(
            self.command(&inventory.0)
                .args([
                    "fetch",
                    "--no-tags",
                    "--no-write-fetch-head",
                    "--no-auto-gc",
                    "--",
                ])
                .arg(&self.locator)
                .args(["+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*"]),
            "fetch history to resolve the abbreviated commit",
        )?;
        let hits = checked(
            self.command(&inventory.0)
                .arg("rev-parse")
                .arg(format!("--disambiguate={spelling}")),
            "resolve the abbreviated commit",
        )?;
        let mut matches = Vec::new();
        for hit in std::str::from_utf8(&hits).map_err(invalid_data)?.lines() {
            let id = hit.parse::<Commit>()?;
            let kind = checked(
                self.command(&inventory.0).args(["cat-file", "-t", hit]),
                "check revision type",
            )?;
            if kind == b"commit\n" {
                matches.push(id);
            }
        }
        match matches.as_slice() {
            [] => Err(io::Error::new(
                ErrorKind::NotFound,
                "no Git commit matches the abbreviation",
            )),
            [id] => {
                self.fetch(id)?;
                Ok(id.clone())
            }
            _ => Err(io::Error::new(
                ErrorKind::InvalidInput,
                "Git commit abbreviation is ambiguous",
            )),
        }
    }

    /// Enumerate raw tracked objects. Git worktree filters and archive
    /// attributes do not participate in the compiler's source inventory.
    pub fn tree(&self, commit: &Commit) -> io::Result<Vec<TreeEntry>> {
        let dir = self.store(commit);
        if !self.is_commit(&dir, commit)? {
            return Err(io::Error::new(
                ErrorKind::NotFound,
                "Git commit is missing from the cache",
            ));
        }
        let bytes = checked(
            self.command(&dir)
                .args(["ls-tree", "-r", "-z", "--full-tree", commit.as_str()]),
            "read tree",
        )?;
        if !bytes.is_empty() && bytes.last() != Some(&0) {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "unterminated Git tree entry",
            ));
        }
        if bytes.is_empty() {
            Ok(Vec::new())
        } else {
            bytes[..bytes.len() - 1]
                .split(|b| *b == 0)
                .map(parse_entry)
                .collect()
        }
    }

    pub fn blob(&self, entry: &TreeEntry) -> io::Result<Vec<u8>> {
        if entry.mode == TreeMode::Submodule {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "a Git submodule has no blob",
            ));
        }
        checked(
            self.command(&self.store(&entry.object)).args([
                "cat-file",
                "blob",
                entry.object.as_str(),
            ]),
            "read blob",
        )
    }

    pub(crate) fn blobs(&self, commit: &Commit, objects: &[&Commit]) -> io::Result<Vec<Vec<u8>>> {
        let mut child = self
            .command(&self.store(commit))
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().expect("piped stdin");
        let output = std::thread::scope(|scope| {
            let request = scope.spawn(move || {
                for object in objects {
                    writeln!(input, "{object}")?;
                }
                Ok::<_, io::Error>(())
            });
            let output = child.wait_with_output()?;
            request.join().expect("Git input writer panicked")?;
            Ok::<_, io::Error>(output)
        })?;
        if !output.status.success() {
            return Err(io::Error::other(format!(
                "read Git blobs: {}",
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        let malformed = || io::Error::new(ErrorKind::InvalidData, "invalid Git batch blob record");
        let mut records = output.stdout.as_slice();
        let mut blobs = Vec::with_capacity(objects.len());
        for id in objects {
            let end = records
                .iter()
                .position(|byte| *byte == b'\n')
                .ok_or_else(malformed)?;
            let header = std::str::from_utf8(&records[..end]).map_err(invalid_data)?;
            let prefix = format!("{id} blob ");
            let size: usize = header
                .strip_prefix(&prefix)
                .ok_or_else(malformed)?
                .parse()
                .map_err(invalid_data)?;
            records = &records[end + 1..];
            if records.get(size) != Some(&b'\n') {
                return Err(malformed());
            }
            blobs.push(records[..size].to_vec());
            records = &records[size + 1..];
        }
        if !records.is_empty() {
            return Err(malformed());
        }
        Ok(blobs)
    }

    fn require_online(&self) -> io::Result<()> {
        if self.offline {
            Err(io::Error::new(
                ErrorKind::NotFound,
                "Git source is unavailable in the offline cache",
            ))
        } else {
            Ok(())
        }
    }

    fn store(&self, object: &Commit) -> PathBuf {
        self.storage.join(object.object_format())
    }

    fn command(&self, dir: &Path) -> Command {
        let mut git = Command::new("git");
        // Only the selected locator can start transport. In particular,
        // repository-local URL rewrites and file/ext helpers cannot redirect it.
        for (key, _) in std::env::vars_os() {
            if key.to_string_lossy().starts_with("GIT_") {
                git.env_remove(key);
            }
        }
        let global = if cfg!(windows) { "NUL" } else { "/dev/null" };
        git.env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", global)
            .env("GIT_DIR", dir)
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_OPTIONAL_LOCKS", "0")
            .args(["-c", "protocol.allow=never"])
            .arg("-c")
            .arg(format!("protocol.{}.allow=always", self.protocol))
            .args([
                "-c",
                "http.followRedirects=false",
                "-c",
                "http.sslVerify=true",
            ])
            .stdin(Stdio::null());
        git
    }

    fn is_commit(&self, dir: &Path, id: &Commit) -> io::Result<bool> {
        if !dir.is_dir() {
            return Ok(false);
        }
        let out = self
            .command(dir)
            .args(["cat-file", "-t", id.as_str()])
            .output()?;
        if out.status.success() && out.stdout != b"commit\n" {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "selected Git object is not a commit",
            ));
        }
        Ok(out.status.success())
    }

    fn initialize_store(&self, dir: &Path, format: &str) -> io::Result<()> {
        if dir.is_dir() {
            return Ok(());
        }
        let staging = Staging::create(&self.storage)?;
        checked(
            self.command(&staging.0)
                .args(["init", "--bare", "--quiet", "--template="])
                .arg(format!("--object-format={format}"))
                .arg(&staging.0),
            "initialize object cache",
        )?;
        match fs::rename(&staging.0, dir) {
            Ok(()) => Ok(()),
            Err(_) if dir.is_dir() => Ok(()),
            Err(e) => Err(e),
        }
    }
}

fn invalid_data(error: impl std::error::Error + Send + Sync + 'static) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, error)
}

fn checked(command: &mut Command, description: &str) -> io::Result<Vec<u8>> {
    let Output {
        status,
        stderr,
        stdout,
    } = command.output()?;
    if !status.success() {
        return Err(io::Error::other(format!(
            "Git could not {description} ({status}): {}",
            String::from_utf8_lossy(&stderr).trim()
        )));
    }
    Ok(stdout)
}

fn parse_entry(raw: &[u8]) -> io::Result<TreeEntry> {
    let malformed = || io::Error::new(ErrorKind::InvalidData, "invalid Git tree entry");
    let tab = raw.iter().position(|b| *b == b'\t').ok_or_else(malformed)?;
    let fields: Vec<_> = std::str::from_utf8(&raw[..tab])
        .map_err(invalid_data)?
        .split(' ')
        .collect();
    let [mode, kind, object] = fields.as_slice() else {
        return Err(malformed());
    };
    let mode = match (*mode, *kind) {
        ("100644", "blob") => TreeMode::File,
        ("100755", "blob") => TreeMode::Executable,
        ("120000", "blob") => TreeMode::Link,
        ("160000", "commit") => TreeMode::Submodule,
        _ => return Err(malformed()),
    };
    let path = &raw[tab + 1..];
    if path.is_empty() {
        return Err(malformed());
    }
    Ok(TreeEntry {
        mode,
        object: object.parse()?,
        path: path.to_vec(),
    })
}

pub(crate) struct Staging(pub(crate) PathBuf);
impl Staging {
    pub(crate) fn create(parent: &Path) -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        fs::create_dir_all(parent)?;
        loop {
            let dir = parent.join(format!(
                ".git-staging-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
    }
}
impl Drop for Staging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semver::VersionReq;

    fn git(directory: &Path, args: &[&str]) -> String {
        String::from_utf8(
            checked(
                Command::new("git")
                    .current_dir(directory)
                    .args([
                        "-c",
                        "user.name=Package test",
                        "-c",
                        "user.email=package@example.invalid",
                    ])
                    .args(args),
                "set up local fixture",
            )
            .unwrap(),
        )
        .unwrap()
    }

    fn commit(repo: &Path, contents: &str) -> Commit {
        fs::write(repo.join("codec/Proverb.toml"), contents).unwrap();
        git(repo, &["add", "."]);
        git(repo, &["commit", "--quiet", "-m", "codec"]);
        git(repo, &["rev-parse", "HEAD"]).trim().parse().unwrap()
    }

    #[test]
    fn tracked_bytes_and_full_commit_survive_a_moved_tag() {
        let scratch = Staging::create(&std::env::temp_dir()).unwrap();
        let repo = scratch.0.join("origin");
        fs::create_dir_all(repo.join("codec")).unwrap();
        git(&repo, &["init", "--quiet", "--initial-branch=main"]);
        // Export metadata must not change source or its later digest.
        fs::write(
            repo.join(".gitattributes"),
            "codec/Proverb.toml export-ignore\n",
        )
        .unwrap();
        fs::write(repo.join("codec/with space.prvb"), b"fn packaged() {}\n").unwrap();
        let original = "[package]\nname = \"codec\"\nversion = \"1.2.3\"\n";
        let old = commit(&repo, original);
        git(&repo, &["tag", "v9.0.0"]);
        git(&repo, &["tag", "-a", "codec/v1.2.3", "-m", "codec release"]);

        let cache = scratch.0.join("objects");
        let url = repo.to_str().unwrap().to_owned();
        let source = Repository::new(url.clone(), &cache, false, "file");
        let refs = source.references().unwrap();
        assert_eq!(refs.head(), Some(&old));
        assert_eq!(refs.branch("main"), Some(&old));
        assert!(source.select(&Snapshot::Branch("missing")).is_err());
        let version = VersionReq::parse("^1").unwrap();
        let releases = refs.releases("codec", &version);
        assert_eq!(releases.len(), 1);
        assert_eq!(releases[0].commit, old);

        let newer = commit(&repo, &format!("{original}description = \"changed\"\n"));
        git(&repo, &["tag", "-f", "codec/v1.2.3"]);
        assert_eq!(
            source.references().unwrap().tag("codec/v1.2.3"),
            Some(&newer)
        );

        // The original selection is fetched by object ID after the tag moves.
        source.fetch(&old).unwrap();
        let inventory = source.tree(&old).unwrap();
        let manifest = inventory
            .iter()
            .find(|e| e.path == b"codec/Proverb.toml")
            .unwrap();
        assert_eq!(source.blob(manifest).unwrap(), original.as_bytes());
        assert_eq!(source.revision(&old.as_str()[..12]).unwrap(), old);
        assert!(source.revision("main").is_err());
        assert!(inventory.iter().any(|e| e.path == b"codec/with space.prvb"));

        git(&repo, &["tag", "-d", "codec/v1.2.3"]);
        let offline = Repository::new(url, &cache, true, "file");
        assert_eq!(
            offline.references().unwrap().tag("codec/v1.2.3"),
            Some(&newer)
        );
        offline.fetch(&old).unwrap();
        assert_eq!(offline.blob(manifest).unwrap(), original.as_bytes());
        assert!(offline.fetch(&newer).is_err());
        assert!(!offline.is_commit(&offline.store(&newer), &newer).unwrap());

        source.fetch(&newer).unwrap();
        git(
            &source.store(&old),
            &["replace", old.as_str(), newer.as_str()],
        );
        assert_eq!(offline.tree(&old).unwrap(), inventory);
    }

    #[test]
    fn tree_modes_preserve_link_and_submodule_information() {
        let object = "1111111111111111111111111111111111111111";
        let mode = |header: &str| {
            parse_entry(format!("{header} {object}\tcodec/path").as_bytes())
                .unwrap()
                .mode
        };
        assert_eq!(mode("100755 blob"), TreeMode::Executable);
        assert_eq!(mode("120000 blob"), TreeMode::Link);
        assert_eq!(mode("160000 commit"), TreeMode::Submodule);
        assert!(parse_entry(format!("100644 commit {object}\tpath").as_bytes()).is_err());
    }

    #[test]
    fn unsupported_transports_and_embedded_credentials_are_rejected() {
        for locator in [
            "ext::helper",
            "file:///root/repo",
            "http://example.net/repo",
            "https://user:secret@example.net/repo",
            "https://example.net/repo?token=secret",
            "https://example.net/repo#wrong",
        ] {
            assert!(Repository::https(locator, Path::new("cache"), false).is_err());
        }
        assert!(
            Repository::https(
                "https://github.com/example/codec.git",
                Path::new("cache"),
                false
            )
            .is_ok()
        );
    }
}
