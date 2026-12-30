//! What a session remembers of the file system. A request asks it again
//! only about what can have changed: the time stamp of each file that it
//! read, and of each directory that it looked for a file in.
use proverb_syntax::hash::{FastMap, FastSet};
use std::ffi::{OsStr, OsString};
use std::path::{Component, Path, PathBuf};
use std::time::{Duration, SystemTime};
use std::{fs, io};

/// How coarse a file system's clock may be. Something that changed less
/// than this before it was read can change again and keep its time stamp.
pub(super) const SETTLED: Duration = Duration::from_secs(2);

/// What identifies one state of a file or a directory.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Stamp {
    device: u64,
    inode: u64,
    len: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

impl Stamp {
    #[cfg(unix)]
    fn of(metadata: &fs::Metadata) -> Option<Self> {
        use std::os::unix::fs::MetadataExt;
        Some(Self {
            device: metadata.dev(),
            inode: metadata.ino(),
            len: metadata.len(),
            modified: (metadata.mtime(), metadata.mtime_nsec()),
            changed: (metadata.ctime(), metadata.ctime_nsec()),
        })
    }
    #[cfg(not(unix))]
    fn of(_: &fs::Metadata) -> Option<Self> {
        None
    }

    fn settled(&self, now: SystemTime) -> bool {
        let latest = self.modified.max(self.changed);
        let (Ok(seconds), Ok(nanos)) = (u64::try_from(latest.0), u32::try_from(latest.1)) else {
            return false;
        };
        let at = SystemTime::UNIX_EPOCH + Duration::new(seconds, nanos);
        now.duration_since(at).is_ok_and(|age| age >= SETTLED)
    }
}

/// The state in which a file or a directory was read.
#[derive(Clone, Copy)]
pub(super) struct Seen(Option<Stamp>);

impl Seen {
    /// The state it has now. Ask before reading it: a change in between
    /// then shows the next time.
    pub(super) fn now(path: &Path) -> io::Result<Self> {
        let now = SystemTime::now();
        let stamp = Stamp::of(&fs::metadata(path)?);
        Ok(Self(stamp.filter(|stamp| stamp.settled(now))))
    }

    /// Whether what was read then is what a read finds in the state `now`.
    pub(super) fn same(&self, now: &Self) -> bool {
        self.0.is_some() && self.0 == now.0
    }
}

/// The answers about paths, and the directories that say whether they are
/// still right. A path that a link is on, or that leaves its package, is
/// asked about again on every request.
#[derive(Default)]
pub(super) struct Paths {
    exists: Answers<bool>,
    canonical: Answers<PathBuf>,
    directories: FastMap<PathBuf, Directory>,
    /// Another number whenever an answer became another one.
    revision: u64,
    checked: bool,
}

struct Answers<T> {
    watched: FastMap<PathBuf, T>,
    others: FastMap<PathBuf, T>,
}

impl<T> Default for Answers<T> {
    fn default() -> Self {
        Self {
            watched: FastMap::default(),
            others: FastMap::default(),
        }
    }
}

impl<T: Clone + PartialEq> Answers<T> {
    fn get(&self, path: &Path) -> Option<T> {
        let known = self.watched.get(path);
        known.or_else(|| self.others.get(path)).cloned()
    }

    fn insert(&mut self, path: &Path, answer: T, watched: bool) {
        let answers = match watched {
            true => &mut self.watched,
            false => &mut self.others,
        };
        answers.insert(path.to_owned(), answer);
    }

    /// Ask about the paths that no directory watches. Whether an answer is
    /// another one now.
    fn ask_again(&mut self, ask: impl Fn(&Path) -> io::Result<T>) -> bool {
        let before = self.others.len();
        (self.others).retain(|path, answer| ask(path).is_ok_and(|now| now == *answer));
        self.others.len() != before
    }

    fn verify(&self, ask: impl Fn(&Path) -> io::Result<T>) -> bool {
        let mut answers = self.watched.iter().chain(&self.others);
        answers.all(|(path, answer)| ask(path).is_ok_and(|now| now == *answer))
    }

    /// Forget the answers about what `directory` has as `name`, or in it.
    fn forget(&mut self, directory: &Path, name: Option<&OsStr>) {
        self.watched.retain(|path, _| {
            let Ok(rest) = path.strip_prefix(directory) else {
                return true;
            };
            let first = rest.components().next();
            let stays = |name| first.is_some_and(|first| !can_be(first.as_os_str(), name));
            name.is_some_and(stays)
        });
    }
}

/// A directory when it was read.
struct Directory {
    seen: Seen,
    entries: FastMap<OsString, Entry>,
    /// the names that were looked for in it
    asked: FastSet<OsString>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Entry {
    File,
    Directory,
    Other,
}

/// Whether some file system takes one name for the other.
fn can_be(a: &OsStr, b: &OsStr) -> bool {
    a.eq_ignore_ascii_case(b) || !a.is_ascii() || !b.is_ascii()
}

impl Directory {
    fn read(path: &Path) -> io::Result<Self> {
        let seen = Seen::now(path)?;
        let entries = fs::read_dir(path)?.map(|entry| {
            let entry = entry?;
            let kind = entry.file_type()?;
            let kind = if kind.is_file() {
                Entry::File
            } else if kind.is_dir() {
                Entry::Directory
            } else {
                Entry::Other
            };
            Ok((entry.file_name(), kind))
        });
        Ok(Self {
            seen,
            entries: entries.collect::<io::Result<_>>()?,
            asked: FastSet::default(),
        })
    }

    /// The names that were looked for and that say something else in `now`.
    fn differences(&self, now: &Self) -> Vec<OsString> {
        let differs = |a: &Self, b: &Self| {
            let names = a.entries.iter().filter(|(name, entry)| {
                let asked = || self.asked.contains(&name.to_ascii_lowercase());
                b.entries.get(*name) != Some(entry) && (!name.is_ascii() || asked())
            });
            names.map(|(name, _)| name.clone()).collect::<Vec<_>>()
        };
        [differs(self, now), differs(now, self)].concat()
    }
}

impl Paths {
    /// Between two requests, anything can change.
    pub(super) fn finish(&mut self) {
        self.checked = false;
    }

    /// The number of the answers as they are in this request.
    pub(super) fn revision(&mut self) -> u64 {
        if !std::mem::replace(&mut self.checked, true) {
            self.check();
        }
        self.revision
    }

    fn check(&mut self) {
        let mut changed = self.exists.ask_again(Path::try_exists);
        changed |= self.canonical.ask_again(Path::canonicalize);
        let mut forgotten = Vec::new();
        self.directories.retain(|path, directory| {
            let now = Seen::now(path);
            if now.is_ok_and(|now| directory.seen.same(&now)) {
                return true;
            }
            let Ok(mut now) = Directory::read(path) else {
                forgotten.push((path.clone(), None));
                return false;
            };
            let names = directory.differences(&now);
            forgotten.extend(names.into_iter().map(|name| (path.clone(), Some(name))));
            now.asked = std::mem::take(&mut directory.asked);
            *directory = now;
            true
        });
        for (directory, name) in &forgotten {
            self.exists.forget(directory, name.as_deref());
            self.canonical.forget(directory, name.as_deref());
        }
        if changed || !forgotten.is_empty() {
            self.revision += 1;
        }
    }

    /// Whether every answer is what the file system says now.
    pub(super) fn verify(&self) -> bool {
        self.exists.verify(Path::try_exists) && self.canonical.verify(Path::canonicalize)
    }

    /// `path.try_exists()`, for a path in the directory `package`, which
    /// has no links.
    pub(super) fn exists(&mut self, package: &Path, path: &Path) -> io::Result<bool> {
        self.revision();
        if let Some(answer) = self.exists.get(path) {
            return Ok(answer);
        }
        let answer = path.try_exists()?;
        let watched = self.watch(package, path, answer);
        self.exists.insert(path, answer, watched);
        Ok(answer)
    }

    /// `path.canonicalize()`.
    pub(super) fn canonical(&mut self, package: &Path, path: &Path) -> io::Result<PathBuf> {
        self.revision();
        if let Some(answer) = self.canonical.get(path) {
            return Ok(answer);
        }
        let answer = path.canonicalize()?;
        let watched = self.watch(package, path, true) && answer == path;
        self.canonical.insert(path, answer.clone(), watched);
        Ok(answer)
    }

    /// Watch the directories that say what `path` is. Whether they can.
    fn watch(&mut self, package: &Path, path: &Path, exists: bool) -> bool {
        let Ok(rest) = path.strip_prefix(package) else {
            return false;
        };
        let mut at = package.to_owned();
        for part in rest.components() {
            let Component::Normal(name) = part else {
                return false;
            };
            if !self.directories.contains_key(&at) {
                let Ok(directory) = Directory::read(&at) else {
                    return false;
                };
                self.directories.insert(at.clone(), directory);
            }
            let directory = self.directories.get_mut(&at).expect("it was read");
            directory.asked.insert(name.to_ascii_lowercase());
            match directory.entries.get(name) {
                Some(Entry::Directory) => at.push(name),
                Some(Entry::File) => return true,
                Some(Entry::Other) => return false,
                // One that exists goes by another name in its directory.
                None => return !exists,
            }
        }
        true
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// Give a path a time stamp that is old enough to be trusted.
    fn settle(path: &Path) {
        // The time of the last change cannot be set, so wait for it.
        while Seen::now(path).unwrap().0.is_none() {
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    #[test]
    fn answers_about_paths_are_those_of_the_file_system() {
        let dir = std::env::temp_dir().join(format!("proverb-paths-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src/a")).unwrap();
        fs::create_dir(dir.join("other")).unwrap();
        let dir = dir.canonicalize().unwrap();
        for file in ["src/lib.prvb", "src/a/b.prvb", "other/c.prvb"] {
            fs::write(dir.join(file), "").unwrap();
        }
        let asked = [
            "src/lib.prvb",
            "src/a.prvb",
            "src/a/mod.prvb",
            "src/a/b.prvb",
            "src/a/b/mod.prvb",
            "src/c.prvb",
            "src/c/mod.prvb",
            "src/../other/c.prvb",
            "src/link/c.prvb",
            "src/link",
            "src/Proverb.toml",
            "src/lib.prvb/x",
        ];
        let mut paths = Paths::default();
        let mut last = None;
        let mut step = |name: &str, changes: bool, paths: &mut Paths| {
            paths.finish();
            let revision = paths.revision();
            for path in asked {
                let path = dir.join(path);
                let context = format!("{name}: {}", path.display());
                let exists = path.try_exists();
                let found = paths.exists(&dir, &path);
                assert_eq!(found.ok(), exists.ok(), "{context}");
                let found = paths.canonical(&dir, &path);
                assert_eq!(found.ok(), path.canonicalize().ok(), "{context}");
            }
            assert_eq!(paths.revision(), revision, "{name}");
            assert!(paths.verify(), "{name}");
            let changed = last.replace(revision).is_some_and(|last| last != revision);
            assert_eq!(changed, changes, "{name}");
        };
        let at = |path: &str| dir.join(path);
        step("first", false, &mut paths);
        step("again", false, &mut paths);
        for directory in ["src", "src/a", ""] {
            settle(&at(directory));
        }
        step("settled", false, &mut paths);
        let watched = paths.directories.values().all(|d| d.seen.0.is_some());
        assert!(watched, "every directory is trusted by now");
        fs::write(at("src/a/b.prvb"), "fn f() {}").unwrap();
        step("another text", false, &mut paths);
        fs::write(at("src/.a.prvb.swp"), "").unwrap();
        step("a name nobody looks for", false, &mut paths);
        fs::write(at("src/c.prvb"), "").unwrap();
        step("a new file", true, &mut paths);
        fs::write(at("src/a/tmp"), "").unwrap();
        fs::rename(at("src/a/tmp"), at("src/a/b.prvb")).unwrap();
        step("a file put in place of another", false, &mut paths);
        std::os::unix::fs::symlink(at("other"), at("src/link")).unwrap();
        step("a link", true, &mut paths);
        fs::rename(at("other"), at("gone")).unwrap();
        step("what a link leads to", true, &mut paths);
        fs::rename(at("gone"), at("other")).unwrap();
        step("what it led to before", true, &mut paths);
        fs::write(at("src/Proverb.toml"), "").unwrap();
        step("a nested package", true, &mut paths);
        fs::remove_dir_all(at("src/a")).unwrap();
        step("a directory that is gone", true, &mut paths);
        fs::create_dir(at("src/a")).unwrap();
        fs::write(at("src/a/mod.prvb"), "").unwrap();
        step("another one in its place", true, &mut paths);
        fs::remove_dir_all(&dir).unwrap();
    }
}
