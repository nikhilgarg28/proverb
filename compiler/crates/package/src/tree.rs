use crate::git::Staging;
use crate::{Commit, Repository, TreeMode};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, ErrorKind, Read};
use std::path::{Component, Path};

struct File {
    mode: TreeMode,
    bytes: Vec<u8>,
}

pub struct SourceTree {
    files: BTreeMap<String, File>,
}

pub fn sha256(bytes: &[u8]) -> String {
    format!("sha256:{:x}", Sha256::digest(bytes))
}

pub fn sha256_reader(mut reader: impl Read) -> io::Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut reader, &mut hash)?;
    Ok(format!("sha256:{:x}", hash.finalize()))
}

impl SourceTree {
    pub fn load(repository: &Repository, commit: &Commit) -> io::Result<Self> {
        repository.fetch(commit)?;
        let entries = repository.tree(commit)?;
        let objects: Vec<_> = entries
            .iter()
            .filter(|entry| matches!(entry.mode, TreeMode::File | TreeMode::Executable))
            .map(|entry| &entry.object)
            .collect();
        let mut blobs = repository.blobs(commit, &objects)?.into_iter();
        let mut files = BTreeMap::new();
        for entry in entries {
            let path = String::from_utf8(entry.path).map_err(invalid)?;
            validate_path(&path)?;
            let bytes = match entry.mode {
                TreeMode::File | TreeMode::Executable => {
                    blobs.next().expect("one batch result per blob")
                }
                _ => vec![],
            };
            if files
                .insert(
                    path,
                    File {
                        mode: entry.mode,
                        bytes,
                    },
                )
                .is_some()
            {
                return Err(invalid("duplicate tracked path"));
            }
        }
        Ok(Self { files })
    }

    /// Hash the tracked bytes and executable bits relative to one package.
    pub fn checksum(&self, directory: &str) -> io::Result<String> {
        let manifest = if directory.is_empty() {
            "Proverb.toml".to_owned()
        } else {
            validate_path(directory)?;
            format!("{directory}/Proverb.toml")
        };
        if !self.files.contains_key(&manifest) {
            return Err(invalid(format!("no tracked manifest at {manifest}")));
        }
        let prefix = if directory.is_empty() {
            String::new()
        } else {
            format!("{directory}/")
        };
        let mut hash = Sha256::new();
        hash.update(b"proverb-tree-v1\0");
        for (path, file) in self.files.range(prefix.clone()..) {
            let Some(relative) = path.strip_prefix(&prefix) else {
                break;
            };
            let executable = match file.mode {
                TreeMode::File => 0,
                TreeMode::Executable => 1,
                _ => {
                    return Err(invalid(format!(
                        "unsupported tracked link or submodule {path}"
                    )));
                }
            };
            hash.update((relative.len() as u64).to_be_bytes());
            hash.update(relative.as_bytes());
            hash.update([executable]);
            hash.update((file.bytes.len() as u64).to_be_bytes());
            hash.update(&file.bytes);
        }
        Ok(format!("sha256:{:x}", hash.finalize()))
    }

    /// Publish one immutable repository snapshot, shared by sibling packages.
    /// A prior caller may have installed it, so verify all entries before use.
    pub fn materialize(&self, destination: &Path) -> io::Result<()> {
        if !destination.exists() {
            let parent = destination
                .parent()
                .ok_or_else(|| invalid("snapshot has no parent"))?;
            let staging = Staging::create(parent)?;
            for (path, file) in &self.files {
                if !matches!(file.mode, TreeMode::File | TreeMode::Executable) {
                    continue;
                }
                let output = staging.0.join(path);
                fs::create_dir_all(output.parent().expect("tracked file has a parent"))?;
                let mut handle = fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&output)?;
                std::io::Write::write_all(&mut handle, &file.bytes)?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let mode = if file.mode == TreeMode::Executable {
                        0o755
                    } else {
                        0o644
                    };
                    handle.set_permissions(fs::Permissions::from_mode(mode))?;
                }
            }
            match fs::rename(&staging.0, destination) {
                Ok(()) => return Ok(()),
                Err(error) if !destination.exists() => return Err(error),
                Err(_) => {}
            }
        }
        let mut pending = vec![destination.to_path_buf()];
        let mut expected = self
            .files
            .iter()
            .filter(|(_, file)| matches!(file.mode, TreeMode::File | TreeMode::Executable))
            .count();
        let tampered =
            |path: &Path| invalid(format!("cached Git snapshot differs at {}", path.display()));
        while let Some(dir) = pending.pop() {
            if !fs::symlink_metadata(&dir)?.is_dir() {
                return Err(tampered(&dir));
            }
            for entry in fs::read_dir(&dir)? {
                let entry = entry?;
                let path = entry.path();
                let relative = portable_relative(&path, destination)?;
                let kind = entry.file_type()?;
                if kind.is_dir() {
                    let prefix = format!("{relative}/");
                    if !self
                        .files
                        .range(prefix.clone()..)
                        .next()
                        .is_some_and(|(name, _)| name.starts_with(&prefix))
                    {
                        return Err(tampered(&path));
                    }
                    pending.push(path);
                } else {
                    let file = self.files.get(&relative).ok_or_else(|| tampered(&path))?;
                    if !kind.is_file()
                        || !matches!(file.mode, TreeMode::File | TreeMode::Executable)
                        || fs::read(&path)? != file.bytes
                    {
                        return Err(tampered(&path));
                    }
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        if (entry.metadata()?.permissions().mode() & 0o111 != 0)
                            != (file.mode == TreeMode::Executable)
                        {
                            return Err(tampered(&path));
                        }
                    }
                    expected -= 1;
                }
            }
        }
        if expected != 0 {
            return Err(tampered(destination));
        }
        Ok(())
    }
}

pub fn portable_relative(path: &Path, root: &Path) -> io::Result<String> {
    let relative = path.strip_prefix(root).map_err(invalid)?;
    let mut parts = Vec::new();
    for component in relative.components() {
        let Component::Normal(value) = component else {
            return Err(invalid("expected a relative tracked path"));
        };
        parts.push(
            value
                .to_str()
                .ok_or_else(|| invalid("tracked path must be UTF-8"))?,
        );
    }
    Ok(parts.join("/"))
}

fn validate_path(path: &str) -> io::Result<()> {
    if path.split('/').any(|part| {
        matches!(part, "" | "." | "..")
            || part.eq_ignore_ascii_case(".git")
            || part.contains(['\\', ':'])
            || part.chars().any(char::is_control)
    }) {
        return Err(invalid(format!("unsupported tracked path {path:?}")));
    }
    Ok(())
}

fn invalid(error: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, error)
}
