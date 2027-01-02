//! Publish one already checked tree. No path from an inventory is trusted.
//! An unchanged file keeps its inode and timestamp, including files.json.
use crate::pipeline::{Failure, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, ErrorKind},
    path::{Path, PathBuf},
};

#[derive(Serialize, Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct Inventory {
    version: u32,
    files: BTreeMap<PathBuf, String>,
}

const LIST: &str = "files.json";

fn digest(path: &Path) -> Result<String> {
    Ok(
        blake3::hash(&fs::read(path).map_err(|e| Failure::io(path, e))?)
            .to_hex()
            .to_string(),
    )
}

fn refuse(root: &Path, why: impl std::fmt::Display) -> Failure {
    Failure::new(
        903,
        format!("cannot update {}: {why}", root.display()),
        "Save any local edits and restore the generated files, or choose another directory with -o.",
    )
}

fn generated(p: &Path) -> bool {
    // Accept only the file classes that this version emits.
    p.components()
        .all(|part| matches!(part, std::path::Component::Normal(_)))
        && (matches!(
            p.to_str(),
            Some("Cargo.lock" | "Cargo.toml" | "report.json")
        ) || (p.components().count() >= 2
            && (p.ends_with("Cargo.toml")
                || p.ends_with("api.h")
                || p.extension().is_some_and(|e| e == "rs"))))
}

fn validate(root: &Path, at: &Path, old: &Inventory) -> Result<()> {
    let dir = root.join(at);
    for entry in fs::read_dir(&dir).map_err(|e| Failure::io(&dir, e))? {
        let entry = entry.map_err(|e| Failure::io(&dir, e))?;
        let relative = at.join(entry.file_name());
        let kind = entry
            .file_type()
            .map_err(|e| Failure::io(&entry.path(), e))?;
        if kind.is_symlink() {
            return Err(refuse(root, format!("{} is a symlink", relative.display())));
        }
        if kind.is_dir() {
            if relative != Path::new("target") {
                validate(root, &relative, old)?;
            }
        } else if !kind.is_file()
            || (!old.files.contains_key(&relative)
                && relative != Path::new(LIST)
                && (generated(&relative)
                    || relative.iter().any(|part| part == ".cargo")
                    || relative.extension().is_some_and(|s| s == "rs")
                    || relative
                        .file_name()
                        .is_some_and(|n| n == "rust-toolchain" || n == "rust-toolchain.toml")))
        {
            return Err(refuse(
                root,
                format!(
                    "unmanaged file {} could change the build",
                    relative.display()
                ),
            ));
        }
    }
    Ok(())
}

fn inspect(root: &Path) -> Result<Inventory> {
    match fs::symlink_metadata(root) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Inventory::default()),
        Ok(m) if m.is_dir() => {}
        _ => return Err(refuse(root, "expected a directory, without a symlink")),
    }
    let list = root.join(LIST);
    if fs::read_dir(root)
        .map_err(|e| Failure::io(root, e))?
        .next()
        .is_none()
    {
        return Ok(Inventory::default());
    }
    if !fs::symlink_metadata(&list).is_ok_and(|m| m.is_file()) {
        return Err(refuse(
            root,
            "nonempty directory without a generated files.json",
        ));
    }
    let old: Inventory =
        serde_json::from_slice(&fs::read(&list).map_err(|e| Failure::io(&list, e))?)
            .map_err(|_| refuse(root, "invalid files.json"))?;
    if old.version != 1
        || !["Cargo.toml", "Cargo.lock", "report.json"]
            .iter()
            .all(|p| old.files.contains_key(Path::new(p)))
        || old
            .files
            .keys()
            .any(|p| !generated(p) || p.starts_with("target"))
    {
        return Err(refuse(root, "invalid generated file list"));
    }
    validate(root, Path::new(""), &old)?;
    for (path, hash) in &old.files {
        let file = root.join(path);
        if !file.is_file() || digest(&file)? != *hash {
            return Err(refuse(
                root,
                format!("{} was edited or removed", path.display()),
            ));
        }
    }
    Ok(old)
}

fn move_file(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst.parent().unwrap())?;
    fs::rename(src, dst)
}

pub(super) fn publish(stage: &Path, root: &Path, files: &[PathBuf]) -> Result<()> {
    let mut old = inspect(root)?;
    let mut new = Inventory {
        version: 1,
        files: BTreeMap::new(),
    };
    for path in files {
        if !old.files.contains_key(path) && fs::symlink_metadata(root.join(path)).is_ok() {
            return Err(refuse(
                root,
                format!("{} is already in use", path.display()),
            ));
        }
        new.files.insert(path.clone(), digest(&stage.join(path))?);
    }
    let list = Path::new(LIST);
    let bytes = serde_json::to_vec_pretty(&new).expect("UTF-8 output paths");
    fs::write(stage.join(list), &bytes).map_err(|e| Failure::io(stage, e))?;
    if old.version == 0 {
        return fs::rename(stage, root).map_err(|e| Failure::io(root, e));
    }
    new.files
        .insert(list.to_owned(), digest(&stage.join(list))?);
    old.files.insert(list.to_owned(), digest(&root.join(list))?);
    let changed = |p: &Path| old.files.get(p) != new.files.get(p);
    let backup = stage.parent().unwrap().join("previous");
    let mut removed = Vec::new();
    let mut added = Vec::new();
    let mut update = || -> io::Result<()> {
        for path in old.files.keys().filter(|p| changed(p)) {
            move_file(&root.join(path), &backup.join(path))?;
            removed.push(path);
        }
        for path in new.files.keys().filter(|p| changed(p)) {
            move_file(&stage.join(path), &root.join(path))?;
            added.push(path);
        }
        Ok(())
    };
    if let Err(error) = update() {
        for path in added.into_iter().rev() {
            fs::remove_file(root.join(path)).map_err(|e| Failure::io(root, e))?;
        }
        for path in removed {
            move_file(&backup.join(path), &root.join(path)).map_err(|e| Failure::io(root, e))?;
        }
        return Err(Failure::io(root, error));
    }
    Ok(())
}
