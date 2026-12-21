//! Stage fixtures select main.prvb or enumerate their files in diagnostic order.
use proverb_resolve::PackageSource;
use std::{fs, io, path::Path};

pub fn read(dir: &Path) -> io::Result<PackageSource> {
    let package = dir
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| io::Error::other("missing fixture name"))?;
    let files = match fs::read_to_string(dir.join("sources.txt")) {
        Ok(list) => list,
        Err(e) if e.kind() == io::ErrorKind::NotFound => "main.prvb".into(),
        Err(e) => return Err(e),
    };
    let mut paths = std::collections::HashMap::new();
    let files: Vec<_> = files
        .lines()
        .map(|entry| {
            if let Some((module, file)) = entry.split_once(' ') {
                paths.insert(file.into(), module.split("::").map(String::from).collect());
                file
            } else {
                entry
            }
        })
        .collect();
    let mut source = PackageSource::read_files(dir, package, &files)?;
    source.layout = proverb_resolve::package::Layout::Fixture(paths);
    Ok(source)
}
