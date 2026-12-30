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

/// How many programs of one package `together` puts into one program.
const TOGETHER: usize = 64;

/// Example files as few programs, for a test that resolves the library
/// again for each program: those of one package that never name it,
/// `TOGETHER` at a time, and each other one alone. A package gets a name of
/// its own, so none sees another.
#[allow(dead_code)]
pub fn together(paths: &[std::path::PathBuf]) -> Vec<(String, Vec<PackageSource>)> {
    let mut alone = Vec::new();
    let mut packages = Vec::new();
    for path in paths {
        let text = std::fs::read_to_string(path).unwrap();
        let mut sources = PackageSource::from_example(&text);
        let name = path.display().to_string();
        if sources.len() == 1 && sources[0].name == "example" && !text.contains("example::") {
            let mut source = sources.remove(0);
            source.name = format!("example_{}", packages.len());
            source.shown_under = name;
            packages.push(source);
        } else {
            alone.push((name, sources));
        }
    }
    // Were most programs alone, each would pay for a library of its own.
    assert!(packages.len() > 10 * alone.len());
    alone.extend(packages.chunks(TOGETHER).map(|some| {
        let (first, last) = (&some[0], &some[some.len() - 1]);
        let name = format!("{} to {}", first.shown_under, last.shown_under);
        (name, some.to_vec())
    }));
    alone
}
