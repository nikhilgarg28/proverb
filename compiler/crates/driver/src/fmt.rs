//! File discovery and IO for proverb fmt. Formatting itself is pure.
use proverb_fmt::{FormatError, SourceKind, format_source};
use proverb_syntax::{Source, render_text};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    thread,
};

const HELP: &str = "usage: proverb fmt [--check | --diff] [--loose] [--all | <path>..]
       proverb fmt [--check | --diff] [--loose] [--stdin-filename <path>] -

With no paths, format the nearest package. --all includes workspace members.
Directory scans honor .proverbfmtignore and skip generated and //~ fixtures. Use --loose for legacy source.
--check lists changed files, --diff shows changes. Neither writes files.
Exit status 1 means changes are needed, 2 means an error occurred.";

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Write,
    Check,
    Diff,
}

pub fn run(args: &[String]) -> ExitCode {
    match execute(args) {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("proverb fmt: {e}");
            ExitCode::from(2)
        }
    }
}

fn execute(args: &[String]) -> io::Result<u8> {
    let mut mode = SourceKind::Module;
    let mut action = Action::Write;
    let mut all = false;
    let mut paths = Vec::new();
    let mut filename = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{HELP}");
                return Ok(0);
            }
            "--loose" => mode = SourceKind::Loose,
            "--check" if action == Action::Write => action = Action::Check,
            "--diff" if action == Action::Write => action = Action::Diff,
            "--all" => all = true,
            "--stdin-filename" => {
                filename = Some(args.next().ok_or_else(|| io::Error::other(HELP))?.as_str())
            }
            "-" => paths.push(PathBuf::from("-")),
            s if s.starts_with('-') => return Err(io::Error::other(HELP)),
            s => paths.push(PathBuf::from(s)),
        }
    }
    if all && !paths.is_empty() {
        return Err(io::Error::other(HELP));
    }
    if paths == [Path::new("-")] {
        let name = filename.unwrap_or("<stdin>");
        let input = io::read_to_string(io::stdin().lock())?;
        let output = format(name, &input, mode)?;
        if action == Action::Write {
            io::stdout().write_all(output.as_bytes())?;
            return Ok(0);
        }
        return report(name, &input, &output, action);
    }
    if filename.is_some() || paths.iter().any(|p| p == Path::new("-")) {
        return Err(io::Error::other(HELP));
    }
    let mut package = false;
    if paths.is_empty() {
        let cwd = std::env::current_dir()?;
        if let Some(m) = cwd
            .ancestors()
            .map(|p| p.join("Proverb.toml"))
            .find(|p| p.is_file())
        {
            package = true;
            paths =
                crate::manifest::format_roots(&m, all).map_err(|e| io::Error::other(e.message))?;
        } else {
            paths.push(cwd);
        }
    }
    let mut files = BTreeMap::new();
    for root in paths {
        collect(&root, package, true, &mut BTreeSet::new(), &mut files)
            .map_err(|e| io::Error::other(format!("{}: {e}", root.display())))?;
    }
    let files: Vec<_> = files.into_iter().collect();
    let workers = thread::available_parallelism()
        .map_or(1, usize::from)
        .min(16);
    let mut status = 0;
    // Bound memory by a batch. Report in path order regardless of scheduling.
    for batch in files.chunks(workers) {
        thread::scope(|scope| -> io::Result<()> {
            let jobs: Vec<_> = batch
                .iter()
                .map(|(path, explicit)| scope.spawn(move || prepare(path, mode, *explicit)))
                .collect();
            for ((path, _), job) in batch.iter().zip(jobs) {
                let result = job.join().unwrap().and_then(|pair| {
                    let Some((input, output)) = pair else {
                        return Ok(0);
                    };
                    if action == Action::Write {
                        replace(path, &input, &output)?;
                        Ok(0)
                    } else {
                        report(&path.to_string_lossy(), &input, &output, action)
                    }
                });
                match result {
                    Ok(code) => status = status.max(code),
                    Err(e) => {
                        eprintln!("{}: {e}", path.display());
                        status = 2;
                    }
                }
            }
            Ok(())
        })?;
    }
    Ok(status)
}

fn collect(
    path: &Path,
    package: bool,
    explicit: bool,
    excluded: &mut BTreeSet<PathBuf>,
    files: &mut BTreeMap<PathBuf, bool>,
) -> io::Result<()> {
    let ty = path.symlink_metadata()?.file_type();
    if ty.is_file() && path.extension().is_some_and(|e| e == "prvb") {
        files
            .entry(path.canonicalize()?)
            .and_modify(|e| *e |= explicit)
            .or_insert(explicit);
    } else if ty.is_dir() {
        // Literal paths are relative to the directory containing the file.
        // A file passed on the command line always bypasses discovery.
        let ignore = path.join(".proverbfmtignore");
        if ignore
            .symlink_metadata()
            .map(|m| m.is_file())
            .or_else(|e| {
                if e.kind() == io::ErrorKind::NotFound {
                    Ok(false)
                } else {
                    Err(e)
                }
            })?
        {
            for line in fs::read_to_string(ignore)?.lines().map(str::trim) {
                if !line.is_empty() && !line.starts_with('#') {
                    excluded.insert(path.join(line));
                }
            }
        }
        for entry in fs::read_dir(path)? {
            let entry = entry?;
            let child = entry.path();
            if excluded.contains(&child) {
                continue;
            }
            let kind = entry.file_type()?;
            if kind.is_dir() {
                if matches!(
                    entry.file_name().to_str(),
                    Some("target" | "node_modules" | ".git" | ".proverb" | ".lake" | "vendor")
                ) || (package && child.join("Proverb.toml").is_file())
                {
                    continue;
                }
            } else if !kind.is_file() || child.extension().is_none_or(|e| e != "prvb") {
                continue;
            }
            collect(&child, package, false, excluded, files)?;
        }
    } else {
        return Err(io::Error::other(
            "expected a regular .prvb file or directory",
        ));
    }
    Ok(())
}

fn format(name: &str, input: &str, mode: SourceKind) -> io::Result<String> {
    format_source(input, mode).map_err(|error| {
        io::Error::other(match error {
            FormatError::Syntax(ds) => {
                let src = Source::new(name, input);
                ds.iter().map(|d| render_text(&src, d)).collect::<String>()
            }
            FormatError::Preservation => {
                "formatter changed syntax or comments, refusing to write".to_owned()
            }
            FormatError::Depth => "syntax exceeds formatter nesting limit".to_owned(),
        })
    })
}

fn prepare(path: &Path, mode: SourceKind, explicit: bool) -> io::Result<Option<(String, String)>> {
    let input = fs::read_to_string(path)?;
    if input.starts_with("// Generated by ") {
        if explicit {
            return Err(io::Error::other(
                "generated file, format the generator instead",
            ));
        }
        return Ok(None);
    }
    if !explicit && input.lines().any(|l| l.trim_start().starts_with("//~")) {
        return Ok(None);
    }
    let output = format(&path.to_string_lossy(), &input, mode)?;
    Ok((input != output).then_some((input, output)))
}

fn report(name: &str, input: &str, output: &str, action: Action) -> io::Result<u8> {
    if input == output {
        return Ok(0);
    }
    if action == Action::Diff {
        let diff = similar::TextDiff::from_lines(input, output);
        write!(
            io::stdout().lock(),
            "{}",
            diff.unified_diff().header(name, name)
        )?;
    } else {
        writeln!(io::stdout().lock(), "{name}")?;
    }
    Ok(1)
}

fn replace(path: &Path, input: &str, output: &str) -> io::Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    tmp.write_all(output.as_bytes())?;
    tmp.as_file()
        .set_permissions(path.metadata()?.permissions())?;
    if path.symlink_metadata()?.is_symlink() || fs::read_to_string(path)? != input {
        return Err(io::Error::other("source changed during formatting"));
    }
    tmp.persist(path)?;
    Ok(())
}
