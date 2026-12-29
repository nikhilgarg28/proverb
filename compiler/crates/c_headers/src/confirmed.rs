//! Headers that a session need not check again.
use super::{Probe, collect, host_compiler, run};
use proverb_syntax::Diagnostic;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs::Metadata,
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};

/// The probes that the host's compiler accepted last, each with the files
/// that decided it. It accepts one again without running while no such file
/// is another one, and none is new where the compiler would have looked.
#[derive(Default)]
pub struct Confirmed(Vec<Row>);

struct Row {
    question: Question,
    read: Vec<(PathBuf, Stamp)>,
    /// Paths that the compiler may have tried and did not find.
    absent: Vec<PathBuf>,
}

/// What a compiler is asked, besides the headers.
#[derive(PartialEq)]
struct Question {
    text: String,
    dir: Option<PathBuf>,
    environment: Vec<Option<OsString>>,
}

impl Question {
    /// What selects the compiler and where it looks.
    const ENVIRONMENT: [&str; 7] = [
        "CC",
        "PATH",
        "CPATH",
        "C_INCLUDE_PATH",
        "COMPILER_PATH",
        "GCC_EXEC_PREFIX",
        "SDKROOT",
    ];

    fn of(probe: &Probe) -> Self {
        Self {
            text: probe.text.clone(),
            dir: probe.dir.clone(),
            environment: Self::ENVIRONMENT.map(std::env::var_os).into(),
        }
    }
}

#[derive(PartialEq)]
struct Stamp {
    bytes: u64,
    modified: SystemTime,
    /// A file that got its old time back is another one here.
    #[cfg(unix)]
    changed: (u64, i64, i64),
}

impl Stamp {
    fn of(path: &Path) -> Option<Self> {
        let file: Metadata = std::fs::metadata(path).ok()?;
        #[cfg(unix)]
        use std::os::unix::fs::MetadataExt;
        Some(Self {
            bytes: file.len(),
            modified: file.modified().ok()?,
            #[cfg(unix)]
            changed: (file.ino(), file.ctime(), file.ctime_nsec()),
        })
    }
}

impl Row {
    fn holds(&self) -> bool {
        let same = |(path, stamp): &(PathBuf, Stamp)| Stamp::of(path).as_ref() == Some(stamp);
        self.read.iter().all(same) && !self.absent.iter().any(|path| path.exists())
    }

    /// Nothing if what the compiler read is not known, or may have changed
    /// since the compiler started.
    fn new(question: Question, started: SystemTime, scratch: &Path) -> Option<Self> {
        let rule = std::fs::read_to_string(scratch.join(DEPENDENCIES)).ok()?;
        let read = prerequisites(&rule).filter(|name| name != "probe.c");
        let read: Vec<PathBuf> = read.map(|name| scratch.join(name)).collect();
        let mut bases: BTreeSet<PathBuf> = read
            .iter()
            .filter_map(|path| path.parent().map(Path::to_owned))
            .collect();
        bases.extend(question.dir.clone());
        bases.extend(search_directories(scratch)?);
        let mut absent = BTreeSet::new();
        for path in &read {
            // The names by which it can have been included.
            for name in bases.iter().filter_map(|base| path.strip_prefix(base).ok()) {
                let others = bases.iter().map(|base| base.join(name));
                absent.extend(others.filter(|other| !other.exists()));
            }
        }
        // The clock of a file system may be behind by some milliseconds.
        let settled = started.checked_sub(Duration::from_millis(50))?;
        let read = read.into_iter().map(|path| {
            let stamp = Stamp::of(&path).filter(|stamp| stamp.modified < settled)?;
            Some((path, stamp))
        });
        Some(Self {
            read: read.collect::<Option<_>>()?,
            absent: absent.into_iter().collect(),
            question,
        })
    }
}

const DEPENDENCIES: &str = "probe.d";

/// The files that a rule for `make` names, as C compilers write it.
fn prerequisites(rule: &str) -> impl Iterator<Item = String> {
    let (_, files) = rule.split_once(": ").unwrap_or_default();
    let mut names = vec![String::new()];
    let mut chars = files.chars().peekable();
    while let Some(c) = chars.next() {
        let name = names.last_mut().expect("never empty");
        match (c, chars.peek()) {
            ('\\', Some(' ' | '#')) | ('$', Some('$')) => name.extend(chars.next()),
            ('\\', Some('\n' | '\r')) => names.push(String::new()),
            (c, _) if c.is_whitespace() => names.push(String::new()),
            _ => name.push(c),
        }
    }
    names.into_iter().filter(|name| !name.is_empty())
}

/// Where the host's compiler looks for headers.
fn search_directories(scratch: &Path) -> Option<Vec<PathBuf>> {
    let mut command = host_compiler(scratch, None);
    command.env("LC_ALL", "C");
    let output = command.args(["-E", "-v", "probe.c"]).output().ok()?;
    let said = String::from_utf8(output.stderr).ok()?;
    let (_, list) = said.split_once("#include <...> search starts here:")?;
    let (list, _) = list.split_once("End of search list.")?;
    let lines = list.lines().map(str::trim).filter(|line| !line.is_empty());
    Some(lines.map(|line| scratch.join(line)).collect())
}

impl Confirmed {
    /// [`check`](super::check) with the host's compiler.
    pub fn check(&mut self, probes: &[Probe]) -> Result<Vec<(usize, Diagnostic)>, String> {
        let mut known = std::mem::take(&mut self.0);
        let mut rest = vec![];
        for probe in probes {
            let question = Question::of(probe);
            let at = known.iter().position(|row| row.question == question);
            match at.map(|at| known.swap_remove(at)).filter(Row::holds) {
                Some(row) => self.0.push(row),
                None => rest.push(probe),
            }
        }
        let results = collect(&rest, |probe| {
            let (mut row, started) = (None, SystemTime::now());
            let compiler = |scratch: &Path, dir: Option<&Path>| {
                let mut command = host_compiler(scratch, dir);
                command.args(["-MD", "-MF", DEPENDENCIES]);
                Ok(command)
            };
            let found = run(probe, &compiler, |scratch| {
                row = Row::new(Question::of(probe), started, scratch);
            })?;
            Ok::<_, String>((found, row))
        });
        let mut out = vec![];
        for (probe, result) in rest.iter().zip(results) {
            let (found, row) = result?;
            self.0.extend(row);
            out.extend(found.into_iter().map(|d| (probe.file, d)));
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_syntax::Span;

    #[test]
    fn a_rule_names_its_files() {
        let rule = "probe.o: probe.c /usr/include/a.h \\\n /x/with\\ space.h /x/$$y\\#.h\n";
        let names: Vec<_> = prerequisites(rule).collect();
        let expected = ["probe.c", "/usr/include/a.h", "/x/with space.h", "/x/$y#.h"];
        assert_eq!(names, expected);
        assert_eq!(prerequisites("").count(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn a_header_is_checked_again_when_another_file_can_decide_it() {
        let name = format!("proverb-confirmed-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        std::fs::create_dir_all(dir.join("part")).unwrap();
        let write = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            // Older than what a check starts from.
            std::thread::sleep(Duration::from_millis(100));
        };
        write(
            "outer.h",
            "#include \"stdlib.h\"\n#include \"part/inner.h\"\n",
        );
        write("part/inner.h", "int here(int);\n");
        let probe = Probe {
            file: 3,
            dir: Some(dir.clone()),
            header: "outer.h".into(),
            span: Span::new(0, 0),
            text: "#include <stddef.h>\n#include \"outer.h\"\nint here(int);\n".into(),
            include: 2,
            claims: vec![],
        };
        let mut confirmed = Confirmed::default();
        let mut check = |errors: usize| {
            let found = confirmed.check(std::slice::from_ref(&probe)).unwrap();
            assert_eq!(found.len(), errors, "{found:?}");
            confirmed.0.first().map(Row::holds)
        };
        assert_eq!(check(0), Some(true));
        assert_eq!(check(0), Some(true));
        // a header that a header includes
        write("part/inner.h", "int here(long);\n");
        assert_eq!(check(1), None);
        write("part/inner.h", "int here(int);\n");
        assert_eq!(check(0), Some(true));
        // one that comes before another
        write("stdlib.h", "#error \"found first\"\n");
        assert_eq!(check(1), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
