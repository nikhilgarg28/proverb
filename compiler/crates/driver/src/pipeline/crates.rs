//! The crates of a session. Each is loaded again on every request, and what
//! the driver adds to a file or reads from it is kept while the file is the
//! same or was edited inside one function.
use super::Result;
use crate::dependency_trust::Declaration;
use crate::testing::{BRIDGE_PREFIX, FileWrappers};
use proverb_resolve::organization::{CrateSession, FileInput, Rows};
use std::collections::HashSet;
use std::sync::Arc;

#[derive(Default)]
pub(super) struct LiveCrate {
    pub(super) session: CrateSession,
    bridged: Option<Bridged>,
}

struct Bridged {
    name: String,
    tests: bool,
    from: Rows,
    to: BridgedCrate,
    /// The last revision without errors of each file.
    files: Vec<BridgedFile>,
}

/// A crate with the bridges of its tests, if it is built for these.
#[derive(Clone, Default)]
pub(super) struct BridgedCrate {
    /// Its files as they were selected.
    pub(super) source: Rows,
    pub(super) files: Rows,
    pub(super) wrappers: Arc<Vec<FileWrappers>>,
    /// the first trusted declaration
    pub(super) trusted: Option<Declaration>,
}

/// One file as it was selected, and with the bridges after it.
struct BridgedFile {
    from: Arc<FileInput>,
    to: Arc<FileInput>,
    /// the text of the bridges
    suffix: String,
    wrappers: FileWrappers,
    trusted: Option<Declaration>,
}

impl BridgedFile {
    fn read(package: &str, from: &Arc<FileInput>, tests: bool) -> Result<Self> {
        let trusted = Declaration::of(from);
        let mut to = from.clone();
        let mut wrappers = vec![];
        if tests {
            let (mut text, mut parsed) = (from.text.clone(), from.parsed.clone());
            wrappers = crate::testing::add_file_wrappers(
                (package, &from.module.logical_path),
                &mut text,
                &mut parsed,
                &mut HashSet::new(),
            )?;
            if !wrappers.is_empty() {
                to = Arc::new(FileInput {
                    path: from.path.clone(),
                    text,
                    parsed,
                    module: from.module.clone(),
                });
            }
        }
        Ok(Self {
            from: from.clone(),
            suffix: to.text.as_str()[from.text.len()..].to_owned(),
            to,
            wrappers: wrappers.into(),
            trusted,
        })
    }

    fn names(&self) -> impl Iterator<Item = &str> {
        self.wrappers.iter().map(|wrapper| wrapper.name())
    }

    /// Follow an edit inside one function. A tree records none that adds or
    /// removes a declaration or an attribute.
    fn advance(&mut self, from: &Arc<FileInput>) -> bool {
        if Arc::ptr_eq(&self.from, from) {
            return true;
        }
        let (old, new) = (&self.from.parsed.tree, &from.parsed.tree);
        let mut tree = self.to.parsed.tree.clone();
        if !old.shares_layout(new) {
            let body = new.body_since(old);
            let Some(edit) = new.edit_since(old).or_else(|| body.map(|b| b.bytes())) else {
                return false;
            };
            let projected = if body.is_some() {
                let written = edit.old().start as usize..edit.end() as usize;
                if (from.text.slice(written)).is_none_or(|s| s.contains(BRIDGE_PREFIX)) {
                    return false;
                }
                new.project_body(old, &tree)
            } else {
                tree.project_edit(edit)
            };
            let Some(projected) = projected else {
                return false;
            };
            tree = projected;
            if !self.wrappers.is_empty() {
                for wrapper in Arc::make_mut(&mut self.wrappers) {
                    wrapper.project(edit, body);
                }
            }
        }
        self.from = from.clone();
        self.to = if self.wrappers.is_empty() {
            from.clone()
        } else {
            let mut text = from.text.clone();
            text.append_generated(&self.suffix);
            let mut parsed = from.parsed.clone();
            parsed.tree = tree;
            Arc::new(FileInput {
                path: from.path.clone(),
                text,
                parsed,
                module: from.module.clone(),
            })
        };
        true
    }
}

impl BridgedCrate {
    /// Look at every file, and keep nothing.
    pub(super) fn read(name: &str, mut files: Rows, tests: bool) -> Result<Self> {
        let trusted = files.iter().find_map(|file| Declaration::of(file));
        let source = files.clone();
        let mut wrappers = vec![];
        if tests {
            let files = Arc::make_mut(&mut files).as_mut_slice();
            wrappers = crate::testing::add_report_wrappers(name, files)?;
        }
        Ok(Self {
            source,
            files,
            wrappers: wrappers.into(),
            trusted,
        })
    }
}

impl LiveCrate {
    /// Whether nothing is kept yet.
    pub(super) fn is_new(&self) -> bool {
        self.bridged.is_none()
    }

    /// `BridgedCrate::read` of a crate that this session loaded.
    pub(super) fn bridge(&mut self, name: &str, from: Rows, tests: bool) -> Result<BridgedCrate> {
        let old = self.bridged.take();
        let old = old.filter(|old| old.name == name && old.tests == tests);
        let old = match old {
            Some(old) if Arc::ptr_eq(&old.from, &from) => {
                let to = old.to.clone();
                self.bridged = Some(old);
                return Ok(to);
            }
            Some(old) => old.files,
            None => vec![],
        };
        let Some((files, to)) = follow(old, name, &from, tests)? else {
            return BridgedCrate::read(name, from, tests);
        };
        self.bridged = Some(Bridged {
            name: name.to_owned(),
            tests,
            from,
            to: to.clone(),
            files,
        });
        Ok(to)
    }
}

/// Each file alone. None if a name of the source or of two tests clashes
/// with that of a bridge.
fn follow(
    old: Vec<BridgedFile>,
    name: &str,
    from: &Rows,
    tests: bool,
) -> Result<Option<(Vec<BridgedFile>, BridgedCrate)>> {
    let mut old = std::collections::VecDeque::from(old);
    let mut files = Vec::with_capacity(from.len());
    let (mut to, mut wrappers) = (Vec::new(), Vec::new());
    let (mut trusted, mut renamed) = (None, false);
    for row in &**from {
        // Files keep their order, so one that is new or gone aside the
        // same one comes next.
        let same = |file: &BridgedFile| {
            let (old, new) = (&file.from, row);
            Arc::ptr_eq(old, new)
                || (&old.module.logical_path, &old.module.physical_path)
                    == (&new.module.logical_path, &new.module.physical_path)
        };
        let mut kept = old.iter().position(same).and_then(|at| old.remove(at));
        let clean = row.parsed.diags.is_empty();
        let follows = |file: &mut BridgedFile| clean && file.advance(row);
        let file = match kept.take_if(|file| follows(file)) {
            Some(file) => file,
            None => {
                if clean && row.text.contains(BRIDGE_PREFIX) {
                    return Ok(None);
                }
                let file = BridgedFile::read(name, row, tests)?;
                let same = kept
                    .as_ref()
                    .is_some_and(|old| old.names().eq(file.names()));
                renamed |= !same && !file.wrappers.is_empty();
                files.extend(kept.filter(|_| !clean));
                file
            }
        };
        to.push(file.to.clone());
        if tests {
            wrappers.push(file.wrappers.clone());
        }
        trusted = trusted.or_else(|| file.trusted.clone());
        if clean {
            files.push(file);
        }
    }
    let mut names = HashSet::new();
    let mut all = wrappers.iter().flat_map(|wrappers| &**wrappers);
    if renamed && !all.all(|wrapper| names.insert(wrapper.name())) {
        return Ok(None);
    }
    let to = BridgedCrate {
        source: from.clone(),
        files: to.into(),
        wrappers: wrappers.into(),
        trusted,
    };
    Ok(Some((files, to)))
}
