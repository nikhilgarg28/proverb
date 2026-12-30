//! The texts and the trees of a session's files, for all of its targets.
use super::Timings;
use super::disk::{Paths, Seen};
use crate::restart::archive::Archive;
use proverb_resolve::organization::Sources;
use proverb_syntax::hash::FastMap;
use proverb_syntax::{Parsed, SourceText};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// Raw parses have no target configuration, ordinals or generated wrappers.
/// Never hold this lock across a worker join.
#[derive(Default, Clone)]
pub(crate) struct ModuleParses(Arc<Mutex<ModuleInputs>>);

/// How many requests a file stays that they do not read.
const IDLE: u8 = 16;

#[derive(Default)]
struct ModuleInputs {
    archives: Vec<(Arc<Archive>, Vec<SourceText>)>,
    pinned: Option<Arc<SourceEdit>>,
    base: Option<String>,
    paths: Paths,
    /// The files that the last requests read, by their paths without links.
    modules: FastMap<PathBuf, Module>,
    // Set only for the current request. The next plain run reloads disk.
    edit: Option<(PathBuf, SourceText)>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct SourceEdit {
    pub base: usize,
    pub snapshot: Option<String>,
    pub path: PathBuf,
    pub start: usize,
    pub end: usize,
    pub text: String,
}

struct Module {
    /// How the file was when it was read. None for a text from elsewhere.
    seen: Option<Seen>,
    /// This request found the file as it was then.
    unchanged: bool,
    text: SourceText,
    /// the tree of `text`, once somebody asked for it
    parsed: Option<Parsed>,
    /// The last revision without errors. The next one is read as an edit
    /// of it.
    clean: Option<(SourceText, Parsed)>,
    /// `ahead` parsed the text, and nobody has asked for the tree.
    ahead: bool,
    /// Only the parts of the file that a restart needed.
    partial: bool,
    /// How many requests ago it was read. The current one keeps what it
    /// found.
    age: u8,
}

impl Module {
    fn new(text: SourceText, seen: Option<Seen>) -> Self {
        Self {
            seen,
            unchanged: false,
            text,
            parsed: None,
            clean: None,
            ahead: false,
            partial: false,
            age: 0,
        }
    }

    fn take(&mut self, text: SourceText, seen: Option<Seen>) {
        if !text.same(&self.text) {
            self.parsed = None;
            self.text = text;
        }
        (self.seen, self.age) = (seen, 0);
    }

    fn read(file: &Path) -> io::Result<Self> {
        let seen = Seen::now(file)?;
        let text = std::fs::read_to_string(file)?;
        Ok(Self::new(text.into(), Some(seen)))
    }

    fn parsed(&mut self, parsed: Parsed) {
        if parsed.diags.is_empty() {
            self.clean = Some((self.text.clone(), parsed.clone()));
        }
        self.parsed = Some(parsed);
    }
}

impl ModuleParses {
    pub(crate) fn measure(&self, timings: &mut Timings) {
        for (archive, sources) in self.0.lock().unwrap().archives.drain(..) {
            timings.stages.push(serde_json::json!({"stage":"snapshot-source","ms":0.0,"read_bytes":archive.bytes_read(),"total_bytes":archive.len,"flattened":sources.iter().filter(|s|s.physical_loaded()).count()}));
        }
    }

    pub(crate) fn pinned(&self) -> bool {
        self.0.lock().unwrap().pinned.is_some()
    }

    /// The edit of a saved revision that this request asks for.
    pub(super) fn pin(&self) -> Option<Arc<SourceEdit>> {
        self.0.lock().unwrap().pinned.clone()
    }

    pub(crate) fn published(&self, id: Option<String>, test: bool) {
        let mut state = self.0.lock().unwrap();
        if !test || state.base == id {
            state.base = id;
        } else {
            state.base = None;
        }
    }

    pub(crate) fn snapshot(&self) -> Option<String> {
        self.0.lock().unwrap().base.clone()
    }

    /// Take the files that a restart read from an archive.
    pub(super) fn restored(
        &self,
        archive: Arc<Archive>,
        files: impl IntoIterator<Item = (PathBuf, (SourceText, Parsed))>,
    ) {
        let mut state = self.0.lock().unwrap();
        let mut texts = Vec::new();
        for (path, (text, parsed)) in files {
            texts.push(text.clone());
            let module = Module {
                parsed: Some(parsed),
                partial: true,
                ..Module::new(text, None)
            };
            state.modules.insert(path, module);
        }
        if state.pinned.is_some() {
            state.archives.push((archive, texts));
        }
    }

    pub(crate) fn replace(&self, mut edit: SourceEdit) -> Option<()> {
        let path = edit.path.canonicalize().ok()?;
        let mut state = self.0.lock().unwrap();
        if let Some(id) = &edit.snapshot {
            if edit.base != 0 || blake3::Hash::from_hex(id).is_err() {
                return None;
            }
            edit.path = path;
            state.pinned = Some(Arc::new(edit));
            return Some(());
        }
        let old = state.modules.get(&path)?;
        let range = edit.start..edit.end;
        let next = if old.partial {
            let text = old.text.physical()?;
            let parsed = proverb_syntax::parse_direct_captures(text);
            SourceText::from(text).splice(&parsed.tree, range, &edit.text)?
        } else {
            let parsed = old.parsed.as_ref().filter(|p| p.diags.is_empty())?;
            old.text.splice(&parsed.tree, range, &edit.text)?
        };
        state.edit = Some((path, next));
        Some(())
    }

    /// Ask about each file that the last request read whether it is still
    /// as it was, on up to `threads` threads.
    pub(super) fn look(&self, threads: usize) {
        /// With fewer, waking the threads costs more than they save.
        const MANY: usize = 128;
        let mut state = self.0.lock().unwrap();
        let known = (state.modules.iter_mut()).filter(|(_, m)| m.age == 1 && !m.unchanged);
        let known = known.filter_map(|(path, m)| Some((path, m.seen?, &mut m.unchanged)));
        let known: Vec<_> = known.collect();
        if threads == 1 || known.len() < MANY {
            return;
        }
        let same = proverb_resolve::in_parallel(known.len(), threads, |i| {
            let (path, seen, _) = &known[i];
            Seen::now(path).is_ok_and(|now| seen.same(&now))
        });
        for ((.., unchanged), same) in known.into_iter().zip(same) {
            *unchanged = same;
        }
    }

    /// Read and parse the files that are new to the session, on up to
    /// `threads` threads. Those that cannot be read are left out.
    fn ahead(&self, files: &[PathBuf], threads: usize) {
        let mut new: Vec<_> = files.iter().collect();
        {
            let state = self.0.lock().unwrap();
            let edited = state.edit.as_ref().map(|(path, _)| path);
            new.retain(|&file| !state.modules.contains_key(file) && edited != Some(file));
        }
        let read = proverb_resolve::in_parallel(new.len(), threads, |i| {
            let mut module = Module::read(new[i]).ok()?;
            module.parsed(proverb_syntax::parse_direct_captures(&module.text));
            module.ahead = true;
            Some(module)
        });
        let read = new.into_iter().cloned().zip(read);
        let read = read.filter_map(|(file, module)| Some((file, module?)));
        self.0.lock().unwrap().modules.extend(read);
    }

    /// The text of a file, which stays the same for the whole request.
    pub(super) fn source(&self, file: &Path) -> io::Result<SourceText> {
        let state = &mut *self.0.lock().unwrap();
        let edited = (state.edit.as_ref()).filter(|(path, _)| path == file);
        // An edit of a part is an edit of the whole file.
        let module = state.modules.get_mut(file);
        let module = module.filter(|m| !m.partial || m.age == 0 && edited.is_none());
        let Some(module) = module else {
            let module = match edited {
                Some((_, text)) => Module::new(text.clone(), None),
                None => Module::read(file)?,
            };
            let text = module.text.clone();
            state.modules.insert(file.to_owned(), module);
            return Ok(text);
        };
        if let Some((_, text)) = edited {
            module.take(text.clone(), None);
        } else if module.age > 0 && module.unchanged {
            module.age = 0;
        } else if module.age > 0 {
            let now = Seen::now(file)?;
            if (module.seen.as_ref()).is_some_and(|seen| seen.same(&now)) {
                module.age = 0;
            } else {
                let text = std::fs::read_to_string(file)?;
                let text = match &module.clean {
                    _ if *module.text == *text => module.text.clone(),
                    Some((clean, parsed)) => clean.reread(&parsed.tree, text),
                    None => text.into(),
                };
                module.take(text, Some(now));
            }
        }
        Ok(module.text.clone())
    }

    /// The tree of a text that `source` gave, and whether nothing was
    /// parsed for it. `splices` counts those parsed as a revision of the
    /// last one.
    pub(super) fn read(
        &self,
        file: &Path,
        text: &SourceText,
        splices: &mut usize,
    ) -> (Parsed, bool) {
        let mut state = self.0.lock().unwrap();
        let module = state.modules.get_mut(file).expect("its text was read");
        if std::mem::take(&mut module.partial) {
            // A restart decodes only the parts that its target uses.
            module.parsed = None;
        }
        if module.text.same(text)
            && let Some(parsed) = &module.parsed
        {
            return (parsed.clone(), !std::mem::take(&mut module.ahead));
        }
        let again = module.clean.as_ref().and_then(|(old, parsed)| {
            if old.same(text) {
                Some((parsed.clone(), true))
            } else if text.change_since(old).is_some() {
                Some((proverb_syntax::reparse_revision(old, parsed, text)?, false))
            } else {
                Some((proverb_syntax::reparse_module(old, parsed, text)?, false))
            }
        });
        *splices += usize::from(again.as_ref().is_some_and(|(_, same)| !same));
        let (parsed, hit) =
            again.unwrap_or_else(|| (proverb_syntax::parse_direct_captures(text), false));
        module.parsed(parsed.clone());
        (parsed, hit)
    }

    /// Whether the files that this request read from the file system are
    /// there as they were read.
    pub(super) fn verify(&self) -> bool {
        let state = self.0.lock().unwrap();
        let read = state
            .modules
            .iter()
            .filter(|(_, m)| m.age == 0 && m.seen.is_some());
        let same = |(path, module): (&PathBuf, &Module)| {
            std::fs::read_to_string(path).is_ok_and(|text| *text == *module.text)
        };
        state.paths.verify() && read.into_iter().all(same)
    }

    /// The folders of the files that it has.
    #[cfg(unix)]
    pub(crate) fn folders(&self) -> std::collections::BTreeSet<PathBuf> {
        let state = self.0.lock().unwrap();
        let folders = state.modules.keys().filter_map(|file| file.parent());
        folders.map(Path::to_owned).collect()
    }

    pub(crate) fn finish(&self, discard: bool) {
        let mut state = self.0.lock().unwrap();
        state.edit = None;
        state.base = None;
        state.pinned = None;
        state.paths.finish();
        // Another target's next command may read a file that this one did not.
        (state.modules).retain(|_, module| {
            module.age += 1;
            module.unchanged = false;
            !discard && module.age <= IDLE
        });
    }
}

/// The files of one package, as the loader asks for them.
pub(super) struct PackageFiles<'a, P> {
    pub(super) files: &'a ModuleParses,
    /// the directory of the package, without links
    pub(super) package: &'a Path,
    pub(super) parse: P,
}

impl<P: FnMut(&Path, &SourceText) -> Parsed> Sources for PackageFiles<'_, P> {
    fn canonical(&mut self, path: &Path) -> io::Result<PathBuf> {
        let mut state = self.files.0.lock().unwrap();
        state.paths.canonical(self.package, path)
    }
    fn exists(&mut self, path: &Path) -> io::Result<bool> {
        let mut state = self.files.0.lock().unwrap();
        state.paths.exists(self.package, path)
    }
    fn read(&mut self, file: &Path) -> io::Result<SourceText> {
        self.files.source(file)
    }
    fn parse(&mut self, file: &Path, text: &SourceText) -> Parsed {
        (self.parse)(file, text)
    }
    fn ahead(&mut self, files: &[PathBuf], threads: usize) {
        self.files.ahead(files, threads);
    }
    fn answers(&mut self) -> Option<u64> {
        Some(self.files.0.lock().unwrap().paths.revision())
    }
}
