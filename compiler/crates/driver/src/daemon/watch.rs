//! Notice when a source is saved.
use std::{collections::BTreeSet, io, path::PathBuf};

#[cfg(target_os = "linux")]
pub(super) struct Watch {
    events: std::sync::Arc<std::os::fd::OwnedFd>,
    folders: std::collections::BTreeMap<PathBuf, i32>,
}

#[cfg(target_os = "linux")]
impl Watch {
    /// Call `saved` for each source that is saved in a folder that this
    /// follows, until it answers `false`.
    pub fn new(mut saved: impl FnMut() -> bool + Send + 'static) -> io::Result<Self> {
        use rustix::fs::inotify::{CreateFlags, ReadFlags, Reader, init};
        let events = std::sync::Arc::new(init(CreateFlags::CLOEXEC)?);
        let from = events.clone();
        std::thread::Builder::new().spawn(move || {
            let mut buffer = [std::mem::MaybeUninit::uninit(); 4096];
            let mut reader = Reader::new(&*from, &mut buffer);
            loop {
                let source = match reader.next() {
                    Ok(event) => {
                        let name = event.file_name().map(std::ffi::CStr::to_bytes);
                        // Some were lost where there are too many.
                        event.events().contains(ReadFlags::QUEUE_OVERFLOW)
                            || name.is_some_and(is_source)
                    }
                    Err(rustix::io::Errno::INTR) => false,
                    Err(_) => return,
                };
                if source && !saved() {
                    return;
                }
            }
        })?;
        Ok(Self {
            events,
            folders: Default::default(),
        })
    }

    /// Follow these folders and no others. Those that the system refuses
    /// are left out: the next command finds what was saved there.
    pub fn follow(&mut self, folders: BTreeSet<PathBuf>) {
        use rustix::fs::inotify::{WatchFlags, add_watch, remove_watch};
        self.folders.retain(|folder, id| {
            let keep = folders.contains(folder);
            if !keep {
                let _ = remove_watch(&*self.events, *id);
            }
            keep
        });
        for folder in folders {
            if self.folders.contains_key(&folder) {
                continue;
            }
            // Editors write a file in place or move a new one there.
            let saves = WatchFlags::CLOSE_WRITE | WatchFlags::MOVED_TO | WatchFlags::ONLYDIR;
            if let Ok(id) = add_watch(&*self.events, &folder, saves) {
                self.folders.insert(folder, id);
            }
        }
    }
}

/// macOS tells of a whole tree what changed in it, to a callback on a thread of
/// its own. It names each folder without symbolic links.
#[cfg(target_os = "macos")]
pub(super) struct Watch {
    told: std::sync::Arc<Told>,
    stream: Option<fsevents::Stream>,
}

#[cfg(target_os = "macos")]
struct Told {
    folders: std::sync::Mutex<BTreeSet<PathBuf>>,
    saved: std::sync::Mutex<Box<dyn FnMut() -> bool + Send>>,
}

#[cfg(target_os = "macos")]
impl Told {
    fn event(&self, path: &std::path::Path, flags: u32) {
        use std::os::unix::ffi::OsStrExt;
        let source = || {
            let (Some(folder), Some(name)) = (path.parent(), path.file_name()) else {
                return false;
            };
            flags & fsevents::CONTENT != 0
                && is_source(name.as_bytes())
                && self.folders.lock().expect("folders").contains(folder)
        };
        // Some were lost where there are too many.
        if flags & fsevents::LOST != 0 || source() {
            (self.saved.lock().expect("what to call"))();
        }
    }
}

#[cfg(target_os = "macos")]
impl Watch {
    /// Call `saved` for each source that is saved in a folder that this
    /// follows. It answers `false` once nobody listens, which changes nothing
    /// here: the daemon then ends, and this with it.
    pub fn new(saved: impl FnMut() -> bool + Send + 'static) -> io::Result<Self> {
        Ok(Self {
            told: std::sync::Arc::new(Told {
                folders: Default::default(),
                saved: std::sync::Mutex::new(Box::new(saved)),
            }),
            stream: None,
        })
    }

    /// Follow these folders and no others. Those that the system refuses
    /// are left out: the next command finds what was saved there.
    pub fn follow(&mut self, folders: BTreeSet<PathBuf>) {
        let folders: BTreeSet<_> = (folders.iter())
            .filter_map(|folder| std::fs::canonicalize(folder).ok())
            .collect();
        // One that did not start is tried again.
        let runs = self.stream.is_some() || folders.is_empty();
        if runs && *self.told.folders.lock().expect("folders") == folders {
            return;
        }
        (self.told.folders.lock().expect("folders")).clone_from(&folders);
        // The new one goes on where the old one stops.
        let since = self.stream.take().map(fsevents::Stream::end);
        let told = self.told.clone();
        let event = move |path: &std::path::Path, flags| told.event(path, flags);
        self.stream = fsevents::Stream::start(&folders, since, Box::new(event));
    }
}

#[cfg(target_os = "macos")]
mod fsevents;

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn is_source(name: &[u8]) -> bool {
    name.ends_with(b".prvb") || name == b"Proverb.toml"
}

/// Other systems do not tell yet.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(super) struct Watch;

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
impl Watch {
    pub fn new(_: impl FnMut() -> bool + Send + 'static) -> io::Result<Self> {
        Err(io::ErrorKind::Unsupported.into())
    }

    pub fn follow(&mut self, _: BTreeSet<PathBuf>) {}
}
