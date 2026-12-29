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

#[cfg(target_os = "linux")]
fn is_source(name: &[u8]) -> bool {
    name.ends_with(b".prvb") || name == b"Proverb.toml"
}

/// Other systems do not tell yet.
#[cfg(not(target_os = "linux"))]
pub(super) struct Watch;

#[cfg(not(target_os = "linux"))]
impl Watch {
    pub fn new(_: impl FnMut() -> bool + Send + 'static) -> io::Result<Self> {
        Err(io::ErrorKind::Unsupported.into())
    }

    pub fn follow(&mut self, _: BTreeSet<PathBuf>) {}
}
