//! The few functions of macOS that tell what changes in folders.
use std::{
    collections::BTreeSet,
    ffi::{CStr, CString, OsStr, c_char, c_void},
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
    ptr::{null, null_mut},
};

/// Something was created, renamed or written: `ItemCreated`, `ItemRenamed`,
/// `ItemModified`.
pub const CONTENT: u32 = 0x100 | 0x800 | 0x1000;
/// `MustScanSubDirs`: events were dropped.
pub const LOST: u32 = 0x1;

/// `NoDefer` and `FileEvents`: at once, and with the path of each file.
const FLAGS: u32 = 0x2 | 0x10;

type Event = Box<dyn Fn(&Path, u32) + Send + Sync>;
type Callback =
    unsafe extern "C" fn(*const c_void, *mut c_void, usize, *mut c_void, *const u32, *const u64);

#[repr(C)]
struct Context {
    version: isize,
    info: *mut c_void,
    retain: *const c_void,
    release: *const c_void,
    describe: *const c_void,
}

#[link(name = "CoreServices", kind = "framework")]
unsafe extern "C" {
    static kCFTypeArrayCallBacks: c_void;
    fn CFStringCreateWithFileSystemRepresentation(
        allocator: *const c_void,
        path: *const c_char,
    ) -> *const c_void;
    fn CFArrayCreate(
        allocator: *const c_void,
        values: *const *const c_void,
        count: isize,
        callbacks: *const c_void,
    ) -> *const c_void;
    fn CFRelease(object: *const c_void);
    fn FSEventsGetCurrentEventId() -> u64;
    fn FSEventStreamCreate(
        allocator: *const c_void,
        callback: Callback,
        context: *const Context,
        paths: *const c_void,
        since: u64,
        latency: f64,
        flags: u32,
    ) -> *mut c_void;
    fn FSEventStreamSetDispatchQueue(stream: *mut c_void, queue: *mut c_void);
    fn FSEventStreamStart(stream: *mut c_void) -> u8;
    fn FSEventStreamStop(stream: *mut c_void);
    fn FSEventStreamInvalidate(stream: *mut c_void);
    fn FSEventStreamRelease(stream: *mut c_void);
    fn FSEventStreamGetLatestEventId(stream: *mut c_void) -> u64;
}
unsafe extern "C" {
    fn dispatch_queue_create(label: *const c_char, attributes: *const c_void) -> *mut c_void;
    fn dispatch_sync_f(
        queue: *mut c_void,
        context: *mut c_void,
        work: unsafe extern "C" fn(*mut c_void),
    );
    fn dispatch_release(queue: *mut c_void);
}

/// Calls a function for each change in some folders and what is in them.
pub struct Stream {
    stream: *mut c_void,
    queue: *mut c_void,
    event: *mut Event,
    started: bool,
}

// SAFETY: The system lets any thread use these objects, and one value alone
// refers to them.
unsafe impl Send for Stream {}

impl Stream {
    /// Tells of everything after the event `since`, or from now on.
    pub fn start(folders: &BTreeSet<PathBuf>, since: Option<u64>, event: Event) -> Option<Self> {
        let paths: Vec<_> = (folders.iter())
            .filter_map(|folder| CString::new(folder.as_os_str().as_bytes()).ok())
            .collect();
        if paths.is_empty() {
            return None;
        }
        let event = Box::into_raw(Box::new(event));
        let context = Context {
            version: 0,
            info: event.cast(),
            retain: null(),
            release: null(),
            describe: null(),
        };
        // SAFETY: Each object is released once: the strings and their list
        // here, as the stream has its own reference, the others in `drop`.
        // `event` lives until then.
        unsafe {
            let since = since.unwrap_or_else(|| FSEventsGetCurrentEventId());
            let mut names: Vec<_> = (paths.iter())
                .map(|path| CFStringCreateWithFileSystemRepresentation(null(), path.as_ptr()))
                .collect();
            names.retain(|name| !name.is_null());
            let count = names.len() as isize;
            let list = CFArrayCreate(
                null(),
                names.as_ptr(),
                count,
                &raw const kCFTypeArrayCallBacks,
            );
            let stream = FSEventStreamCreate(null(), told, &context, list, since, 0.0, FLAGS);
            for object in names.into_iter().chain([list]) {
                CFRelease(object);
            }
            let queue = dispatch_queue_create(c"proverb.watch".as_ptr(), null());
            let mut this = Self {
                stream,
                queue,
                event,
                started: false,
            };
            if !stream.is_null() {
                FSEventStreamSetDispatchQueue(stream, queue);
                this.started = FSEventStreamStart(stream) != 0;
            }
            this.started.then_some(this)
        }
    }

    /// The last event that it told of.
    pub fn end(self) -> u64 {
        // SAFETY: A started stream is one.
        unsafe { FSEventStreamGetLatestEventId(self.stream) }
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        unsafe extern "C" fn nothing(_: *mut c_void) {}
        // SAFETY: What `start` made, in the order that the system asks for.
        // Once the queue has done one more thing, no callback runs, and none
        // follows for a stream that is invalid.
        unsafe {
            if !self.stream.is_null() {
                if self.started {
                    FSEventStreamStop(self.stream);
                }
                FSEventStreamInvalidate(self.stream);
                FSEventStreamRelease(self.stream);
            }
            dispatch_sync_f(self.queue, null_mut(), nothing);
            dispatch_release(self.queue);
            drop(Box::from_raw(self.event));
        }
    }
}

unsafe extern "C" fn told(
    _: *const c_void,
    event: *mut c_void,
    count: usize,
    paths: *mut c_void,
    flags: *const u32,
    _: *const u64,
) {
    // SAFETY: `event` is what `start` gave the stream, and the system passes
    // as many C strings and flags as it says.
    unsafe {
        let event = &*event.cast::<Event>();
        let paths = paths.cast::<*const c_char>();
        for i in 0..count {
            let path = CStr::from_ptr(*paths.add(i));
            event(Path::new(OsStr::from_bytes(path.to_bytes())), *flags.add(i));
        }
    }
}
