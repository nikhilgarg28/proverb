//! What compiled code calls in order to run on several threads.
use std::cell::UnsafeCell;
use std::ptr::{null_mut, without_provenance_mut};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// Two words that a thread keeps for its compiled code: the first is the
/// address of a region from `malloc`, or null.
#[repr(C)]
struct Scratch {
    base: *mut u8,
    top: usize,
}

struct Region(UnsafeCell<Scratch>);

impl Drop for Region {
    fn drop(&mut self) {
        // SAFETY: The thread runs no compiled code any more, and nothing else
        // knows the region.
        unsafe { libc::free(self.0.get_mut().base.cast()) }
    }
}

thread_local! {
    static SCRATCH: Region = const {
        Region(UnsafeCell::new(Scratch { base: null_mut(), top: 0 }))
    };
}

/// The calling thread's words, with a region of that size.
pub(super) extern "C" fn scratch(bytes: usize) -> *mut u64 {
    let words = SCRATCH.with(|scratch| scratch.0.get());
    // SAFETY: Only this thread uses its words.
    unsafe {
        if (*words).base.is_null() {
            (*words).base = libc::malloc(bytes).cast();
            if (*words).base.is_null() {
                std::process::abort();
            }
        }
    }
    words.cast()
}

/// Takes the address of a pointer, and writes one to the first address.
type Run = unsafe extern "C" fn(*mut *mut u8, *mut *mut u8);

struct Job {
    run: Run,
    argument: *mut u8,
}

extern "C" fn enter(job: *mut libc::c_void) -> *mut libc::c_void {
    // SAFETY: `start` made it for this thread alone.
    let mut job = *unsafe { Box::from_raw(job.cast::<Job>()) };
    let mut result = null_mut();
    // SAFETY: The compiler gave a function of this type.
    unsafe { (job.run)(&mut result, &mut job.argument) };
    result.cast()
}

/// Whether this process ever had more threads than its first.
pub(super) static SEVERAL: AtomicBool = AtomicBool::new(false);

/// Start a thread that calls that function once. Gives the thread's handle,
/// or zero when the system has no thread to give.
pub(super) extern "C" fn start(run: Run, argument: *mut u8) -> usize {
    SEVERAL.store(true, Relaxed);
    let job = Box::into_raw(Box::new(Job { run, argument }));
    let mut thread = 0;
    // SAFETY: The thread owns the job from here on.
    if unsafe { libc::pthread_create(&mut thread, std::ptr::null(), enter, job.cast()) } == 0 {
        // It has this type on macOS, and another one of its size on Linux.
        #[allow(clippy::unnecessary_cast)]
        return thread as usize;
    }
    // SAFETY: There is no thread that could own it.
    drop(unsafe { Box::from_raw(job) });
    0
}

/// Wait for a thread and give what its function gave.
pub(super) extern "C" fn join(thread: usize) -> *mut u8 {
    let mut result = without_provenance_mut(0);
    // SAFETY: Compiled code waits once for each thread that it started.
    if unsafe { libc::pthread_join(thread as libc::pthread_t, &mut result) } != 0 {
        std::process::abort();
    }
    result.cast()
}
