//! The slots of one run, on a CPU where a thread has to wait before it runs
//! new code.
//!
//! The compiler writes the address of each new body to the slots of the image,
//! at any time. A run that called functions through those could jump to a body
//! that another run asked for, before its core has the code. So it has slots of
//! its own. It takes over what the image has when it starts, and whenever it
//! waited for the compiler, and then waits for the code too.
//!
//! Only the thread that takes over waits. If the run has others, new slots lead
//! them to an entry that waits at each call.
use super::{threads::SEVERAL, worker::find};
use crate::space::{FUNCTIONS, IMAGE_SLOTS_SIZE, SLOTS, SLOTS_SIZE};
use crate::{arch, memory};
use anyhow::{Result, ensure};
use std::{
    os::fd::AsFd,
    slice,
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering::*},
    },
};

/// Below the slots: the addresses of the functions whose slots lead to
/// [`arch::settle`].
const BODIES: u64 = SLOTS - SLOTS_SIZE;

/// Get memory for the slots of a run, which each process that this one forks
/// then has for itself.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(super) unsafe fn map() -> Result<()> {
    // SAFETY: As the caller says.
    unsafe { memory::map_own(BODIES, 2 * SLOTS_SIZE)? };
    Ok(())
}

/// # Safety
/// [`map`] was called, and `start` is that of the slots or of the bodies.
unsafe fn words(start: u64) -> &'static [AtomicU64] {
    // SAFETY: That memory stays, and everything uses it as atomics.
    unsafe { slice::from_raw_parts(start as *const AtomicU64, FUNCTIONS as usize) }
}

/// The slots of the image and, after them, how many are in use.
static IMAGE: OnceLock<&[AtomicU64]> = OnceLock::new();

/// Take part in an image.
pub(super) fn start(slots: impl AsFd) -> Result<()> {
    let image = memory::view(slots, IMAGE_SLOTS_SIZE)?;
    // SAFETY: It stays, and the compiler changes it only as atomics.
    let image = unsafe { slice::from_raw_parts(image.cast().as_ptr(), IMAGE_SLOTS_SIZE / 8) };
    ensure!(IMAGE.set(image).is_ok(), "one image in a process");
    take_over();
    Ok(())
}

/// Give the functions that have a body in the image the same one here. No two
/// threads do so at a time.
pub(super) fn take_over() {
    let image = *IMAGE.get().expect("the slots of an image");
    // SAFETY: The worker mapped them.
    let (own, bodies) = unsafe { (words(SLOTS), words(BODIES)) };
    let missing = arch::missing as *const () as u64;
    let settle = arch::settle as *const () as u64;
    // Every function that some new body calls has to have a slot that leads
    // somewhere before a thread can get to that body. The compiler counts it
    // before it writes the address of the body, so it is among those that are
    // in use after the last address was read.
    let mut new = vec![];
    let mut at = 0;
    while at < image[FUNCTIONS as usize].load(Acquire) as usize {
        let old = own[at].load(Relaxed);
        if old == 0 {
            own[at].store(missing, Relaxed);
        }
        if old == 0 || old == missing {
            let body = image[at].load(Acquire);
            if body != 0 && body != missing {
                new.push((at, body));
            }
        }
        at += 1;
    }
    arch::synchronize();
    let several = SEVERAL.load(Relaxed);
    for (at, body) in new {
        if several {
            bodies[at].store(body, Relaxed);
            own[at].store(settle, Release);
        } else {
            own[at].store(body, Relaxed);
        }
    }
}

/// Where the function of this slot is, which had no address when it was
/// called.
pub(crate) extern "C" fn find_slot(slot: u64) -> u64 {
    find(((slot - SLOTS) / 8) as u32)
}
