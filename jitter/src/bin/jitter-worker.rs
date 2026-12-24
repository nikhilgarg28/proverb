//! Starts the processes of a [`jitter::isolate::Pool`] whose own executable
//! does not do so.
fn main() -> anyhow::Result<()> {
    anyhow::ensure!(
        std::env::args().nth(1).as_deref() == Some("--image-worker"),
        "started by a Jitter pool, not by hand"
    );
    // SAFETY: Nothing has run in this process yet, and the pool that
    // started it is at the other end of stdin.
    unsafe { jitter::isolate::worker_main() }
}
