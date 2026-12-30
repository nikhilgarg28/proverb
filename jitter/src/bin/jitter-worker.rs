//! Starts the processes of a [`jitter::isolate::ImageFactory`] whose own executable
//! does not do so.
fn main() -> anyhow::Result<()> {
    anyhow::ensure!(
        std::env::args().nth(1).as_deref() == Some("--image-worker"),
        "started by Jitter, not by hand"
    );
    // SAFETY: Nothing has run in this process yet, and the factory
    // that started it is at the other end of stdin.
    unsafe { jitter::isolate::worker_main() }
}
