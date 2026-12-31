use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

pub struct Workspace(pub PathBuf);
impl Workspace {
    pub fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        // Diagnostics name the folder as the system does, which on macOS is
        // not how `TMPDIR` names it.
        let tmp = fs::canonicalize(std::env::temp_dir()).unwrap();
        let p = tmp.join(format!(
            "proverb-cli-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
    pub fn write(&self, name: &str, contents: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), contents).unwrap();
    }
    // a test that sets up the command itself has no use for it
    #[allow(dead_code)]
    pub fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
    pub fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_proverb"));
        // Scripts keep their lock and build output in this per-user cache.
        c.current_dir(&self.0)
            .env("PROVERB_CACHE_DIR", self.cache())
            .args(args);
        c
    }
    pub fn cache(&self) -> PathBuf {
        self.0.with_extension("cache")
    }
    /// Delete what earlier commands left, also of scripts.
    #[allow(dead_code)]
    pub fn forget(&self) {
        let _ = fs::remove_dir_all(self.0.join("target/proverb-cache"));
        let _ = fs::remove_dir_all(self.cache());
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
        let _ = fs::remove_dir_all(self.cache());
    }
}
