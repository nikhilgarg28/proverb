//! Local cache identity for the running tool.
use std::{fs, sync::OnceLock};

pub fn current() -> Option<blake3::Hash> {
    static CURRENT: OnceLock<Option<blake3::Hash>> = OnceLock::new();
    *CURRENT.get_or_init(identity)
}

fn identity() -> Option<blake3::Hash> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        // An installer may have replaced the path since the tool started.
        let executable = fs::File::open("/proc/self/exe").ok();
        if let (Some(meta), Ok(boot)) = (
            executable.as_ref().and_then(|f| f.metadata().ok()),
            fs::read("/proc/sys/kernel/random/boot_id"),
        ) && boot.len() == 37
            && meta.ino() != 0
            && meta.ctime_nsec() != 0
        {
            let mut h = blake3::Hasher::new_derive_key("Proverb local tool inode v1");
            h.update(&boot);
            for field in [
                meta.dev(),
                meta.ino(),
                meta.len(),
                meta.ctime() as u64,
                meta.ctime_nsec() as u64,
                meta.mtime() as u64,
                meta.mtime_nsec() as u64,
            ] {
                h.update(&field.to_le_bytes());
            }
            return Some(h.finalize());
        }
        if let Some(executable) = executable {
            return digest(executable);
        }
    }
    digest(fs::File::open(std::env::current_exe().ok()?).ok()?)
}

fn digest(file: fs::File) -> Option<blake3::Hash> {
    let mut h = blake3::Hasher::new();
    h.update_reader(file).ok()?;
    Some(h.finalize())
}
