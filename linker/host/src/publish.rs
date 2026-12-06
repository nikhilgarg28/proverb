//! Seed a fresh inode when the filesystem supports cloning. An unsupported
//! filesystem can write the complete candidate directly.
use std::{
    fs::File,
    io::{self, Read, Seek, Write},
    os::unix::fs::FileExt,
    path::Path,
    sync::OnceLock,
};
use tempfile::NamedTempFile;

pub struct Publication {
    pub cloned: bool,
    pub written: usize,
}

const LARGE_IMAGE: usize = 1 << 20;

/// Use a bounded, shared pool for large image digests. This computes the same
/// BLAKE3 digest used by the streaming verifier and the generation receipts.
pub fn image_digest(bytes: &[u8]) -> blake3::Hash {
    static POOL: OnceLock<Option<rayon::ThreadPool>> = OnceLock::new();
    if bytes.len() >= LARGE_IMAGE
        && let Some(pool) = POOL.get_or_init(|| {
            let workers = std::thread::available_parallelism().ok()?.get().min(4);
            (workers > 1).then_some(())?;
            rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .ok()
        })
    {
        return pool.install(|| blake3::Hasher::new().update_rayon(bytes).finalize());
    }
    blake3::hash(bytes)
}

#[cfg(target_os = "linux")]
pub fn try_clone(destination: &mut NamedTempFile, source: &File) -> bool {
    rustix::fs::ioctl_ficlone(destination.as_file(), source).is_ok()
}

#[cfg(target_os = "macos")]
pub fn try_clone(destination: &mut NamedTempFile, source: &File) -> bool {
    use std::{fs, os::unix::fs::PermissionsExt};

    // APFS requires a nonexistent destination. Clone inside a private
    // directory and keep the original tempfile intact until the last rename.
    let clone = || -> io::Result<File> {
        let parent = destination.path().parent().unwrap_or(Path::new("."));
        let directory = tempfile::tempdir_in(parent)?;
        rustix::fs::fclonefileat(
            source,
            File::open(directory.path())?,
            "image",
            rustix::fs::CloneFlags::NOOWNERCOPY,
        )?;
        let path = directory.path().join("image");
        let file = File::options().read(true).write(true).open(&path)?;
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        fs::rename(&path, destination.path())?;
        Ok(file)
    };
    if let Ok(file) = clone() {
        *destination.as_file_mut() = file;
        return true;
    }
    false
}

pub fn write_image(
    new: &mut NamedTempFile,
    previous: Option<&Path>,
    bytes: &[u8],
) -> io::Result<Publication> {
    // Linux clones file data alone. On macOS only clone private cache images
    // or our own candidates, since fclonefileat also copies file metadata.
    if cfg!(target_os = "linux")
        && let Some(base) = previous.and_then(|p| File::open(p).ok())
        && try_clone(new, &base)
    {
        return Ok(Publication {
            cloned: true,
            written: patch_clone(new.as_file(), bytes)?,
        });
    }
    new.write_all(bytes)?;
    Ok(Publication {
        cloned: false,
        written: bytes.len(),
    })
}

/// Restore and authenticate an exact generation into a fresh private file.
/// A mismatching or unreadable generation leaves an empty candidate for a clean link.
pub fn restore_image(
    new: &mut NamedTempFile,
    mut source: File,
    expected: blake3::Hash,
) -> io::Result<Option<(Publication, usize)>> {
    let cloned = try_clone(new, &source);
    let new = new.as_file_mut();
    let mut hash = blake3::Hasher::new();
    let mut total = 0usize;
    let mut buffer = [0u8; 32768];
    loop {
        let input = if cloned { &mut *new } else { &mut source };
        let count = match input.read(&mut buffer) {
            Ok(0) => {
                if hash.finalize() == expected {
                    return Ok(Some((
                        Publication {
                            cloned,
                            written: if cloned { 0 } else { total },
                        },
                        total,
                    )));
                }
                break;
            }
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        };
        hash.update(&buffer[..count]);
        if !cloned {
            new.write_all(&buffer[..count])?;
        }
        total += count;
    }
    new.set_len(0)?;
    new.rewind()?;
    Ok(None)
}

const PATCH_PAGE: usize = 4096;
const WINDOW: usize = 128 * 1024;

// Compare against the private clone. A concurrent replacement of the base path
// cannot change these bytes. Group adjacent changed pages into one write.
fn patch_clone(file: &File, bytes: &[u8]) -> io::Result<usize> {
    file.set_len(bytes.len() as u64)?;
    let mut old = vec![0u8; WINDOW.min(bytes.len())];
    let mut written = 0;
    for (i, chunk) in bytes.chunks(WINDOW).enumerate() {
        let offset = (i * WINDOW) as u64;
        let before = &mut old[..chunk.len()];
        file.read_exact_at(before, offset)?;
        if before == chunk {
            continue;
        }
        let mut start = None;
        for (page, (a, b)) in before
            .chunks(PATCH_PAGE)
            .zip(chunk.chunks(PATCH_PAGE))
            .enumerate()
        {
            let at = page * PATCH_PAGE;
            if a != b {
                start.get_or_insert(at);
            } else if let Some(first) = start.take() {
                file.write_all_at(&chunk[first..at], offset + first as u64)?;
                written += at - first;
            }
        }
        if let Some(first) = start {
            file.write_all_at(&chunk[first..], offset + first as u64)?;
            written += chunk.len() - first;
        }
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn image_digest_agrees_with_serial_blake3() {
        let bytes: Vec<_> = (0..3 * LARGE_IMAGE + 17)
            .map(|i| (i ^ (i >> 5) ^ (i >> 13)) as u8)
            .collect();
        for len in [0, LARGE_IMAGE - 1, LARGE_IMAGE, bytes.len()] {
            assert_eq!(image_digest(&bytes[..len]), blake3::hash(&bytes[..len]));
        }
    }

    #[test]
    fn patch_two_windows_keep_clean_pages_and_handle_length_changes() {
        let file = tempfile::tempfile().unwrap();
        let mut bytes = vec![31; 2 * WINDOW + 3];
        file.write_all_at(&bytes, 0).unwrap();
        assert_eq!(patch_clone(&file, &bytes).unwrap(), 0);
        bytes[WINDOW - 2] = 1;
        bytes[WINDOW] = 2;
        bytes[WINDOW + PATCH_PAGE] = 3;
        bytes[2 * WINDOW] = 4;
        assert_eq!(patch_clone(&file, &bytes).unwrap(), 3 * PATCH_PAGE + 3);
        let mut actual = vec![0; bytes.len()];
        file.read_exact_at(&mut actual, 0).unwrap();
        assert_eq!(actual, bytes);
        bytes.truncate(7);
        assert_eq!(patch_clone(&file, &bytes).unwrap(), 0);
        bytes.extend_from_slice(&[0, 0, 1]);
        assert_eq!(patch_clone(&file, &bytes).unwrap(), bytes.len());
        file.read_exact_at(&mut actual[..bytes.len()], 0).unwrap();
        assert_eq!(&actual[..bytes.len()], bytes);
        assert_eq!(patch_clone(&file, &[]).unwrap(), 0);
        assert_eq!(file.metadata().unwrap().len(), 0);
    }
}
