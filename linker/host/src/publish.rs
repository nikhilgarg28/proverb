//! Seed a fresh inode when the filesystem supports cloning. An unsupported
//! filesystem can write the complete candidate directly.
use std::{
    fs::File,
    io::{self, Write},
    os::unix::fs::FileExt,
    path::Path,
};

pub struct Publication {
    pub cloned: bool,
    pub written: usize,
}

pub fn write_image(
    new: &mut File,
    previous: Option<&Path>,
    bytes: &[u8],
) -> io::Result<Publication> {
    if let Some(base) = previous.and_then(|p| File::open(p).ok())
        && rustix::fs::ioctl_ficlone(&*new, &base).is_ok()
    {
        return Ok(Publication {
            cloned: true,
            written: patch_clone(new, bytes)?,
        });
    }
    new.write_all(bytes)?;
    Ok(Publication {
        cloned: false,
        written: bytes.len(),
    })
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
