//! Seed a fresh inode only when the filesystem supports cloning. In this
//! initial policy a complete planned image is available for a clean write.
use std::{
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
    path::Path,
};

pub fn write_image(new: &mut File, previous: Option<&Path>, bytes: &[u8]) -> io::Result<()> {
    if let Some(base) = previous.and_then(|p| File::open(p).ok())
        && rustix::fs::ioctl_ficlone(&*new, &base).is_ok()
    {
        // Compare with the private clone, so concurrent replacement of the base is harmless.
        new.set_len(bytes.len() as u64)?;
        let mut block = [0u8; 4096];
        for (i, chunk) in bytes.chunks(block.len()).enumerate() {
            let offset = (i * block.len()) as u64;
            new.read_exact(&mut block[..chunk.len()])?;
            if &block[..chunk.len()] != chunk {
                new.seek(SeekFrom::Start(offset))?;
                new.write_all(chunk)?;
            }
        }
        return Ok(());
    }
    new.write_all(bytes)
}
