//! Offline collection of private image copies. Published executables and their
//! placement metadata remain independently usable by running programs and debuggers.
use std::{
    collections::HashSet,
    ffi::OsString,
    fs::{self, File},
    io,
    path::Path,
};

use super::Result;

pub fn collect(mut args: impl Iterator<Item = OsString>) -> Result<()> {
    let directory = args.next().ok_or("expected cache directory")?;
    let budget = args
        .next()
        .ok_or("expected byte budget")?
        .into_string()
        .map_err(|_| "invalid byte budget")?
        .parse::<u64>()?;
    let mut keep = HashSet::new();
    for image in args {
        let hash = blake3::Hasher::new()
            .update_reader(File::open(image)?)?
            .finalize();
        keep.insert(hash);
    }
    let directory = Path::new(&directory);
    // Lock the directory inode itself, so cleanup never unlinks a lockfile
    // held by another process. Image writers use a shared lock.
    let guard = File::open(directory)?;
    guard.lock()?;
    let mut generations = Vec::new();
    let mut total = 0u64;
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(digest) = name
            .to_str()
            .and_then(|n| n.strip_prefix("generation-"))
            .and_then(|s| blake3::Hash::from_hex(s).ok())
        else {
            continue;
        };
        if !entry.file_type()?.is_file() {
            continue;
        }
        let meta = entry.metadata()?;
        total = total
            .checked_add(meta.len())
            .ok_or("generation sizes overflow")?;
        generations.push((meta.modified()?, name, digest, meta.len()));
    }
    generations.sort_unstable_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
    if let Some(newest) = generations.last() {
        keep.insert(newest.2);
    }
    let mut evicted = HashSet::new();
    let mut removed = 0;
    for (_, name, digest, bytes) in generations {
        if total <= budget {
            break;
        }
        if keep.contains(&digest) {
            continue;
        }
        match fs::remove_file(directory.join(name)) {
            Ok(()) => {
                removed += 1;
                evicted.insert(digest);
                total -= bytes;
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                total -= bytes;
                evicted.insert(digest);
            }
            Err(e) => return Err(e.into()),
        }
    }
    if !evicted.is_empty() {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            let name = entry.file_name();
            let Some(key) = name
                .to_str()
                .and_then(|n| n.strip_prefix(super::cache::IMAGE_RECEIPT_PREFIX))
                .and_then(|s| blake3::Hash::from_hex(s).ok())
            else {
                continue;
            };
            if !entry.file_type()?.is_file() {
                continue;
            }
            let path = entry.path();
            if super::cache::image_receipt_digest(&path, &key).is_some_and(|d| evicted.contains(&d))
            {
                match fs::remove_file(&path) {
                    Ok(()) => (),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e.into()),
                }
            }
        }
    }
    println!("removed {removed} cached generations; {total} bytes retained");
    Ok(())
}
