//! Check ordinary SHA-256 code slots in the primary CodeDirectory of a thin
//! ARM64 development executable. Entitlements and signing authority belong to
//! the platform verifier.
use super::Result;
use object::{LittleEndian, Object, macho, read::macho::MachOFile64};
use sha2::{Digest, Sha256};

fn word(data: &[u8], offset: usize) -> Result<usize> {
    Ok(u32::from_be_bytes(
        data.get(offset..offset + 4)
            .ok_or("truncated code signature")?
            .try_into()?,
    ) as usize)
}

struct Slots {
    limit: usize,
    page: usize,
    start: usize,
    count: usize,
}

fn slots(image: &[u8]) -> Result<Slots> {
    let file = MachOFile64::<LittleEndian>::parse(image)?;
    if file.architecture() != object::Architecture::Aarch64
        || file.kind() != object::ObjectKind::Executable
    {
        return Err("expected a thin ARM64 Mach-O executable".into());
    }
    let mut commands = file.macho_load_commands()?;
    let mut signed = None;
    while let Some(command) = commands.next()? {
        if command.cmd() == macho::LC_CODE_SIGNATURE {
            let link: &macho::LinkeditDataCommand<LittleEndian> = command.data()?;
            let offset = link.dataoff.get(LittleEndian) as usize;
            let bytes = link.data(LittleEndian, image)?;
            if bytes.len() != image.len() - offset || signed.replace((offset, bytes)).is_some() {
                return Err("expected one terminal code signature".into());
            }
        }
    }
    let (limit, signature) = signed.ok_or("missing code signature")?;
    if word(signature, 0)? != macho::CSMAGIC_EMBEDDED_SIGNATURE as usize {
        return Err("expected an embedded signature".into());
    }
    let len = word(signature, 4)?;
    let signature = signature
        .get(..len)
        .ok_or("invalid embedded signature length")?;
    let count = word(signature, 8)?;
    let table_end = 12 + count * 8;
    let index = signature
        .get(12..table_end)
        .ok_or("truncated signature index")?;
    let mut primary = None;
    for record in index.as_chunks::<8>().0 {
        if word(record, 0)? == 0 {
            let offset = word(record, 4)?;
            if offset < table_end || primary.is_some() {
                return Err("invalid primary CodeDirectory index".into());
            }
            let blob = signature
                .get(offset..)
                .ok_or("missing primary CodeDirectory")?;
            primary = Some((
                offset,
                blob.get(..word(blob, 4)?)
                    .ok_or("invalid primary CodeDirectory length")?,
            ));
        }
    }
    let (offset, dir) = primary.ok_or("missing primary CodeDirectory")?;
    let header = match word(dir, 8)? {
        0x20400 => 88,
        0x20500 if word(dir, 92)? == 0 => 96,
        0x20600 if word(dir, 92)? == 0 && word(dir, 104)? == 0 => 108,
        _ => return Err("unsupported CodeDirectory version or extension".into()),
    };
    if word(dir, 0)? != macho::CSMAGIC_CODEDIRECTORY as usize
        || dir.len() < header
        || word(dir, 12)? & 2 == 0
        || dir[36..38] != [32, 2]
        || word(dir, 44)? != 0
        || dir[56..64] != [0; 8]
        || word(dir, 32)? != limit
    {
        return Err("expected a contiguous ad hoc SHA-256 CodeDirectory".into());
    }
    let page = match dir[39] {
        12 => 4096,
        14 => 16384,
        _ => return Err("unsupported signing page size".into()),
    };
    let pages = limit.div_ceil(page);
    let hashes = word(dir, 16)?;
    let special_count = word(dir, 24)?;
    if word(dir, 28)? != pages || hashes < header + 32 * special_count {
        return Err("invalid code slot table".into());
    }
    dir.get(hashes..hashes + 32 * pages)
        .ok_or("truncated code slots")?;
    Ok(Slots {
        limit,
        page,
        start: limit + offset + hashes,
        count: pages,
    })
}

pub fn signed_len(image: &[u8]) -> Result<usize> {
    Ok(slots(image)?.limit)
}

fn uuid_offset(image: &[u8]) -> Result<usize> {
    let file = MachOFile64::<LittleEndian>::parse(image)?;
    let mut commands = file.macho_load_commands()?;
    let mut offset = size_of::<macho::MachHeader64<LittleEndian>>();
    let mut uuid = None;
    while let Some(command) = commands.next()? {
        let size = command.raw_data().len();
        if command.cmd() == macho::LC_UUID && (size != 24 || uuid.replace(offset + 8).is_some()) {
            return Err("expected one Mach-O UUID".into());
        }
        offset += size;
    }
    uuid.ok_or_else(|| "missing Mach-O UUID".into())
}

pub fn resign(image: &mut [u8]) -> Result<()> {
    let slots = slots(image)?;
    let uuid = uuid_offset(image)?;
    let (body, signature) = image.split_at_mut(slots.limit);
    // LLDB keys debug information by UUID. Derive it from the signed body
    // with just the UUID field zeroed, even when replay patches only one page.
    body.get_mut(uuid..uuid + 16)
        .ok_or("UUID outside signed body")?
        .fill(0);
    let id = blake3::derive_key("Proverb arm64 executable UUID v2", body);
    body[uuid..uuid + 16].copy_from_slice(&id[..16]);
    let start = slots.start - slots.limit;
    for (data, hash) in body.chunks(slots.page).zip(
        signature[start..start + 32 * slots.count]
            .as_chunks_mut::<32>()
            .0,
    ) {
        hash.copy_from_slice(&Sha256::digest(data));
    }
    Ok(())
}

pub fn verify(image: &[u8]) -> Result<usize> {
    let slots = slots(image)?;
    let table = &image[slots.start..slots.start + 32 * slots.count];
    for (i, (data, expected)) in image[..slots.limit]
        .chunks(slots.page)
        .zip(table.as_chunks::<32>().0)
        .enumerate()
    {
        if Sha256::digest(data).as_slice() != expected {
            return Err(format!("signed page {i} differs").into());
        }
    }
    Ok(slots.count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::write::{Object, StandardSection, Symbol, SymbolSection};
    use std::{fs, path::Path, process::Command};

    #[test]
    fn checks_lld_signed_pages_and_rejects_mutations() {
        let directory = tempfile::tempdir().unwrap();
        let obj = directory.path().join("entry.o");
        let image = directory.path().join("image");
        let mut input = Object::new(
            object::BinaryFormat::MachO,
            object::Architecture::Aarch64,
            object::Endianness::Little,
        );
        let text = input.section_id(StandardSection::Text);
        // mov w0, #42; ret
        let code = [
            0x1f, 0x20, 0x03, 0xd5, 0x40, 5, 0x80, 0x52, 0xc0, 3, 0x5f, 0xd6,
        ];
        input.append_section_data(text, &code, 4);
        input.add_symbol(Symbol {
            name: b"main".to_vec(),
            value: 4,
            size: 0,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: object::SymbolFlags::None,
        });
        let objects = [input.write().unwrap()];
        fs::write(&obj, &objects[0]).unwrap();
        let candidate = crate::macho_image::link(&objects, "_main").unwrap();
        assert!(crate::macho_image::link(&objects, "_missing").is_err());
        let libdir = Command::new("rustc")
            .args(["--print", "target-libdir"])
            .output()
            .unwrap();
        assert!(libdir.status.success());
        let lld = Path::new(std::str::from_utf8(&libdir.stdout).unwrap().trim())
            .parent()
            .unwrap()
            .join("bin/rust-lld");
        assert!(
            Command::new(lld)
                .args([
                    "-flavor",
                    "darwin",
                    "-arch",
                    "arm64",
                    "-platform_version",
                    "macos",
                    "11.0",
                    "11.0",
                    "-e",
                    "_main",
                    "-adhoc_codesign",
                    "-o"
                ])
                .arg(&image)
                .arg(obj)
                .status()
                .unwrap()
                .success()
        );
        let bytes = fs::read(image).unwrap();
        for executable in [candidate.as_slice(), bytes.as_slice()] {
            use object::{Object as _, ObjectSection};
            let image = MachOFile64::<LittleEndian>::parse(executable).unwrap();
            let section = image.section_by_name("__text").unwrap();
            assert_eq!(section.data().unwrap(), code);
            let (file_offset, _) = section.file_range().unwrap();
            assert_eq!(image.entry(), file_offset + 4);
            verify(executable).unwrap();
        }
        let pages = verify(&bytes).unwrap();
        assert!(pages >= 2);
        for page in 0..pages {
            let mut bad = bytes.clone();
            // Keep the first page's Mach header and load commands readable.
            bad[if page == 0 { 2048 } else { page * 4096 }] ^= 1;
            assert_eq!(
                verify(&bad).unwrap_err().to_string(),
                format!("signed page {page} differs")
            );
        }
        let file = MachOFile64::<LittleEndian>::parse(bytes.as_slice()).unwrap();
        let mut commands = file.macho_load_commands().unwrap();
        let signature = loop {
            let command = commands.next().unwrap().unwrap();
            if command.cmd() == macho::LC_CODE_SIGNATURE {
                let link: &macho::LinkeditDataCommand<LittleEndian> = command.data().unwrap();
                break link.dataoff.get(LittleEndian) as usize;
            }
        };
        let directory = signature + word(&bytes[signature..], 16).unwrap();
        for (offset, value) in [(16, u32::MAX), (24, u32::MAX), (28, 1), (32, 0), (44, 16)] {
            let mut bad = bytes.clone();
            bad[directory + offset..directory + offset + 4].copy_from_slice(&value.to_be_bytes());
            assert!(verify(&bad).is_err());
        }
        assert!(verify(&bytes[..bytes.len() - 1]).is_err());
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(verify(&bad).is_err());
    }
}
