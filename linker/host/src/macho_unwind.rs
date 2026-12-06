//! Convert ordinary compact-unwind entries into Apple's two-level lookup table.
use crate::Result;
use object::{
    LittleEndian as LE, Object, ObjectSection, ObjectSymbol, macho as m,
    read::macho::{MachOFile64, MachOSection64},
};

pub struct Row {
    pub(crate) start: u32,
    length: u32,
    encoding: u32,
}

fn supported_encoding(word: u32) -> bool {
    const PAIRS: u32 = 0x00000f1f;
    const STACK: u32 = 0x00fff000;
    match word & 0xff00_0000 {
        0x04000000 => word & !(0x04000000 | PAIRS) == 0,
        0x02000000 => {
            // Each saved X or D register pair occupies one 16-byte stack unit.
            word & !(0x02000000 | STACK | PAIRS) == 0
                && ((word & STACK) >> 12) >= (word & PAIRS).count_ones()
        }
        _ => false,
    }
}

pub fn read(
    file: &MachOFile64<'_, LE>,
    input: &MachOSection64<'_, '_, LE>,
    text: &MachOSection64<'_, '_, LE>,
    base: usize,
) -> Result<Vec<Row>> {
    let bytes = input.data()?;
    let object::SectionFlags::MachO {
        flags,
        reserved2: 0,
    } = input.flags()
    else {
        return Err("invalid compact-unwind flags".into());
    };
    if flags.0 & !m::S_ATTR_DEBUG.0 != 0
        || bytes.len() % 32 != 0
        || bytes.len() as u64 != input.size()
    {
        return Err("invalid ARM64 compact-unwind section".into());
    }
    let mut starts = vec![None; bytes.len() / 32];
    for raw in input.macho_relocations()? {
        let rel = raw.info(LE);
        let site = rel.r_address as usize;
        if rel.r_type != m::ARM64_RELOC_UNSIGNED
            || rel.r_length != 3
            || rel.r_pcrel
            || !site.is_multiple_of(32)
            || site >= bytes.len()
        {
            return Err("unsupported compact-unwind relocation".into());
        }
        let field = u64::from_le_bytes(bytes[site..site + 8].try_into()?);
        let address = if rel.r_extern {
            let symbol = file.symbol_by_index(object::SymbolIndex(rel.r_symbolnum as usize))?;
            if symbol.section_index() != Some(text.index()) || symbol.is_weak() || field != 0 {
                return Err(
                    "unwind row must name a defined function in its text contribution".into(),
                );
            }
            symbol.address()
        } else if rel.r_symbolnum as usize == text.index().0 {
            field
        } else {
            return Err("unwind reference outside text".into());
        };
        let offset = address
            .checked_sub(text.address())
            .ok_or("unwind address below text")?;
        if !offset.is_multiple_of(4) || starts[site / 32].replace(offset).is_some() {
            return Err("unaligned or duplicate unwind reference".into());
        }
    }
    let mut rows = Vec::with_capacity(starts.len());
    for (record, start) in bytes.as_chunks::<32>().0.iter().zip(starts) {
        let start = start.ok_or("missing compact-unwind function relocation")?;
        let length = u32::from_le_bytes(record[8..12].try_into()?);
        let encoding = u32::from_le_bytes(record[12..16].try_into()?);
        if !supported_encoding(encoding)
            || record[16..] != [0; 16]
            || length == 0
            || length % 4 != 0
            || start
                .checked_add(length.into())
                .is_none_or(|end| end > text.size())
        {
            return Err("unsupported ARM64 unwind encoding or range".into());
        }
        rows.push(Row {
            start: u32::try_from(base as u64 + start)?,
            length,
            encoding,
        });
    }
    Ok(rows)
}

pub fn encode(rows: &mut [Row], text_start: u32) -> Result<Vec<u8>> {
    if rows.is_empty() {
        return Ok(Vec::new());
    }
    rows.sort_unstable_by_key(|r| r.start);
    let mut entries = Vec::new();
    let mut end = 0;
    for r in rows {
        let start = text_start
            .checked_add(r.start)
            .ok_or("unwind offset overflow")?;
        if start < end {
            return Err("overlapping compact-unwind rows".into());
        }
        if end > 0 && start > end {
            entries.push((end, 0));
        }
        entries.push((start, r.encoding));
        end = start.checked_add(r.length).ok_or("unwind end overflow")?;
    }
    // Regular second-level pages hold up to 511 pairs after their 8-byte header.
    let page_count = entries.len().div_ceil(511);
    let first_page = 28 + 12 * (page_count + 1);
    let mut bytes = Vec::new();
    let word = |b: &mut Vec<u8>, w: u32| b.extend(w.to_le_bytes());
    for w in [1, 28, 0, 28, 0, 28, u32::try_from(page_count + 1)?] {
        word(&mut bytes, w);
    }
    let mut offset = first_page;
    for page in entries.chunks(511) {
        for w in [
            page[0].0,
            u32::try_from(offset)?,
            u32::try_from(first_page)?,
        ] {
            word(&mut bytes, w);
        }
        offset += 8 + page.len() * 8;
    }
    for w in [end, 0, u32::try_from(first_page)?] {
        word(&mut bytes, w);
    }
    for page in entries.chunks(511) {
        word(&mut bytes, 2);
        bytes.extend(8u16.to_le_bytes());
        bytes.extend((page.len() as u16).to_le_bytes());
        for &(start, encoding) in page {
            word(&mut bytes, start);
            word(&mut bytes, encoding);
        }
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::write::{Object as Writer, Relocation, StandardSection, Symbol, SymbolSection};
    use std::{fs, path::Path, process::Command};

    fn word(bytes: &[u8], i: usize) -> u32 {
        u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap())
    }
    fn half(bytes: &[u8], i: usize) -> usize {
        u16::from_le_bytes(bytes[i..i + 2].try_into().unwrap()) as usize
    }

    // Lookup by instruction address, including compressed pages produced by ld64.lld.
    fn lookup(bytes: &[u8], pc: u32) -> Option<u32> {
        let index = word(bytes, 20) as usize;
        let count = word(bytes, 24) as usize;
        let page = (0..count - 1).find(|i| {
            word(bytes, index + 12 * i) <= pc && pc < word(bytes, index + 12 * (i + 1))
        })?;
        let first = word(bytes, index + 12 * page);
        let base = word(bytes, index + 12 * page + 4) as usize;
        let entries = base + half(bytes, base + 4);
        let count = half(bytes, base + 6);
        let mut result = None;
        for i in 0..count {
            let (start, encoding) = match word(bytes, base) {
                2 => (
                    word(bytes, entries + 8 * i),
                    word(bytes, entries + 8 * i + 4),
                ),
                3 => {
                    let entry = word(bytes, entries + 4 * i);
                    let id = entry >> 24;
                    let common = word(bytes, 8);
                    let offset = if id < common {
                        word(bytes, 4) as usize + 4 * id as usize
                    } else {
                        base + half(bytes, base + 8) + 4 * (id - common) as usize
                    };
                    (first + (entry & 0xffffff), word(bytes, offset))
                }
                _ => panic!("unknown second-level page kind"),
            };
            if start > pc {
                break;
            }
            result = Some(encoding);
        }
        result
    }

    #[test]
    fn frame_masks_and_stack_extent_match_the_arm64_record() {
        for mask in 0u32..4096 {
            let pairs = mask.count_ones();
            let valid = mask & !0xf1f == 0;
            assert_eq!(supported_encoding(0x04000000 | mask), valid);
            assert_eq!(supported_encoding(0x02000000 | pairs << 12 | mask), valid);
            if pairs > 0 {
                assert!(!supported_encoding(0x02000000 | (pairs - 1) << 12 | mask));
            }
        }
        for mode in [0x03000000, 0x05000000, 0x14000000, 0x44000000] {
            assert!(!supported_encoding(mode));
        }
    }

    #[test]
    fn gaps_and_page_transitions_obey_half_open_ranges() {
        let mut rows: Vec<_> = (0..600)
            .rev()
            .map(|i| Row {
                start: 8 * i,
                length: 4,
                encoding: 0x02000000,
            })
            .collect();
        let data = encode(&mut rows, 1024).unwrap();
        for i in 0..600 {
            assert_eq!(lookup(&data, 1024 + 8 * i + 3), Some(0x02000000));
            assert_eq!(
                lookup(&data, 1024 + 8 * i + 4),
                if i == 599 { None } else { Some(0) }
            );
        }
        rows[1].start = 0;
        assert!(encode(&mut rows, 1024).is_err());
    }

    #[test]
    fn agrees_with_apple_lld_on_frame_and_leaf_rules() {
        let mut obj = Writer::new(
            object::BinaryFormat::MachO,
            object::Architecture::Aarch64,
            object::Endianness::Little,
        );
        let text = obj.section_id(StandardSection::Text);
        let words: [u32; 5] = [0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0xd65f03c0, 0xd65f03c0];
        obj.append_section_data(
            text,
            &words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>(),
            4,
        );
        let uw = obj.add_section(
            b"__LD".to_vec(),
            b"__compact_unwind".to_vec(),
            object::SectionKind::Debug,
        );
        for (name, start, length, encoding) in [
            ("leaf", 16, 4u32, 0x02000000u32),
            ("main", 0, 16, 0x04000000),
        ] {
            let symbol = obj.add_symbol(Symbol {
                name: name.as_bytes().to_vec(),
                value: start,
                size: 0,
                kind: object::SymbolKind::Text,
                scope: object::SymbolScope::Linkage,
                weak: false,
                section: SymbolSection::Section(text),
                flags: object::SymbolFlags::None,
            });
            let mut row = [0; 32];
            row[8..12].copy_from_slice(&length.to_le_bytes());
            row[12..16].copy_from_slice(&encoding.to_le_bytes());
            let offset = obj.append_section_data(uw, &row, 8);
            obj.add_relocation(
                uw,
                Relocation {
                    offset,
                    symbol,
                    addend: 0,
                    flags: object::RelocationFlags::MachO {
                        r_type: m::ARM64_RELOC_UNSIGNED,
                        r_pcrel: false,
                        r_length: 3,
                    },
                },
            )
            .unwrap();
        }
        let inputs = [obj.write().unwrap()];
        let ours = crate::macho_image::link(&inputs, "_main").unwrap();
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("test.o"), &inputs[0]).unwrap();
        let lib = Command::new("rustc")
            .args(["--print", "target-libdir"])
            .output()
            .unwrap();
        let lld = Path::new(std::str::from_utf8(&lib.stdout).unwrap().trim())
            .parent()
            .unwrap()
            .join("bin/rust-lld");
        assert!(
            Command::new(lld)
                .current_dir(temp.path())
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
                    "-o",
                    "reference",
                    "test.o"
                ])
                .status()
                .unwrap()
                .success()
        );
        for image in [ours, fs::read(temp.path().join("reference")).unwrap()] {
            let file = MachOFile64::<LE>::parse(image.as_slice()).unwrap();
            let text = file.section_by_name("__text").unwrap();
            let base = text.file_range().unwrap().0 as u32;
            let info = file
                .section_by_name("__unwind_info")
                .unwrap()
                .data()
                .unwrap();
            for i in 0..20 {
                assert_eq!(
                    lookup(info, base + i),
                    Some(if i < 16 { 0x04000000 } else { 0x02000000 })
                );
            }
        }
    }
}
