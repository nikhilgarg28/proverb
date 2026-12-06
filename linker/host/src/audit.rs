//! Re-read the object definitions and the candidate executable. Only placement
//! decisions come from the producer. Proverb evaluates the relocation fields.
use super::{Location, Result, Segment, verify};
use object::{Object, ObjectSection, ObjectSegment, ObjectSymbol};
use std::collections::{BTreeMap, HashMap};

pub fn check(
    inputs: &[Vec<u8>],
    placements: &HashMap<Location, Segment>,
    slots: &HashMap<String, u64>,
    entry: &str,
    bytes: &[u8],
) -> Result<()> {
    verify_mappings(bytes, placements, slots)?;
    let image = object::File::parse(bytes)?;
    let files: Vec<_> = inputs
        .iter()
        .map(|b| object::File::parse(b.as_slice()))
        .collect::<std::result::Result<_, _>>()?;
    let mut definitions = BTreeMap::new();
    for (module, file) in files.iter().enumerate() {
        for symbol in file
            .symbols()
            .filter(|s| s.is_global() && s.is_definition())
        {
            let index = symbol.section_index().ok_or("definition without section")?;
            let seg = placements
                .get(&(module, index))
                .ok_or("definition without placement")?;
            if definitions
                .insert(
                    symbol.name()?,
                    seg.address
                        .checked_add(symbol.address())
                        .ok_or("symbol overflow")?,
                )
                .is_some()
            {
                return Err("ambiguous definition".into());
            }
        }
    }
    if slots.get(entry).or_else(|| definitions.get(entry)) != Some(&image.entry()) {
        return Err("entry address mismatch".into());
    }
    for (name, addr) in slots {
        let target = *definitions
            .get(name.as_str())
            .ok_or("stub lacks a definition")?;
        let encoding = image
            .segments()
            .filter(|s| matches!(s.flags(), object::SegmentFlags::Elf { p_flags, .. } if p_flags.0 == 5))
            .find_map(|s| s.data_range(*addr, 5).ok().flatten())
            .ok_or("stub outside image")?;
        if encoding[0] != 0xe9
            || !verify(
                target,
                -4,
                addr + 1,
                u32::from_le_bytes(encoding[1..5].try_into()?),
            )
        {
            return Err("stub does not jump to its definition".into());
        }
    }
    for (module, file) in files.iter().enumerate() {
        for source in file.sections() {
            let object::SectionFlags::Elf { sh_flags, .. } = source.flags() else {
                return Err("unexpected source format".into());
            };
            if sh_flags.0 & 2 == 0 || source.size() == 0 {
                continue;
            }
            let placement = placements
                .get(&(module, source.index()))
                .ok_or("loadable input left out")?;
            let min_flags = 4
                | if sh_flags.0 & 4 != 0 { 1 } else { 0 }
                | if sh_flags.0 & 1 != 0 { 2 } else { 0 };
            let actual = image
                .segments()
                .filter(|s| matches!(s.flags(), object::SegmentFlags::Elf { p_flags, .. } if p_flags.0 == min_flags))
                .find_map(|s| s.data_range(placement.address, source.size()).ok().flatten())
                .ok_or("section outside expected load permissions")?;
            let original = source.data()?;
            let mut relocs: Vec<_> = source.relocations().collect();
            relocs.sort_by_key(|r| r.0);
            let mut cursor = 0;
            for (off, r) in relocs {
                if !matches!(
                    r.flags(),
                    object::RelocationFlags::Elf {
                        r_type: object::elf::R_X86_64_PC32 | object::elf::R_X86_64_PLT32
                    }
                ) || r.has_implicit_addend()
                {
                    return Err("unsupported audited relocation".into());
                }
                let at = usize::try_from(off)?;
                let end = at.checked_add(4).ok_or("field overflow")?;
                if at < cursor || end > actual.len() || original[cursor..at] != actual[cursor..at] {
                    return Err("unexpected instruction or data bytes".into());
                }
                let object::RelocationTarget::Symbol(id) = r.target() else {
                    return Err("invalid relocation target".into());
                };
                let sym = file.symbol_by_index(id)?;
                let target = if let Some(&slot) = slots.get(sym.name()?) {
                    slot
                } else if sym.is_local() {
                    placements
                        .get(&(module, sym.section_index().ok_or("local without section")?))
                        .ok_or("local placement missing")?
                        .address
                        .checked_add(sym.address())
                        .ok_or("local overflow")?
                } else {
                    *definitions.get(sym.name()?).ok_or("definition missing")?
                };
                let field = u32::from_le_bytes(actual[at..end].try_into()?);
                if !matches!(
                    r.flags(),
                    object::RelocationFlags::Elf {
                        r_type: object::elf::R_X86_64_PC32 | object::elf::R_X86_64_PLT32
                    }
                ) || !verify(target, r.addend(), placement.address + off, field)
                {
                    return Err("relocation disagrees with original binding".into());
                }
                cursor = end;
            }
            if original[cursor..] != actual[cursor..] {
                return Err("unexplained bytes after final relocation".into());
            }
        }
    }
    Ok(())
}

fn verify_mappings(
    bytes: &[u8],
    placements: &HashMap<Location, Segment>,
    slots: &HashMap<String, u64>,
) -> Result<()> {
    use object::read::elf::{ElfFile64, ProgramHeader};
    let elf = ElfFile64::<object::LittleEndian>::parse(bytes)?;
    if elf.architecture() != object::Architecture::X86_64
        || elf.kind() != object::ObjectKind::Dynamic
    {
        return Err("unexpected output architecture or ELF type".into());
    }
    let endian = object::LittleEndian;
    let mut stack = false;
    let mut ends = (0, 0);
    for ph in elf.elf_program_headers() {
        let flags = ph.p_flags(endian).0;
        if ph.p_type(endian) == object::elf::PT_GNU_STACK {
            if stack || flags != 6 {
                return Err("invalid stack permissions".into());
            }
            stack = true;
            continue;
        }
        if ph.p_type(endian) != object::elf::PT_LOAD || !matches!(flags, 4..=6) {
            return Err("unsupported output segment or permissions".into());
        }
        let (offset, addr, size) = (ph.p_offset(endian), ph.p_vaddr(endian), ph.p_filesz(endian));
        let page = super::PAGE as u64;
        if size == 0
            || size != ph.p_memsz(endian)
            || ph.p_align(endian) != page
            || offset % page != 0
            || addr % page != 0
            || offset < ends.0
            || addr < ends.1
        {
            return Err("overlapping or misaligned load segments".into());
        }
        if ends == (0, 0) && (offset, addr, size, flags) != (0, 0, page, 4) {
            return Err("ELF headers lack an isolated read-only mapping".into());
        }
        ends = (
            offset.checked_add(size).ok_or("file range overflow")?,
            addr.checked_add(size).ok_or("address overflow")?,
        );
        if ends.0 > bytes.len() as u64 {
            return Err("load segment outside file".into());
        }
    }
    if !stack {
        return Err("missing stack permissions".into());
    }
    let mut ranges: Vec<_> = placements
        .values()
        .map(|s| (s.address, s.size as u64))
        .collect();
    ranges.extend(slots.values().map(|&address| (address, 16)));
    ranges.sort_unstable();
    let mut end = super::PAGE as u64;
    for (start, size) in ranges {
        if start < end {
            return Err("overlapping placement or stub".into());
        }
        end = start.checked_add(size).ok_or("placement overflow")?;
    }
    Ok(())
}
