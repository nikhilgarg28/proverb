//! Resolve the parsed object definitions independently and read the candidate
//! executable. The producer supplies only placements. Proverb evaluates fields.
use super::{Location, Profile, Result, Segment, verify};
use object::{Object, ObjectSection, ObjectSegment, ObjectSymbol};
use std::collections::{BTreeMap, HashMap};

pub fn check(
    files: &[object::File<'_>],
    placements: &HashMap<Location, Segment>,
    slots: &HashMap<String, u64>,
    indexes: &[Option<Vec<&str>>],
    entry: &str,
    bytes: &[u8],
    mut profile: Profile,
) -> Result<()> {
    verify_mappings(bytes, placements, slots)?;
    profile.mark("audit_mappings");
    let image = object::File::parse(bytes)?;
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
    profile.mark("audit_definitions");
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
    profile.mark("audit_stubs");
    let check_object = |module: usize| -> Result<()> {
        let file = &files[module];
        let mut observed = std::collections::BTreeSet::new();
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
            if placement.size as u64 != source.size()
                || !placement.address.is_multiple_of(source.align().max(1))
            {
                return Err("input size or alignment disagrees with placement".into());
            }
            let actual = image
                .segments()
                .filter(|s| matches!(s.flags(), object::SegmentFlags::Elf { p_flags, .. } if p_flags.0 == min_flags))
                .find_map(|s| {
                    let displacement = placement.address.checked_sub(s.address())?;
                    if s.file_range().0.checked_add(displacement)? != placement.offset as u64 {
                        return None;
                    }
                    s.data_range(placement.address, source.size()).ok().flatten()
                })
                .ok_or("section outside expected file mapping or permissions")?;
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
                if indexes[module].is_some()
                    && (sym.is_undefined() || super::stubs::is_canonical(sym.name()?))
                {
                    observed.insert(sym.name()?);
                }
                let target = if super::stubs::is_canonical(sym.name()?) {
                    *slots
                        .get(sym.name()?)
                        .ok_or("canonical reference lacks a stub")?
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
        if let Some(index) = &indexes[module]
            && !observed.into_iter().eq(index.iter().copied())
        {
            return Err("compiler import index disagrees with object relocations".into());
        }
        Ok(())
    };
    let workers = if placements.len() < 512 {
        1
    } else {
        std::thread::available_parallelism()
            .map_or(1, |n| n.get().min(4))
            .min(files.len())
    };
    if workers < 2 {
        for module in 0..files.len() {
            check_object(module)?;
        }
    } else {
        let size = files.len().div_ceil(workers);
        std::thread::scope(|scope| -> Result<()> {
            let check_range = |start: usize| -> std::result::Result<(), String> {
                for module in start..(start + size).min(files.len()) {
                    check_object(module).map_err(|error| error.to_string())?;
                }
                Ok(())
            };
            let auditors: Vec<_> = (size..files.len())
                .step_by(size)
                .map(|start| scope.spawn(move || check_range(start)))
                .collect();
            check_range(0)?;
            for auditor in auditors {
                auditor.join().expect("object auditor panicked")?;
            }
            Ok(())
        })?;
    }
    profile.mark("audit_objects");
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
    let headers = elf.elf_program_headers();
    let header_end = 64 + headers.len() * 56;
    if bytes.get(0..16) != Some(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0")
        || bytes.get(20..24) != Some(&1u32.to_le_bytes())
        || bytes.get(32..40) != Some(&64u64.to_le_bytes())
        || bytes.get(40..52) != Some(&[0; 12])
        || bytes.get(52..56) != Some(&[64, 0, 56, 0])
        || bytes.get(58..64) != Some(&[0; 6])
        || header_end > super::PAGE
    {
        return Err("unexpected ELF header fields".into());
    }
    let mut stack = false;
    let mut ends = (0, 0);
    for ph in headers {
        let flags = ph.p_flags(endian).0;
        if ph.p_type(endian) == object::elf::PT_GNU_STACK {
            if stack
                || flags != 6
                || ph.p_offset(endian) != 0
                || ph.p_vaddr(endian) != 0
                || ph.p_paddr(endian) != 0
                || ph.p_filesz(endian) != 0
                || ph.p_memsz(endian) != 0
                || ph.p_align(endian) != 16
            {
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
            || ph.p_paddr(endian) != addr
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
    if ends.0 != bytes.len() as u64 {
        return Err("unexplained trailing bytes".into());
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
    // Verify every gap using the file mapping derived from the ELF headers.
    // The stub mapping fills vacant slots and instruction tails with INT3.
    let mut spans = vec![(0usize, header_end, 0u8)];
    for s in placements.values() {
        let end = s
            .offset
            .checked_add(s.size)
            .ok_or("section file range overflow")?;
        spans.push((s.offset, end, 0));
    }
    for ph in headers {
        if ph.p_type(endian) != object::elf::PT_LOAD {
            continue;
        }
        let address = ph.p_vaddr(endian);
        let offset = usize::try_from(ph.p_offset(endian))?;
        let size = usize::try_from(ph.p_filesz(endian))?;
        let mut stub_offsets: Vec<_> = slots
            .values()
            .filter_map(|slot| {
                let relative = usize::try_from(slot.checked_sub(address)?).ok()?;
                (relative < size).then_some(relative)
            })
            .collect();
        if stub_offsets.is_empty() {
            continue;
        }
        stub_offsets.sort_unstable();
        let mut cursor = 0;
        for relative in stub_offsets {
            if relative % 16 != 0 || relative < cursor || relative + 16 > size {
                return Err("misaligned or overlapping canonical stub".into());
            }
            spans.push((offset + cursor, offset + relative, 0xcc));
            spans.push((offset + relative, offset + relative + 5, 0));
            cursor = relative + 5;
        }
        spans.push((offset + cursor, offset + size, 0xcc));
    }
    spans.sort_unstable();
    let mut cursor = 0;
    for (start, end, fill) in spans {
        if start < cursor
            || end > bytes.len()
            || bytes[cursor..start].iter().any(|&b| b != 0)
            || (fill != 0 && bytes[start..end].iter().any(|&b| b != fill))
        {
            return Err("invalid linker padding or file placement".into());
        }
        cursor = end;
    }
    if bytes[cursor..].iter().any(|&b| b != 0) {
        return Err("invalid trailing linker padding".into());
    }
    Ok(())
}
