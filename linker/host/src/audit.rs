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
