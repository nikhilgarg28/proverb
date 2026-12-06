//! ELF input validation and relocation used by full and retained-layout links.
use super::{PAGE, Result, Segment, put32, verify};
use object::{Object, ObjectSection, ObjectSymbol, SectionIndex};
use std::collections::HashMap;

pub struct Loadable<'a> {
    pub flags: u32,
    pub index: SectionIndex,
    pub alignment: usize,
    pub bytes: &'a [u8],
    pub name: &'a str,
}

type Metadata<'a> = (Option<[u8; 32]>, Option<Vec<&'a str>>);

pub fn inspect<'a>(
    file: &object::File<'a>,
    mut visit: impl FnMut(Loadable<'a>),
) -> Result<Metadata<'a>> {
    let mut explicit_id = None;
    let mut imports = None;
    if file.format() != object::BinaryFormat::Elf
        || file.architecture() != object::Architecture::X86_64
        || !file.is_little_endian()
        || file.kind() != object::ObjectKind::Relocatable
    {
        return Err("expected Linux x86-64 relocatable ELF".into());
    }
    for section in file.sections() {
        let object::SectionFlags::Elf {
            sh_flags: flags,
            sh_type,
        } = section.flags()
        else {
            return Err("unknown section format".into());
        };
        let flags = flags.0;
        let name = section.name()?;
        if name == ".note.GNU-stack" && flags & 4 != 0 {
            return Err("executable stack request".into());
        }
        if name == ".proverb.module.v1" {
            if flags != 0
                || sh_type != object::elf::SHT_PROGBITS
                || section.relocations().next().is_some()
                || explicit_id.is_some()
            {
                return Err("invalid module identity section".into());
            }
            explicit_id = Some(<[u8; 32]>::try_from(section.data()?)?);
            continue;
        }
        if name == ".proverb.imports.v1" {
            if flags != 0
                || sh_type != object::elf::SHT_PROGBITS
                || section.relocations().next().is_some()
                || imports.is_some()
            {
                return Err("invalid import index section".into());
            }
            let data = section.data()?;
            let names = if data.is_empty() {
                Vec::new()
            } else {
                let body = data.strip_suffix(&[0]).ok_or("unterminated import index")?;
                body.split(|&b| b == 0)
                    .map(std::str::from_utf8)
                    .collect::<std::result::Result<Vec<_>, _>>()?
            };
            if names.iter().any(|s| s.is_empty()) || names.windows(2).any(|p| p[0] >= p[1]) {
                return Err("unordered import index".into());
            }
            imports = Some(names);
            continue;
        }
        if flags & 2 == 0 {
            let bookkeeping = matches!(
                sh_type,
                object::elf::SHT_SYMTAB | object::elf::SHT_STRTAB | object::elf::SHT_RELA
            );
            if !bookkeeping
                && name != ".comment"
                && !(name == ".note.GNU-stack" && section.size() == 0)
            {
                return Err(format!("unsupported auxiliary section {name}").into());
            }
            continue;
        }
        if flags & !7 != 0 || section.align() > PAGE as u64 || flags & 5 == 5 {
            return Err(format!("unsupported flags/alignment for {name}").into());
        }
        if !matches!(
            section.kind(),
            object::SectionKind::Text
                | object::SectionKind::ReadOnlyData
                | object::SectionKind::Data
        ) {
            if section.size() == 0 && section.kind() == object::SectionKind::UninitializedData {
                continue;
            }
            return Err(format!("unsupported loadable section {name}").into());
        }
        // Static metadata can have a read-only section type but needs special processing.
        if ![".text", ".rodata", ".data"].iter().any(|root| {
            name == *root
                || name
                    .strip_prefix(*root)
                    .is_some_and(|rest| rest.starts_with('.'))
        }) {
            return Err(format!("unsupported section {name}").into());
        }
        if section.size() == 0 {
            continue;
        }
        let bytes = section.data()?;
        if bytes.len() as u64 != section.size() || !section.align().max(1).is_power_of_two() {
            return Err("invalid section size or alignment".into());
        }
        let protection =
            4 | (if flags & 1 != 0 { 2 } else { 0 }) | (if flags & 4 != 0 { 1 } else { 0 });
        let index = section.index();
        let alignment = section.align();
        visit(Loadable {
            flags: protection,
            index,
            alignment: alignment.max(1) as usize,
            bytes,
            name,
        });
    }
    Ok((explicit_id, imports))
}

pub type Definition = (u64, u32, bool);

pub fn define<'a>(
    file: &object::File<'a>,
    section: impl Fn(SectionIndex) -> Option<Segment>,
    definitions: &mut HashMap<&'a str, Definition>,
) -> Result<()> {
    for sym in file.symbols() {
        if let object::SymbolFlags::Elf { st_info, .. } = sym.flags()
            && !matches!(
                st_info.st_type(),
                object::elf::STT_NOTYPE
                    | object::elf::STT_FUNC
                    | object::elf::STT_OBJECT
                    | object::elf::STT_SECTION
                    | object::elf::STT_FILE
            )
        {
            return Err("unsupported symbol type".into());
        }
        if sym.is_global() && sym.name()?.starts_with("pv_dev_") && sym.name()?.ends_with(".body") {
            return Err("non-local reference or definition of a private function body".into());
        }
        if sym.is_common() || sym.is_weak() {
            return Err("unsupported common or weak binding".into());
        }
        if !sym.is_global() || sym.is_undefined() {
            continue;
        }
        let seg = sym
            .section_index()
            .and_then(&section)
            .ok_or("unsupported global definition")?;
        if sym.address() > seg.size as u64 || sym.size() > seg.size as u64 - sym.address() {
            return Err("symbol outside section".into());
        }
        let addr = seg.address + sym.address();
        if definitions
            .insert(
                sym.name()?,
                (addr, seg.flags, sym.address() < seg.size as u64),
            )
            .is_some()
        {
            return Err("duplicate global definition".into());
        }
    }
    Ok(())
}

pub fn relocate(
    file: &object::File<'_>,
    placement: impl Fn(SectionIndex) -> Option<Segment>,
    canonical: impl Fn(&str) -> bool,
    bind: impl Fn(&str) -> Option<u64>,
    image: &mut [u8],
    check_field: bool,
) -> Result<()> {
    for section in file.sections() {
        let Some(seg) = placement(section.index()) else {
            continue;
        };
        image[seg.offset..seg.offset + seg.size].copy_from_slice(section.data()?);
        let mut sites = std::collections::BTreeSet::new();
        for (offset, rel) in section.relocations() {
            if !matches!(
                rel.flags(),
                object::RelocationFlags::Elf {
                    r_type: object::elf::R_X86_64_PC32 | object::elf::R_X86_64_PLT32
                }
            ) || rel.has_implicit_addend()
            {
                let target = match rel.target() {
                    object::RelocationTarget::Symbol(id) => file.symbol_by_index(id)?.name()?,
                    _ => "<non-symbol>",
                };
                return Err(format!(
                    "unsupported relocation {:?} in {} at {offset:#x} targeting {target}",
                    rel.flags(),
                    section.name()?
                )
                .into());
            }
            if offset
                .checked_add(4)
                .is_none_or(|end| end > seg.size as u64)
            {
                return Err("relocation outside section".into());
            }
            if sites
                .range(offset.saturating_sub(3)..=offset + 3)
                .next()
                .is_some()
            {
                return Err("overlapping relocations".into());
            }
            sites.insert(offset);
            let object::RelocationTarget::Symbol(index) = rel.target() else {
                return Err("unsupported relocation target".into());
            };
            let symbol = file.symbol_by_index(index)?;
            let target = if symbol.is_undefined() || canonical(symbol.name()?) {
                bind(symbol.name()?).ok_or("unresolved symbol")?
            } else {
                let dst = symbol
                    .section_index()
                    .and_then(&placement)
                    .ok_or("unplaced target")?;
                if symbol.address() > dst.size as u64 {
                    return Err("target outside section".into());
                }
                dst.address + symbol.address()
            };
            let at = seg.offset + offset as usize;
            let place = seg.address + offset;
            let value =
                i32::try_from(i128::from(target) + i128::from(rel.addend()) - i128::from(place))?;
            put32(image, at, value as u32);
            if check_field {
                let field = u32::from_le_bytes(image[at..at + 4].try_into()?);
                if !verify(target, rel.addend(), place, field) {
                    return Err(
                        std::io::Error::other("Proverb rejected the relocation encoding").into(),
                    );
                }
            }
        }
    }
    Ok(())
}
