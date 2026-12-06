//! Freestanding AMD64 COFF objects to a PE32+ console image.
//! Restrict inputs to plain text and read-only data until unwind, writable
//! data, imports, COMDAT selection and base relocations are independently audited.
use super::{Result, Unsupported};
use object::{
    Object, ObjectSection, ObjectSymbol, pe,
    write::pe::{NtHeaders, Writer},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[derive(Clone, Copy)]
struct Contribution {
    class: usize,
    offset: usize,
    len: usize,
}

fn link(inputs: &[Vec<u8>], entry: &str) -> Result<Vec<u8>> {
    let files = inputs
        .iter()
        .map(|b| object::read::coff::CoffFile::<&[u8]>::parse(&**b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let mut areas = [Vec::new(), Vec::new()];
    let mut placed = HashMap::new();
    for (module, file) in files.iter().enumerate() {
        if file.architecture() != object::Architecture::X86_64
            || file.kind() != object::ObjectKind::Relocatable
            || file.comdats().next().is_some()
        {
            return Err("expected ordinary AMD64 COFF without COMDAT".into());
        }
        for section in file.sections() {
            // The convenience iterator treats a malformed relocation table as empty.
            section.coff_relocations()?;
            if section.address() != 0 {
                return Err("expected zero COFF input section address".into());
            }
            let name = section.name()?;
            if section.size() == 0
                && matches!(name, ".bss" | ".data" | ".text" | ".rdata")
                && section.relocations().next().is_none()
            {
                continue;
            }
            let class = match name {
                ".text" => 0,
                ".rdata" => 1,
                _ => return Err(format!("unsupported COFF section {name}").into()),
            };
            let object::SectionFlags::Coff { characteristics } = section.flags() else {
                return Err("invalid section flags".into());
            };
            let flags = characteristics.0 & !pe::IMAGE_SCN_ALIGN_MASK;
            let expected = if class == 0 {
                pe::IMAGE_SCN_CNT_CODE | pe::IMAGE_SCN_MEM_READ | pe::IMAGE_SCN_MEM_EXECUTE
            } else {
                pe::IMAGE_SCN_CNT_INITIALIZED_DATA | pe::IMAGE_SCN_MEM_READ
            };
            if flags != expected.0 {
                return Err(format!("unsupported COFF protection or flags for {name}").into());
            }
            let align = usize::try_from(section.align())?;
            if !align.is_power_of_two() || align > 4096 {
                return Err("unsupported COFF section alignment".into());
            }
            let area = &mut areas[class];
            let offset = area.len().next_multiple_of(align);
            let bytes = section.data()?;
            if section.size() != bytes.len() as u64
                || offset
                    .checked_add(bytes.len())
                    .is_none_or(|n| n > 256 << 20)
            {
                return Err("unsupported COFF extent".into());
            }
            area.resize(offset, if class == 0 { 0xcc } else { 0 });
            area.extend_from_slice(bytes);
            placed.insert(
                (module, section.index()),
                Contribution {
                    class,
                    offset,
                    len: bytes.len(),
                },
            );
        }
    }
    if areas[0].is_empty() {
        return Err("PE entry requires code".into());
    }
    let mut image = Vec::new();
    let mut writer = Writer::new(true, 4096, 512, &mut image);
    writer.reserve_dos_header_and_stub();
    writer.reserve_nt_headers(16);
    writer.reserve_section_headers(if areas[1].is_empty() { 1 } else { 2 });
    let text = writer.reserve_text_section(areas[0].len() as u32);
    let rodata = if areas[1].is_empty() {
        Default::default()
    } else {
        writer.reserve_rdata_section(areas[1].len() as u32)
    };
    let ranges = [text, rodata];
    let address = |c: Contribution, offset: u64| -> Result<u32> {
        if offset > c.len as u64 {
            return Err("COFF symbol outside its section".into());
        }
        Ok(ranges[c.class].virtual_address + c.offset as u32 + u32::try_from(offset)?)
    };
    let mut globals = BTreeMap::new();
    for (module, file) in files.iter().enumerate() {
        for symbol in file.symbols() {
            if symbol.is_weak() || symbol.is_common() {
                return Err("unsupported weak or common COFF symbol".into());
            }
            if !symbol.is_global() || symbol.is_undefined() {
                continue;
            }
            let location = symbol
                .section_index()
                .and_then(|s| placed.get(&(module, s)))
                .ok_or("unsupported external COFF symbol")?;
            let value = address(*location, symbol.address())?;
            if globals
                .insert(
                    symbol.name()?,
                    (
                        value,
                        location.class == 0 && symbol.address() < location.len as u64,
                    ),
                )
                .is_some()
            {
                return Err("duplicate external COFF definition".into());
            }
        }
    }
    let &(start, true) = globals.get(entry).ok_or("unresolved PE entry")? else {
        return Err("PE entry outside text".into());
    };
    for (module, file) in files.iter().enumerate() {
        for section in file.sections() {
            let Some(&location) = placed.get(&(module, section.index())) else {
                continue;
            };
            let mut sites = BTreeSet::new();
            for (offset, rel) in section.relocations() {
                let object::RelocationFlags::Coff { typ } = rel.flags() else {
                    return Err("expected COFF relocation".into());
                };
                if !(pe::IMAGE_REL_AMD64_REL32.0..=pe::IMAGE_REL_AMD64_REL32_5.0).contains(&typ.0)
                    || !rel.has_implicit_addend()
                {
                    return Err(format!("unsupported AMD64 COFF relocation {typ}").into());
                }
                if offset
                    .checked_add(4)
                    .is_none_or(|end| end > location.len as u64)
                    || sites
                        .range(offset.saturating_sub(3)..=offset + 3)
                        .next()
                        .is_some()
                {
                    return Err("invalid COFF relocation site".into());
                }
                sites.insert(offset);
                let object::RelocationTarget::Symbol(id) = rel.target() else {
                    return Err("unsupported COFF relocation target".into());
                };
                let symbol = file.symbol_by_index(id)?;
                let target = if symbol.is_undefined() {
                    globals
                        .get(symbol.name()?)
                        .ok_or("unresolved COFF external")?
                        .0
                } else {
                    address(
                        *placed
                            .get(&(
                                module,
                                symbol.section_index().ok_or("expected section symbol")?,
                            ))
                            .ok_or("unplaced COFF target")?,
                        symbol.address(),
                    )?
                };
                let place = address(location, offset)?;
                let pos = location.offset + offset as usize;
                let site = &mut areas[location.class][pos..pos + 4];
                let original = i32::from_le_bytes(site[..].try_into()?);
                let bias = i64::from(typ.0 - pe::IMAGE_REL_AMD64_REL32.0) + 4;
                let displacement = i32::try_from(
                    i64::from(target) + i64::from(original) - (i64::from(place) + bias),
                )?;
                site.copy_from_slice(&displacement.to_le_bytes());
                if !super::verify(
                    target.into(),
                    i64::from(original) + rel.addend(),
                    place.into(),
                    displacement as u32,
                ) {
                    return Err("COFF PC-relative field disagrees with Proverb auditor".into());
                }
            }
        }
    }
    writer.write_dos_header_and_stub()?;
    writer.write_nt_headers(NtHeaders {
        machine: pe::IMAGE_FILE_MACHINE_AMD64,
        time_date_stamp: 0,
        characteristics: pe::IMAGE_FILE_EXECUTABLE_IMAGE
            | pe::IMAGE_FILE_LARGE_ADDRESS_AWARE
            | pe::IMAGE_FILE_RELOCS_STRIPPED,
        major_linker_version: 1,
        minor_linker_version: 0,
        address_of_entry_point: start,
        image_base: 0x140000000,
        major_operating_system_version: 6,
        minor_operating_system_version: 0,
        major_image_version: 0,
        minor_image_version: 0,
        major_subsystem_version: 6,
        minor_subsystem_version: 0,
        subsystem: pe::IMAGE_SUBSYSTEM_WINDOWS_CUI,
        dll_characteristics: pe::IMAGE_DLLCHARACTERISTICS_NX_COMPAT,
        size_of_stack_reserve: 1 << 20,
        size_of_stack_commit: 4096,
        size_of_heap_reserve: 1 << 20,
        size_of_heap_commit: 4096,
    });
    writer.write_section_headers();
    for (range, bytes) in ranges.iter().zip(&areas) {
        writer.write_section(range.file_offset, bytes);
    }
    Ok(image)
}

pub fn write(paths: &[PathBuf], entry: &str, output: &Path) -> Result<()> {
    if let Ok(out) = output.canonicalize()
        && paths
            .iter()
            .any(|p| p.canonicalize().is_ok_and(|p| p == out))
    {
        return Err("PE output aliases an input".into());
    }
    let inputs = paths
        .iter()
        .map(fs::read)
        .collect::<std::io::Result<Vec<_>>>()?;
    let image = link(&inputs, entry).map_err(|e| Unsupported(e.to_string()))?;
    let mut pending = tempfile::NamedTempFile::new_in(
        output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )?;
    pending.write_all(&image)?;
    super::commit_output(pending, output)
}
