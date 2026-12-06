//! Freestanding AMD64 COFF objects to a PE32+ console image.
//! Accept plain text, read-only data and simple x64 stack unwind records.
use super::{Result, Unsupported};

const IMAGE_BASE: u64 = 0x140000000;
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

unsafe extern "C" {
    fn proverb_link_check_va64(
        base_hi: u32,
        base_lo: u32,
        target: u32,
        addend_hi: u32,
        addend_lo: u32,
        field_hi: u32,
        field_lo: u32,
    ) -> bool;
    fn proverb_link_check_rva32(target: u32, addend: u32, field: u32) -> bool;
}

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
    let mut areas: [Vec<u8>; 5] = Default::default();
    let mut has_pointers = false;
    let mut bss = Vec::new();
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
            let relocations = section.coff_relocations()?;
            has_pointers |= relocations
                .iter()
                .any(|rel| rel.typ.get(object::LittleEndian) == pe::IMAGE_REL_AMD64_ADDR64);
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
                ".pdata" => 2,
                ".xdata" => 3,
                ".data" | ".bss" => 4,
                _ => return Err(format!("unsupported COFF section {name}").into()),
            };
            let object::SectionFlags::Coff { characteristics } = section.flags() else {
                return Err("invalid section flags".into());
            };
            let flags = characteristics.0 & !pe::IMAGE_SCN_ALIGN_MASK;
            let expected = if class == 0 {
                pe::IMAGE_SCN_CNT_CODE | pe::IMAGE_SCN_MEM_READ | pe::IMAGE_SCN_MEM_EXECUTE
            } else if name == ".bss" {
                pe::IMAGE_SCN_CNT_UNINITIALIZED_DATA
                    | pe::IMAGE_SCN_MEM_READ
                    | pe::IMAGE_SCN_MEM_WRITE
            } else if class == 4 {
                pe::IMAGE_SCN_CNT_INITIALIZED_DATA
                    | pe::IMAGE_SCN_MEM_READ
                    | pe::IMAGE_SCN_MEM_WRITE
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
            if name == ".bss" {
                if !relocations.is_empty()
                    || section
                        .coff_section()
                        .pointer_to_raw_data
                        .get(object::LittleEndian)
                        != 0
                {
                    return Err("COFF zero-fill contribution contains bytes or relocations".into());
                }
                bss.push((
                    (module, section.index()),
                    align,
                    usize::try_from(section.size())?,
                ));
                continue;
            }
            if class == 2 && (section.size() % 12 != 0 || align > 4) {
                return Err("expected a packed AMD64 runtime function table".into());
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
    // The loader supplies zeroes after the initialized prefix. Assign offsets
    // once all initialized input contributions have been laid out.
    let mut data_size = areas[4].len();
    for (key, align, len) in bss {
        let offset = data_size.next_multiple_of(align);
        data_size = offset
            .checked_add(len)
            .filter(|n| *n <= 256 << 20)
            .ok_or("unsupported COFF zero-fill extent")?;
        placed.insert(
            key,
            Contribution {
                class: 4,
                offset,
                len,
            },
        );
    }
    let mut image = Vec::new();
    let mut writer = Writer::new(true, 4096, 512, &mut image);
    writer.reserve_dos_header_and_stub();
    writer.reserve_nt_headers(16);
    writer.reserve_section_headers(
        areas[..4].iter().filter(|a| !a.is_empty()).count() as u16
            + u16::from(data_size != 0)
            + u16::from(has_pointers),
    );
    let text = writer.reserve_text_section(areas[0].len() as u32);
    let rodata = if areas[1].is_empty() {
        Default::default()
    } else {
        writer.reserve_rdata_section(areas[1].len() as u32)
    };
    let mut ranges = [
        text,
        rodata,
        Default::default(),
        Default::default(),
        Default::default(),
    ];
    if !areas[2].is_empty() {
        ranges[2] = writer.reserve_pdata_section(areas[2].len() as u32);
    }
    if !areas[3].is_empty() {
        ranges[3] = writer.reserve_xdata_section(areas[3].len() as u32);
    }
    if data_size != 0 {
        ranges[4] = writer.reserve_data_section(data_size as u32, areas[4].len() as u32);
    }
    let mut fixups = BTreeSet::new();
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
            let mut sites = BTreeMap::new();
            for (offset, rel) in section.relocations() {
                let object::RelocationFlags::Coff { typ } = rel.flags() else {
                    return Err("expected COFF relocation".into());
                };
                let pointer = typ == pe::IMAGE_REL_AMD64_ADDR64 && matches!(location.class, 1 | 4);
                let rva = typ == pe::IMAGE_REL_AMD64_ADDR32NB;
                if location.class == 3 || (location.class == 2 && (!rva || offset % 4 != 0)) {
                    return Err("unsupported unwind relocation".into());
                }
                if !pointer
                    && !rva
                    && !(pe::IMAGE_REL_AMD64_REL32.0..=pe::IMAGE_REL_AMD64_REL32_5.0)
                        .contains(&typ.0)
                    || !rel.has_implicit_addend()
                {
                    return Err(format!("unsupported AMD64 COFF relocation {typ}").into());
                }
                let width = if pointer { 8 } else { 4 };
                let end = offset
                    .checked_add(width)
                    .filter(|e| *e <= location.len as u64)
                    .ok_or("invalid COFF relocation extent")?;
                if sites
                    .range(..end)
                    .next_back()
                    .is_some_and(|(_, prev_end)| *prev_end > offset)
                {
                    return Err("overlapping COFF relocation sites".into());
                }
                sites.insert(offset, end);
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
                // Sorting the final exception table can move individual rows.
                if ranges[2].virtual_size > 0
                    && (ranges[2].virtual_address
                        ..ranges[2].virtual_address + ranges[2].virtual_size)
                        .contains(&target)
                {
                    return Err("reference into sorted exception table".into());
                }
                let place = address(location, offset)?;
                let pos = location.offset + offset as usize;
                if pointer {
                    apply_pointer(
                        (&mut areas[location.class][pos..pos + 8]).try_into()?,
                        target,
                    )?;
                    fixups.insert(place);
                    continue;
                }
                let site = &mut areas[location.class][pos..pos + 4];
                let original = i32::from_le_bytes(site[..].try_into()?);
                if rva {
                    let value = u32::try_from(i64::from(target) + i64::from(original))?;
                    site.copy_from_slice(&value.to_le_bytes());
                    // The scalar Proverb kernel independently widens both input words.
                    if !unsafe {
                        proverb_link_check_rva32(
                            target,
                            original as u32,
                            u32::from_le_bytes(site[..].try_into()?),
                        )
                    } {
                        return Err(
                            "COFF image-relative field disagrees with Proverb auditor".into()
                        );
                    }
                    continue;
                }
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
            if location.class == 2 && sites.len() != location.len / 4 {
                return Err("missing runtime function RVA relocation".into());
            }
        }
    }
    order_unwind(&mut areas, &ranges, &placed)?;
    for site in fixups {
        writer.add_reloc(site, pe::IMAGE_REL_BASED_DIR64);
    }
    if has_pointers {
        writer.reserve_reloc_section();
    }
    writer.write_dos_header_and_stub()?;
    writer.write_nt_headers(NtHeaders {
        machine: pe::IMAGE_FILE_MACHINE_AMD64,
        time_date_stamp: 0,
        characteristics: pe::IMAGE_FILE_EXECUTABLE_IMAGE
            | pe::IMAGE_FILE_LARGE_ADDRESS_AWARE
            | if has_pointers {
                pe::FileFlags(0)
            } else {
                pe::IMAGE_FILE_RELOCS_STRIPPED
            },
        major_linker_version: 1,
        minor_linker_version: 0,
        address_of_entry_point: start,
        image_base: IMAGE_BASE,
        major_operating_system_version: 6,
        minor_operating_system_version: 0,
        major_image_version: 0,
        minor_image_version: 0,
        major_subsystem_version: 6,
        minor_subsystem_version: 0,
        subsystem: pe::IMAGE_SUBSYSTEM_WINDOWS_CUI,
        dll_characteristics: pe::IMAGE_DLLCHARACTERISTICS_NX_COMPAT
            | if has_pointers {
                pe::IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE
                    | pe::IMAGE_DLLCHARACTERISTICS_HIGH_ENTROPY_VA
            } else {
                pe::DllFlags(0)
            },
        size_of_stack_reserve: 1 << 20,
        size_of_stack_commit: 4096,
        size_of_heap_reserve: 1 << 20,
        size_of_heap_commit: 4096,
    });
    writer.write_section_headers();
    for (range, bytes) in ranges.iter().zip(&areas) {
        writer.write_section(range.file_offset, bytes);
    }
    writer.write_reloc_section();
    Ok(image)
}

fn apply_pointer(site: &mut [u8; 8], target: u32) -> Result<()> {
    let addend = i64::from_le_bytes(*site);
    let value = u64::try_from(i128::from(IMAGE_BASE) + i128::from(target) + i128::from(addend))?;
    site.copy_from_slice(&value.to_le_bytes());
    let field = u64::from_le_bytes(*site);
    // The independent scalar checker reconstructs the signed addend
    // from its two words and checks the full unsigned result.
    if !unsafe {
        proverb_link_check_va64(
            (IMAGE_BASE >> 32) as u32,
            IMAGE_BASE as u32,
            target,
            (addend >> 32) as u32,
            addend as u32,
            (field >> 32) as u32,
            field as u32,
        )
    } {
        return Err("COFF absolute pointer disagrees with Proverb auditor".into());
    }
    Ok(())
}

// PE binary search requires records ordered by beginning RVA. Check ranges
// against individual contributions so padding cannot describe executable code.
fn order_unwind(
    areas: &mut [Vec<u8>; 5],
    ranges: &[object::write::pe::SectionRange; 5],
    placed: &HashMap<(usize, object::SectionIndex), Contribution>,
) -> Result<()> {
    if areas[2].is_empty() {
        return Ok(());
    }
    let mut extents: [BTreeMap<u32, u32>; 5] = Default::default();
    for c in placed.values() {
        let start = ranges[c.class].virtual_address + c.offset as u32;
        extents[c.class].insert(start, start + c.len as u32);
    }
    let word = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("runtime function field"));
    let mut rows = Vec::new();
    for row in areas[2].as_chunks::<12>().0 {
        let (start, end, info) = (word(&row[..4]), word(&row[4..8]), word(&row[8..]));
        if start >= end
            || !extents[0]
                .range(..=start)
                .next_back()
                .is_some_and(|(_, limit)| end <= *limit)
        {
            return Err("runtime function range outside a text contribution".into());
        }
        let (_, limit) = extents[3]
            .range(..=info)
            .next_back()
            .ok_or("unplaced unwind info")?;
        if info % 4 != 0 || info >= *limit {
            return Err("invalid unwind info RVA".into());
        }
        let record = &areas[3][(info - ranges[3].virtual_address) as usize
            ..(*limit - ranges[3].virtual_address) as usize];
        if record.len() < 4 || record[0] != 1 || record[3] != 0 {
            return Err(
                "expected version-one unwind info without a frame register or handler".into(),
            );
        }
        let prolog = record[1];
        let slots = usize::from(record[2]);
        if u32::from(prolog) > end - start || record.len() < 4 + 2 * slots.next_multiple_of(2) {
            return Err("truncated unwind code array or prolog outside function".into());
        }
        let mut last = prolog;
        let mut codes = record[4..4 + slots * 2].chunks_exact(2);
        while let Some(code) = codes.next() {
            if code[0] > last || code[0] == 0 {
                return Err("out-of-order AMD64 unwind operation".into());
            }
            last = code[0];
            let info = code[1] >> 4;
            match (code[1] & 15, info) {
                (0, 3 | 5 | 6 | 7 | 12..=15) | (2, _) => (),
                // ALLOC_LARGE operands occupy additional two-byte slots.
                // They are immediates, so their bytes carry no prolog offset.
                (1, form @ (0 | 1)) => {
                    let low = codes.next().ok_or("missing ALLOC_LARGE size")?;
                    let low = u32::from(u16::from_le_bytes([low[0], low[1]]));
                    let size = if form == 0 {
                        low * 8
                    } else {
                        let high = codes.next().ok_or("truncated ALLOC_LARGE size")?;
                        low | u32::from(u16::from_le_bytes([high[0], high[1]])) << 16
                    };
                    if size == 0 || size % 8 != 0 {
                        return Err("invalid ALLOC_LARGE size".into());
                    }
                }
                _ => return Err("unsupported AMD64 unwind operation".into()),
            }
        }
        rows.push((start, end, info));
    }
    rows.sort_unstable();
    if rows.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err("overlapping runtime function ranges".into());
    }
    for ((start, end, info), row) in rows.into_iter().zip(areas[2].as_chunks_mut::<12>().0) {
        row[..4].copy_from_slice(&start.to_le_bytes());
        row[4..8].copy_from_slice(&end.to_le_bytes());
        row[8..].copy_from_slice(&info.to_le_bytes());
    }
    Ok(())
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
