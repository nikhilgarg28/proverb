//! A thin macOS arm64 executable assembled from ordinary text contributions.
use super::{Result, overlay};
use object::{
    LittleEndian, Object, ObjectSection, ObjectSymbol, macho as m, read::macho::MachOFile64,
    write::macho as w,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

unsafe extern "C" {
    fn proverb_link_check_branch26(site: u32, target: u32, original: u32, word: u32) -> bool;
}

const BASE: u64 = 1 << 32;
const PAGE: usize = 16 << 10;
const TEXT_OFFSET: usize = 1024;
const SIGN_PAGE: usize = 4096;
const SIGN_IDENTIFIER: &[u8; 8] = b"proverb\0";

pub fn link(inputs: &[Vec<u8>], entry: &str) -> Result<Vec<u8>> {
    link_image(inputs, entry, false).map(|(image, _)| image)
}

pub fn link_image(
    inputs: &[Vec<u8>],
    entry: &str,
    record: bool,
) -> Result<(Vec<u8>, Option<overlay::Recipe>)> {
    let mut text = Text::default();
    for input in inputs {
        text.append(input, record)?;
    }
    text.reserve_got()?;
    let start = *text
        .definitions
        .get(entry)
        .ok_or("missing Mach-O entry symbol")?;
    let prefix = text.resolve_branches()?;
    text.unwind =
        super::macho_unwind::encode(&mut text.unwind_rows, (TEXT_OFFSET + prefix).try_into()?)?;
    text.resolve_page_refs(prefix)?;
    let rebases = text.resolve_pointers(prefix)?;
    let binds = text.bind_program();
    let image = executable(&text, &rebases, &binds, start + prefix, prefix)?;
    text.audit_output(&image, start + prefix, prefix)
        .map_err(|error| {
            std::io::Error::other(format!("independent Mach-O image audit: {error}"))
        })?;
    let recipe = if record {
        for (_, offset) in text.replay_spans.iter_mut().flatten() {
            *offset += TEXT_OFFSET + prefix;
        }
        overlay::Recipe::payload_spans(inputs, text.replay_spans)
    } else {
        None
    };
    Ok((image, recipe))
}

// No object metadata or other payload may share the text's file range.
// Fingerprint everything except the copied slices, including each original
// relocation instruction. The certified layout preserves its linked value.
fn replay_spans(
    file: &MachOFile64<'_, LittleEndian>,
    base: usize,
) -> Option<Vec<(Range<usize>, usize)>> {
    let text = file.section_by_name("__text")?;
    let (start, size) = text.file_range()?;
    let end = start.checked_add(size)?;
    let overlaps = |offset: u64, size: u64| {
        size != 0 && offset < end && offset.checked_add(size).is_none_or(|end| end > start)
    };
    if size == 0
        || overlaps(
            0,
            32 + u64::from(file.macho_header().sizeofcmds.get(LittleEndian)),
        )
    {
        return None;
    }
    for section in file.sections() {
        if section.index() != text.index()
            && section
                .file_range()
                .is_some_and(|(off, len)| overlaps(off, len))
        {
            return None;
        }
        let raw = section.macho_section();
        if overlaps(
            u64::from(raw.reloff.get(LittleEndian)),
            8 * u64::from(raw.nreloc.get(LittleEndian)),
        ) {
            return None;
        }
    }
    let mut commands = file.macho_load_commands().ok()?;
    while let Some(command) = commands.next().ok()? {
        if let Some(table) = command.symtab().ok()?
            && (overlaps(
                u64::from(table.symoff.get(LittleEndian)),
                16 * u64::from(table.nsyms.get(LittleEndian)),
            ) || overlaps(
                u64::from(table.stroff.get(LittleEndian)),
                u64::from(table.strsize.get(LittleEndian)),
            ))
        {
            return None;
        }
        if command.cmd() == m::LC_DYSYMTAB {
            let table: &m::DysymtabCommand<LittleEndian> = command.data().ok()?;
            if [
                table.ntoc,
                table.nmodtab,
                table.nextrefsyms,
                table.nindirectsyms,
                table.nextrel,
                table.nlocrel,
            ]
            .iter()
            .any(|count| count.get(LittleEndian) != 0)
            {
                return None;
            }
        }
    }
    let start = usize::try_from(start).ok()?;
    let size = usize::try_from(size).ok()?;
    let mut sites: Vec<_> = text
        .macho_relocations()
        .ok()?
        .iter()
        .map(|row| row.info(LittleEndian).r_address as usize)
        .collect();
    sites.sort_unstable();
    let mut tail = 0;
    let mut spans = Vec::new();
    for site in sites {
        if site < tail || site.checked_add(4)? > size {
            return None;
        }
        if tail < site {
            spans.push((start + tail..start + site, base + tail));
        }
        tail = site + 4;
    }
    if tail < size {
        spans.push((start + tail..start + size, base + tail));
    }
    Some(spans)
}

fn branch_field(site: usize, target: usize) -> Option<u32> {
    let words = (target as i64 - site as i64) / 4;
    (-(1 << 25)..(1 << 25))
        .contains(&words)
        .then_some(words as u32 & 0x03ff_ffff)
}

// Mach-O ARM64 reserves x16 for linker-generated branch islands. ADRP operates
// on architectural 4 KiB pages, independently of the segment alignment.
fn page_field(site: usize, target: usize) -> u32 {
    let from = TEXT_OFFSET + site;
    let to = TEXT_OFFSET + target;
    let pages = ((to >> 12) as i64 - (from >> 12) as i64) as u32;
    ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5)
}

fn page_offset_field(target: usize) -> u32 {
    (((TEXT_OFFSET + target) & 0xfff) as u32) << 10
}

fn veneer(site: usize, target: usize) -> [u32; 3] {
    let adrp = 0x90000010 | page_field(site, target);
    let add = 0x91000210 | page_offset_field(target);
    [adrp, add, 0xd61f0200]
}

#[derive(Default)]
struct Text {
    code: Vec<u8>,
    definitions: BTreeMap<String, usize>,
    unwind_rows: Vec<super::macho_unwind::Row>,
    unwind: Vec<u8>,
    constants: Vec<u8>,
    constant_symbols: BTreeMap<String, usize>,
    data: Vec<u8>,
    data_symbols: BTreeMap<String, usize>,
    pointers: BTreeMap<usize, AddressTarget>,
    got: BTreeMap<AddressTarget, usize>,
    import_stubs: BTreeMap<String, usize>,
    imports: BTreeMap<usize, String>,
    branches: BTreeMap<usize, AddressTarget>,
    page_refs: BTreeMap<usize, (AddressTarget, PageRef)>,
    replay_spans: Vec<Vec<(Range<usize>, usize)>>,
}

// A Mach-O symbol-index relocation can name a local nlist entry even
// when its extern bit is set. Local addresses are bound to the object
// contribution that defined them, regardless of the nlist spelling.
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
enum AddressTarget {
    Global(String),
    Text(usize),
    Constant(usize),
    Data(usize),
}

enum PageRef {
    Adrp,
    Offset { scale: u32 },
    GotAdrp,
    GotLoad,
}

fn runtime_function(name: &str) -> bool {
    matches!(
        name,
        "_abort"
            | "_fputs"
            | "_malloc"
            | "_free"
            | "_memcpy"
            | "_memmove"
            | "_memset"
            | "_strlen"
            | "_fopen"
            | "_fwrite"
            | "_fclose"
            | "___stack_chk_fail"
    )
}

impl Text {
    fn reserve_got(&mut self) -> Result<()> {
        let calls: BTreeSet<_> = self
            .branches
            .values()
            .filter_map(|target| match target {
                AddressTarget::Global(name) if !self.definitions.contains_key(name) => {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect();
        for name in calls {
            if !runtime_function(&name)
                || self.constant_symbols.contains_key(&name)
                || self.data_symbols.contains_key(&name)
            {
                return Err(format!("unresolved ARM64 branch to {name}").into());
            }
            let site = self.code.len();
            if site + 12 > 256 << 20 {
                return Err("combined ARM64 text exceeds supported extent".into());
            }
            // x16 is the ABI scratch register for linker stubs. A B or BL
            // at the caller sets the return address, so the stub tail-branches.
            for word in [0x9000_0010u32, 0xf940_0210, 0xd61f_0200] {
                self.code.extend_from_slice(&word.to_le_bytes());
            }
            let target = AddressTarget::Global(name.clone());
            self.page_refs
                .insert(site, (target.clone(), PageRef::GotAdrp));
            self.page_refs.insert(site + 4, (target, PageRef::GotLoad));
            self.import_stubs.insert(name, site);
        }
        let names: BTreeSet<_> = self
            .page_refs
            .values()
            .filter_map(|(name, kind)| {
                matches!(kind, PageRef::GotAdrp | PageRef::GotLoad).then_some(name.clone())
            })
            .collect();
        for target in names {
            let site = self.data.len().next_multiple_of(8);
            if site + 8 > 256 << 20 {
                return Err("combined Mach-O data exceeds supported extent".into());
            }
            if let AddressTarget::Global(name) = &target
                && !self.definitions.contains_key(name)
                && !self.constant_symbols.contains_key(name)
                && !self.data_symbols.contains_key(name)
            {
                if !runtime_function(name)
                    && !matches!(name.as_str(), "___stderrp" | "___stack_chk_guard")
                {
                    return Err(format!("unsupported Mach-O runtime import {name}").into());
                }
                // All these non-weak runtime symbols come from the one
                // LC_LOAD_DYLIB entry for libSystem, at ordinal 1.
                self.imports.insert(site, name.clone());
            } else {
                self.pointers.insert(site, target.clone());
            }
            self.data.resize(site + 8, 0);
            self.got.insert(target, site);
        }
        Ok(())
    }

    fn bind_program(&self) -> Vec<u8> {
        if self.imports.is_empty() {
            return Vec::new();
        }
        let mut program = vec![
            m::BIND_OPCODE_SET_DYLIB_ORDINAL_IMM.0 | 1,
            m::BIND_OPCODE_SET_TYPE_IMM.0 | m::BIND_TYPE_POINTER.0,
        ];
        for (&site, name) in &self.imports {
            program.push(m::BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM.0);
            program.extend_from_slice(name.as_bytes());
            program.push(0);
            program.push(m::BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB.0 | 2); // __DATA
            uleb(&mut program, site);
            program.push(m::BIND_OPCODE_DO_BIND.0);
        }
        program.push(m::BIND_OPCODE_DONE.0);
        program
    }
    fn resolve_branches(&mut self) -> Result<usize> {
        // Put islands outside all input contributions. Moving the complete
        // text by an aligned prefix preserves every intra-object displacement.
        let length = self.code.len();
        let mut head = BTreeMap::new();
        let mut tail = BTreeMap::new();
        let target_for = |target: &AddressTarget| match target {
            AddressTarget::Text(offset) => Ok(*offset),
            AddressTarget::Global(name) => self
                .definitions
                .get(name)
                .or_else(|| self.import_stubs.get(name))
                .copied()
                .ok_or("unresolved ARM64 branch"),
            _ => Err("ARM64 branch to a non-text symbol"),
        };
        for (&site, name) in &self.branches {
            let target = target_for(name)?;
            if branch_field(site, target).is_none() {
                let slots = if site < length / 2 {
                    &mut head
                } else {
                    &mut tail
                };
                let next = slots.len() * 12;
                slots.entry(target).or_insert(next);
            }
        }
        let prefix = (head.len() * 12).next_multiple_of(16);
        self.code.resize(prefix + length + tail.len() * 12, 0);
        if prefix > 0 {
            self.code.copy_within(0..length, prefix);
            self.code[..prefix].fill(0);
        }
        for (slots, base) in [(&head, 0), (&tail, prefix + length)] {
            for (&target, &offset) in slots {
                let index = base + offset;
                for (i, word) in veneer(index, prefix + target).into_iter().enumerate() {
                    self.code[index + i * 4..index + i * 4 + 4]
                        .copy_from_slice(&word.to_le_bytes());
                }
            }
        }
        for (&site, name) in &self.branches {
            let target = target_for(name)?;
            let destination = if branch_field(site, target).is_some() {
                prefix + target
            } else if site < length / 2 {
                head[&target]
            } else {
                prefix + length + tail[&target]
            };
            let site = prefix + site;
            let field =
                branch_field(site, destination).ok_or("ARM64 branch cannot reach its island")?;
            let bytes = &mut self.code[site..site + 4];
            let opcode = u32::from_le_bytes(bytes[..].try_into()?);
            bytes.copy_from_slice(&(opcode | field).to_le_bytes());
            let encoded = u32::from_le_bytes(bytes[..].try_into()?);
            if !unsafe {
                proverb_link_check_branch26(
                    site.try_into()?,
                    destination.try_into()?,
                    opcode,
                    encoded,
                )
            } {
                return Err(std::io::Error::other("ARM64 branch failed destination audit").into());
            }
        }
        Ok(prefix)
    }

    fn unwind_start(&self) -> usize {
        ((TEXT_OFFSET + self.code.len()).next_multiple_of(16) + self.constants.len())
            .next_multiple_of(4)
    }
    fn data_start(&self) -> usize {
        (self.unwind_start() + self.unwind.len()).next_multiple_of(PAGE)
    }

    fn target_offset(&self, name: &str, prefix: usize) -> Result<usize> {
        if let Some(offset) = self.definitions.get(name) {
            return Ok(prefix + offset);
        }
        if let Some(offset) = self.constant_symbols.get(name) {
            return Ok(self.code.len().next_multiple_of(16) + offset);
        }
        Ok(self.data_start() - TEXT_OFFSET
            + self
                .data_symbols
                .get(name)
                .ok_or("unresolved Mach-O symbol")?)
    }

    fn address_offset(&self, target: &AddressTarget, prefix: usize) -> Result<usize> {
        Ok(match target {
            AddressTarget::Global(name) => self.target_offset(name, prefix)?,
            AddressTarget::Text(offset) => prefix + offset,
            AddressTarget::Constant(offset) => self.code.len().next_multiple_of(16) + offset,
            AddressTarget::Data(offset) => self.data_start() - TEXT_OFFSET + offset,
        })
    }

    fn audit_output(&self, image: &[u8], entry: usize, prefix: usize) -> Result<()> {
        let file = MachOFile64::<LittleEndian>::parse(image)?;
        let text_end = self.data_start();
        let data_end = text_end + self.data.len().next_multiple_of(PAGE);
        let linkedit_len = image
            .len()
            .checked_sub(data_end)
            .ok_or("truncated Mach-O image")?;
        let mut expected = vec![
            (b"__PAGEZERO".as_slice(), 0, BASE, 0, 0, m::VmProt(0)),
            (
                b"__TEXT".as_slice(),
                BASE,
                text_end as u64,
                0,
                text_end as u64,
                m::VM_PROT_READ | m::VM_PROT_EXECUTE,
            ),
        ];
        if !self.data.is_empty() {
            let length = (data_end - text_end) as u64;
            expected.push((
                b"__DATA",
                BASE + text_end as u64,
                length,
                text_end as u64,
                length,
                m::VM_PROT_READ | m::VM_PROT_WRITE,
            ));
        }
        expected.push((
            b"__LINKEDIT",
            BASE + data_end as u64,
            linkedit_len.next_multiple_of(PAGE) as u64,
            data_end as u64,
            linkedit_len as u64,
            m::VM_PROT_READ,
        ));
        let mut segments = expected.into_iter();
        let mut entries = 0;
        let mut commands = file.macho_load_commands()?;
        while let Some(command) = commands.next()? {
            if let Some(main) = command.entry_point()? {
                entries += 1;
                if main.entryoff.get(LittleEndian) != (TEXT_OFFSET + entry) as u64 {
                    return Err("Mach-O entry does not point to the requested symbol".into());
                }
            }
            if command.cmd() == m::LC_SEGMENT_64 {
                let seg: &m::SegmentCommand64<LittleEndian> = command.data()?;
                let (label, address, size, offset, length, protections) =
                    segments.next().ok_or("unexpected Mach-O segment")?;
                if seg.segname != name(label)
                    || seg.vmaddr.get(LittleEndian) != address
                    || seg.vmsize.get(LittleEndian) != size
                    || seg.fileoff.get(LittleEndian) != offset
                    || seg.filesize.get(LittleEndian) != length
                    || seg.initprot.get(LittleEndian) != protections
                    || seg.maxprot.get(LittleEndian) != protections
                {
                    return Err("Mach-O segment mapping or protection differs from layout".into());
                }
            }
        }
        if entries != 1 || segments.next().is_some() {
            return Err("incomplete Mach-O entry or segment table".into());
        }

        for (label, segment, offset, bytes) in [
            ("__text", "__TEXT", TEXT_OFFSET, &self.code),
            (
                "__const",
                "__TEXT",
                (TEXT_OFFSET + self.code.len()).next_multiple_of(16),
                &self.constants,
            ),
            ("__unwind_info", "__TEXT", self.unwind_start(), &self.unwind),
            ("__data", "__DATA", text_end, &self.data),
        ] {
            let section = file.section_by_name(label);
            if bytes.is_empty() && label != "__text" {
                if section.is_some() {
                    return Err("unexpected empty Mach-O output section".into());
                }
                continue;
            }
            let section = section.ok_or("missing Mach-O output section")?;
            if section.segment_name()? != Some(segment)
                || section.address() != BASE + offset as u64
                || section.file_range() != Some((offset as u64, bytes.len() as u64))
                || section.data()? != bytes
            {
                return Err(
                    format!("Mach-O output section {label} does not match linked bytes").into(),
                );
            }
        }
        let mut seen = BTreeSet::new();
        for symbol in file.symbols() {
            let label = symbol.name()?;
            if !seen.insert(label) || !symbol.is_global() || symbol.is_weak() {
                return Err("unexpected Mach-O output symbol attributes".into());
            }
            if symbol.is_undefined() {
                if symbol.address() != 0 || !self.imports.values().any(|name| name == label) {
                    return Err("wrong Mach-O import symbol".into());
                }
            } else {
                let section = if self.definitions.contains_key(label) {
                    "__text"
                } else if self.constant_symbols.contains_key(label) {
                    "__const"
                } else {
                    "__data"
                };
                let actual_section = file.section_by_index(
                    symbol
                        .section_index()
                        .ok_or("missing Mach-O symbol section")?,
                )?;
                let target = (TEXT_OFFSET + self.target_offset(label, prefix)?) as u64;
                if actual_section.name()? != section || symbol.address() != BASE + target {
                    return Err("wrong Mach-O output symbol address or section".into());
                }
            }
        }
        if seen.len()
            != self.definitions.len()
                + self.constant_symbols.len()
                + self.data_symbols.len()
                + self.imports.len()
        {
            return Err("incomplete Mach-O output symbol table".into());
        }
        self.audit_fixups(image, prefix)
    }

    // Read the emitted loader program through an independent interpreter.
    // Every decoded site must match exactly one ordinary-object relocation.
    fn audit_fixups(&self, image: &[u8], prefix: usize) -> Result<()> {
        let file = MachOFile64::<LittleEndian>::parse(image)?;
        let mut commands = file.macho_load_commands()?;
        let mut data = None;
        let mut index = 0;
        let mut expected = self.pointers.iter();
        let mut imports = self.imports.iter();
        let mut found_info = false;
        let mut found_libsystem = false;
        while let Some(command) = commands.next()? {
            if let Some(dylib) = command.dylib()? {
                if found_libsystem
                    || command.cmd() != m::LC_LOAD_DYLIB
                    || command.string(LittleEndian, dylib.dylib.name)?
                        != b"/usr/lib/libSystem.B.dylib"
                {
                    return Err("unexpected Mach-O library binding target".into());
                }
                found_libsystem = true;
            }
            if command.cmd() == m::LC_SEGMENT_64 {
                let seg: &m::SegmentCommand64<LittleEndian> = command.data()?;
                if seg.segname == name(b"__DATA") {
                    if data.is_some()
                        || seg.initprot.get(LittleEndian) != m::VM_PROT_READ | m::VM_PROT_WRITE
                        || seg.vmaddr.get(LittleEndian) != BASE + self.data_start() as u64
                        || seg.fileoff.get(LittleEndian) != self.data_start() as u64
                    {
                        return Err("invalid Mach-O writable segment mapping".into());
                    }
                    data = Some(index);
                }
                index += 1;
            }
            if let Some(info) = command.dyld_info()? {
                if found_info {
                    return Err("duplicate Mach-O dyld info".into());
                }
                if info.weak_bind_size.get(LittleEndian) != 0
                    || info.lazy_bind_size.get(LittleEndian) != 0
                {
                    return Err("unexpected weak or lazy Mach-O binding".into());
                }
                found_info = true;
                let mut rows = info.rebases(LittleEndian, image, 8)?;
                while let Some(row) = rows.next()? {
                    let (&site, target) = expected.next().ok_or("unexpected loader rebase")?;
                    if row.kind != m::REBASE_TYPE_POINTER
                        || Some(row.segment_index) != data
                        || row.segment_offset != site as u64
                    {
                        return Err("loader rebase does not match object relocation".into());
                    }
                    let offset = self.data_start() + site;
                    let bytes = image
                        .get(offset..offset + 8)
                        .ok_or("missing preferred pointer")?;
                    if u64::from_le_bytes(bytes.try_into()?)
                        != BASE + (TEXT_OFFSET + self.address_offset(target, prefix)?) as u64
                    {
                        return Err("wrong Mach-O preferred pointer".into());
                    }
                }
                let mut bindings = info.binds(LittleEndian, image, 8)?;
                while let Some(row) = bindings.next()? {
                    let (&site, name) = imports.next().ok_or("unexpected runtime binding")?;
                    let offset = self.data_start() + site;
                    if row.kind != m::BIND_TYPE_POINTER
                        || Some(row.segment_index) != data
                        || row.segment_offset != site as u64
                        || row.symbol != name.as_bytes()
                        || row.dylib.index() != Some(1)
                        || row.addend != 0
                        || row.flags.0 != 0
                        || image.get(offset..offset + 8) != Some(&[0; 8][..])
                    {
                        return Err("Mach-O runtime binding does not match its GOT slot".into());
                    }
                }
            }
        }
        if !found_info
            || !found_libsystem
            || expected.next().is_some()
            || imports.next().is_some()
            || (data.is_some() == self.data.is_empty())
        {
            return Err("incomplete Mach-O fixup coverage".into());
        }
        let data_base = self.data_start();
        for (&offset, (reference, kind)) in &self.page_refs {
            let site = TEXT_OFFSET + prefix + offset;
            let target = match kind {
                PageRef::GotAdrp | PageRef::GotLoad => data_base + self.got[reference],
                _ => TEXT_OFFSET + self.address_offset(reference, prefix)?,
            };
            let word = || -> Result<u32> {
                Ok(u32::from_le_bytes(
                    image
                        .get(site..site + 4)
                        .ok_or("missing relocated GOT instruction")?
                        .try_into()?,
                ))
            };
            match kind {
                PageRef::Adrp | PageRef::GotAdrp => {
                    let word = word()?;
                    let immediate = (((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3);
                    let displacement = i64::from(((immediate as i32) << 11) >> 11) * 4096;
                    if word & 0x9f00_0000 != 0x9000_0000
                        || (site as i64 & !4095) + displacement != (target as i64 & !4095)
                    {
                        return Err("wrong Mach-O relocated page address".into());
                    }
                }
                PageRef::GotLoad => {
                    let word = word()?;
                    if word & 0xffc0_0000 != 0xf940_0000
                        || (((word >> 10) & 4095) as usize * 8) != target & 4095
                    {
                        return Err("wrong Mach-O GOT page offset".into());
                    }
                }
                PageRef::Offset { scale } => {
                    let word = word()?;
                    let add = *scale == 0 && word & 0xffc0_0000 == 0x9100_0000;
                    let load = word & 0x3fc0_0000 == 0x3940_0000 && (word >> 30) == *scale;
                    if (!add && !load)
                        || ((((word >> 10) & 4095) as usize) << scale) != target & 4095
                    {
                        return Err("wrong Mach-O relocated page offset".into());
                    }
                }
            }
        }
        for &offset in self.import_stubs.values() {
            let start = TEXT_OFFSET + prefix + offset + 8;
            if image.get(start..start + 4) != Some(&0xd61f_0200u32.to_le_bytes()[..]) {
                return Err("wrong Mach-O import stub branch".into());
            }
        }
        Ok(())
    }

    fn resolve_pointers(&mut self, prefix: usize) -> Result<Vec<u8>> {
        let mut program = Vec::new();
        if self.pointers.is_empty() {
            return Ok(program);
        }
        program.push(m::REBASE_OPCODE_SET_TYPE_IMM.0 | m::REBASE_TYPE_POINTER.0);
        let mut run_start = 0;
        let mut count = 0;
        for (&site, target) in &self.pointers {
            let address = BASE + (TEXT_OFFSET + self.address_offset(target, prefix)?) as u64;
            self.data[site..site + 8].copy_from_slice(&address.to_le_bytes());
            if count != 0 && site != run_start + count * 8 {
                write_rebase_run(&mut program, run_start, count);
                count = 0;
            }
            if count == 0 {
                run_start = site;
            }
            count += 1;
        }
        write_rebase_run(&mut program, run_start, count);
        program.push(0); // DONE
        Ok(program)
    }

    fn resolve_page_refs(&mut self, prefix: usize) -> Result<()> {
        for (&offset, (reference, kind)) in &self.page_refs {
            let target = match kind {
                PageRef::GotAdrp | PageRef::GotLoad => {
                    self.data_start() - TEXT_OFFSET + self.got[reference]
                }
                _ => self.address_offset(reference, prefix)?,
            };
            let site = prefix + offset;
            let bits = match kind {
                PageRef::Adrp | PageRef::GotAdrp => page_field(site, target),
                PageRef::GotLoad => page_offset_field(target) >> 3,
                PageRef::Offset { scale } => {
                    let offset = (TEXT_OFFSET + target) & 0xfff;
                    if !offset.is_multiple_of(1 << scale) {
                        return Err("unaligned ARM64 page-offset target".into());
                    }
                    ((offset as u32) >> scale) << 10
                }
            };
            let bytes = &mut self.code[site..site + 4];
            let op = u32::from_le_bytes(bytes[..].try_into()?);
            bytes.copy_from_slice(&(op | bits).to_le_bytes());
        }
        Ok(())
    }

    fn append(&mut self, input: &[u8], record: bool) -> Result<()> {
        let file = MachOFile64::<LittleEndian>::parse(input)?;
        if file.architecture() != object::Architecture::Aarch64
            || file.kind() != object::ObjectKind::Relocatable
            || file.macho_header().cpusubtype.get(LittleEndian) != m::CPU_SUBTYPE_ARM64_ALL.into()
        {
            return Err("expected an ordinary ARM64 Mach-O object".into());
        }
        let mut commands = file.macho_load_commands()?;
        while let Some(command) = commands.next()? {
            match command.cmd() {
                m::LC_SEGMENT_64 | m::LC_SYMTAB | m::LC_DYSYMTAB => (),
                m::LC_BUILD_VERSION => {
                    let version: &m::BuildVersionCommand<LittleEndian> = command.data()?;
                    if version.platform.get(LittleEndian) != m::PLATFORM_MACOS
                        || version.minos.get(LittleEndian).0 > 0xb0000
                    {
                        return Err("unsupported Mach-O build platform or minimum OS".into());
                    }
                }
                _ => return Err("unsupported Mach-O object load command".into()),
            }
        }
        let mut text = None;
        let mut unwind = None;
        let mut constant = None;
        let mut data = None;
        for section in file.sections() {
            match (section.segment_name()?, section.name()?) {
                (Some("__TEXT"), "__text") if text.is_none() => text = Some(section),
                (Some("__LD"), "__compact_unwind") if unwind.is_none() => unwind = Some(section),
                (Some("__TEXT"), "__const") if constant.is_none() => constant = Some(section),
                (Some("__DATA"), "__data") if data.is_none() => data = Some(section),
                _ => return Err("unsupported or duplicate Mach-O section".into()),
            }
        }
        let mut const_base = 0;
        let mut data_base = 0;
        for (maybe_section, writable) in [(&constant, false), (&data, true)] {
            let Some(section) = maybe_section else {
                continue;
            };
            let object::SectionFlags::MachO {
                flags,
                reserved2: 0,
            } = section.flags()
            else {
                return Err("invalid Mach-O data attributes".into());
            };
            let relocations = section.macho_relocations()?;
            if flags.0 != 0
                || !section.align().is_power_of_two()
                || section.align() > 16
                || (!writable && !relocations.is_empty())
            {
                return Err("unsupported Mach-O data attributes or relocations".into());
            }
            let buffer = if writable {
                &mut self.data
            } else {
                &mut self.constants
            };
            let base = buffer.len().next_multiple_of(section.align() as usize);
            if base as u64 + section.size() > 256 << 20
                || section.data()?.len() as u64 != section.size()
            {
                return Err("invalid Mach-O data extent".into());
            }
            buffer.resize(base, 0);
            buffer.extend_from_slice(section.data()?);
            if writable {
                data_base = base;
            } else {
                const_base = base;
            }
        }
        let text = text.ok_or("missing text section")?;
        if !text.align().is_power_of_two()
            || text.align() > 16
            || text.size() > 256 << 20
            || text.size() % 4 != 0
        {
            return Err("expected one ARM64 text section per object".into());
        }
        let object::SectionFlags::MachO {
            flags,
            reserved2: 0,
        } = text.flags()
        else {
            return Err("expected Mach-O section flags".into());
        };
        if flags.0 & !(m::S_ATTR_PURE_INSTRUCTIONS | m::S_ATTR_SOME_INSTRUCTIONS).0 != 0
            || text.data()?.len() as u64 != text.size()
        {
            return Err("unsupported Mach-O text attributes or extent".into());
        }
        let base = self
            .code
            .len()
            .next_multiple_of(text.align().max(4) as usize);
        if base as u64 + text.size() > 256 << 20 {
            return Err("combined ARM64 text exceeds supported extent".into());
        }
        if record {
            self.replay_spans
                .push(replay_spans(&file, base).unwrap_or_default());
        }
        self.code.resize(base, 0);
        self.code.extend_from_slice(text.data()?);
        if let Some(u) = &unwind {
            self.unwind_rows
                .extend(super::macho_unwind::read(&file, u, &text, base)?);
        }
        let mut locals = BTreeMap::new();
        for symbol in file.symbols() {
            if !symbol.is_global()
                && unwind
                    .as_ref()
                    .is_some_and(|u| symbol.section_index() == Some(u.index()))
            {
                continue;
            }
            if symbol.is_weak() {
                return Err("unsupported weak Mach-O symbol".into());
            }
            if symbol.is_undefined() && symbol.is_global() {
                continue;
            }
            let is_text = symbol.section_index() == Some(text.index());
            let is_data = data
                .as_ref()
                .is_some_and(|s| symbol.section_index() == Some(s.index()));
            let (section, origin) = if is_text {
                (&text, base)
            } else if let Some(s) = data.as_ref().filter(|_| is_data) {
                (s, data_base)
            } else {
                (
                    constant
                        .as_ref()
                        .filter(|s| symbol.section_index() == Some(s.index()))
                        .ok_or("unsupported Mach-O symbol")?,
                    const_base,
                )
            };
            let offset = symbol
                .address()
                .checked_sub(section.address())
                .ok_or("invalid symbol offset")?;
            if offset > section.size() || (is_text && !offset.is_multiple_of(4)) {
                return Err("invalid Mach-O symbol offset".into());
            }
            let position = origin + offset as usize;
            if symbol.is_global() {
                if offset == section.size() {
                    return Err("invalid Mach-O definition at end of section".into());
                }
                let name = symbol.name()?;
                if self.definitions.contains_key(name)
                    || self.constant_symbols.contains_key(name)
                    || self.data_symbols.contains_key(name)
                {
                    return Err("duplicate Mach-O definition".into());
                }
                let table = if is_text {
                    &mut self.definitions
                } else if is_data {
                    &mut self.data_symbols
                } else {
                    &mut self.constant_symbols
                };
                table.insert(name.to_owned(), position);
            } else if offset < section.size() {
                let target = if is_text {
                    AddressTarget::Text(position)
                } else if is_data {
                    AddressTarget::Data(position)
                } else {
                    AddressTarget::Constant(position)
                };
                locals.insert(symbol.index().0, target);
            }
        }
        let target_for = |index: u32| -> Result<_> {
            let symbol = file.symbol_by_index(object::SymbolIndex(index as usize))?;
            let name = symbol.name()?;
            let target = if symbol.is_global() {
                AddressTarget::Global(name.to_owned())
            } else {
                locals
                    .get(&(index as usize))
                    .cloned()
                    .ok_or_else(|| format!("unsupported Mach-O local reference to {name}"))?
            };
            Ok((name, target))
        };
        if let Some(section) = &data {
            for raw in section.macho_relocations()? {
                let r = raw.info(LittleEndian);
                let offset = r.r_address as usize;
                let site = data_base + offset;
                if r.r_type != m::ARM64_RELOC_UNSIGNED
                    || r.r_length != 3
                    || r.r_pcrel
                    || !r.r_extern
                    || !site.is_multiple_of(8)
                    || offset as u64 + 8 > section.size()
                    || self.data[site..site + 8] != [0; 8]
                {
                    return Err("expected aligned Mach-O data pointer with zero addend".into());
                }
                let (_, target) = target_for(r.r_symbolnum)?;
                if self.pointers.insert(site, target).is_some() {
                    return Err("overlapping Mach-O pointer relocations".into());
                }
            }
        }
        for raw in text.macho_relocations()? {
            let r = raw.info(LittleEndian);
            if r.r_length != 2 || !r.r_extern {
                return Err("unsupported ARM64 relocation width or binding".into());
            }
            let offset = r.r_address as usize;
            if !offset.is_multiple_of(4) || offset as u64 + 4 > text.size() {
                return Err("invalid ARM64 relocation site".into());
            }
            let site = base + offset;
            let op = u32::from_le_bytes(self.code[site..site + 4].try_into()?);
            if self.branches.contains_key(&site) || self.page_refs.contains_key(&site) {
                return Err(format!("overlapping ARM64 relocations at __text+{offset:#x}").into());
            }
            let (name, target) = target_for(r.r_symbolnum)?;
            match (r.r_type, r.r_pcrel) {
                (m::ARM64_RELOC_BRANCH26, true) if matches!(op, 0x14000000 | 0x94000000) => {
                    self.branches.insert(site, target);
                }
                (m::ARM64_RELOC_PAGE21, true) if op & !31 == 0x90000000 => {
                    self.page_refs.insert(site, (target, PageRef::Adrp));
                }
                (m::ARM64_RELOC_GOT_LOAD_PAGE21, true) if op & !31 == 0x90000000 => {
                    self.page_refs.insert(site, (target, PageRef::GotAdrp));
                }
                (m::ARM64_RELOC_GOT_LOAD_PAGEOFF12, false) if op & 0xffff_fc00 == 0xf940_0000 => {
                    self.page_refs.insert(site, (target, PageRef::GotLoad));
                }
                (m::ARM64_RELOC_PAGEOFF12, false) if op & !1023 == 0x91000000 => {
                    self.page_refs
                        .insert(site, (target, PageRef::Offset { scale: 0 }));
                }
                // LDR{B,H,W,X} with unsigned scaled immediate and zero addend.
                (m::ARM64_RELOC_PAGEOFF12, false) if op & 0x3fff_fc00 == 0x3940_0000 => {
                    self.page_refs
                        .insert(site, (target, PageRef::Offset { scale: op >> 30 }));
                }
                _ => {
                    return Err(format!(
                        "unsupported ARM64 relocation {} for {name} at __text+{offset:#x} (instruction {op:#010x})",
                        r.r_type
                    ).into());
                }
            }
        }
        Ok(())
    }
}

fn uleb(program: &mut Vec<u8>, mut value: usize) {
    while value >= 128 {
        program.push((value as u8 & 127) | 128);
        value >>= 7;
    }
    program.push(value as u8);
}

fn write_rebase_run(program: &mut Vec<u8>, start: usize, count: usize) {
    // __PAGEZERO and __TEXT occupy the first two segment indices.
    program.push(m::REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB.0 | 2);
    uleb(program, start);
    if count <= 15 {
        program.push(m::REBASE_OPCODE_DO_REBASE_IMM_TIMES.0 | count as u8);
    } else {
        program.push(m::REBASE_OPCODE_DO_REBASE_ULEB_TIMES.0);
        uleb(program, count);
    }
}

fn name(bytes: &[u8]) -> [u8; 16] {
    let mut field = [0; 16];
    field[..bytes.len()].copy_from_slice(bytes);
    field
}

fn executable(
    text: &Text,
    rebases: &[u8],
    binds: &[u8],
    entry: usize,
    prefix: usize,
) -> Result<Vec<u8>> {
    let code = &text.code;
    let constants = &text.constants;
    let const_start = (TEXT_OFFSET + code.len()).next_multiple_of(16);
    let text_end = text.data_start();
    let data_end = text_end + text.data.len().next_multiple_of(PAGE);
    let enc = w::Encoder::new(LittleEndian, true);
    let mut starts: Vec<_> = text
        .definitions
        .values()
        .copied()
        .chain(text.unwind_rows.iter().map(|row| row.start as usize))
        .collect();
    starts.sort_unstable();
    starts.dedup();
    let mut functions = Vec::new();
    let mut previous = 0;
    for start in starts {
        let offset = TEXT_OFFSET + prefix + start;
        uleb(&mut functions, offset - previous);
        previous = offset;
    }
    functions.push(0);
    functions.resize(functions.len().next_multiple_of(8), 0);
    let mut symbols = Vec::new();
    let mut strings = vec![0];
    let data_section = 2 + u8::from(!constants.is_empty()) + u8::from(!text.unwind.is_empty());
    let mut definitions: Vec<_> = [
        (&text.definitions, 1, TEXT_OFFSET + prefix),
        (&text.constant_symbols, 2, const_start),
        (&text.data_symbols, data_section, text_end),
    ]
    .into_iter()
    .flat_map(|(definitions, section, base)| {
        definitions
            .iter()
            .map(move |(name, offset)| (name, section, base + offset))
    })
    .collect();
    definitions.sort_unstable_by_key(|&(name, _, _)| name);
    for (name, section, offset) in definitions {
        enc.nlist(
            &mut symbols,
            &w::Nlist {
                n_strx: strings.len().try_into()?,
                n_type: m::N_EXT | m::N_SECT.into(),
                n_sect: section,
                n_desc: m::SymbolDesc(0),
                n_value: BASE + offset as u64,
            },
        );
        strings.extend(name.as_bytes());
        strings.push(0);
    }
    let defined_count = u32::try_from(symbols.len() as u64 / enc.nlist_size())?;
    for name in text.imports.values() {
        enc.nlist(
            &mut symbols,
            &w::Nlist {
                n_strx: strings.len().try_into()?,
                n_type: m::N_EXT | m::N_UNDF.into(),
                n_sect: 0,
                n_desc: m::SymbolDesc(1 << 8), // 1-based libSystem ordinal
                n_value: 0,
            },
        );
        strings.extend(name.as_bytes());
        strings.push(0);
    }
    let bind_off = data_end + rebases.len().next_multiple_of(8);
    let functions_off = bind_off + binds.len().next_multiple_of(8);
    let symoff = functions_off + functions.len();
    let stroff = symoff + symbols.len();
    let signed_len = (stroff + strings.len()).next_multiple_of(16);
    let signed_size = u32::try_from(signed_len)?;
    let pages = signed_len.div_ceil(SIGN_PAGE);
    let directory_len = 88 + SIGN_IDENTIFIER.len() + pages * 32;
    let signature_len = 24 + directory_len;
    let mut commands = Vec::new();
    let rx = m::VM_PROT_READ | m::VM_PROT_EXECUTE;
    let segment = |cmds: &mut Vec<u8>, segment, vmaddr, vmsize, fileoff, filesize, prot, nsects| {
        enc.segment_command(
            cmds,
            &w::SegmentCommand {
                segname: name(segment),
                vmaddr,
                vmsize,
                fileoff,
                filesize,
                maxprot: prot,
                initprot: prot,
                nsects,
                flags: m::SegmentFlags(0),
            },
        );
    };
    segment(&mut commands, b"__PAGEZERO", 0, BASE, 0, 0, m::VmProt(0), 0);
    segment(
        &mut commands,
        b"__TEXT",
        BASE,
        text_end as u64,
        0,
        text_end as u64,
        rx,
        1 + u32::from(!constants.is_empty()) + u32::from(!text.unwind.is_empty()),
    );
    enc.section_header(
        &mut commands,
        &w::SectionHeader {
            sectname: name(b"__text"),
            segname: name(b"__TEXT"),
            addr: BASE + TEXT_OFFSET as u64,
            size: code.len() as u64,
            offset: TEXT_OFFSET as u32,
            align: 4,
            reloff: 0,
            nreloc: 0,
            flags: m::S_ATTR_PURE_INSTRUCTIONS | m::S_ATTR_SOME_INSTRUCTIONS,
            reserved1: 0,
            reserved2: 0,
            reserved3: 0,
        },
    );
    if !constants.is_empty() {
        enc.section_header(
            &mut commands,
            &w::SectionHeader {
                sectname: name(b"__const"),
                segname: name(b"__TEXT"),
                addr: BASE + const_start as u64,
                size: constants.len() as u64,
                offset: const_start as u32,
                align: 4,
                reloff: 0,
                nreloc: 0,
                flags: m::S_REGULAR.into(),
                reserved1: 0,
                reserved2: 0,
                reserved3: 0,
            },
        );
    }
    if !text.unwind.is_empty() {
        let offset = text.unwind_start();
        enc.section_header(
            &mut commands,
            &w::SectionHeader {
                sectname: name(b"__unwind_info"),
                segname: name(b"__TEXT"),
                addr: BASE + offset as u64,
                size: text.unwind.len() as u64,
                offset: offset as u32,
                align: 2,
                reloff: 0,
                nreloc: 0,
                flags: m::S_REGULAR.into(),
                reserved1: 0,
                reserved2: 0,
                reserved3: 0,
            },
        );
    }
    if !text.data.is_empty() {
        let len = (data_end - text_end) as u64;
        segment(
            &mut commands,
            b"__DATA",
            BASE + text_end as u64,
            len,
            text_end as u64,
            len,
            m::VM_PROT_READ | m::VM_PROT_WRITE,
            1,
        );
        enc.section_header(
            &mut commands,
            &w::SectionHeader {
                sectname: name(b"__data"),
                segname: name(b"__DATA"),
                addr: BASE + text_end as u64,
                size: text.data.len() as u64,
                offset: text_end as u32,
                align: 4,
                reloff: 0,
                nreloc: 0,
                flags: m::S_REGULAR.into(),
                reserved1: 0,
                reserved2: 0,
                reserved3: 0,
            },
        );
    }
    let linkedit_len = signed_len - data_end + signature_len;
    segment(
        &mut commands,
        b"__LINKEDIT",
        BASE + data_end as u64,
        linkedit_len.next_multiple_of(PAGE) as u64,
        data_end as u64,
        linkedit_len as u64,
        m::VM_PROT_READ,
        0,
    );
    enc.dyld_info_command(
        &mut commands,
        m::LC_DYLD_INFO_ONLY,
        &w::DyldInfoCommand {
            rebase_off: if rebases.is_empty() {
                0
            } else {
                data_end as u32
            },
            rebase_size: rebases.len() as u32,
            bind_off: if binds.is_empty() {
                0
            } else {
                bind_off.try_into()?
            },
            bind_size: binds.len().try_into()?,
            weak_bind_off: 0,
            weak_bind_size: 0,
            lazy_bind_off: 0,
            lazy_bind_size: 0,
            export_off: 0,
            export_size: 0,
        },
    );
    let count = u32::try_from(symbols.len() as u64 / enc.nlist_size())?;
    enc.symtab_command(
        &mut commands,
        &w::SymtabCommand {
            symoff: symoff.try_into()?,
            nsyms: count,
            stroff: stroff.try_into()?,
            strsize: (signed_len - stroff).try_into()?,
        },
    );
    enc.dysymtab_command(
        &mut commands,
        &w::DysymtabCommand {
            nextdefsym: defined_count,
            iundefsym: defined_count,
            nundefsym: count - defined_count,
            ..Default::default()
        },
    );
    enc.linkedit_data_command(
        &mut commands,
        m::LC_FUNCTION_STARTS,
        functions_off.try_into()?,
        functions.len().try_into()?,
    );
    let mut loader = 12u32.to_le_bytes().to_vec();
    loader.extend_from_slice(b"/usr/lib/dyld\0");
    loader.resize(loader.len().next_multiple_of(8), 0);
    enc.load_command(&mut commands, m::LC_LOAD_DYLINKER, &loader);
    enc.load_command(&mut commands, m::LC_UUID, &[0; 16]);
    enc.build_version_command(
        &mut commands,
        &w::BuildVersionCommand {
            platform: m::PLATFORM_MACOS,
            minos: m::Version(0xb0000),
            sdk: m::Version(0xb0000),
            ntools: 0,
        },
    );
    let mut main = [0; 16];
    main[..8].copy_from_slice(&((TEXT_OFFSET + entry) as u64).to_le_bytes());
    enc.load_command(&mut commands, m::LC_MAIN, &main);
    enc.dylib_command(
        &mut commands,
        &w::DylibCommand {
            cmd: m::LC_LOAD_DYLIB,
            name: b"/usr/lib/libSystem.B.dylib",
            timestamp: 0,
            current_version: m::Version(0x10000),
            compatibility_version: m::Version(0x10000),
        },
    );
    enc.linkedit_data_command(
        &mut commands,
        m::LC_CODE_SIGNATURE,
        signed_size,
        signature_len as u32,
    );
    let mut image = Vec::with_capacity(signed_len + signature_len);
    enc.mach_header(
        &mut image,
        &w::MachHeader {
            cputype: m::CPU_TYPE_ARM64,
            cpusubtype: m::CPU_SUBTYPE_ARM64_ALL.into(),
            filetype: m::MH_EXECUTE,
            ncmds: 13 + u32::from(!text.data.is_empty()),
            sizeofcmds: commands.len() as u32,
            flags: m::MH_NOUNDEFS | m::MH_DYLDLINK | m::MH_TWOLEVEL | m::MH_PIE,
        },
    );
    image.extend(commands);
    if image.len() > TEXT_OFFSET {
        return Err("Mach-O load commands exceed reserved extent".into());
    }
    image.resize(TEXT_OFFSET, 0);
    image.extend_from_slice(code);
    image.resize(const_start, 0);
    image.extend_from_slice(constants);
    image.resize(text.unwind_start(), 0);
    image.extend_from_slice(&text.unwind);
    image.resize(text_end, 0);
    image.extend_from_slice(&text.data);
    image.resize(data_end, 0);
    image.extend_from_slice(rebases);
    image.resize(bind_off, 0);
    image.extend_from_slice(binds);
    image.resize(functions_off, 0);
    image.extend_from_slice(&functions);
    image.extend_from_slice(&symbols);
    image.extend_from_slice(&strings);
    image.resize(signed_len, 0);
    // Embedded signature with one ad hoc CodeDirectory v0x20400.
    for word in [
        m::CSMAGIC_EMBEDDED_SIGNATURE,
        signature_len as u32,
        1,
        0,
        24,
        0,
        m::CSMAGIC_CODEDIRECTORY,
        directory_len as u32,
        0x20400,
        0x20002,
        96,
        88,
        0,
        pages as u32,
        signed_size,
    ] {
        image.extend(word.to_be_bytes());
    }
    image.extend([32, 2, 0, 12]);
    image.extend([0; 32]); // spare, scatter, team, spare3, codeLimit64 and execSegBase
    image.extend((text_end as u64).to_be_bytes());
    image.extend(1u64.to_be_bytes()); // CS_EXECSEG_MAIN_BINARY
    image.extend(SIGN_IDENTIFIER);
    image.resize(signed_len + signature_len, 0);
    super::macho_pages::resign(&mut image)?;
    super::macho_pages::verify(&image).map_err(|error| {
        std::io::Error::other(format!("independent Mach-O signature audit: {error}"))
    })?;
    Ok(image)
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::write::{Object as Writer, Relocation, StandardSection, Symbol, SymbolSection};

    fn module(name: &str, words: &[u32], branch: Option<&str>) -> Vec<u8> {
        reloc_module(name, words, branch, &[(0, m::ARM64_RELOC_BRANCH26, true)])
    }

    fn reloc_module(
        name: &str,
        words: &[u32],
        target: Option<&str>,
        relocs: &[(u64, m::RelocationType, bool)],
    ) -> Vec<u8> {
        let mut obj = Writer::new(
            object::BinaryFormat::MachO,
            object::Architecture::Aarch64,
            object::Endianness::Little,
        );
        let section = obj.section_id(StandardSection::Text);
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        obj.append_section_data(section, &bytes, 4);
        let symbol = |name: &str, section| Symbol {
            name: name.as_bytes().to_vec(),
            value: 0,
            size: 0,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section,
            flags: object::SymbolFlags::None,
        };
        obj.add_symbol(symbol(name, SymbolSection::Section(section)));
        if let Some(target) = target {
            let id = obj.add_symbol(symbol(target, SymbolSection::Undefined));
            for &(offset, r_type, r_pcrel) in relocs {
                obj.add_relocation(
                    section,
                    Relocation {
                        offset,
                        symbol: id,
                        addend: 0,
                        flags: object::RelocationFlags::MachO {
                            r_type,
                            r_pcrel,
                            r_length: 2,
                        },
                    },
                )
                .unwrap();
            }
        }
        obj.write().unwrap()
    }

    #[test]
    fn keeps_same_named_local_literals_in_their_defining_objects() {
        fn object_with_literal(name: &str, literal: u32) -> Vec<u8> {
            let mut object = Writer::new(
                object::BinaryFormat::MachO,
                object::Architecture::Aarch64,
                object::Endianness::Little,
            );
            let text = object.section_id(StandardSection::Text);
            let constant = object.section_id(StandardSection::ReadOnlyData);
            let code = [0x9000_0000u32, 0xb940_0000, 0xd65f_03c0];
            let code: Vec<_> = code.into_iter().flat_map(u32::to_le_bytes).collect();
            object.append_section_data(text, &code, 4);
            object.append_section_data(constant, &literal.to_le_bytes(), 4);
            let symbol = |name: &str, section, kind, scope| Symbol {
                name: name.as_bytes().to_vec(),
                value: 0,
                size: 0,
                kind,
                scope,
                weak: false,
                section: SymbolSection::Section(section),
                flags: object::SymbolFlags::None,
            };
            object.add_symbol(symbol(
                name,
                text,
                object::SymbolKind::Text,
                object::SymbolScope::Linkage,
            ));
            let id = object.add_symbol(symbol(
                "L_literal",
                constant,
                object::SymbolKind::Data,
                object::SymbolScope::Compilation,
            ));
            for (offset, r_type, r_pcrel) in [
                (0, m::ARM64_RELOC_PAGE21, true),
                (4, m::ARM64_RELOC_PAGEOFF12, false),
            ] {
                object
                    .add_relocation(
                        text,
                        Relocation {
                            offset,
                            symbol: id,
                            addend: 0,
                            flags: object::RelocationFlags::MachO {
                                r_type,
                                r_pcrel,
                                r_length: 2,
                            },
                        },
                    )
                    .unwrap();
            }
            object.write().unwrap()
        }

        let inputs = [
            object_with_literal("main", 42),
            object_with_literal("other", 57),
        ];
        let mut image = link(&inputs, "_main").unwrap();
        let mut expected = Text::default();
        for input in &inputs {
            expected.append(input, false).unwrap();
        }
        expected.audit_fixups(&image, 0).unwrap();
        let first_load = TEXT_OFFSET + 4;
        let second_load = first_load + 12;
        let word = |offset| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap());
        assert_eq!(word(second_load) - word(first_load), 1 << 10);
        let parsed = MachOFile64::<LittleEndian>::parse(&*image).unwrap();
        assert!(
            parsed
                .symbols()
                .all(|symbol| !symbol.name().unwrap().contains("L_literal"))
        );
        image[second_load + 1] ^= 4;
        assert!(expected.audit_fixups(&image, 0).is_err());
    }

    #[test]
    fn runtime_slots_bind_to_libsystem_and_audit_the_got_relocation() {
        let words = [0x90000010, 0xf9400210, 0xd61f0200];
        let relocations = [
            (0, m::ARM64_RELOC_GOT_LOAD_PAGE21, true),
            (4, m::ARM64_RELOC_GOT_LOAD_PAGEOFF12, false),
        ];
        let input = reloc_module("main", &words, Some("strlen"), &relocations);
        let mut image = link(std::slice::from_ref(&input), "_main").unwrap();
        let mut expected = Text::default();
        expected.append(&input, false).unwrap();
        expected.reserve_got().unwrap();
        assert_eq!(
            expected.imports.get(&0).map(String::as_str),
            Some("_strlen")
        );
        expected.audit_fixups(&image, 0).unwrap();
        image[TEXT_OFFSET + 5] ^= 4;
        assert!(expected.audit_fixups(&image, 0).is_err());

        let unknown = reloc_module("main", &words, Some("missing"), &relocations);
        assert!(
            link(&[unknown], "_main")
                .unwrap_err()
                .to_string()
                .contains("unsupported Mach-O runtime import _missing")
        );
    }

    #[test]
    fn direct_runtime_branch_reaches_the_bound_slot_via_a_stub() {
        let input = module("main", &[0x94000000, 0xd65f03c0], Some("strlen"));
        let mut image = link(std::slice::from_ref(&input), "_main").unwrap();
        let displacement =
            u32::from_le_bytes(image[TEXT_OFFSET..TEXT_OFFSET + 4].try_into().unwrap());
        assert_eq!(displacement, 0x94000002);
        let mut expected = Text::default();
        expected.append(&input, false).unwrap();
        expected.reserve_got().unwrap();
        expected.audit_fixups(&image, 0).unwrap();
        image[TEXT_OFFSET + 16] ^= 1;
        assert!(expected.audit_fixups(&image, 0).is_err());
        let data_call = module("main", &[0x94000000, 0xd65f03c0], Some("__stderrp"));
        assert!(link(&[data_call], "_main").is_err());
    }

    #[test]
    fn independently_audits_signed_entry_symbols_and_segment_protection() {
        let input = module("main", &[0x5280_0540, 0xd65f_03c0], None);
        let image = link(std::slice::from_ref(&input), "_main").unwrap();
        let mut expected = Text::default();
        expected.append(&input, false).unwrap();
        expected.audit_output(&image, 0, 0).unwrap();
        let file = MachOFile64::<LittleEndian>::parse(&*image).unwrap();
        let mut commands = file.macho_load_commands().unwrap();
        let mut offset = 32;
        while let Some(command) = commands.next().unwrap() {
            let field = if command.cmd() == m::LC_MAIN {
                Some(offset + 8)
            } else if command.cmd() == m::LC_SEGMENT_64 && &command.raw_data()[8..14] == b"__TEXT" {
                Some(offset + 60)
            } else {
                command
                    .symtab()
                    .unwrap()
                    .map(|table| table.symoff.get(LittleEndian) as usize + 8)
            };
            if let Some(field) = field {
                let mut edited = image.clone();
                edited[field] ^= 2;
                super::super::macho_pages::resign(&mut edited).unwrap();
                super::super::macho_pages::verify(&edited).unwrap();
                assert!(expected.audit_output(&edited, 0, 0).is_err());
            }
            offset += command.raw_data().len();
        }
    }

    #[test]
    fn signs_symbol_names_and_function_starts_at_their_final_addresses() {
        let inputs = [
            module("main", &[0x94000000, 0xd65f03c0], Some("leaf")),
            module("leaf", &[0xd65f03c0], None),
        ];
        let image = link(&inputs, "_main").unwrap();
        let parsed = MachOFile64::<LittleEndian>::parse(&*image).unwrap();
        let text = parsed.section_by_name("__text").unwrap();
        let symbols: Vec<_> = parsed
            .symbols()
            .map(|symbol| {
                (
                    symbol.name().unwrap(),
                    symbol.address(),
                    symbol.section_index(),
                )
            })
            .collect();
        assert_eq!(
            symbols,
            [
                ("_leaf", text.address() + 8, Some(text.index())),
                ("_main", text.address(), Some(text.index())),
            ]
        );
        let mut commands = parsed.macho_load_commands().unwrap();
        let starts = loop {
            let command = commands.next().unwrap().unwrap();
            if command.cmd() == m::LC_FUNCTION_STARTS {
                break command
                    .data::<m::LinkeditDataCommand<LittleEndian>>()
                    .unwrap();
            }
        };
        let offset = starts.dataoff.get(LittleEndian) as usize;
        let size = starts.datasize.get(LittleEndian) as usize;
        // 0x400 bytes from __TEXT for _main, then 8 for _leaf, then the terminator.
        assert_eq!(&image[offset..offset + size], &[0x80, 8, 8, 0, 0, 0, 0, 0]);
        let mut changed = image;
        changed[offset + 2] = 4;
        assert!(super::super::macho_pages::verify(&changed).is_err());
    }

    #[test]
    fn materializes_cross_page_function_addresses_without_relaxing_instructions() {
        let relocs = [
            (0, m::ARM64_RELOC_PAGE21, true),
            (4, m::ARM64_RELOC_PAGEOFF12, false),
        ];
        let mut words = vec![0; 1025];
        words[..2].copy_from_slice(&[0x9000000f, 0x910001ee]); // adrp x15; add x14,x15
        let caller = reloc_module("main", &words, Some("value"), &relocs);
        let target = module("value", &[0xd65f03c0], None);
        for (inputs, site, adrp, add) in [
            (
                vec![caller.clone(), target.clone()],
                0,
                0xb000000fu32,
                0x911011eeu32,
            ),
            (vec![target, caller], 4, 0x9000000f, 0x911001ee),
        ] {
            let image = link(&inputs, "_main").unwrap();
            let site = TEXT_OFFSET + site;
            assert_eq!(image[site..site + 4], adrp.to_le_bytes());
            assert_eq!(image[site + 4..site + 8], add.to_le_bytes());
        }
        words[1] |= 1 << 10;
        let bad = reloc_module("main", &words, Some("value"), &relocs);
        assert!(Text::default().append(&bad, false).is_err());
    }

    #[test]
    fn loader_rebases_every_absolute_pointer_in_the_writable_segment() {
        let caller = module("main", &[0x52800540, 0xd65f03c0], None);
        let mut obj = Writer::new(
            object::BinaryFormat::MachO,
            object::Architecture::Aarch64,
            object::Endianness::Little,
        );
        obj.section_id(StandardSection::Text);
        let section = obj.section_id(StandardSection::Data);
        obj.append_section_data(section, &[0; 2056], 8);
        let id = obj.add_symbol(Symbol {
            name: b"main".to_vec(),
            value: 0,
            size: 0,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Undefined,
            flags: object::SymbolFlags::None,
        });
        let sites: Vec<usize> = (0..1024).step_by(8).chain([2048]).collect();
        for &site in &sites {
            obj.add_relocation(
                section,
                Relocation {
                    offset: site as u64,
                    symbol: id,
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
        let inputs = [caller, obj.write().unwrap()];
        let image = link(&inputs, "_main").unwrap();
        let mut expected = Text::default();
        for input in &inputs {
            expected.append(input, false).unwrap();
        }
        let mut damaged = image.clone();
        damaged[expected.data_start()] ^= 1;
        assert!(expected.audit_fixups(&damaged, 0).is_err());
        let file = MachOFile64::<LittleEndian>::parse(image.as_slice()).unwrap();
        let data = file.section_by_name("__data").unwrap();
        let entry = file.section_by_name("__text").unwrap().address();
        let mut commands = file.macho_load_commands().unwrap();
        let mut slots = Vec::new();
        let mut segments = Vec::new();
        while let Some(command) = commands.next().unwrap() {
            if command.cmd() == m::LC_SEGMENT_64 {
                let seg: &m::SegmentCommand64<LittleEndian> = command.data().unwrap();
                segments.push((seg.segname, seg.initprot.get(LittleEndian)));
            }
            if let Some(info) = command.dyld_info().unwrap() {
                assert_eq!(info.rebase_size.get(LittleEndian), 11);
                let mut missing = image.clone();
                missing[info.rebase_off.get(LittleEndian) as usize] = 0;
                assert!(expected.audit_fixups(&missing, 0).is_err());
                let mut rows = info.rebases(LittleEndian, image.as_slice(), 8).unwrap();
                while let Some(row) = rows.next().unwrap() {
                    assert_eq!(row.kind, m::REBASE_TYPE_POINTER);
                    assert_eq!(row.segment_index, 2);
                    let at = row.segment_offset as usize;
                    let address =
                        u64::from_le_bytes(data.data().unwrap()[at..at + 8].try_into().unwrap());
                    assert_eq!(address, entry);
                    slots.push(at);
                }
            }
        }
        assert_eq!(slots, sites);
        assert_eq!(
            segments[2],
            (name(b"__DATA"), m::VM_PROT_READ | m::VM_PROT_WRITE)
        );
    }

    #[test]
    fn reads_a_literal_from_an_independently_placed_constant_contribution() {
        let mut obj = Writer::new(
            object::BinaryFormat::MachO,
            object::Architecture::Aarch64,
            object::Endianness::Little,
        );
        obj.section_id(StandardSection::Text);
        let section = obj.add_section(
            b"__TEXT".to_vec(),
            b"__const".to_vec(),
            object::SectionKind::ReadOnlyData,
        );
        obj.append_section_data(section, &[0, 0, 0, 42], 16);
        obj.add_symbol(Symbol {
            name: b"literal".to_vec(),
            value: 3,
            size: 0,
            kind: object::SymbolKind::Data,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(section),
            flags: object::SymbolFlags::None,
        });
        let data = obj.write().unwrap();
        let relocs = [
            (0, m::ARM64_RELOC_PAGE21, true),
            (4, m::ARM64_RELOC_PAGEOFF12, false),
        ];
        let caller = reloc_module(
            "main",
            &[0x90000010, 0x39400200, 0xd65f03c0],
            Some("literal"),
            &relocs,
        );
        let objects = [data, caller];
        let image = link(&objects, "_main").unwrap();
        let file = MachOFile64::<LittleEndian>::parse(image.as_slice()).unwrap();
        let literal = file.section_by_name("__const").unwrap();
        assert_eq!(literal.data().unwrap(), &[0, 0, 0, 42]);
        assert_eq!(literal.address() % 16, 0);
        let field = u32::from_le_bytes(image[TEXT_OFFSET + 4..TEXT_OFFSET + 8].try_into().unwrap());
        assert_eq!(
            (field >> 10) & 4095,
            ((literal.address() + 3) % 4096) as u32
        );
        assert!(link(&objects, "_literal").is_err());
    }

    #[test]
    fn scaled_page_offsets_use_the_load_width() {
        let target = module("literal", &[0, 0], None);
        let relocs = [(0, m::ARM64_RELOC_PAGEOFF12, false)];
        for scale in 0..=3 {
            let op = 0x39400220 | (scale << 30);
            let source = reloc_module("main", &[op, 0xd65f03c0], Some("literal"), &relocs);
            let image = link(&[source, target.clone()], "_main").unwrap();
            let word = u32::from_le_bytes(image[TEXT_OFFSET..TEXT_OFFSET + 4].try_into().unwrap());
            assert_eq!((word >> 10 & 4095) << scale, 1032);
            assert_eq!(word & !(4095 << 10), op);
        }
        let source = reloc_module("main", &[0xf9400220], Some("literal"), &relocs);
        assert!(link(&[source, target], "_main").is_err());
    }

    #[test]
    fn distant_branches_reach_their_targets_through_position_independent_islands() {
        let far = (1 << 27) + 4;
        let mut text = Text::default();
        text.code.resize(far + 4, 0);
        for (site, name, target, opcode) in
            [(0, "far", far, 0x94000000u32), (far, "near", 0, 0x14000000)]
        {
            text.definitions.insert(name.into(), target);
            text.branches
                .insert(site, AddressTarget::Global(name.into()));
            text.code[site..site + 4].copy_from_slice(&opcode.to_le_bytes());
        }
        let prefix = text.resolve_branches().unwrap();
        let word = |site| u32::from_le_bytes(text.code[site..site + 4].try_into().unwrap());
        for (site, target, opcode) in [
            (prefix, prefix + far, 0x94000000),
            (prefix + far, prefix, 0x14000000),
        ] {
            let branch = word(site);
            assert_eq!(branch & 0xfc00_0000, opcode);
            let displacement = ((branch << 6) as i32 >> 6) as i64 * 4;
            let island = (site as i64 + displacement) as usize;
            let adrp = word(island);
            let add = word(island + 4);
            assert_eq!(adrp & 0x9f00001f, 0x90000010);
            assert_eq!(add & 0xffc003ff, 0x91000210);
            assert_eq!(word(island + 8), 0xd61f0200);
            let pages = ((adrp >> 29) & 3) | (((adrp >> 5) & 0x7ffff) << 2);
            let pages = (pages << 11) as i32 >> 11;
            let page = ((TEXT_OFFSET + island) & !4095) as i64 + i64::from(pages) * 4096;
            assert_eq!(
                page + i64::from((add >> 10) & 4095),
                (TEXT_OFFSET + target) as i64
            );
        }
        assert_eq!(branch_field(0, (1 << 27) - 4), Some(0x01ff_ffff));
        assert_eq!(branch_field(1 << 27, 0), Some(0x0200_0000));
    }

    #[test]
    fn resolves_forward_and_backward_branch26_and_refuses_bad_sites() {
        let target = module("value", &[0x52800540, 0xd65f03c0], None);
        for opcode in [0x14000000, 0x94000000] {
            let caller = module("main", &[opcode], Some("value"));
            for (inputs, offset, expected) in [
                (vec![caller.clone(), target.clone()], 0, opcode | 1),
                (
                    vec![target.clone(), caller.clone()],
                    8,
                    opcode | 0x03ff_fffe,
                ),
            ] {
                let image = link(&inputs, "_main").unwrap();
                assert_eq!(
                    image[TEXT_OFFSET + offset..TEXT_OFFSET + offset + 4],
                    expected.to_le_bytes()
                );
            }
            assert!(link(&[caller], "_main").is_err());
        }
        let bad = module("main", &[0xd503201f], Some("value"));
        assert!(link(&[bad, target.clone()], "_main").is_err());
        assert!(link(&[target.clone(), target], "_value").is_err());
    }
}
