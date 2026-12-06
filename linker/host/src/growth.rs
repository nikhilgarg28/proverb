//! Replay an edit whose sections still fit the audited layout. This path
//! accepts ordinary ordinal-identified ELF objects with no canonical stubs.
use super::{Placements, Segment, audit, elf, placement};
use object::SectionIndex;
use std::collections::HashMap;

fn word(out: &mut Vec<u8>, value: usize) {
    out.extend_from_slice(&(value as u64).to_le_bytes());
}

fn take_word(body: &mut &[u8]) -> Option<usize> {
    let (word, rest) = body.split_at_checked(8)?;
    *body = rest;
    usize::try_from(u64::from_le_bytes(word.try_into().ok()?)).ok()
}

fn section_shape(sections: &[elf::Loadable<'_>]) -> Option<blake3::Hash> {
    let mut hash = blake3::Hasher::new_derive_key("Proverb ELF retained layout shape v1");
    for section in sections {
        let (size, align) = placement::request(section.bytes.len(), section.alignment).ok()?;
        for value in [
            section.index.0,
            section.flags as usize,
            size,
            align,
            section.name.len(),
        ] {
            hash.update(&(value as u64).to_le_bytes());
        }
        hash.update(section.name.as_bytes());
    }
    Some(hash.finalize())
}

fn exports(definitions: &HashMap<&str, elf::Definition>) -> blake3::Hash {
    let mut symbols: Vec<_> = definitions.iter().collect();
    symbols.sort_unstable_by_key(|&(&name, _)| name);
    let mut hash = blake3::Hasher::new_derive_key("Proverb ELF retained exports v1");
    for (&name, &(address, flags, inside)) in symbols {
        hash.update(&(name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
        hash.update(&address.to_le_bytes());
        hash.update(&flags.to_le_bytes());
        hash.update(&[u8::from(inside)]);
    }
    hash.finalize()
}

fn ordinary_sections<'a>(file: &object::File<'a>) -> Option<Vec<elf::Loadable<'a>>> {
    let mut sections = Vec::new();
    if elf::inspect(file, |section| sections.push(section)).ok()? != (None, None) {
        return None;
    }
    Some(sections)
}

pub fn record(
    objects: &[object::File<'_>],
    placements: &Placements,
    segments: &[Segment],
    globals: &HashMap<&str, elf::Definition>,
    imports: &[Vec<&str>],
) -> Option<Vec<u8>> {
    let mut recipe = Vec::new();
    for (module, file) in objects.iter().enumerate() {
        let sections = ordinary_sections(file)?;
        let mut definitions = HashMap::new();
        elf::define(
            file,
            |i| placements.get(module, i).copied(),
            &mut definitions,
        )
        .ok()?;
        let start = recipe.len();
        word(&mut recipe, 0);
        recipe.extend_from_slice(section_shape(&sections)?.as_bytes());
        recipe.extend_from_slice(exports(&definitions).as_bytes());
        word(&mut recipe, sections.len());
        for section in sections {
            let placed = placements.get(module, section.index)?;
            let end = placed.offset.checked_add(placed.size)?;
            let mapping = segments.iter().find(|segment| {
                segment.flags == placed.flags
                    && segment.offset <= placed.offset
                    && end <= segment.offset + segment.size
            })?;
            let mapping_end = mapping.offset + mapping.size;
            let (capacity, _) = placement::request(placed.size, section.alignment).ok()?;
            let room = capacity.min(mapping_end - placed.offset);
            for value in [
                placed.offset,
                usize::try_from(placed.address).ok()?,
                room,
                if end == mapping_end { placed.size } else { 0 },
            ] {
                word(&mut recipe, value);
            }
        }
        for &name in &imports[module] {
            word(&mut recipe, usize::try_from(globals.get(name)?.0).ok()?);
            word(&mut recipe, name.len());
            recipe.extend_from_slice(name.as_bytes());
        }
        let len = recipe.len() - start - 8;
        recipe[start..start + 8].copy_from_slice(&(len as u64).to_le_bytes());
    }
    Some(recipe)
}

struct Edited<'a> {
    file: object::File<'a>,
    sections: Vec<Option<Segment>>,
    clear: Vec<std::ops::Range<usize>>,
    imports: HashMap<&'a str, u64>,
}

fn edit<'a>(base: &[u8], bytes: &'a [u8], row: &'a [u8]) -> Option<Edited<'a>> {
    let file = object::File::parse(bytes).ok()?;
    let sections = ordinary_sections(&file)?;
    let (shape, row) = row.split_at_checked(32)?;
    let (expected_exports, mut row) = row.split_at_checked(32)?;
    if shape != section_shape(&sections)?.as_bytes() || take_word(&mut row)? != sections.len() {
        return None;
    }
    let mut placed = vec![None; sections.last().map_or(0, |section| section.index.0 + 1)];
    let mut clear = Vec::with_capacity(sections.len());
    for section in sections {
        let offset = take_word(&mut row)?;
        let address = take_word(&mut row)? as u64;
        let room = take_word(&mut row)?;
        let fixed = take_word(&mut row)?;
        let size = section.bytes.len();
        if size > room || (fixed != 0 && size != fixed) {
            return None;
        }
        let range = offset..offset.checked_add(room)?;
        base.get(range.clone())?;
        clear.push(range);
        *placed.get_mut(section.index.0)? = Some(Segment {
            offset,
            address,
            size,
            flags: section.flags,
        });
    }
    let mut definitions = HashMap::new();
    elf::define(
        &file,
        |i| placed.get(i.0).copied().flatten(),
        &mut definitions,
    )
    .ok()?;
    if expected_exports != exports(&definitions).as_bytes() {
        return None;
    }
    let mut imports = HashMap::new();
    while !row.is_empty() {
        let addr = take_word(&mut row)? as u64;
        let length = take_word(&mut row)?;
        let (name, rest) = row.split_at_checked(length)?;
        row = rest;
        let name = std::str::from_utf8(name).ok()?;
        if imports.insert(name, addr).is_some() || definitions.contains_key(name) {
            return None;
        }
    }
    // Audit uses the current module's independently resolved definitions plus
    // the checked predecessor's bindings for untouched providers.
    for (name, (addr, _, _)) in definitions {
        imports.insert(name, addr);
    }
    Some(Edited {
        file,
        sections: placed,
        clear,
        imports,
    })
}

pub fn apply<'a: 'r, 'r>(
    mut recipe: &'r [u8],
    base: &mut [u8],
    input: impl Fn(usize) -> Option<&'a [u8]>,
    old: &[blake3::Hash],
    new: &[blake3::Hash],
) -> Option<usize> {
    let mut edits = Vec::new();
    for (i, (old, new)) in old.iter().zip(new).enumerate() {
        let length = take_word(&mut recipe)?;
        let (row, rest) = recipe.split_at_checked(length)?;
        recipe = rest;
        if old != new {
            edits.push(edit(base, input(i)?, row)?);
        }
    }
    if edits.is_empty() || !recipe.is_empty() {
        return None;
    }
    // Only changed windows need an undo copy if their independent audit fails.
    let undo: Vec<_> = edits
        .iter()
        .flat_map(|edit| &edit.clear)
        .map(|range| (range.clone(), base[range.clone()].to_vec()))
        .collect();
    let checked = (|| {
        for edit in &edits {
            for range in &edit.clear {
                base[range.clone()].fill(0);
            }
            let placed = |i: SectionIndex| edit.sections.get(i.0).copied().flatten();
            let resolve = |name: &str| edit.imports.get(name).copied();
            elf::relocate(&edit.file, placed, |_| false, resolve, base, false).ok()?;
            audit::check_module(
                &edit.file,
                &object::File::parse(&*base).ok()?,
                placed,
                resolve,
                &HashMap::new(),
                None,
            )
            .ok()?;
        }
        Some(edits.len())
    })();
    if checked.is_none() {
        for (range, original) in undo {
            base[range].copy_from_slice(&original);
        }
    }
    checked
}
