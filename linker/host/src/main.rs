//! Linux x86-64 static PIE linking and verified module reuse.
mod audit;
mod cache;
mod delta;
mod macho_image;
mod macho_pages;
mod macho_unwind;
mod overlay;
mod pe_image;
mod placement;
mod publish;
mod retention;
mod stubs;
use object::{Object, ObjectSection, ObjectSymbol};
use std::{
    collections::HashMap,
    env,
    error::Error,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::Instant,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const PAGE: usize = 4096;

unsafe extern "C" {
    fn proverb_link_extent_fits(cursor: u32, start: u32, end: u32, limit: u32) -> bool;
    fn proverb_link_small_class(bytes: u32) -> u32;
    fn proverb_link_check_pc32(
        sh: u32,
        sl: u32,
        ah: u32,
        al: u32,
        ph: u32,
        pl: u32,
        field: u32,
    ) -> bool;
}

fn verify(symbol: u64, addend: i64, place: u64, field: u32) -> bool {
    // The Proverb extern function accepts only scalar words and accesses no host memory.
    unsafe {
        proverb_link_check_pc32(
            (symbol >> 32) as u32,
            symbol as u32,
            (addend >> 32) as u32,
            addend as u32,
            (place >> 32) as u32,
            place as u32,
            field,
        )
    }
}

#[derive(Clone, Copy)]
struct Segment {
    offset: usize,
    address: u64,
    size: usize,
    flags: u32,
}

struct Placements {
    modules: Vec<Vec<Option<Segment>>>,
    section_count: usize,
}

impl Placements {
    fn get(&self, module: usize, index: object::SectionIndex) -> Option<&Segment> {
        self.modules.get(module)?.get(index.0)?.as_ref()
    }

    fn values(&self) -> impl Iterator<Item = &Segment> {
        self.modules.iter().flatten().flatten()
    }
}

struct Profile(Option<Instant>);

impl Profile {
    fn mark(&mut self, phase: &str) {
        if let Some(last) = &mut self.0 {
            let now = Instant::now();
            eprintln!("phase {phase} {} ns", (now - *last).as_nanos());
            *last = Instant::now();
        }
    }
}

enum Audit<'a> {
    Optional,
    Output,
    Previous(&'a [u8]),
}

struct ObjectInput<'a> {
    path: &'a Path,
    expected: Option<blake3::Hash>,
    streamed: Option<Vec<u8>>,
}

fn read_objects(
    requests: &mut [ObjectInput<'_>],
    digest_inputs: bool,
) -> std::io::Result<Vec<(Vec<u8>, Option<blake3::Hash>)>> {
    let read = |batch: &mut [ObjectInput<'_>]| -> std::io::Result<Vec<_>> {
        batch
            .iter_mut()
            .map(|input| {
                if let Some(bytes) = input.streamed.take() {
                    // The delta reader already checked the requested digest.
                    return Ok((bytes, input.expected));
                }
                let bytes = fs::read(input.path)?;
                let digest = digest_inputs.then(|| blake3::hash(&bytes));
                if input.expected.is_some() && digest != input.expected {
                    return Err(std::io::Error::other(
                        "object bytes disagree with requested digest",
                    ));
                }
                Ok((bytes, digest))
            })
            .collect()
    };
    // Parallel file reads help large object lists. Keep the small path
    // allocation-light and limit worker creation for interactive builds.
    let parallel_min = if digest_inputs { 64 } else { 128 };
    let workers = if requests.len() < parallel_min {
        1
    } else {
        std::thread::available_parallelism().map_or(1, |n| n.get().min(4))
    };
    if workers == 1 {
        return read(requests);
    }
    let chunk_size = requests.len().div_ceil(workers);
    std::thread::scope(|scope| {
        let mut batches = requests.chunks_mut(chunk_size);
        let first = batches.next().expect("nonempty object list");
        let readers: Vec<_> = batches.map(|batch| scope.spawn(|| read(batch))).collect();
        let mut objects = read(first)?;
        // Completion order cannot affect placement or which error is reported.
        for reader in readers {
            objects.extend(reader.join().expect("object reader panicked")?);
        }
        Ok(objects)
    })
}

fn put16(bytes: &mut [u8], at: usize, value: u16) {
    bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
}
fn put32(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}
fn put64(bytes: &mut [u8], at: usize, value: u64) {
    bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn header(image: &mut [u8], entry: u64, segments: &[Segment]) {
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put16(image, 16, 3); // static PIE, with image-relative relocations only
    put16(image, 18, 62);
    put32(image, 20, 1);
    put64(image, 24, entry);
    put64(image, 32, 64);
    put16(image, 52, 64);
    put16(image, 54, 56);
    put16(image, 56, (segments.len() + 1) as u16);
    for (index, seg) in segments.iter().enumerate() {
        let ph = 64 + 56 * index;
        put32(image, ph, 1);
        put32(image, ph + 4, seg.flags);
        put64(image, ph + 8, seg.offset as u64);
        put64(image, ph + 16, seg.address);
        put64(image, ph + 24, seg.address);
        put64(image, ph + 32, seg.size as u64);
        put64(image, ph + 40, seg.size as u64);
        put64(image, ph + 48, PAGE as u64);
    }
    let stack = 64 + segments.len() * 56;
    put32(image, stack, object::elf::PT_GNU_STACK.0);
    put32(image, stack + 4, 6);
    put64(image, stack + 48, 16);
}

#[derive(Default)]
struct Generation {
    layout: placement::Plan,
    stubs: Vec<String>,
    section_bytes: std::collections::BTreeMap<[u8; 32], u64>,
    module_extents: cache::ModuleIndex,
    recipe: Option<overlay::Recipe>,
}

impl Generation {
    fn load(cache: &cache::Cache, key: &blake3::Hash, entry: &str, size: usize) -> Self {
        let dir = cache.directory();
        let anchor = overlay::State::load(dir, key)
            .filter(|state| state.certified(cache, key, entry))
            .map_or(*key, |state| state.anchor);
        Self {
            layout: placement::load(dir, &anchor).unwrap_or_default(),
            stubs: stubs::previous(dir, &anchor),
            section_bytes: Default::default(),
            module_extents: cache::ModuleIndex::load(dir, key, size).unwrap_or_default(),
            recipe: None,
        }
    }

    fn save(&self, dir: &Path, key: &blake3::Hash) -> Result<()> {
        placement::save(dir, key, &self.layout)?;
        stubs::save(dir, key, &self.stubs)?;
        delta::save_sections(dir, key, &self.section_bytes)?;
        self.module_extents.save(dir, key)?;
        Ok(())
    }
}

enum LinkMetadata {
    Full(Generation),
    Overlay(overlay::State),
}

impl LinkMetadata {
    fn save(
        &self,
        dir: &Path,
        generation: &blake3::Hash,
        ids: &[blake3::Hash],
    ) -> Result<Option<blake3::Hash>> {
        match self {
            Self::Overlay(state) => Ok(Some(state.save(dir, generation)?)),
            Self::Full(plan) => {
                plan.save(dir, generation)?;
                let Some(recipe) = &plan.recipe else {
                    return Ok(None);
                };
                let state = overlay::State {
                    anchor: *generation,
                    recipe: recipe.save(dir)?,
                    inputs: ids.to_vec(),
                };
                Ok(Some(state.save(dir, generation)?))
            }
        }
    }
}

fn link(
    inputs: &[Vec<u8>],
    entry: &str,
    cache: Option<(&cache::Cache, &[blake3::Hash])>,
    audit: Audit<'_>,
    previous_image: Option<&[u8]>,
    previous: &Generation,
    profile: &mut Profile,
) -> Result<(Vec<u8>, usize, Generation)> {
    let mut placement_profile = Profile(profile.0.map(|_| Instant::now()));
    let mut reused = 0;
    let files: Vec<_> = inputs
        .iter()
        .map(|bytes| object::File::parse(bytes.as_slice()))
        .collect::<std::result::Result<_, _>>()?;
    let mut segments = vec![Segment {
        offset: 0,
        address: 0,
        size: PAGE,
        flags: 4,
    }];
    let mut image = vec![0; PAGE];
    let mut pending = Vec::new();
    let mut import_indexes = Vec::new();
    let mut module_ids = Vec::with_capacity(files.len());
    let mut section_slots = Vec::with_capacity(files.len());
    let mut seen = std::collections::BTreeSet::new();
    for (module, file) in files.iter().enumerate() {
        let mut explicit_id = None;
        let mut imports = None;
        let mut slots = 0;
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
            slots = slots.max(index.0 + 1);
            pending.push((
                protection,
                module,
                index,
                section.align().max(1) as usize,
                bytes,
                name,
            ));
        }
        let id = explicit_id.unwrap_or_else(|| {
            let mut hash = blake3::Hasher::new_derive_key("Proverb unindexed input ordinal v1");
            hash.update(&(module as u64).to_le_bytes());
            *hash.finalize().as_bytes()
        });
        if !seen.insert(id) {
            return Err("duplicate native module identity".into());
        }
        module_ids.push(id);
        section_slots.push(slots);
        import_indexes.push(imports);
    }
    placement_profile.mark("placement_inventory");
    // One load segment per protection class. Preserve module and object order
    // within each segment; group independent functions on the same pages.
    pending.sort_by_key(|&(flags, ..)| flags);
    // Duplicate ELF section names are legal. Disambiguate only within a
    // module and spelling, so inserting unrelated sections preserves identity.
    let mut occurrences = HashMap::new();
    let mut requests = Vec::with_capacity(pending.len());
    let section_key =
        cache.map(|_| blake3::Hasher::new_derive_key("Proverb ELF placement section v1"));
    for &(flags, module, _, alignment, bytes, name) in &pending {
        let key = if let Some(context) = &section_key {
            let ordinal = occurrences.entry((module, flags, name)).or_insert(0u64);
            let mut hash = context.clone();
            hash.update(&module_ids[module]);
            hash.update(&ordinal.to_le_bytes());
            hash.update(name.as_bytes());
            *ordinal += 1;
            *hash.finalize().as_bytes()
        } else {
            // A cache-free link only needs section positions in input order.
            [0; 32]
        };
        let length = bytes.len();
        let capacity = if length <= PAGE {
            // Nonempty sections enter pending; the kernel accepts at most PAGE.
            (unsafe { proverb_link_small_class(length as u32) }) as usize
        } else {
            length
                .checked_next_multiple_of(PAGE)
                .ok_or("section slot overflow")?
        };
        requests.push(((flags, key), capacity, capacity.min(PAGE).max(alignment)));
    }
    placement_profile.mark("placement_keys");
    let (plan, offsets) = if cache.is_some() {
        let plan = placement::allocate(&requests, &previous.layout)?;
        let offsets = requests.iter().map(|(key, _, _)| plan[key].start).collect();
        (plan, offsets)
    } else {
        (
            placement::Plan::new(),
            placement::allocate_fresh(&requests)?,
        )
    };
    placement_profile.mark("placement_allocate");
    let mut sections = Placements {
        modules: section_slots
            .into_iter()
            .map(|slots| vec![None; slots])
            .collect(),
        section_count: pending.len(),
    };
    let mut first = 0;
    for class in pending.chunk_by(|a, b| a.0 == b.0) {
        let flags = class[0].0;
        let base = placement::base(flags);
        let file_base = image
            .len()
            .checked_next_multiple_of(PAGE)
            .ok_or("image too large")?;
        let mut end = file_base;
        for (&(_, module, index, _, bytes, _), &relative) in class.iter().zip(&offsets[first..]) {
            let offset = file_base
                .checked_add(relative)
                .ok_or("file offset overflow")?;
            let next = offset.checked_add(bytes.len()).ok_or("section overflow")?;
            sections.modules[module][index.0] = Some(Segment {
                offset,
                address: base + relative as u64,
                size: bytes.len(),
                flags,
            });
            end = end.max(next);
        }
        image.resize(end, 0);
        first += class.len();
        segments.push(Segment {
            offset: file_base,
            address: base,
            size: end - file_base,
            flags,
        });
    }
    placement_profile.mark("placement_image");
    profile.mark("placement");
    let mut globals = HashMap::new();
    for (module, file) in files.iter().enumerate() {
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
            if sym.is_global()
                && sym.name()?.starts_with("pv_dev_")
                && sym.name()?.ends_with(".body")
            {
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
                .and_then(|i| sections.get(module, i))
                .ok_or("unsupported global definition")?;
            if sym.address() > seg.size as u64 || sym.size() > seg.size as u64 - sym.address() {
                return Err("symbol outside section".into());
            }
            let addr = seg.address + sym.address();
            if globals
                .insert(
                    sym.name()?,
                    (addr, seg.flags, sym.address() < seg.size as u64),
                )
                .is_some()
            {
                return Err("duplicate global definition".into());
            }
        }
    }
    let mut needed = std::collections::BTreeSet::new();
    let mut unindexed_imports = cache.is_some().then(|| vec![Vec::new(); files.len()]);
    for (module, file) in files.iter().enumerate() {
        if let Some(index) = &import_indexes[module] {
            for &name in index {
                if stubs::is_canonical(name) {
                    needed.insert(name);
                }
            }
            continue;
        }
        for section in file.sections() {
            for (_, rel) in section.relocations() {
                if let object::RelocationTarget::Symbol(id) = rel.target() {
                    let symbol = file.symbol_by_index(id)?;
                    let name = symbol.name()?;
                    let canonical = stubs::is_canonical(name);
                    if canonical {
                        needed.insert(name);
                    }
                    if let Some(imports) = &mut unindexed_imports
                        && (symbol.is_undefined() || canonical)
                        && sections.get(module, section.index()).is_some()
                    {
                        imports[module].push(name);
                    }
                }
            }
        }
    }
    let names = stubs::slots(&needed, &previous.stubs)?;
    let slots = stubs::install(&needed, &names, &mut globals, &mut image, &mut segments)?;
    if 64 + 56 * (segments.len() + 1) > PAGE {
        return Err("program header reservation exhausted".into());
    }
    let &(start, flags, inside) = globals.get(entry).ok_or("missing entry")?;
    if flags & 1 == 0 || !inside {
        return Err("entry outside executable code".into());
    }
    let mut bindings = Vec::new();
    if let Some(imports) = &mut unindexed_imports {
        bindings.reserve(files.len());
        for (listed, scanned) in import_indexes.iter().zip(imports) {
            let names = if let Some(names) = listed {
                names
            } else {
                scanned.sort_unstable();
                scanned.dedup();
                scanned
            };
            // The receipt hashes each module's distinct imports in lexical order.
            let mut hash = blake3::Hasher::new();
            for &name in names {
                let address = globals
                    .get(name)
                    .ok_or_else(|| format!("unresolved symbol {name}"))?
                    .0;
                hash.update(&(name.len() as u64).to_le_bytes());
                hash.update(name.as_bytes());
                hash.update(&address.to_le_bytes());
            }
            bindings.push(hash);
        }
    }
    profile.mark("symbols");
    let audit_required =
        !matches!(audit, Audit::Optional) || import_indexes.iter().any(Option::is_some);
    let mut module_extents = cache::ModuleIndex::default();
    for (module, file) in files.iter().enumerate() {
        if let Some((cache, digests)) = cache {
            let placements: Vec<_> = sections.modules[module].iter().flatten().copied().collect();
            let key = cache.key(&digests[module], &placements, &bindings[module]);
            if !matches!(audit, Audit::Previous(_))
                && let Some(base) = previous_image
                && module_extents.recover(
                    &previous.module_extents,
                    &key,
                    &placements,
                    base,
                    &mut image,
                )
            {
                reused += 1;
                continue;
            }
            module_extents.record(&key, &placements);
        }
        for section in file.sections() {
            let Some(seg) = sections.get(module, section.index()) else {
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
                let target = if symbol.is_undefined() || needed.contains(symbol.name()?) {
                    globals.get(symbol.name()?).ok_or("unresolved symbol")?.0
                } else {
                    let dst = symbol
                        .section_index()
                        .and_then(|i| sections.get(module, i))
                        .ok_or("unplaced target")?;
                    if symbol.address() > dst.size as u64 {
                        return Err("target outside section".into());
                    }
                    dst.address + symbol.address()
                };
                let at = seg.offset + offset as usize;
                let place = seg.address + offset;
                let value = i32::try_from(
                    i128::from(target) + i128::from(rel.addend()) - i128::from(place),
                )?;
                put32(&mut image, at, value as u32);
                if !audit_required {
                    let field = u32::from_le_bytes(image[at..at + 4].try_into()?);
                    if !verify(target, rel.addend(), place, field) {
                        return Err(std::io::Error::other(
                            "Proverb rejected the relocation encoding",
                        )
                        .into());
                    }
                }
            }
        }
    }
    profile.mark("relocate_and_copy");
    let previous_image_to_verify = match audit {
        Audit::Previous(candidate) => Some(candidate),
        _ => None,
    };
    header(&mut image, start, &segments);
    if audit_required || reused != 0 {
        audit::check(
            &files,
            &sections,
            &slots,
            &import_indexes,
            entry,
            previous_image_to_verify.unwrap_or(&image),
            Profile(profile.0.map(|_| Instant::now())),
        )
        .map_err(|e| std::io::Error::other(format!("independent image audit: {e}")))?;
    }
    if previous_image_to_verify.is_some_and(|old| old != image) {
        return Err(
            std::io::Error::other("image differs from reconstructed layout or bytes").into(),
        );
    }
    profile.mark("audit");
    let section_bytes = if previous_image_to_verify.is_none() {
        module_extents.section_bytes(&image)
    } else {
        Default::default()
    };
    profile.mark("section_index");
    let recipe = if cache.is_some()
        && matches!(audit, Audit::Output)
        && import_indexes.iter().any(Option::is_some)
    {
        overlay::Recipe::record(inputs, &files, &sections)
    } else {
        None
    };
    profile.mark("overlay_recipe");
    Ok((
        image,
        reused,
        Generation {
            layout: plan,
            stubs: names,
            section_bytes,
            module_extents,
            recipe,
        },
    ))
}

#[derive(Debug)]
struct Unsupported(String);

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl Error for Unsupported {}

fn run() -> Result<()> {
    let mut args = env::args_os().skip(1).peekable();
    if args.next_if(|arg| arg == "audit-macho-pages").is_some() {
        let path = args.next().ok_or("expected a Mach-O executable")?;
        if args.next().is_some() {
            return Err("expected one Mach-O executable".into());
        }
        let count = macho_pages::verify(&fs::read(path)?)?;
        println!("verified {count} signed pages");
        return Ok(());
    }
    if args.next_if(|arg| arg == "gc-generations").is_some() {
        return retention::collect(args);
    }
    let mut target = None;
    let mut compiler_main = false;
    let mut content_addressed = false;
    let mut delta_input = false;
    let mut section_delta = false;
    let mut cache_dir = None;
    let mut previous = None;
    let mut stats = false;
    let mut audit_image = false;
    let mut check_image = None;
    let mut output = None;
    let mut fallback = None;
    let mut entry = String::from("_start");
    let mut paths = Vec::new();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--cache-dir") => {
                cache_dir = Some(PathBuf::from(args.next().ok_or("missing cache directory")?))
            }
            Some("--target") => target = Some(args.next().ok_or("missing target")?),
            Some("--previous") => {
                previous = Some(PathBuf::from(
                    args.next().ok_or("missing previous executable")?,
                ))
            }
            Some("--check-image") => {
                check_image = Some(PathBuf::from(args.next().ok_or("missing image path")?))
            }
            Some("--audit") => audit_image = true,
            Some("--stats") => stats = true,
            Some("--object-delta-v1") => delta_input = true,
            Some("--section-delta-v1") => {
                delta_input = true;
                section_delta = true;
            }
            Some("--content-addressed") => content_addressed = true,
            Some("--proverb-main") => compiler_main = true,
            Some("-o") => output = Some(PathBuf::from(args.next().ok_or("missing output path")?)),
            Some("--entry") => {
                entry = args
                    .next()
                    .ok_or("missing entry name")?
                    .into_string()
                    .map_err(|_| "invalid entry name")?
            }
            Some("--fallback") => fallback = Some(args.next().ok_or("missing platform linker")?),
            Some(s) if s.starts_with('-') => return Err(format!("unknown option {s}").into()),
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    if paths.is_empty() {
        return Err("provide at least one object".into());
    }
    if compiler_main && (entry != "_start" || fallback.is_some()) {
        return Err("driver startup requires _start and delegates fallback to the driver".into());
    }
    if let Some(target) = target {
        if compiler_main
            || delta_input
            || check_image.is_some()
            || fallback.is_some()
            || audit_image
        {
            return Err(Box::new(Unsupported(
                "unsupported clean target link options".into(),
            )));
        }
        let cache = cache_dir.as_deref().and_then(cache::Cache::open);
        return clean_target(CleanTarget {
            paths: &paths,
            entry: &entry,
            output: &output.ok_or("missing output")?,
            target: target.to_str().ok_or("invalid target name")?,
            cache: cache.as_ref(),
            previous: previous.as_deref(),
            stats,
            content_addressed,
        });
    }
    let mut profile = Profile(stats.then(Instant::now));
    let startup =
        compiler_main.then_some(include_bytes!(concat!(env!("OUT_DIR"), "/start.o")).as_slice());
    let cache = cache_dir.as_deref().and_then(cache::Cache::open);
    let expected = if content_addressed {
        let mut ids = Vec::with_capacity(paths.len() + usize::from(compiler_main));
        ids.extend(startup.map(blake3::hash));
        ids.extend(object_ids(&paths)?);
        Some(ids)
    } else {
        None
    };
    let base = previous.as_ref().and_then(|path| fs::read(path).ok());
    let base_digest = base.as_deref().map(blake3::hash);
    profile.mark("predecessor");
    let mut changed = if delta_input {
        if !content_addressed || check_image.is_some() {
            return Err("object deltas require content-addressed build inputs".into());
        }
        let ids = &expected.as_ref().unwrap()[usize::from(compiler_main)..];
        let delta = delta::read(base.as_deref(), ids, section_delta);
        if stats {
            match &delta {
                Some(objects) => eprintln!("accepted object delta: {} supplied", objects.len()),
                None => eprintln!("ignored stale or invalid object delta"),
            }
        }
        delta.unwrap_or_default()
    } else {
        Default::default()
    };
    profile.mark("delta");
    let load_inputs = |changed: &mut std::collections::BTreeMap<usize, Vec<u8>>| -> Result<_> {
        let mut inputs = Vec::with_capacity(paths.len() + usize::from(compiler_main));
        let mut digests = (cache.is_some() || content_addressed).then(Vec::new);
        if let Some(bytes) = startup {
            inputs.push(bytes.to_vec());
            if let Some(ids) = &mut digests {
                ids.push(blake3::hash(bytes));
            }
        }
        let mut requests: Vec<_> = paths
            .iter()
            .enumerate()
            .map(|(index, path)| ObjectInput {
                path,
                expected: expected
                    .as_ref()
                    .map(|ids| ids[index + usize::from(compiler_main)]),
                streamed: changed.remove(&index),
            })
            .collect();
        for (bytes, digest) in read_objects(&mut requests, digests.is_some())? {
            inputs.push(bytes);
            if let Some(ids) = &mut digests {
                ids.push(digest.expect("requested object digest"));
            }
        }
        Ok((inputs, digests))
    };
    if let Some(path) = check_image {
        if output.is_some() || fallback.is_some() {
            return Err("--check-image takes no output or fallback".into());
        }
        let (inputs, digests) = load_inputs(&mut changed)?;
        profile.mark("objects");
        let candidate = fs::read(path)?;
        let plan = cache
            .as_ref()
            .map(|c| Generation::load(c, &blake3::hash(&candidate), &entry, candidate.len()))
            .unwrap_or_default();
        link(
            &inputs,
            &entry,
            cache.as_ref().zip(digests.as_deref()),
            Audit::Previous(&candidate),
            None,
            &plan,
            &mut profile,
        )?;
        return Ok(());
    }
    let out =
        output.ok_or("usage: proverb-link -o OUTPUT [--entry SYMBOL] [--fallback LD] OBJECT...")?;
    if let Ok(actual) = out.canonicalize()
        && paths
            .iter()
            .any(|p| p.canonicalize().is_ok_and(|p| p == actual))
    {
        return Err("output aliases an input".into());
    }
    let dir = out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    profile.mark("prepare_output");
    // Digest-addressed invocation defines the requested object contents. An
    // audited base can satisfy that request before opening any backing files.
    let mut loaded = None;
    if !audit_image && let Some(cache) = &cache {
        let ids = if let Some(ids) = &expected {
            ids
        } else {
            let (_, digests) = loaded.insert(load_inputs(&mut changed)?);
            profile.mark("objects");
            digests.as_ref().expect("opened cache has object digests")
        };
        let key = cache.image_key(&entry, ids);
        let current = base_digest
            .as_ref()
            .filter(|digest| cache.matches_image(&key, digest))
            .and(base.as_deref());
        let restored = if let Some(bytes) = current {
            let published = publish::write_image(tmp.as_file_mut(), previous.as_deref(), bytes)?;
            Some((published, bytes.len()))
        } else if let Some((source, digest)) =
            cache.historical_image(&cache::Cache::history_key(&key, base_digest.as_ref()))
        {
            publish::restore_image(tmp.as_file_mut(), source, digest)?
        } else {
            None
        };
        profile.mark("exact_lookup_and_restore");
        if let Some((publication, size)) = restored {
            if stats {
                eprintln!("reused audited executable");
                if content_addressed {
                    eprintln!("object inputs read: 0");
                }
                report_publication(&publication, size);
            }
            commit_output(tmp, &out)?;
            profile.mark("rename");
            return Ok(());
        }
    }
    let ordered = expected
        .as_deref()
        .or_else(|| loaded.as_ref()?.1.as_deref());
    let replay = if !audit_image
        && let Some(((cache, ids), (digest, base))) = cache
            .as_ref()
            .zip(ordered)
            .zip(base_digest.as_ref().zip(base.as_deref()))
    {
        overlay::State::load(cache.directory(), digest).and_then(|mut state| {
            if ids.len() != state.inputs.len() || !state.certified(cache, digest, &entry) {
                return None;
            }
            let (image, count) = if let Some((inputs, _)) = &loaded {
                state.apply(
                    cache.directory(),
                    base,
                    |i| inputs.get(i).map(Vec::as_slice),
                    ids,
                )?
            } else {
                // Digest-addressed builds request contents, and the certified
                // predecessor supplies the retained inputs without opening them.
                let mut edits = HashMap::new();
                for (index, id) in ids
                    .iter()
                    .enumerate()
                    .filter(|&(i, id)| id != &state.inputs[i])
                {
                    let bytes = if let Some(file) = index.checked_sub(usize::from(compiler_main)) {
                        if let Some(streamed) = changed.get(&file) {
                            streamed.clone()
                        } else {
                            fs::read(paths.get(file)?).ok()?
                        }
                    } else {
                        startup?.to_vec()
                    };
                    if blake3::hash(&bytes) != *id {
                        return None;
                    }
                    edits.insert(index, bytes);
                }
                state.apply(
                    cache.directory(),
                    base,
                    |i| edits.get(&i).map(Vec::as_slice),
                    ids,
                )?
            };
            state.inputs = ids.to_vec();
            Some((image, count, state))
        })
    } else {
        None
    };
    profile.mark("overlay");
    let total = paths.len() + usize::from(compiler_main);
    let (linked, digests) = if let Some((image, count, state)) = replay {
        if stats {
            eprintln!("patched {count} of {total} objects in audited image");
        }
        let ids = Some(state.inputs.clone());
        (
            Ok((image, total - count, LinkMetadata::Overlay(state))),
            ids,
        )
    } else {
        let (inputs, digests) = match loaded {
            Some(loaded) => loaded,
            None => {
                let loaded = load_inputs(&mut changed)?;
                profile.mark("objects");
                loaded
            }
        };
        let plan = cache
            .as_ref()
            .zip(base_digest.as_ref().zip(base.as_deref()))
            .map(|(c, (digest, bytes))| Generation::load(c, digest, &entry, bytes.len()))
            .unwrap_or_default();
        profile.mark("sidecar_load");
        let cached = cache.as_ref().zip(digests.as_deref());
        let linked = link(
            &inputs,
            &entry,
            cached,
            if audit_image || cached.is_some() {
                Audit::Output
            } else {
                Audit::Optional
            },
            base.as_deref(),
            &plan,
            &mut profile,
        )
        .map(|(image, reused, metadata)| (image, reused, LinkMetadata::Full(metadata)));
        (linked, digests)
    };
    let cached = cache.as_ref().zip(digests.as_deref());
    let receipt = cached.map(|(cache, digests)| (cache, cache.image_key(&entry, digests)));
    match linked {
        Ok((bytes, reused, plan)) => {
            let generation = receipt.map(|_| blake3::hash(&bytes));
            let overlay = cached
                .zip(generation.as_ref())
                .and_then(|((cache, ids), digest)| {
                    match plan.save(cache.directory(), digest, ids) {
                        Ok(overlay) => overlay,
                        Err(error) => {
                            eprintln!("placement cache write: {error}");
                            None
                        }
                    }
                });
            profile.mark("sidecar_write");
            let publication = publish::write_image(tmp.as_file_mut(), previous.as_deref(), &bytes)?;
            profile.mark("publication");
            if let Some(((cache, key), digest)) = receipt.zip(generation.as_ref())
                && let Err(error) = cache.remember_image(
                    &key,
                    Some(&cache::Cache::history_key(&key, base_digest.as_ref())),
                    &bytes,
                    digest,
                    tmp.as_file(),
                    overlay,
                )
            {
                eprintln!("executable receipt write: {error}");
            }
            profile.mark("history_write");
            if stats {
                eprintln!("reused {reused} of {total} objects");
                report_publication(&publication, bytes.len());
            }
        }
        Err(reason) if reason.is::<std::io::Error>() => return Err(reason),
        Err(reason) => {
            let Some(ld) = fallback else {
                return Err(Box::new(Unsupported(reason.to_string())));
            };
            eprintln!("system link: {reason}");
            if !Command::new(ld)
                .args(["-static", "-e", &entry])
                .arg("-o")
                .arg(tmp.path())
                .args(&paths)
                .status()?
                .success()
            {
                return Err("system link failed".into());
            }
        }
    }
    commit_output(tmp, &out)?;
    profile.mark("rename");
    Ok(())
}

fn report_publication(publication: &publish::Publication, size: usize) {
    eprintln!(
        "publication cloned={} written={} image={size}",
        publication.cloned, publication.written
    );
}

fn object_ids(paths: &[PathBuf]) -> Result<Vec<blake3::Hash>> {
    paths
        .iter()
        .map(|path| {
            if path.extension().is_none_or(|ext| ext != "o") {
                return Err("expected a digest-named object".into());
            }
            let id = path
                .file_stem()
                .and_then(|s| s.to_str())
                .ok_or("invalid object digest")?;
            Ok(blake3::Hash::from_hex(id)?)
        })
        .collect()
}

struct CleanTarget<'a> {
    paths: &'a [PathBuf],
    entry: &'a str,
    output: &'a Path,
    target: &'a str,
    cache: Option<&'a cache::Cache>,
    previous: Option<&'a Path>,
    stats: bool,
    content_addressed: bool,
}

fn clean_target(request: CleanTarget<'_>) -> Result<()> {
    let CleanTarget {
        paths,
        entry,
        output,
        target,
        cache,
        previous,
        stats,
        content_addressed,
    } = request;
    let link = match target {
        "aarch64-apple-darwin" => macho_image::link,
        "x86_64-pc-windows-msvc" => pe_image::link,
        _ => return Err(Box::new(Unsupported("unsupported linker target".into()))),
    };
    if let Ok(out) = output.canonicalize()
        && paths
            .iter()
            .any(|p| p.canonicalize().is_ok_and(|p| p == out))
    {
        return Err("output aliases an input".into());
    }
    let load_inputs = || {
        paths
            .iter()
            .map(fs::read)
            .collect::<std::io::Result<Vec<_>>>()
    };
    let mut loaded = None;
    let ids = if content_addressed {
        object_ids(paths)?
    } else if cache.is_some() {
        loaded
            .insert(load_inputs()?)
            .iter()
            .map(|b| blake3::hash(b))
            .collect()
    } else {
        Vec::new()
    };
    // PE and Mach-O clean placement is deterministic for an ordered input list.
    // Scope this request separately from ELF, whose layout also depends on lineage.
    let request = cache.map(|cache| {
        let mut hash = blake3::Hasher::new_derive_key("Proverb target image request v1");
        hash.update(target.as_bytes());
        hash.update(cache.image_key(entry, &ids).as_bytes());
        (cache, hash.finalize())
    });
    let mut pending = tempfile::NamedTempFile::new_in(
        output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )?;
    if let Some((cache, key)) = &request
        && let Some((source, digest)) = cache.historical_image(key)
        && let Some((publication, size)) =
            publish::restore_image(pending.as_file_mut(), source, digest)?
    {
        if stats {
            eprintln!("reused target executable");
            if content_addressed {
                eprintln!("object inputs read: 0");
            }
            report_publication(&publication, size);
        }
        return commit_output(pending, output);
    }
    let inputs = match loaded {
        Some(inputs) => inputs,
        None => load_inputs()?,
    };
    if content_addressed
        && inputs
            .iter()
            .zip(&ids)
            .any(|(bytes, id)| blake3::hash(bytes) != *id)
    {
        return Err("object bytes disagree with requested digest".into());
    }
    let image = link(&inputs, entry).map_err(|e| Unsupported(e.to_string()))?;
    let publication = publish::write_image(pending.as_file_mut(), previous, &image)?;
    if let Some((cache, key)) = request
        && let Err(error) = cache.remember_image(
            &key,
            None,
            &image,
            &blake3::hash(&image),
            pending.as_file(),
            None,
        )
    {
        eprintln!("executable receipt write: {error}");
    }
    if stats {
        eprintln!("linked target executable");
        report_publication(&publication, image.len());
    }
    commit_output(pending, output)
}

fn commit_output(tmp: tempfile::NamedTempFile, out: &Path) -> Result<()> {
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700))?;
    // Close the writable descriptor before the name becomes executable. A
    // concurrent exec between rename and close would otherwise see ETXTBSY.
    tmp.into_temp_path().persist(out)?;
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("proverb-link: {e}");
            if e.is::<Unsupported>() {
                ExitCode::from(2)
            } else {
                ExitCode::FAILURE
            }
        }
    }
}

#[cfg(test)]
mod target_cache_tests {
    use super::*;
    use object::write::{Object, StandardSection, Symbol, SymbolSection};

    #[test]
    fn pc32_auditor_agrees_with_wide_arithmetic_across_carry_boundaries() {
        let addresses = [
            0,
            1,
            0xffff,
            0x1_0000,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
            0x1_0000_0000,
            u64::MAX - 1,
            u64::MAX,
        ];
        let addends = [
            i64::MIN,
            -0x1_0000_0001,
            -0x8000_0001,
            -0x8000_0000,
            -0x1_0000,
            -1,
            0,
            1,
            0xffff,
            0x7fff_ffff,
            0x8000_0000,
            i64::MAX,
        ];
        for symbol in addresses {
            for place in addresses {
                for addend in addends {
                    let displacement = i128::from(symbol) + i128::from(addend) - i128::from(place);
                    for field in [displacement as u32, (displacement as u32) ^ 1] {
                        let expected = displacement == i128::from(field as i32);
                        assert_eq!(
                            verify(symbol, addend, place, field),
                            expected,
                            "S={symbol:#x}, A={addend}, P={place:#x}, F={field:#x}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn large_object_reads_keep_order_and_validate_requested_digests() {
        let dir = tempfile::tempdir().unwrap();
        let paths: Vec<_> = (0..=130)
            .map(|i| dir.path().join(format!("{i}.o")))
            .collect();
        let mut requests: Vec<_> = paths
            .iter()
            .enumerate()
            .map(|(i, path)| {
                let bytes = vec![i as u8; 32];
                let expected = Some(blake3::hash(&bytes));
                let streamed = if i == 13 {
                    Some(bytes)
                } else {
                    fs::write(path, bytes).unwrap();
                    None
                };
                ObjectInput {
                    path,
                    expected,
                    streamed,
                }
            })
            .collect();
        let objects = read_objects(&mut requests, true).unwrap();
        for (i, (bytes, digest)) in objects.iter().enumerate() {
            assert_eq!(bytes, &[i as u8; 32]);
            assert_eq!(*digest, Some(blake3::hash(bytes)));
        }

        requests[13].streamed = Some(vec![13; 32]);
        fs::write(&paths[120], b"mismatched object").unwrap();
        let error = read_objects(&mut requests, true).unwrap_err();
        assert_eq!(
            error.to_string(),
            "object bytes disagree with requested digest"
        );
    }

    #[test]
    fn exact_requests_work_offline_and_damaged_generations_rebuild() {
        let dir = tempfile::tempdir().unwrap();
        let cache = cache::Cache::open(&dir.path().join("cache")).unwrap();
        let output = dir.path().join("out");
        for (format, arch, target, entry, body) in [
            (
                object::BinaryFormat::MachO,
                object::Architecture::Aarch64,
                "aarch64-apple-darwin",
                "_main",
                &[0xc0, 3, 0x5f, 0xd6][..],
            ),
            (
                object::BinaryFormat::Coff,
                object::Architecture::X86_64,
                "x86_64-pc-windows-msvc",
                "main",
                &[0xc3][..],
            ),
        ] {
            let mut obj = Object::new(format, arch, object::Endianness::Little);
            let text = obj.section_id(StandardSection::Text);
            obj.append_section_data(text, body, 4);
            obj.add_symbol(Symbol {
                name: b"main".to_vec(),
                value: 0,
                size: 0,
                kind: object::SymbolKind::Text,
                scope: object::SymbolScope::Linkage,
                weak: false,
                section: SymbolSection::Section(text),
                flags: object::SymbolFlags::None,
            });
            let bytes = obj.write().unwrap();
            let input = dir.path().join(format!("{}.o", blake3::hash(&bytes)));
            fs::write(&input, &bytes).unwrap();
            let render = |name, target| {
                clean_target(CleanTarget {
                    paths: std::slice::from_ref(&input),
                    entry: name,
                    output: &output,
                    target,
                    cache: Some(&cache),
                    previous: Some(&output),
                    stats: false,
                    content_addressed: true,
                })
            };
            render(entry, target).unwrap();
            let good = fs::read(&output).unwrap();
            fs::remove_file(&input).unwrap();
            fs::write(&output, b"damaged public output").unwrap();
            render(entry, target).unwrap();
            assert_eq!(fs::read(&output).unwrap(), good);
            assert!(render("other", target).is_err());
            let other_target = if format == object::BinaryFormat::Coff {
                "aarch64-apple-darwin"
            } else {
                "x86_64-pc-windows-msvc"
            };
            assert!(render(entry, other_target).is_err());
            let generation = cache
                .directory()
                .join(format!("generation-{}", blake3::hash(&good)));
            fs::write(&generation, b"damaged private output").unwrap();
            fs::write(&input, b"wrong object content").unwrap();
            assert!(render(entry, target).is_err());
            assert_eq!(fs::read(&output).unwrap(), good);
            fs::write(&input, &bytes).unwrap();
            render(entry, target).unwrap();
            assert_eq!(fs::read(&generation).unwrap(), good);
        }
    }
}
