//! Reads the relocatable object of one function, and writes it out for the
//! address at which it will run.
use crate::{arch, valid_name};
use anyhow::{Context, Result, bail, ensure};
use object::{
    Object as _, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionFlags,
    SymbolIndex, elf,
};
use std::collections::HashMap;

/// What compiled code may call besides functions of the program. A worker
/// says where they are in the processes that it forks.
pub(crate) const RUNTIME: [&str; if cfg!(target_os = "linux") { 15 } else { 16 }] = [
    "jitter_abort",
    "jitter_scratch",
    "jitter_thread_start",
    "jitter_thread_join",
    "memcpy",
    "memmove",
    "memset",
    "malloc",
    "aligned_alloc",
    "free",
    // for waits
    #[cfg(target_os = "linux")]
    "syscall",
    #[cfg(target_os = "macos")]
    "__ulock_wait",
    #[cfg(target_os = "macos")]
    "__ulock_wake",
    "__udivti3",
    "__divti3",
    "__umodti3",
    "__modti3",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Import<'a> {
    /// A function of the program, called through its gate.
    Call(&'a str),
    /// Storage of the image.
    Data(&'a str),
    /// By its position in [`RUNTIME`].
    Runtime(usize),
    /// A function of the C library.
    Outside(&'a str),
}

impl<'a> Import<'a> {
    fn of(symbol: &'a str) -> Option<Self> {
        if let Some(at) = RUNTIME.iter().position(|name| *name == symbol) {
            return Some(Self::Runtime(at));
        }
        if let Some(name) = symbol.strip_prefix("jitter_outside_") {
            return valid_name(name).then_some(Self::Outside(name));
        }
        let (name, import): (_, fn(&'a str) -> Self) = match symbol.strip_prefix("jitter_call_") {
            Some(name) => (name, Self::Call),
            None => (symbol.strip_prefix("jitter_data_")?, Self::Data),
        };
        valid_name(name).then(|| import(name))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target {
    /// At this offset in the object's own memory.
    Local(u64),
    /// By position among the imports.
    Import(usize),
}

#[derive(Clone, Copy)]
pub(crate) enum Field {
    Absolute,
    Part(arch::Part),
}

struct Fix {
    at: u64,
    field: Field,
    target: Target,
    addend: i64,
    /// Where there is room for a stub, if a call may need one.
    stub: Option<u64>,
}

/// How far it is from `at` to `to`, if that fits.
pub(crate) fn distance(at: u64, to: u64) -> Result<[u8; 4]> {
    let distance = i32::try_from(to.wrapping_sub(at) as i64);
    Ok(distance.context("a call too far")?.to_le_bytes())
}

/// An object as it will lie in memory: its sections, then a table of the
/// addresses that it reads instead of writing them into the code, and stubs
/// for its calls.
pub(crate) struct Object<'a> {
    pub imports: Vec<Import<'a>>,
    /// Where the function starts.
    pub body: u64,
    pub size: u64,
    pub align: u64,
    sections: Vec<(u64, &'a [u8])>,
    fixes: Vec<Fix>,
}

impl<'a> Object<'a> {
    /// It defines `body` and nothing else that is visible from outside, and
    /// has only memory that no run of it changes.
    pub fn parse(bytes: &'a [u8], body: &str) -> Result<Self> {
        let file = object::File::parse(bytes)?;
        ensure!(
            file.format() == object::BinaryFormat::Elf
                && file.kind() == object::ObjectKind::Relocatable
                && file.architecture() == arch::ELF,
            "wrong native target"
        );
        let mut this = Self {
            imports: vec![],
            body: 0,
            size: 0,
            align: 16,
            sections: vec![],
            fixes: vec![],
        };
        let mut placed = HashMap::new();
        for section in file.sections() {
            let SectionFlags::Elf { sh_flags, .. } = section.flags() else {
                bail!("not an ELF section")
            };
            let name = section.name()?;
            let has = |flag: elf::SectionFlags| sh_flags.0 & flag.0 != 0;
            // Nothing unwinds through compiled code.
            if !has(elf::SHF_ALLOC) || section.size() == 0 || name.starts_with(".eh_frame") {
                continue;
            }
            ensure!(
                !has(elf::SHF_TLS) && (!has(elf::SHF_WRITE) || name.starts_with(".data.rel.ro")),
                "section {name} is not constant"
            );
            let data = section.data()?;
            ensure!(
                data.len() as u64 == section.size(),
                "section {name} has no contents"
            );
            let at = this.reserve(section.size(), section.align().max(1))?;
            placed.insert(section.index(), at);
            this.sections.push((at, data));
        }

        let mut targets = HashMap::<SymbolIndex, Target>::new();
        let mut found = None;
        for symbol in file.symbols() {
            if symbol.is_undefined() {
                continue;
            }
            let at = (symbol.section_index())
                .and_then(|section| placed.get(&section))
                .map(|at| at + symbol.address());
            if symbol.is_global() {
                ensure!(
                    found.is_none()
                        && symbol.name()? == body
                        && symbol.kind() == object::SymbolKind::Text,
                    "unexpected export"
                );
                found = Some(at.context("a function without code")?);
            }
            if let Some(at) = at {
                targets.insert(symbol.index(), Target::Local(at));
            }
        }
        this.body = found.with_context(|| format!("missing implementation {body}"))?;
        ensure!(this.body < this.size, "a function outside its object");

        let mut table = HashMap::new();
        let mut stubs = HashMap::new();
        for section in file.sections() {
            let Some(&start) = placed.get(&section.index()) else {
                continue;
            };
            for (offset, relocation) in section.relocations() {
                let RelocationTarget::Symbol(symbol) = relocation.target() else {
                    bail!("a relocation without a symbol")
                };
                let target = match targets.get(&symbol) {
                    Some(&target) => target,
                    None => {
                        let name = file.symbol_by_index(symbol)?.name()?;
                        let import = Import::of(name)
                            .with_context(|| format!("unexpected import {name}"))?;
                        let target = Target::Import(this.imports.len());
                        this.imports.push(import);
                        targets.insert(symbol, target);
                        target
                    }
                };
                let RelocationFlags::Elf { r_type } = relocation.flags() else {
                    bail!("not an ELF relocation")
                };
                let (field, in_table) = arch::relocation(r_type, relocation.addend())
                    .with_context(|| format!("unsupported relocation {r_type:?}"))?;
                let mut room =
                    |places: &mut HashMap<Target, u64>, size, align| match places.get(&target) {
                        Some(&at) => Ok(at),
                        None => {
                            let at = this.reserve(size, align)?;
                            places.insert(target, at);
                            anyhow::Ok(at)
                        }
                    };
                let stub = match (field, target) {
                    (Field::Part(part), Target::Import(_)) if part.branches() => {
                        ensure!(relocation.addend() == 0, "a call into a function");
                        Some(room(&mut stubs, arch::STUB as u64, 4)?)
                    }
                    _ => None,
                };
                let target = match in_table {
                    true => Target::Local(room(&mut table, 8, 8)?),
                    false => target,
                };
                let width = match field {
                    Field::Absolute => 8,
                    Field::Part(_) => 4,
                };
                ensure!(
                    offset
                        .checked_add(width)
                        .is_some_and(|end| end <= section.size()),
                    "a relocation outside its section"
                );
                this.fixes.push(Fix {
                    at: start + offset,
                    field,
                    target,
                    addend: relocation.addend(),
                    stub,
                });
            }
        }
        this.fixes.extend(table.into_iter().map(|(target, at)| Fix {
            at,
            field: Field::Absolute,
            target,
            addend: 0,
            stub: None,
        }));
        Ok(this)
    }

    fn reserve(&mut self, size: u64, align: u64) -> Result<u64> {
        ensure!(align.is_power_of_two(), "invalid section alignment");
        let at = self.size.next_multiple_of(align);
        self.align = self.align.max(align);
        self.size = at.checked_add(size).context("an object too large")?;
        Ok(at)
    }

    /// Its memory at `address`, with the addresses of its imports.
    pub fn write(&self, address: u64, imports: &[u64]) -> Result<Vec<u8>> {
        let mut out = vec![0; self.size as usize];
        for &(at, data) in &self.sections {
            out[at as usize..][..data.len()].copy_from_slice(data);
        }
        for fix in &self.fixes {
            let target = match fix.target {
                Target::Local(at) => address + at,
                Target::Import(i) => imports[i],
            };
            let value = target.wrapping_add_signed(fix.addend);
            let field = &mut out[fix.at as usize..];
            match fix.field {
                Field::Absolute => field[..8].copy_from_slice(&value.to_le_bytes()),
                Field::Part(part) => {
                    let at = address + fix.at;
                    let field = field.first_chunk_mut().context("an instruction cut off")?;
                    match fix.stub {
                        Some(stub) if !part.reaches(at, value) => {
                            part.write(field, at, address + stub)?;
                            let code = arch::stub(address + stub, value)?;
                            out[stub as usize..][..code.len()].copy_from_slice(&code);
                        }
                        _ => part.write(field, at, value)?,
                    }
                }
            }
        }
        Ok(out)
    }
}
