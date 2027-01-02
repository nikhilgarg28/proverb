//! The memory that compiled code runs from. The compiler links every body
//! into it once. A worker and all processes that it forks have it mapped at
//! the same address, where they cannot write to it.
//!
//! ```text
//! SLOTS   per image: where each function is, or the entry that asks for it
//! TEXT    a gate for each function, which jumps to where its slot says;
//!         then runtime gates, bodies, constants and tables
//! ZEROED  writable storage that starts out zero in each process
//! ```
//!
//! Code calls a function through its gate, so a body stands while the ones
//! that it calls change, and the next image can use it as it is.
use crate::link::{Import, Object, RUNTIME};
use crate::memory::{self, Code};
use crate::{Initializer, Key, arch, valid_name};
use anyhow::{Context, Result, ensure};
use rustix::mm::{MapFlags, MprotectFlags, ProtFlags, mmap_anonymous, mprotect, munmap};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    os::{
        fd::{AsFd, OwnedFd},
        unix::ffi::OsStrExt,
    },
    path::Path,
    ptr::NonNull,
    slice,
    sync::{
        Arc, Mutex, MutexGuard, OnceLock,
        atomic::{AtomicU32, AtomicU64, Ordering},
    },
};

/// How many functions one space numbers.
pub(crate) const FUNCTIONS: u64 = 1 << 21;
const GATE: u64 = 16;

// Everything is less than 2 GiB from everything else, which is as far as
// code can refer to anything.
pub(crate) const SLOTS: u64 = arch::BASE;
pub(crate) const SLOTS_SIZE: u64 = FUNCTIONS * 8;
const TEXT: u64 = SLOTS + SLOTS_SIZE;
const TEXT_SIZE: u64 = 1 << 30;
const ZEROED: u64 = TEXT + TEXT_SIZE;
const ZEROED_SIZE: u64 = 1 << 29;

const RUNTIME_GATES: u64 = FUNCTIONS * GATE;
/// The gates of the runtime and, after them, to functions of the C library
/// have pages to themselves, so that a process can have its own.
const FIRST_BODY: u64 = RUNTIME_GATES + (64 << 10);
/// How many functions of the C library one space numbers.
const OUTSIDE: usize = ((FIRST_BODY - RUNTIME_GATES) / GATE) as usize - RUNTIME.len();
const _: () = assert!(RUNTIME_GATES.is_multiple_of(arch::PAGE));
const _: () = assert!(FIRST_BODY.is_multiple_of(arch::PAGE));
const _: () = assert!(TEXT.is_multiple_of(arch::ALIAS as u64));

/// See [`ImageSlots`].
pub(crate) const IMAGE_SLOTS_SIZE: usize = SLOTS_SIZE as usize + 8 + 4 * LISTED;
/// A function is on the list of an image at most twice.
const LISTED: usize = 2 * FUNCTIONS as usize;

fn runtime_gate(position: usize) -> u64 {
    TEXT + RUNTIME_GATES + position as u64 * GATE
}
/// Bodies of earlier revisions stay. A space filled this far is not used
/// for another image.
const WORN: u64 = TEXT_SIZE / 4 * 3;

pub(crate) fn slot(function: u32) -> u64 {
    SLOTS + u64::from(function) * 8
}

pub(crate) fn gate(function: u32) -> u64 {
    TEXT + u64::from(function) * GATE
}

/// Memory that this process writes to and others have too, by what `H` says of
/// it.
struct Shared<H> {
    handle: H,
    start: NonNull<u8>,
    size: usize,
}

// SAFETY: Nothing refers to the mapping but through these methods, which
// write only to parts that their caller alone has, or atomically.
unsafe impl<H: Send> Send for Shared<H> {}
unsafe impl<H: Sync> Sync for Shared<H> {}

impl<H> Shared<H> {
    /// # Safety
    /// Nothing else writes to this part, and nothing reads it yet.
    unsafe fn write(&self, at: u64, bytes: &[u8]) {
        let at = at as usize;
        assert!(at <= self.size && bytes.len() <= self.size - at);
        // SAFETY: Inside the mapping, which overlaps no Rust value.
        unsafe {
            let to = self.start.add(at).as_ptr();
            to.copy_from_nonoverlapping(bytes.as_ptr(), bytes.len());
        }
    }

    /// The same for code, which can run as soon as something has its address.
    ///
    /// # Safety
    /// As for `write`.
    unsafe fn write_code(&self, at: u64, bytes: &[u8]) {
        // SAFETY: As the caller says, and `write` checks that it is inside.
        unsafe {
            self.write(at, bytes);
            arch::written(self.start.add(at as usize).as_ptr(), bytes.len());
        }
    }
}

impl<H> Drop for Shared<H> {
    fn drop(&mut self) {
        // SAFETY: No reference outlives this value.
        let _ = unsafe { munmap(self.start.as_ptr().cast(), self.size) };
    }
}

/// A copy of the slots of all functions by their numbers, for [`map_slots`].
/// It stays as it is, and its other slots lead nowhere.
pub(crate) fn write_slots(slots: &[[u8; 8]]) -> Result<OwnedFd> {
    memory::data_of(slots.as_flattened())
}

/// What is in the memory for the slots of an image, see [`Slots`].
#[derive(Clone, Copy)]
pub(crate) struct ImageSlots<'a> {
    pub slots: &'a [AtomicU64],
    /// How many functions are on the list.
    pub listed: &'a AtomicU64,
    pub list: &'a [AtomicU32],
}

impl ImageSlots<'_> {
    /// # Safety
    /// [`IMAGE_SLOTS_SIZE`] bytes are mapped there, at the start of a page, for
    /// as long as the result is used, and only ever used as these atomics.
    pub unsafe fn at(start: NonNull<u8>) -> Self {
        // SAFETY: As the caller says. Each part is aligned.
        unsafe {
            let listed = start.add(SLOTS_SIZE as usize);
            Self {
                slots: slice::from_raw_parts(start.cast().as_ptr(), FUNCTIONS as usize),
                listed: listed.cast().as_ref(),
                list: slice::from_raw_parts(listed.add(8).cast().as_ptr(), LISTED),
            }
        }
    }
}

/// Where the functions of one image are.
///
/// Runs that have slots of their own follow a list of the functions whose slot
/// changed: when it first led somewhere, and when it first led to a body. A
/// function is on it before others can see the first, and after the second.
pub(crate) struct Slots {
    memory: Shared<OwnedFd>,
    /// How long the list is, for the one thread that changes slots.
    listed: Mutex<usize>,
}

impl Slots {
    pub fn new() -> Result<Self> {
        let size = IMAGE_SLOTS_SIZE;
        let (handle, start) = memory::data(size)?;
        Ok(Self {
            memory: Shared {
                handle,
                start,
                size,
            },
            listed: Mutex::default(),
        })
    }

    pub fn fd(&self) -> &OwnedFd {
        &self.memory.handle
    }

    fn slot(&self, function: u32) -> &AtomicU64 {
        assert!(u64::from(function) < FUNCTIONS);
        &self.image().slots[function as usize]
    }

    fn image(&self) -> ImageSlots<'_> {
        // SAFETY: The mapping is that large, and the processes that run the
        // code use it in the same way.
        unsafe { ImageSlots::at(self.memory.start) }
    }

    /// No other thread changes a slot until this is dropped.
    fn listed(&self) -> MutexGuard<'_, usize> {
        self.listed.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn list(&self, length: &mut usize, function: u32) {
        if arch::OWN_SLOTS {
            let image = self.image();
            image.list[*length].store(function, Ordering::Relaxed);
            *length += 1;
            image.listed.store(*length as u64, Ordering::Release);
        }
    }

    /// Calls of the function lead here until it has an address.
    pub fn expect(&self, function: u32, entry: u64) {
        let mut length = self.listed();
        let slot = self.slot(function);
        if slot.load(Ordering::Relaxed) == 0 {
            self.list(&mut length, function);
            slot.store(entry, Ordering::Release);
        }
    }

    /// From now on every process calls this body, also one that runs
    /// already, unless it has slots of its own. All of the body has to be
    /// written. Returns whether calls of the function led nowhere until now, or
    /// to this entry.
    pub fn publish(&self, function: u32, body: u64, entry: u64) -> bool {
        let mut length = self.listed();
        let before = self.slot(function).swap(body, Ordering::AcqRel);
        let first = before == 0 || before == entry;
        if first {
            self.list(&mut length, function);
        }
        first
    }

    pub fn get(&self, function: u32) -> u64 {
        self.slot(function).load(Ordering::Acquire)
    }
}

/// What a worker tells about itself.
#[derive(Clone, Copy)]
pub(crate) struct Addresses {
    /// The entry that asks for the function in r11.
    pub missing: u64,
    pub runtime: [u64; RUNTIME.len()],
}

/// Storage in its place.
#[derive(Clone)]
pub(crate) struct Placed {
    pub address: u64,
    /// The functions that it, or storage that it leads to, has the gates of.
    pub functions: Arc<[u32]>,
    /// The names of that storage, and its own.
    pub reaches: Arc<[Arc<str>]>,
}

/// A linked body. It can serve any image in which its function has the same
/// object and its data is at the same addresses.
pub(crate) struct Body {
    pub address: u64,
    /// The functions that it calls or takes the address of, also from
    /// storage that it can reach.
    pub calls: Box<[u32]>,
    pub data: Box<[(Box<str>, u64)]>,
    /// Whether it calls the C library.
    pub outside: bool,
    key: Key,
}

/// How much of `TEXT` storage takes. Storage of no bytes has an address too,
/// and nothing else is there.
fn room(bytes: &[u8]) -> u64 {
    bytes.len().max(1) as u64
}

/// Storage as an image placed it.
struct Table {
    address: u64,
    contents: Contents,
    /// Where what it points to was.
    data: Box<[u64]>,
}

/// What is in some storage, but for the addresses of other storage.
#[derive(PartialEq, Eq)]
struct Contents {
    hash: Key,
    align: usize,
    functions: Box<[(u32, u32)]>,
    data: Box<[u32]>,
}

impl Table {
    /// The bytes at the address that it got.
    fn write(&self, bytes: &[u8]) -> Result<Vec<u8>> {
        let mut bytes = bytes.to_vec();
        let functions = self.contents.functions.iter();
        let functions = functions.map(|&(at, function)| (at, gate(function)));
        let data = self
            .contents
            .data
            .iter()
            .copied()
            .zip(self.data.iter().copied());
        for (at, address) in functions.chain(data) {
            let field = bytes
                .get_mut(at as usize..)
                .and_then(|b| b.first_chunk_mut());
            *field.context("invalid image relocation")? = address.to_le_bytes();
        }
        Ok(bytes)
    }
}

#[derive(Default)]
struct State {
    numbers: HashMap<Arc<str>, u32>,
    names: Vec<Arc<str>>,
    bodies: HashMap<u32, Vec<Arc<Body>>>,
    tables: HashMap<Box<str>, Vec<Table>>,
    zeroed: HashMap<(Box<str>, usize, usize), u64>,
    /// Functions of the C library, in the order of their gates.
    outside: Vec<Arc<str>>,
    /// How much of `ZEROED` is taken.
    used: u64,
    /// Where each body and table starts in `TEXT`, and its size, for
    /// [`Space::lend`].
    parts: BTreeMap<u64, u64>,
}

impl State {
    fn add_part(&mut self, start: u64, size: u64) {
        if memory::COPIES {
            self.parts.insert(start, size);
        }
    }
}

pub(crate) struct Space {
    text: Shared<Code>,
    /// How much of `TEXT` is taken.
    used: AtomicU64,
    state: Mutex<State>,
    addresses: OnceLock<Addresses>,
}

impl Space {
    pub fn new() -> Result<Self> {
        let (handle, start) = Code::new(TEXT_SIZE)?;
        Ok(Self {
            text: Shared {
                handle,
                start,
                size: TEXT_SIZE as usize,
            },
            used: FIRST_BODY.into(),
            state: Mutex::default(),
            addresses: OnceLock::new(),
        })
    }

    pub fn code(&self) -> &Code {
        &self.text.handle
    }

    /// The code for a process that this one did not start, whose program can get
    /// to the functions and storage at these addresses.
    pub fn lend(&self, reached: impl Iterator<Item = u64>) -> Result<OwnedFd> {
        let mut parts = vec![];
        if memory::COPIES {
            let state = self.state();
            let mut needed = BTreeMap::from([(TEXT, state.names.len() as u64 * GATE)]);
            for address in reached.filter(|at| *at < ZEROED) {
                let part = state.parts.range(..=address).next_back();
                let part = part.filter(|(start, size)| address - *start < **size);
                let (start, size) = part.context("a program with unknown code")?;
                needed.insert(*start, *size);
            }
            for (start, size) in needed {
                let at = start - TEXT;
                // SAFETY: Inside the mapping. Gates, bodies and tables stay as
                // they are once `state` has them.
                let bytes = unsafe {
                    let start = self.text.start.add(at as usize).as_ptr();
                    slice::from_raw_parts(start.cast_const(), size as usize)
                };
                parts.push((at, bytes));
            }
        }
        self.text.handle.lend(&parts)
    }

    /// The worker that maps this space has started.
    pub fn started(&self, addresses: Addresses) -> Result<()> {
        let gates = addresses.runtime.map(arch::far_gate);
        // SAFETY: Reserved for this, and no body is linked before.
        unsafe { self.text.write_code(RUNTIME_GATES, gates.as_flattened()) };
        ensure!(
            self.addresses.set(addresses).is_ok(),
            "a worker started twice"
        );
        Ok(())
    }

    pub fn missing(&self) -> u64 {
        self.addresses.get().expect("a started worker").missing
    }

    pub fn worn(&self) -> bool {
        self.used.load(Ordering::Relaxed) > WORN
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The same for each image of this space.
    pub fn number(&self, name: &str) -> Result<u32> {
        self.number_in(&mut self.state(), name)
    }

    fn number_in(&self, state: &mut State, name: &str) -> Result<u32> {
        if let Some(&number) = state.numbers.get(name) {
            return Ok(number);
        }
        ensure!(valid_name(name), "invalid symbol {name:?}");
        let number = state.names.len() as u32;
        ensure!(u64::from(number) < FUNCTIONS, "too many functions");
        // SAFETY: This function's gate, which nothing knows of yet.
        unsafe { (self.text).write_code(gate(number) - TEXT, &arch::gate(gate(number), number)) };
        let name: Arc<str> = name.into();
        state.names.push(name.clone());
        state.numbers.insert(name, number);
        Ok(number)
    }

    /// The gate to a function of the C library, which only a process that
    /// entered by [`map_runtime`] has.
    fn outside(&self, name: &str) -> Result<u64> {
        let mut state = self.state();
        let known = state.outside.iter().position(|known| **known == *name);
        let position = match known {
            Some(position) => position,
            None => {
                ensure!(state.outside.len() < OUTSIDE, "too many C functions");
                state.outside.push(name.into());
                state.outside.len() - 1
            }
        };
        Ok(runtime_gate(RUNTIME.len() + position))
    }

    /// The functions of the C library that its code may call, for
    /// [`map_runtime`].
    pub fn outsiders(&self) -> Vec<Arc<str>> {
        self.state().outside.clone()
    }

    pub fn name(&self, function: u32) -> Option<Arc<str>> {
        self.state().names.get(function as usize).cloned()
    }

    /// An address for bytes that no process changes.
    fn reserve(&self, size: u64, align: u64) -> Result<u64> {
        let start = |used: u64| (TEXT + used).checked_next_multiple_of(align);
        let end = |used: u64| {
            let end = start(used)?.checked_add(size)?;
            (end <= TEXT + TEXT_SIZE).then(|| end - TEXT)
        };
        (self.used)
            .try_update(Ordering::Relaxed, Ordering::Relaxed, end)
            .ok()
            .and_then(start)
            .context("the memory for compiled code is full")
    }

    /// The body linked from the object with this key, if its data is where it
    /// says.
    pub fn find(
        &self,
        number: u32,
        key: Key,
        mut data: impl FnMut(&str) -> Option<Placed>,
    ) -> Option<Arc<Body>> {
        let bodies: Vec<_> = {
            let state = self.state();
            let all = state.bodies.get(&number)?;
            let same = all.iter().filter(|body| body.key == key);
            same.cloned().collect()
        };
        let mut stands =
            |(name, address): &(Box<str>, u64)| data(name).is_some_and(|d| d.address == *address);
        (bodies.into_iter().rev()).find(|body| body.data.iter().all(&mut stands))
    }

    /// Link the object compiled for a function. `data` says where what it
    /// reads is. Returns whether nothing else did so meanwhile.
    pub fn link(
        &self,
        number: u32,
        key: Key,
        object: &Object<'_>,
        data: impl Fn(&str) -> Result<Placed>,
    ) -> Result<(Arc<Body>, bool)> {
        if let Some(body) = self.find(number, key, |name| data(name).ok()) {
            return Ok((body, false));
        }
        let mut calls = vec![];
        let mut reads = vec![];
        let mut addresses = Vec::with_capacity(object.imports.len());
        for import in &object.imports {
            addresses.push(match *import {
                Import::Call(name) => {
                    let callee = self.number(name)?;
                    calls.push(callee);
                    gate(callee)
                }
                Import::Data(name) => {
                    let placed = data(name)?;
                    calls.extend_from_slice(&placed.functions);
                    reads.push((name.into(), placed.address));
                    placed.address
                }
                Import::Runtime(i) => runtime_gate(i),
                Import::Outside(name) => self.outside(name)?,
            });
        }
        let start = self.reserve(object.size, object.align)?;
        let bytes = object.write(start, &addresses)?;
        ensure!(
            bytes.len() as u64 <= object.size,
            "more bytes than announced"
        );
        // SAFETY: This part was reserved for this call alone.
        unsafe { self.text.write_code(start - TEXT, &bytes) };
        let body = Arc::new(Body {
            address: start + object.body,
            calls: calls.into(),
            data: reads.into(),
            outside: (object.imports.iter()).any(|i| matches!(i, Import::Outside(_))),
            key,
        });
        let mut state = self.state();
        state.add_part(start, object.size);
        let bodies = state.bodies.entry(number).or_default();
        let same = |b: &&Arc<Body>| b.key == body.key && b.data == body.data;
        if let Some(first) = bodies.iter().find(same) {
            return Ok((first.clone(), false));
        }
        bodies.push(body.clone());
        Ok((body, true))
    }

    /// Place initialized storage, with the gates of its functions at their
    /// offsets, or find it as an earlier image placed it. `known` has all
    /// that it leads to and that is not among `new`.
    pub fn tables(
        &self,
        new: &[(Arc<str>, Arc<Initializer>)],
        known: impl Fn(&str) -> Option<Placed>,
    ) -> Result<Vec<Placed>> {
        /// Storage that some of the new one points to.
        enum Target {
            New(usize),
            Known(Placed),
        }
        let positions: HashMap<&str, usize> =
            (new.iter().enumerate().map(|(i, (name, _))| (&**name, i))).collect();
        let mut state = self.state();
        let mut contents = Vec::with_capacity(new.len());
        let mut targets = Vec::with_capacity(new.len());
        for (_, init) in new {
            let functions = init.functions.iter();
            let functions =
                functions.map(|(at, name)| Ok((*at, self.number_in(&mut state, name)?)));
            contents.push(Contents {
                hash: blake3::hash(init.bytes()?).into(),
                align: init.align,
                functions: functions.collect::<Result<_>>()?,
                data: init.data.iter().map(|(at, _)| *at).collect(),
            });
            let target = |(_, name): &(u32, String)| match positions.get(name.as_str()) {
                Some(&i) => Ok(Target::New(i)),
                None => known(name)
                    .map(Target::Known)
                    .with_context(|| format!("undeclared image data {name}")),
            };
            targets.push(init.data.iter().map(target).collect::<Result<Vec<_>>>()?);
        }

        // It stands where an earlier image had the same if all that it points
        // to does too. Assume so for the latest of each, and go back to
        // older ones until no assumption is wrong. They can lead in a circle.
        let mut kept: Vec<Vec<&Table>> = (new.iter().zip(&contents))
            .map(|((name, _), contents)| {
                let tables = state.tables.get(&**name).into_iter().flatten();
                tables.filter(|t| t.contents == *contents).collect()
            })
            .collect();
        let mut stable = false;
        while !stable {
            stable = true;
            for i in 0..new.len() {
                while let Some(table) = kept[i].last()
                    && !table.data.iter().zip(&targets[i]).all(|(&at, t)| match t {
                        Target::New(j) => kept[*j].last().is_some_and(|t| t.address == at),
                        Target::Known(placed) => placed.address == at,
                    })
                {
                    kept[i].pop();
                    stable = false;
                }
            }
        }
        let kept: Vec<_> = (kept.iter())
            .map(|tables| tables.last().map(|t| t.address))
            .collect();
        let addresses = (new.iter().zip(&kept))
            .map(|((_, init), kept)| match kept {
                Some(address) => Ok(*address),
                None => self.reserve(room(init.bytes()?), init.align as u64),
            })
            .collect::<Result<Vec<_>>>()?;
        for (i, contents) in contents.into_iter().enumerate() {
            if kept[i].is_some() {
                continue;
            }
            let (name, init) = &new[i];
            let address = |t: &Target| match t {
                Target::New(j) => addresses[*j],
                Target::Known(placed) => placed.address,
            };
            let table = Table {
                address: addresses[i],
                contents,
                data: targets[i].iter().map(address).collect(),
            };
            let bytes = table.write(init.bytes()?)?;
            // SAFETY: This part was reserved for this call alone.
            unsafe { self.text.write(table.address - TEXT, &bytes) };
            state.add_part(table.address, room(&bytes));
            state
                .tables
                .entry((&**name).into())
                .or_default()
                .push(table);
        }

        let mut placed = Vec::with_capacity(new.len());
        for (i, &address) in addresses.iter().enumerate() {
            let mut seen = vec![false; new.len()];
            let mut functions = BTreeSet::new();
            let mut reaches = BTreeSet::new();
            let mut open = vec![i];
            while let Some(i) = open.pop() {
                if std::mem::replace(&mut seen[i], true) {
                    continue;
                }
                reaches.insert(new[i].0.clone());
                for (_, name) in &new[i].1.functions {
                    functions.insert(state.numbers[name.as_str()]);
                }
                for target in &targets[i] {
                    match target {
                        Target::New(j) => open.push(*j),
                        Target::Known(placed) => {
                            functions.extend(placed.functions.iter().copied());
                            reaches.extend(placed.reaches.iter().cloned());
                        }
                    }
                }
            }
            placed.push(Placed {
                address,
                functions: functions.into_iter().collect(),
                reaches: reaches.into_iter().collect(),
            });
        }
        Ok(placed)
    }

    /// Storage that is zero when a run starts, at the same address in every
    /// image that has it in this size.
    pub fn zeroed(&self, name: &str, size: usize, align: usize) -> Result<u64> {
        let mut state = self.state();
        let key = (name.into(), size, align);
        if let Some(&address) = state.zeroed.get(&key) {
            return Ok(address);
        }
        let address = (ZEROED + state.used)
            .checked_next_multiple_of(align as u64)
            .filter(|at| {
                let end = at.checked_add(size as u64);
                end.is_some_and(|end| end <= ZEROED + ZEROED_SIZE)
            })
            .context("the writable storage of an image is too large")?;
        state.used = address + size as u64 - ZEROED;
        state.zeroed.insert(key, address);
        Ok(address)
    }
}

/// Map a space where its code expects it, before any other memory is needed.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_space(code: &Code) -> Result<()> {
    // SAFETY: As the caller says.
    unsafe {
        code.map(TEXT, TEXT_SIZE)?;
        memory::map_own(ZEROED, ZEROED_SIZE)?;
    }
    Ok(())
}

/// The same in a process that is no worker of the space.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_lent(code: &OwnedFd) -> Result<()> {
    // SAFETY: As the caller says.
    unsafe {
        memory::map_lent(code, TEXT, TEXT_SIZE)?;
        memory::map_own(ZEROED, ZEROED_SIZE)?;
    }
    Ok(())
}

/// Where a function of the C library is in this process. Others that this
/// process has are not for programs: an executable would not have them.
fn outside(name: &str) -> Option<u64> {
    const NAME: &std::ffi::CStr = match cfg!(target_os = "macos") {
        true => c"/usr/lib/libSystem.B.dylib",
        false => c"libc.so.6",
    };
    static LIBRARY: OnceLock<usize> = OnceLock::new();
    let library = *LIBRARY.get_or_init(|| {
        // SAFETY: It is loaded already, or this finds nothing.
        unsafe { libc::dlopen(NAME.as_ptr(), libc::RTLD_LAZY | libc::RTLD_NOLOAD) as usize }
    });
    within(NonNull::new(library as *mut libc::c_void)?, name)
}

/// Where a loaded library, which nothing closes, has the function of this name.
fn within(library: NonNull<libc::c_void>, name: &str) -> Option<u64> {
    let name = std::ffi::CString::new(name).ok()?;
    // SAFETY: The handle is never closed.
    let found = unsafe { libc::dlsym(library.as_ptr(), name.as_ptr()) };
    (!found.is_null()).then_some(found as u64)
}

/// Load the library with the C functions that a program brings along.
fn load(path: &Path) -> Result<NonNull<libc::c_void>> {
    let name = std::ffi::CString::new(path.as_os_str().as_bytes())?;
    // SAFETY: It is part of the program that this process goes on as, and an
    // executable would have run its initializers too.
    let library = unsafe { libc::dlopen(name.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    NonNull::new(library).with_context(|| {
        // SAFETY: It gives a string, which the next call may change, or null.
        let why = unsafe { libc::dlerror() };
        let why = (!why.is_null()).then(|| unsafe { std::ffi::CStr::from_ptr(why) });
        format!(
            "cannot load {}: {}",
            path.display(),
            why.unwrap_or_default().to_string_lossy()
        )
    })
}

/// Stands for a function that only an earlier program of the space called.
extern "C" fn gone() -> ! {
    eprintln!("Jitter: a call to a C function that this program doesn't have");
    std::process::abort()
}

/// Whether [`Linked`](crate::isolate::Linked) programs can call the function
/// of this name in the C library.
pub fn offers(name: &str) -> bool {
    valid_name(name) && outside(name).is_some()
}

/// Put gates to this process's own runtime where the space has those of its
/// worker, and to its functions of these names, in the C library or in the
/// one at this path.
///
/// # Safety
/// The space is mapped, and none of its code has run yet.
pub(crate) unsafe fn map_runtime(
    runtime: [u64; RUNTIME.len()],
    outsiders: &[Arc<str>],
    library: Option<&Path>,
) -> Result<()> {
    ensure!(outsiders.len() <= OUTSIDE, "too many C functions");
    let library = library.map(load).transpose()?;
    let mut gates = runtime.map(arch::far_gate).to_vec();
    for name in outsiders {
        let address = outside(name).or_else(|| within(library?, name));
        let address = address.unwrap_or(gone as *const () as u64);
        gates.push(arch::far_gate(address));
    }
    let gates = gates.as_flattened();
    let size = gates.len().next_multiple_of(arch::PAGE as usize);
    let at = (TEXT + RUNTIME_GATES) as *mut u8;
    // SAFETY: The pages hold only the gates, and nothing uses them yet.
    unsafe {
        let access = ProtFlags::READ | ProtFlags::WRITE;
        let flags = MapFlags::PRIVATE | MapFlags::FIXED;
        mmap_anonymous(at.cast(), size, access, flags)?;
        at.copy_from_nonoverlapping(gates.as_ptr(), gates.len());
        arch::written(at, gates.len());
        let run = MprotectFlags::READ | MprotectFlags::EXEC;
        mprotect(at.cast(), size, run)?;
    }
    Ok(())
}

/// Map the slots of the image that a process is to run.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_slots(slots: impl AsFd) -> Result<()> {
    // SAFETY: As the caller says.
    unsafe { memory::map_data(slots, SLOTS, SLOTS_SIZE) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs that follow the list miss no change, and it has room for all.
    #[test]
    fn a_function_is_listed_when_it_leads_somewhere_and_when_it_has_a_body() -> Result<()> {
        const ENTRY: u64 = 1;
        let slots = Slots::new()?;
        let list = || {
            let image = slots.image();
            let length = image.listed.load(Ordering::Acquire) as usize;
            let list = image.list[..length].iter();
            list.map(|at| at.load(Ordering::Relaxed))
                .collect::<Vec<_>>()
        };
        let listed = |all: &[u32]| {
            if arch::OWN_SLOTS {
                all.to_vec()
            } else {
                vec![]
            }
        };
        slots.expect(7, ENTRY);
        slots.expect(7, ENTRY);
        assert_eq!((slots.get(7), list()), (ENTRY, listed(&[7])));
        assert!(slots.publish(7, 20, ENTRY) && slots.publish(5, 30, ENTRY));
        assert!(!slots.publish(7, 20, ENTRY) && !slots.publish(5, 40, ENTRY));
        slots.expect(5, ENTRY);
        assert_eq!((slots.get(7), slots.get(5)), (20, 40));
        assert_eq!(list(), listed(&[7, 7, 5]));
        Ok(())
    }
}
