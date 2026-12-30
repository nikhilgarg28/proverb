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
use crate::{Initializer, Key, arch, valid_name};
use anyhow::{Context, Result, ensure};
use rustix::{
    fs::{MemfdFlags, ftruncate, memfd_create},
    mm::{MapFlags, MprotectFlags, ProtFlags, mmap, mmap_anonymous, mprotect, munmap},
};
use std::{
    collections::{BTreeSet, HashMap},
    ffi::c_void,
    fs::File,
    io::Write,
    os::fd::{AsFd, OwnedFd},
    ptr::{NonNull, null_mut},
    slice,
    sync::{
        Arc, Mutex, OnceLock,
        atomic::{AtomicU64, Ordering},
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

pub(crate) const IMAGE_SLOTS_SIZE: usize = SLOTS_SIZE as usize + 8;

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

/// Map memory at some address that is a multiple of [`arch::ALIAS`], as that of
/// `TEXT` is.
unsafe fn map_shared(fd: &OwnedFd, size: usize) -> Result<*mut c_void> {
    let access = ProtFlags::READ | ProtFlags::WRITE;
    if arch::ALIAS as u64 <= arch::PAGE {
        // SAFETY: Overlaps nothing.
        return Ok(unsafe { mmap(null_mut(), size, access, MapFlags::SHARED, fd, 0)? });
    }
    let whole = size.next_multiple_of(arch::PAGE as usize) + arch::ALIAS;
    let free = MapFlags::PRIVATE | MapFlags::NORESERVE;
    // SAFETY: Replaces a part of a new mapping, and gives up what is before and
    // after that.
    unsafe {
        let room = mmap_anonymous(null_mut(), whole, ProtFlags::empty(), free)?;
        let before = room.addr().next_multiple_of(arch::ALIAS) - room.addr();
        let start = room.byte_add(before);
        mmap(
            start,
            size,
            access,
            MapFlags::SHARED | MapFlags::FIXED,
            fd,
            0,
        )?;
        if before > 0 {
            munmap(room, before)?;
        }
        let after = arch::ALIAS - before;
        munmap(room.byte_add(whole - after), after)?;
        Ok(start)
    }
}

/// Memory of the compiler that other processes can map too.
struct Shared {
    fd: OwnedFd,
    start: NonNull<u8>,
    size: usize,
}

// SAFETY: Nothing refers to the mapping but through these methods, which
// write only to parts that their caller alone has, or atomically.
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

impl Shared {
    fn new(name: &str, size: u64) -> Result<Self> {
        let fd = memfd_create(name, MemfdFlags::CLOEXEC)?;
        // Only the pages that are written to exist.
        ftruncate(&fd, size)?;
        let size = usize::try_from(size)?;
        // SAFETY: A new mapping at an address of the kernel's choice.
        let start = unsafe { map_shared(&fd, size)? };
        Ok(Self {
            fd,
            start: NonNull::new(start.cast()).context("a mapping at null")?,
            size,
        })
    }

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

impl Drop for Shared {
    fn drop(&mut self) {
        // SAFETY: No reference outlives this value.
        let _ = unsafe { munmap(self.start.as_ptr().cast(), self.size) };
    }
}

/// A copy of the slots of all functions by their numbers, for [`map_slots`].
/// It stays as it is, and its other slots lead nowhere.
pub(crate) fn write_slots(slots: &[[u8; 8]]) -> Result<OwnedFd> {
    let mut file = File::from(memfd_create("jitter-slots", MemfdFlags::CLOEXEC)?);
    file.write_all(slots.as_flattened())?;
    Ok(file.into())
}

/// Where the functions of one image are. After the slots comes how many of
/// them can be in use, for runs that have slots of their own.
pub(crate) struct Slots(Shared);

impl Slots {
    pub fn new() -> Result<Self> {
        Shared::new("jitter-slots", IMAGE_SLOTS_SIZE as u64).map(Self)
    }

    pub fn fd(&self) -> &OwnedFd {
        &self.0.fd
    }

    fn slot(&self, function: u32) -> &AtomicU64 {
        assert!(u64::from(function) < FUNCTIONS);
        &self.words()[function as usize]
    }

    fn words(&self) -> &[AtomicU64] {
        // SAFETY: Aligned words of the mapping, which are only ever used as
        // atomics here and read by the processes that run the code.
        unsafe { slice::from_raw_parts(self.0.start.cast().as_ptr(), IMAGE_SLOTS_SIZE / 8) }
    }

    fn used(&self, function: u32) {
        if arch::OWN_SLOTS {
            self.words()[FUNCTIONS as usize].fetch_max(u64::from(function) + 1, Ordering::Release);
        }
    }

    /// Calls of the function lead here until it has an address.
    pub fn expect(&self, function: u32, entry: u64) {
        self.used(function);
        let _ =
            (self.slot(function)).compare_exchange(0, entry, Ordering::Release, Ordering::Relaxed);
    }

    /// From now on every process calls this body, also one that runs
    /// already, unless it has slots of its own. All of the body has to be
    /// written. Returns the slot's value until now.
    pub fn publish(&self, function: u32, body: u64) -> u64 {
        self.used(function);
        self.slot(function).swap(body, Ordering::AcqRel)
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
}

pub(crate) struct Space {
    text: Shared,
    /// How much of `TEXT` is taken.
    used: AtomicU64,
    state: Mutex<State>,
    addresses: OnceLock<Addresses>,
}

impl Space {
    pub fn new() -> Result<Self> {
        Ok(Self {
            text: Shared::new("jitter-text", TEXT_SIZE)?,
            used: FIRST_BODY.into(),
            state: Mutex::default(),
            addresses: OnceLock::new(),
        })
    }

    pub fn fd(&self) -> &OwnedFd {
        &self.text.fd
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
                ensure!(offers(name), "the C library has no {name}");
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
                None => self.reserve(init.bytes()?.len() as u64, init.align as u64),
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
pub(crate) unsafe fn map_space(text: impl AsFd) -> Result<()> {
    let fixed = MapFlags::FIXED_NOREPLACE;
    // SAFETY: The kernel refuses addresses that are taken.
    unsafe {
        let run = ProtFlags::READ | ProtFlags::EXEC;
        let at = TEXT as *mut _;
        let got = mmap(
            at,
            TEXT_SIZE as usize,
            run,
            MapFlags::SHARED | fixed,
            text,
            0,
        )?;
        ensure!(got == at, "the address of compiled code is taken");
        let access = ProtFlags::READ | ProtFlags::WRITE;
        let flags = MapFlags::PRIVATE | MapFlags::NORESERVE | fixed;
        let at = ZEROED as *mut _;
        let got = mmap_anonymous(at, ZEROED_SIZE as usize, access, flags)?;
        ensure!(got == at, "the address of image storage is taken");
    }
    Ok(())
}

/// Where a function of the C library is in this process. Others that this
/// process has are not for programs: an executable would not have them.
fn outside(name: &str) -> Option<u64> {
    static LIBRARY: OnceLock<usize> = OnceLock::new();
    let library = *LIBRARY.get_or_init(|| {
        // SAFETY: It is loaded already, or this finds nothing.
        unsafe { libc::dlopen(c"libc.so.6".as_ptr(), libc::RTLD_LAZY | libc::RTLD_NOLOAD) as usize }
    });
    let name = std::ffi::CString::new(name).ok()?;
    let library = NonNull::new(library as *mut libc::c_void)?;
    // SAFETY: The handle is never closed.
    let found = unsafe { libc::dlsym(library.as_ptr(), name.as_ptr()) };
    (!found.is_null()).then_some(found as u64)
}

/// Whether [`Linked`](crate::isolate::Linked) programs can call the function
/// of this name in the C library.
pub fn offers(name: &str) -> bool {
    valid_name(name) && outside(name).is_some()
}

/// Put gates to this process's own runtime where the space has those of its
/// worker, and to its functions of these names in the C library.
///
/// # Safety
/// The space is mapped, and none of its code has run yet.
pub(crate) unsafe fn map_runtime(
    runtime: [u64; RUNTIME.len()],
    outsiders: &[Arc<str>],
) -> Result<()> {
    ensure!(outsiders.len() <= OUTSIDE, "too many C functions");
    let mut gates = runtime.map(arch::far_gate).to_vec();
    for name in outsiders {
        let address = outside(name).with_context(|| format!("the C library has no {name}"))?;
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
    let at = SLOTS as *mut _;
    let flags = MapFlags::SHARED | MapFlags::FIXED_NOREPLACE;
    // SAFETY: The kernel refuses addresses that are taken.
    let got = unsafe { mmap(at, SLOTS_SIZE as usize, ProtFlags::READ, flags, slots, 0)? };
    ensure!(got == at, "the address of the slots is taken");
    Ok(())
}
