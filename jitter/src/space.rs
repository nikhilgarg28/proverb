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
use crate::{Function, Key, valid_name};
use anyhow::{Context, Result, ensure};
use rustix::{
    fs::{MemfdFlags, ftruncate, memfd_create},
    mm::{MapFlags, ProtFlags, mmap, mmap_anonymous, munmap},
};
use std::{
    collections::HashMap,
    os::fd::{AsFd, OwnedFd},
    ptr::{NonNull, null_mut},
    sync::{
        Arc, Mutex, OnceLock,
        atomic::{AtomicU64, Ordering},
    },
};

/// How many functions one space numbers.
const FUNCTIONS: u64 = 1 << 21;
const GATE: u64 = 16;

// Everything is less than 2 GiB from everything else, as calls and
// references to constants are 32 bits wide. Linux gives out no address near
// this one unless asked to.
const SLOTS: u64 = 0x1000_0000_0000;
const SLOTS_SIZE: u64 = FUNCTIONS * 8;
const TEXT: u64 = SLOTS + SLOTS_SIZE;
const TEXT_SIZE: u64 = 1 << 30;
const ZEROED: u64 = TEXT + TEXT_SIZE;
const ZEROED_SIZE: u64 = 1 << 29;

const RUNTIME_GATES: u64 = FUNCTIONS * GATE;
const FIRST_BODY: u64 = RUNTIME_GATES + RUNTIME.len() as u64 * GATE;
/// Bodies of earlier revisions stay. A space filled this far is not used
/// for another image.
const WORN: u64 = TEXT_SIZE / 4 * 3;

fn slot(function: u32) -> u64 {
    SLOTS + u64::from(function) * 8
}

pub(crate) fn gate(function: u32) -> u64 {
    TEXT + u64::from(function) * GATE
}

/// `mov r11d, function; jmp [slot]`. The entry for a function that is not
/// there yet finds in r11 which one it is.
fn gate_code(function: u32) -> [u8; GATE as usize] {
    let mut code = [0xcc; GATE as usize];
    code[..2].copy_from_slice(&[0x41, 0xbb]);
    code[2..6].copy_from_slice(&function.to_le_bytes());
    code[6..8].copy_from_slice(&[0xff, 0x25]);
    let distance = slot(function).wrapping_sub(gate(function) + 12) as i32;
    code[8..12].copy_from_slice(&distance.to_le_bytes());
    code
}

/// `jmp [rip]`, before the address.
fn runtime_code(address: u64) -> [u8; GATE as usize] {
    let mut code = [0; GATE as usize];
    code[..2].copy_from_slice(&[0xff, 0x25]);
    code[6..14].copy_from_slice(&address.to_le_bytes());
    code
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
        let start = unsafe {
            let access = ProtFlags::READ | ProtFlags::WRITE;
            mmap(null_mut(), size, access, MapFlags::SHARED, &fd, 0)?
        };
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
}

impl Drop for Shared {
    fn drop(&mut self) {
        // SAFETY: No reference outlives this value.
        let _ = unsafe { munmap(self.start.as_ptr().cast(), self.size) };
    }
}

/// Where the functions of one image are.
pub(crate) struct Slots(Shared);

impl Slots {
    pub fn new() -> Result<Self> {
        Shared::new("jitter-slots", SLOTS_SIZE).map(Self)
    }

    pub fn fd(&self) -> &OwnedFd {
        &self.0.fd
    }

    fn slot(&self, function: u32) -> &AtomicU64 {
        assert!(u64::from(function) < FUNCTIONS);
        // SAFETY: An aligned word of the mapping, which is only ever used
        // as an atomic here and read by the processes that run the code.
        unsafe {
            self.0
                .start
                .cast::<AtomicU64>()
                .add(function as usize)
                .as_ref()
        }
    }

    /// Calls of the function lead here until it has an address.
    pub fn expect(&self, function: u32, entry: u64) {
        let _ =
            (self.slot(function)).compare_exchange(0, entry, Ordering::Release, Ordering::Relaxed);
    }

    /// From now on every process calls this body, also one that runs
    /// already. All of the body has to be written. Returns the slot's value
    /// until now.
    pub fn publish(&self, function: u32, body: u64) -> u64 {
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

/// A linked body. It can serve any image in which its function has the same
/// input and its data is at the same addresses.
pub(crate) struct Body {
    pub address: u64,
    /// The functions that it calls or takes the address of.
    pub calls: Box<[u32]>,
    pub data: Box<[(Box<str>, u64)]>,
    identity: [Key; 3],
}

struct Table {
    hash: Key,
    align: usize,
    functions: Box<[(u32, u32)]>,
    address: u64,
}

#[derive(Default)]
struct State {
    numbers: HashMap<Arc<str>, u32>,
    names: Vec<Arc<str>>,
    bodies: HashMap<u32, Vec<Arc<Body>>>,
    tables: HashMap<Box<str>, Vec<Table>>,
    zeroed: HashMap<(Box<str>, usize, usize), u64>,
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

fn identity(build: &Key, f: &Function) -> [Key; 3] {
    [*build, f.source_digest, f.environment]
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
        for (i, &address) in addresses.runtime.iter().enumerate() {
            let at = RUNTIME_GATES + i as u64 * GATE;
            // SAFETY: Reserved for this, and no body is linked before.
            unsafe { self.text.write(at, &runtime_code(address)) };
        }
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
        unsafe { (self.text).write(gate(number) - TEXT, &gate_code(number)) };
        let name: Arc<str> = name.into();
        state.names.push(name.clone());
        state.numbers.insert(name, number);
        Ok(number)
    }

    pub fn name(&self, function: u32) -> Option<Arc<str>> {
        self.state().names.get(function as usize).cloned()
    }

    /// Write bytes that no process changes to an address of their own, given
    /// what they are at that address.
    fn place(
        &self,
        size: u64,
        align: u64,
        bytes: impl FnOnce(u64) -> Result<Vec<u8>>,
    ) -> Result<u64> {
        let start = |used: u64| (TEXT + used).checked_next_multiple_of(align);
        let end = |used: u64| {
            let end = start(used)?.checked_add(size)?;
            (end <= TEXT + TEXT_SIZE).then(|| end - TEXT)
        };
        let address = (self.used)
            .try_update(Ordering::Relaxed, Ordering::Relaxed, end)
            .ok()
            .and_then(start)
            .context("the memory for compiled code is full")?;
        let bytes = bytes(address)?;
        ensure!(bytes.len() as u64 <= size, "more bytes than announced");
        // SAFETY: The update above gave this part to this call alone.
        unsafe { self.text.write(address - TEXT, &bytes) };
        Ok(address)
    }

    /// The body linked for the function with these inputs, if its data is
    /// still where it says.
    pub fn find(
        &self,
        build: &Key,
        f: &Function,
        number: u32,
        mut data: impl FnMut(&str) -> Option<u64>,
    ) -> Option<Arc<Body>> {
        let identity = identity(build, f);
        let bodies: Vec<_> = {
            let state = self.state();
            let all = state.bodies.get(&number)?;
            let same = all.iter().filter(|body| body.identity == identity);
            same.cloned().collect()
        };
        let mut stands = |(name, address): &(Box<str>, u64)| data(name) == Some(*address);
        (bodies.into_iter().rev()).find(|body| body.data.iter().all(&mut stands))
    }

    /// Link the object compiled for a function. `data` gives the addresses
    /// of what it reads. Returns whether nothing else did so meanwhile.
    pub fn link(
        &self,
        build: &Key,
        f: &Function,
        number: u32,
        object: &Object<'_>,
        data: impl Fn(&str) -> Result<u64>,
    ) -> Result<(Arc<Body>, bool)> {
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
                    let address = data(name)?;
                    reads.push((name.into(), address));
                    address
                }
                Import::Runtime(i) => TEXT + RUNTIME_GATES + i as u64 * GATE,
            });
        }
        let write = |at| object.write(at, &addresses);
        let start = self.place(object.size, object.align, write)?;
        let body = Arc::new(Body {
            address: start + object.body,
            calls: calls.into(),
            data: reads.into(),
            identity: identity(build, f),
        });
        let mut state = self.state();
        let bodies = state.bodies.entry(number).or_default();
        let same = |b: &&Arc<Body>| b.identity == body.identity && b.data == body.data;
        if let Some(first) = bodies.iter().find(same) {
            return Ok((first.clone(), false));
        }
        bodies.push(body.clone());
        Ok((body, true))
    }

    /// Place initialized storage, with the gates of `functions` at their
    /// offsets, or find it as an earlier image placed it.
    pub fn table(
        &self,
        name: &str,
        align: usize,
        bytes: &[u8],
        functions: &[(u32, String)],
    ) -> Result<u64> {
        let hash: Key = blake3::hash(bytes).into();
        let mut state = self.state();
        let functions = (functions.iter())
            .map(|(at, name)| Ok((*at, self.number_in(&mut state, name)?)))
            .collect::<Result<Box<[_]>>>()?;
        let tables = state.tables.entry(name.into()).or_default();
        let same = |t: &&Table| t.hash == hash && t.align == align && t.functions == functions;
        if let Some(table) = tables.iter().find(same) {
            return Ok(table.address);
        }
        let address = self.place(bytes.len() as u64, align as u64, |_| {
            let mut bytes = bytes.to_vec();
            for &(at, function) in &functions {
                let field = bytes
                    .get_mut(at as usize..)
                    .and_then(|b| b.first_chunk_mut());
                *field.context("invalid image relocation")? = gate(function).to_le_bytes();
            }
            Ok(bytes)
        })?;
        tables.push(Table {
            hash,
            align,
            functions,
            address,
        });
        Ok(address)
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
