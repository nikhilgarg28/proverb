use std::{any::Any, cell::UnsafeCell, collections::{HashMap, HashSet}, ffi::c_void, hash::{Hash, Hasher}, mem::MaybeUninit, sync::{Mutex, OnceLock}};
// ---- ordinary generic Rust, which knows nothing of Proverb
pub fn distinct<T: Hash + Eq>(a: T, b: T, c: T) -> u32 { let mut s = HashSet::new(); s.insert(a); s.insert(b); s.insert(c); s.len() as u32 }
pub fn swap<T>(a: &mut T, b: &mut T) { std::mem::swap(a, b) }
pub fn sort<T: Ord>(xs: &mut [T]) { xs.sort() }
pub fn larger<'a, T: Ord>(a: &'a mut T, b: &'a mut T) -> &'a mut T { if *a > *b { a } else { b } }
static KEPT: Mutex<Vec<Box<dyn Any + Send>>> = Mutex::new(vec![]);
pub fn keep<T: Any + Send>(t: T) { KEPT.lock().unwrap().push(Box::new(t)) }
pub fn take<T: Any>() -> Option<T> { let b = KEPT.lock().unwrap().pop()?; b.downcast().ok().map(|b| *b) }
pub fn count<T: Hash + Eq>(a: T, b: T) -> u32 { let mut m = HashMap::new(); *m.entry(a).or_insert(0) += 1; *m.entry(b).or_insert(0) += 1; m.len() as u32 }
// ---- what the bridge would print: the same size and alignment, and the program's own bytes
type Ord2 = extern "C" fn(*const c_void, *const c_void) -> u32;
type Hash2 = extern "C" fn(*const c_void, *mut c_void);
type Drop2 = extern "C" fn(*mut c_void);
#[derive(Clone, Copy)] struct Vt { cmp: Ord2, hash: Hash2, drop: Drop2 }
static VT: OnceLock<Vt> = OnceLock::new();
#[repr(C, align(8))] struct Name(UnsafeCell<MaybeUninit<[u8; 16]>>);
unsafe impl Send for Name {}
unsafe extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
// only for this trial: a value crosses in a box whose memory the other side frees
fn boxed(v: [u8; 16]) -> *mut c_void { unsafe { let p = malloc(16); p.cast::<[u8; 16]>().write(v); p } }
unsafe fn unbox(p: *mut c_void) -> Name { unsafe { let v = p.cast::<Name>().read(); free(p); v } }
fn vt() -> &'static Vt { VT.get().unwrap() }
fn p(n: &Name) -> *const c_void { n.0.get().cast() }
impl PartialEq for Name { fn eq(&self, o: &Self) -> bool { self.cmp(o).is_eq() } }
impl Eq for Name {}
impl PartialOrd for Name { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl Ord for Name { fn cmp(&self, o: &Self) -> std::cmp::Ordering { (vt().cmp)(p(self), p(o)).cmp(&1) } }
// Rust chooses `H`. The program's code sees one type for all of them.
impl Hash for Name { fn hash<H: Hasher>(&self, h: &mut H) { let mut d: &mut dyn Hasher = h; (vt().hash)(p(self), (&raw mut d).cast()) } }
impl Drop for Name { fn drop(&mut self) { let b = boxed(unsafe { (self.0.get() as *const [u8; 16]).read() }); (vt().drop)(b) } }
#[unsafe(no_mangle)] unsafe extern "C" fn t_setup(cmp: Ord2, hash: Hash2, drop: Drop2) { let _ = VT.set(Vt { cmp, hash, drop }); }
#[unsafe(no_mangle)] unsafe extern "C" fn t_write(h: *mut c_void, n: u32) { unsafe { (*h.cast::<&mut dyn Hasher>()).write_u32(n) } }
// by value: the caller's place is moved from
#[unsafe(no_mangle)] unsafe extern "C" fn t_distinct(a: *mut c_void, b: *mut c_void, c: *mut c_void) -> u32 { unsafe { distinct(unbox(a), unbox(b), unbox(c)) } }
#[unsafe(no_mangle)] unsafe extern "C" fn t_count(a: *mut c_void, b: *mut c_void) -> u32 { unsafe { count(unbox(a), unbox(b)) } }
#[unsafe(no_mangle)] unsafe extern "C" fn t_keep(a: *mut c_void) { unsafe { keep(unbox(a)) } }
#[unsafe(no_mangle)] unsafe extern "C" fn t_take(out: *mut Name) { unsafe { *out = take::<Name>().unwrap() } }
static DROPS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
#[unsafe(no_mangle)] extern "C" fn t_dropped(_n: u64) { DROPS.fetch_add(1, std::sync::atomic::Ordering::SeqCst); }
#[unsafe(no_mangle)] extern "C" fn t_drops() -> u32 { DROPS.load(std::sync::atomic::Ordering::SeqCst) }
#[unsafe(no_mangle)] extern "C" fn t_swap(a: &mut Name, b: &mut Name) { swap(a, b) }
#[unsafe(no_mangle)] unsafe extern "C" fn t_sort(a: *mut Name, n: usize) { sort(unsafe { std::slice::from_raw_parts_mut(a, n) }) }
#[unsafe(no_mangle)] extern "C" fn t_larger<'a>(a: &'a mut Name, b: &'a mut Name) -> &'a mut Name { larger(a, b) }
pub fn nothing() {}

// ---- a Rust type whose value lives in a Proverb place
type Map = HashMap<Name, u32>;
const _: () = assert!(size_of::<Map>() == 48 && align_of::<Map>() == 8);
#[unsafe(no_mangle)] unsafe extern "C" fn m_new(out: *mut Map) { unsafe { out.write(HashMap::new()) } }
#[unsafe(no_mangle)] unsafe extern "C" fn m_insert(m: &mut Map, k: *mut c_void, v: u32) { m.insert(unsafe { unbox(k) }, v); }
#[unsafe(no_mangle)] extern "C" fn m_get_mut<'a>(m: &'a mut Map, k: &Name) -> &'a mut u32 { m.get_mut(k).unwrap() }
#[unsafe(no_mangle)] extern "C" fn m_len(m: &Map) -> u32 { m.len() as u32 }
#[unsafe(no_mangle)] unsafe extern "C" fn m_drop(m: *mut Map) { unsafe { m.drop_in_place() } }
