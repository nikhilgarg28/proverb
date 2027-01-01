#![allow(non_upper_case_globals)]
use serde::ser::{Serialize, SerializeSeq, SerializeStruct, Serializer};
use std::{ffi::c_void, marker::PhantomData};
pub fn nothing() {}
// ---- ordinary Rust: three serializers, which Proverb never hears of
pub fn all<T: Serialize>(t: &T) -> [String; 3] { [serde_json::to_string(t).unwrap(), serde_json::to_string_pretty(t).unwrap(), serde_json::to_value(t).unwrap().to_string()] }
// ---- what the bridge would print
type V = c_void;
/// The methods of one `S` that the program's code uses, with each type that it uses them with.
#[repr(C)] pub struct Table {
    u32: unsafe fn(*mut V, u32) -> *mut V,
    open: unsafe fn(*mut V, &'static str, usize) -> *mut V,
    field_u32: unsafe fn(*mut V, &'static str, &u32) -> bool, field_inner: unsafe fn(*mut V, &'static str, &Inner) -> bool, field_list: unsafe fn(*mut V, &'static str, &List) -> bool,
    close: unsafe fn(*mut V) -> *mut V,
    seq: unsafe fn(*mut V, usize) -> *mut V, item_u32: unsafe fn(*mut V, &u32) -> bool, seq_end: unsafe fn(*mut V) -> *mut V,
}
type Pv = extern "C" fn(*const V, *mut V, *mut V);
#[allow(static_mut_refs)] #[unsafe(no_mangle)] extern "C" fn t_setup(a: Pv, b: Pv, c: Pv) { let _ = (pv_outer.set(a), pv_inner.set(b), pv_list.set(c)); }
struct Of<S>(PhantomData<S>);
fn keep<T>(t: T) -> *mut V { Box::into_raw(Box::new(t)).cast() }
unsafe fn take<T>(p: *mut V) -> T { *unsafe { Box::from_raw(p.cast::<T>()) } }
// errors end the trial: null for `Err`
impl<S: Serializer> Of<S> { const TABLE: &'static Table = &Table {
    u32: |s, n| unsafe { take::<S>(s).serialize_u32(n).map_or(std::ptr::null_mut(), keep) },
    open: |s, name, n| unsafe { take::<S>(s).serialize_struct(name, n).map_or(std::ptr::null_mut(), keep) },
    field_u32: |s, k, v| unsafe { (*s.cast::<S::SerializeStruct>()).serialize_field(k, v).is_ok() },
    field_inner: |s, k, v| unsafe { (*s.cast::<S::SerializeStruct>()).serialize_field(k, v).is_ok() },
    field_list: |s, k, v| unsafe { (*s.cast::<S::SerializeStruct>()).serialize_field(k, v).is_ok() },
    close: |s| unsafe { take::<S::SerializeStruct>(s).end().map_or(std::ptr::null_mut(), keep) },
    seq: |s, n| unsafe { take::<S>(s).serialize_seq(Some(n)).map_or(std::ptr::null_mut(), keep) },
    item_u32: |s, v| unsafe { (*s.cast::<S::SerializeSeq>()).serialize_element(v).is_ok() },
    seq_end: |s| unsafe { take::<S::SerializeSeq>(s).end().map_or(std::ptr::null_mut(), keep) },
}; }
#[repr(C)] struct Erased { p: *mut V, t: &'static Table }
macro_rules! theirs { ($($name:ident $size:literal $f:ident),*) => { $(
    #[repr(C, align(4))] pub struct $name([u8; $size]);
    pub static $f: std::sync::OnceLock<Pv> = std::sync::OnceLock::new();
    impl Serialize for $name { fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut e = Erased { p: keep(s), t: Of::<S>::TABLE }; let mut out = Erased { p: std::ptr::null_mut(), t: Of::<S>::TABLE };
        unsafe { $f.get().unwrap()((self as *const $name).cast(), (&raw mut e).cast(), (&raw mut out).cast()); assert!(!out.p.is_null()); Ok(take::<S::Ok>(out.p)) }
    } } )* } }
// sizes as Proverb lays them out
theirs!(Outer 20 pv_outer, Inner 4 pv_inner, List 12 pv_list);
macro_rules! over { ($($n:ident($($a:ident: $t:ty),*) $(-> $r:ty)? = $f:ident($($g:expr),*) $how:ident;)*) => { $( #[unsafe(no_mangle)] unsafe extern "C" fn $n(s: &mut Erased $(, $a: $t)*) $(-> $r)? { unsafe { over!($how s (s.t.$f)(s.p $(, $g)*)) } } )* };
    (next $s:ident $e:expr) => { $s.p = $e }; (same $s:ident $e:expr) => { $e } }
const NAMES: [&str; 5] = ["Outer", "id", "inner", "list", "Inner"];
over! {
    s_u32(n: u32) = u32(n) next; s_open(name: u32, n: u32) = open(NAMES[name as usize], n as usize) next;
    s_field_u32(k: u32, v: &u32) -> bool = field_u32(NAMES[k as usize], v) same; s_field_inner(k: u32, v: &Inner) -> bool = field_inner(NAMES[k as usize], v) same; s_field_list(k: u32, v: &List) -> bool = field_list(NAMES[k as usize], v) same;
    s_close() = close() next; s_seq(n: u32) = seq(n as usize) next; s_item_u32(v: &u32) -> bool = item_u32(v) same; s_seq_end() = seq_end() next;
}
#[unsafe(no_mangle)] extern "C" fn t_all(o: &Outer) -> u32 {
    let got = all(o); let want = r#"{"id":7,"inner":42,"list":[1,2,3]}"#;
    eprintln!("{got:?}");
    if got[0] != want { 1 } else if got[1] != serde_json::to_string_pretty(&serde_json::from_str::<serde_json::Value>(want).unwrap()).unwrap() { 2 } else if got[2] != want { 3 } else { 0 }
}
