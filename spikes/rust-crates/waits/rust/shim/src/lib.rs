//! Printed by rust-bridge. Do not edit.
#![allow(dead_code, unused_unsafe, unused_variables, unused_parens, unused_braces, non_camel_case_types, clippy::all)]
use std::ffi::c_void;

unsafe fn super_text(p: *mut u8, n: usize) -> &'static str {
    unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n)) }
}
unsafe fn super_bytes(p: *mut u8, n: usize) -> &'static [u8] {
    unsafe { std::slice::from_raw_parts(p, n) }
}
#[repr(C)]
pub struct View { ptr: *mut u8, len: usize }
#[unsafe(no_mangle)]
pub extern "C" fn str_view(p: *mut u8, n: usize) -> View { View { ptr: p, len: n } }
#[unsafe(no_mangle)]
pub extern "C" fn bytes_view(p: *mut u8, n: usize) -> View { View { ptr: p, len: n } }
#[unsafe(no_mangle)]
pub extern "C" fn str_ptr(p: *mut u8, _: usize) -> *mut u8 { p }
#[unsafe(no_mangle)]
pub extern "C" fn bytes_ptr(p: *mut u8, _: usize) -> *mut u8 { p }
#[unsafe(no_mangle)]
pub extern "C" fn no_bytes() -> *mut u8 { std::ptr::dangling_mut::<u8>() }
#[unsafe(no_mangle)]
pub extern "C" fn no_value() -> *mut c_void { std::ptr::dangling_mut::<u8>().cast() }
#[repr(C)]
pub struct R1 { a0: *mut c_void, a1: *mut c_void }
fn check1_channel<>(a0: usize) -> (tokio::sync::mpsc::Sender<u32>, tokio::sync::mpsc::Receiver<u32>) { waits_rust::channel(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs1_channel(room_0: usize) -> R1 { unsafe {
    let r = { let _in = enter(); waits_rust::channel(room_0) };
    let (a0, a1) = { let (v1, v2) = r; { let v3 = Box::into_raw(Box::new(v1)).cast::<c_void>(); let v4 = Box::into_raw(Box::new(v2)).cast::<c_void>(); (v3, v4) } }; R1 { a0, a1 }
} }
fn check2_same<'e0, 'e1>(a0: &'e0 str, a1: &'e1 str) -> bool { waits_rust::same(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs2_same(a: *mut u8, a_len: usize, b: *mut u8, b_len: usize) -> bool { unsafe {
    let r = { let _in = enter(); waits_rust::same(super_text(a, a_len), super_text(b, b_len)) };
    let a0 = r; a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Numbers(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<tokio::sync::mpsc::Receiver<u32>>()) }) }
#[repr(C)]
pub struct R3 { a0: bool, a1: u32 }
async fn check3_recv<'e0>(a0: &'e0 mut tokio::sync::mpsc::Receiver<u32>) -> std::option::Option<u32> { <tokio::sync::mpsc::Receiver<u32>>::recv(a0).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs3_recv(me_0: *mut c_void) -> R3 { unsafe {
    let r = wait(|| <tokio::sync::mpsc::Receiver<u32>>::recv(&mut *me_0.cast::<tokio::sync::mpsc::Receiver<u32>>()));
    let (a0, a1) = match r { Some(v1) => { let v2 = v1; (true, v2) }, None => (false, 0) }; R3 { a0, a1 }
} }
fn check4_len<'e0>(a0: &'e0 tokio::sync::mpsc::Receiver<u32>) -> usize { <tokio::sync::mpsc::Receiver<u32>>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs4_len(me_0: *mut c_void) -> usize { unsafe {
    let r = { let _in = enter(); <tokio::sync::mpsc::Receiver<u32>>::len(&*me_0.cast::<tokio::sync::mpsc::Receiver<u32>>()) };
    let a0 = r; a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Client(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<pages::Client>()) }) }
fn check5_new<>(a0: u16, a1: u64) -> pages::Client { <pages::Client>::new(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs5_new(port_0: u16, patience_0: u64) -> *mut c_void { unsafe {
    let r = { let _in = enter(); <pages::Client>::new(port_0, patience_0) };
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R6 { a0: bool, a1: *mut c_void, a2: u32, a3: u64 }
async fn check6_fetch<'e0, 'e1>(a0: &'e0 pages::Client, a1: &'e1 str) -> std::result::Result<std::string::String, pages::FetchError> { <pages::Client>::fetch(a0, a1).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs6_fetch(me_0: *mut c_void, line: *mut u8, line_len: usize) -> R6 { unsafe {
    let r = wait(|| <pages::Client>::fetch(&*me_0.cast::<pages::Client>(), super_text(line, line_len)));
    let (a0, a1, a2, a3) = match r { Ok(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2, 0, 0) }, Err(v1) => { let (v5, v6) = match v1 { pages::FetchError::Refused => (0, 0), pages::FetchError::TooSlow(v3) => { let v4 = v3; (1, v4) }, pages::FetchError::Broken => (2, 0) }; (false, std::ptr::dangling_mut::<u8>().cast(), v5, v6) } }; R6 { a0, a1, a2, a3 }
} }
#[repr(C)]
pub struct R7 { a0: *mut u8, a1: usize }
async fn check7_remember<'c0, 'e1>(a0: &'c0 mut pages::Client, a1: &'e1 str) -> &'c0 str { <pages::Client>::remember(a0, a1).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs7_remember(me_0: *mut c_void, line: *mut u8, line_len: usize) -> R7 { unsafe {
    let r = wait(|| <pages::Client>::remember(&mut *me_0.cast::<pages::Client>(), super_text(line, line_len)));
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R7 { a0, a1 }
} }
async fn check8_length<'e0, 'e1>(a0: &'e0 pages::Client, a1: &'e1 str) -> usize { <pages::Client>::length(a0, a1).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs8_length(me_0: *mut c_void, line: *mut u8, line_len: usize) -> usize { unsafe {
    let r = wait(|| <pages::Client>::length(&*me_0.cast::<pages::Client>(), super_text(line, line_len)));
    let a0 = r; a0
} }
async fn check9_boxed<'e0, 'e1>(a0: &'e0 pages::Client, a1: &'e1 str) -> bool { <pages::Client>::boxed(a0, a1).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs9_boxed(me_0: *mut c_void, line: *mut u8, line_len: usize) -> bool { unsafe {
    let r = wait(|| <pages::Client>::boxed(&*me_0.cast::<pages::Client>(), super_text(line, line_len)));
    let a0 = r; a0
} }
fn check10_later<'e0>(a0: &'e0 pages::Client, a1: u32) -> tokio::task::JoinHandle<u32> { <pages::Client>::later(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs10_later(me_0: *mut c_void, n_0: u32) -> *mut c_void { unsafe {
    let r = { let _in = enter(); <pages::Client>::later(&*me_0.cast::<pages::Client>(), n_0) };
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Server(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<pages::Server>()) }) }
#[repr(C)]
pub struct R11 { a0: bool, a1: *mut c_void, a2: *mut c_void }
async fn check11_start<>() -> std::result::Result<pages::Server, std::io::Error> { <pages::Server>::start().await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs11_start() -> R11 { unsafe {
    let r = wait(|| <pages::Server>::start());
    let (a0, a1, a2) = match r { Ok(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2, std::ptr::dangling_mut::<u8>().cast()) }, Err(v1) => { let v3 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (false, std::ptr::dangling_mut::<u8>().cast(), v3) } }; R11 { a0, a1, a2 }
} }
fn check12_port<'e0>(a0: &'e0 pages::Server) -> u16 { <pages::Server>::port(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs12_port(me_0: *mut c_void) -> u16 { unsafe {
    let r = { let _in = enter(); <pages::Server>::port(&*me_0.cast::<pages::Server>()) };
    let a0 = r; a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Sender_u32(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<tokio::sync::mpsc::Sender<u32>>()) }) }
#[repr(C)]
pub struct R13 { a0: bool, a1: u32 }
async fn check13_send<'e0>(a0: &'e0 tokio::sync::mpsc::Sender<u32>, a1: u32) -> std::result::Result<(), tokio::sync::mpsc::error::SendError<u32>> { <tokio::sync::mpsc::Sender<u32>>::send(a0, a1).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs13_send(me_0: *mut c_void, value_0: u32) -> R13 { unsafe {
    let r = wait(|| <tokio::sync::mpsc::Sender<u32>>::send(&*me_0.cast::<tokio::sync::mpsc::Sender<u32>>(), value_0));
    let (a0, a1) = match r { Ok(v1) => { { let _: () = v1; }; (true, 0) }, Err(v1) => { let v4 = match v1 { tokio::sync::mpsc::error::SendError(v2) => { let v3 = v2; v3 } }; (false, v4) } }; R13 { a0, a1 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_String(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::string::String>()) }) }
fn check14_new<>() -> std::string::String { <std::string::String>::new() }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs14_new() -> *mut c_void { unsafe {
    let r = <std::string::String>::new();
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R15 { a0: *mut u8, a1: usize }
fn check15_as_str<'c0>(a0: &'c0 std::string::String) -> &'c0 str { <std::string::String>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs15_as_str(me_0: *mut c_void) -> R15 { unsafe {
    let r = <std::string::String>::as_str(&*me_0.cast::<std::string::String>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R15 { a0, a1 }
} }
fn check16_len<'e0>(a0: &'e0 std::string::String) -> usize { <std::string::String>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs16_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <std::string::String>::len(&*me_0.cast::<std::string::String>());
    let a0 = r; a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_JoinHandle_u32(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<tokio::task::JoinHandle<u32>>()) }) }
#[repr(C)]
pub struct R17 { a0: bool, a1: u32, a2: *mut c_void }
async fn check17_wait<>(a0: tokio::task::JoinHandle<u32>) -> std::result::Result<u32, tokio::task::JoinError> { std::convert::identity(a0).await }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs17_wait(me_0: *mut c_void) -> R17 { unsafe {
    let r = wait(|| std::convert::identity(*Box::from_raw(me_0.cast::<tokio::task::JoinHandle<u32>>())));
    let (a0, a1, a2) = match r { Ok(v1) => { let v2 = v1; (true, v2, std::ptr::dangling_mut::<u8>().cast()) }, Err(v1) => { let v3 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (false, 0, v3) } }; R17 { a0, a1, a2 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Error(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::io::Error>()) }) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_JoinError(x: *mut c_void) { let _in = enter(); drop(unsafe { Box::from_raw(x.cast::<tokio::task::JoinError>()) }) }

struct Unpark(std::thread::Thread);
impl std::task::Wake for Unpark {
    fn wake(self: std::sync::Arc<Self>) { self.0.unpark() }
}
fn wait<F: std::future::IntoFuture>(f: impl FnOnce() -> F) -> F::Output {
    let _in = enter();
    let mut f = std::pin::pin!(f().into_future());
    let waker = std::sync::Arc::new(Unpark(std::thread::current())).into();
    let mut with = std::task::Context::from_waker(&waker);
    loop {
        match f.as_mut().poll(&mut with) {
            std::task::Poll::Ready(x) => return x,
            std::task::Poll::Pending => std::thread::park(),
        }
    }
}

fn enter() -> Option<tokio::runtime::EnterGuard<'static>> {
    static ONE: std::sync::OnceLock<tokio::runtime::Runtime> = std::sync::OnceLock::new();
    if tokio::runtime::Handle::try_current().is_ok() { return None }
    Some(ONE.get_or_init(|| tokio::runtime::Builder::new_multi_thread().enable_all().build().expect("Tokio's runtime starts")).enter())
}
