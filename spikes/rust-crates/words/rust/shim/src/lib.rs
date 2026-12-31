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
fn check1_same<'e0, 'e1>(a0: &'e0 str, a1: &'e1 str) -> bool { words_rust::same(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs1_same(a: *mut u8, a_len: usize, b: *mut u8, b_len: usize) -> bool { unsafe {
    let r = words_rust::same(super_text(a, a_len), super_text(b, b_len));
    let a0 = r; a0
} }
#[repr(C)]
pub struct R2 { a0: bool, a1: u32, a2: u32 }
fn check2_overlap<'e0>(a0: wordbook::Span, a1: &'e0 wordbook::Span) -> std::option::Option<wordbook::Span> { wordbook::overlap(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs2_overlap(a_0: u32, a_1: u32, b_0: u32, b_1: u32) -> R2 { unsafe {
    let r = wordbook::overlap({ wordbook::Span { start: a_0, end: a_1 } }, &{ wordbook::Span { start: b_0, end: b_1 } });
    let (a0, a1, a2) = match r { Some(v1) => { let (v6, v7) = match v1 { wordbook::Span { start: v2, end: v3 } => { let v4 = v2; let v5 = v3; (v4, v5) } }; (true, v6, v7) }, None => (false, 0, 0) }; R2 { a0, a1, a2 }
} }
fn check3_shout<'e0>(a0: &'e0 str) -> std::string::String { wordbook::shout(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs3_shout(text: *mut u8, text_len: usize) -> *mut c_void { unsafe {
    let r = wordbook::shout(super_text(text, text_len));
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Book(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<wordbook::Book>()) }) }
fn check4_new<>() -> wordbook::Book { <wordbook::Book>::new() }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs4_new() -> *mut c_void { unsafe {
    let r = <wordbook::Book>::new();
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R5 { a0: bool, a1: *mut c_void, a2: u32, a3: usize, a4: u64 }
fn check5_load<'e0>(a0: &'e0 str) -> std::result::Result<wordbook::Book, wordbook::LoadError> { <wordbook::Book>::load(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs5_load(text: *mut u8, text_len: usize) -> R5 { unsafe {
    let r = <wordbook::Book>::load(super_text(text, text_len));
    let (a0, a1, a2, a3, a4) = match r { Ok(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2, 0, 0, 0) }, Err(v1) => { let (v7, v8, v9) = match v1 { wordbook::LoadError::Empty => (0, 0, 0), wordbook::LoadError::BadCount { line: v3 } => { let v4 = v3; (1, v4, 0) }, wordbook::LoadError::TooLong(v5) => { let v6 = v5; (2, 0, v6) } }; (false, std::ptr::dangling_mut::<u8>().cast(), v7, v8, v9) } }; R5 { a0, a1, a2, a3, a4 }
} }
fn check6_add<'e0, 'e1>(a0: &'e0 mut wordbook::Book, a1: &'e1 str) -> u32 { <wordbook::Book>::add(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs6_add(me_0: *mut c_void, word: *mut u8, word_len: usize) -> u32 { unsafe {
    let r = <wordbook::Book>::add(&mut *me_0.cast::<wordbook::Book>(), super_text(word, word_len));
    let a0 = r; a0
} }
fn check7_add_all<'e0, 'e1, 'e2, 'e3>(a0: &'e0 mut wordbook::Book, a1: &'e1 str, a2: &'e2 (dyn wordbook::Filter + 'e3)) -> () { <wordbook::Book>::add_all(a0, a1, a2) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs7_add_all(me_0: *mut c_void, text: *mut u8, text_len: usize, filter: *mut c_void, filter_keep: extern "C" fn(*mut c_void, *const u8, usize) -> bool) { unsafe {
    struct Given7_filter { c: *mut c_void, filter_keep: extern "C" fn(*mut c_void, *const u8, usize) -> bool }
    impl wordbook::Filter for Given7_filter {
        fn keep(&self, p0: &str) -> bool { (self.filter_keep)(self.c, p0.as_ptr(), p0.len()) }
    }
    let r = <wordbook::Book>::add_all(&mut *me_0.cast::<wordbook::Book>(), super_text(text, text_len), &Given7_filter { c: filter, filter_keep });
    
} }
fn check8_len<'e0>(a0: &'e0 wordbook::Book) -> usize { <wordbook::Book>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs8_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <wordbook::Book>::len(&*me_0.cast::<wordbook::Book>());
    let a0 = r; a0
} }
#[repr(C)]
pub struct R9 { a0: bool, a1: u32 }
fn check9_count<'e0, 'e1>(a0: &'e0 wordbook::Book, a1: &'e1 str) -> std::option::Option<u32> { <wordbook::Book>::count(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs9_count(me_0: *mut c_void, word: *mut u8, word_len: usize) -> R9 { unsafe {
    let r = <wordbook::Book>::count(&*me_0.cast::<wordbook::Book>(), super_text(word, word_len));
    let (a0, a1) = match r { Some(v1) => { let v2 = v1; (true, v2) }, None => (false, 0) }; R9 { a0, a1 }
} }
#[repr(C)]
pub struct R10 { a0: bool, a1: *mut u8, a2: usize }
fn check10_longest<'k1>(a0: &'k1 wordbook::Book) -> std::option::Option<&'k1 str> { <wordbook::Book>::longest(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs10_longest(me_0: *mut c_void) -> R10 { unsafe {
    let r = <wordbook::Book>::longest(&*me_0.cast::<wordbook::Book>());
    let (a0, a1, a2) = match r { Some(v1) => { let (v3, v4) = { let v2 = v1; (v2.as_ptr().cast_mut(), v2.len()) }; (true, v3, v4) }, None => (false, std::ptr::dangling_mut::<u8>(), 0) }; R10 { a0, a1, a2 }
} }
fn check11_iter<'k1>(a0: &'k1 wordbook::Book) -> wordbook::Iter<'k1> { <wordbook::Book>::iter(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs11_iter(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <wordbook::Book>::iter(&*me_0.cast::<wordbook::Book>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
fn check12_each<'e0>(a0: &'e0 wordbook::Book, a1: &mut dyn FnMut(&str, u32) -> ()) -> () { <wordbook::Book>::each(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs12_each(me_0: *mut c_void, f: *mut c_void, f_call: extern "C" fn(*mut c_void, *const u8, usize, u32)) { unsafe {
    let r = <wordbook::Book>::each(&*me_0.cast::<wordbook::Book>(), move |p0: &str, p1: u32| f_call(f, p0.as_ptr(), p0.len(), p1));
    
} }
fn check13_merge<'e0>(a0: &'e0 mut wordbook::Book, a1: wordbook::Book) -> () { <wordbook::Book>::merge(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs13_merge(me_0: *mut c_void, other_0: *mut c_void) { unsafe {
    let r = <wordbook::Book>::merge(&mut *me_0.cast::<wordbook::Book>(), *Box::from_raw(other_0.cast::<wordbook::Book>()));
    
} }
fn check14_note<'e0>(a0: &'e0 mut wordbook::Book, a1: std::string::String) -> () { <wordbook::Book>::note(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs14_note(me_0: *mut c_void, word_0: *mut c_void) { unsafe {
    let r = <wordbook::Book>::note(&mut *me_0.cast::<wordbook::Book>(), *Box::from_raw(word_0.cast::<std::string::String>()));
    
} }
fn check15_clone<'e0>(a0: &'e0 wordbook::Book) -> wordbook::Book { <wordbook::Book as Clone>::clone(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs15_clone(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <wordbook::Book as Clone>::clone(&*me_0.cast::<wordbook::Book>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_String(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::string::String>()) }) }
fn check16_new<>() -> std::string::String { <std::string::String>::new() }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs16_new() -> *mut c_void { unsafe {
    let r = <std::string::String>::new();
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R17 { a0: *mut u8, a1: usize }
fn check17_as_str<'c0>(a0: &'c0 std::string::String) -> &'c0 str { <std::string::String>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs17_as_str(me_0: *mut c_void) -> R17 { unsafe {
    let r = <std::string::String>::as_str(&*me_0.cast::<std::string::String>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R17 { a0, a1 }
} }
fn check18_len<'e0>(a0: &'e0 std::string::String) -> usize { <std::string::String>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs18_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <std::string::String>::len(&*me_0.cast::<std::string::String>());
    let a0 = r; a0
} }
fn check19_clone<'e0>(a0: &'e0 std::string::String) -> std::string::String { <std::string::String as Clone>::clone(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs19_clone(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <std::string::String as Clone>::clone(&*me_0.cast::<std::string::String>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Iter(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<wordbook::Iter<'static>>()) }) }
#[repr(C)]
pub struct R20 { a0: bool, a1: *mut u8, a2: usize, a3: u32 }
fn check20_next<'e0, 'k1>(a0: &'e0 mut wordbook::Iter<'k1>) -> std::option::Option<(&'k1 str, u32)> { <wordbook::Iter<'_> as Iterator>::next(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs20_next(me_0: *mut c_void) -> R20 { unsafe {
    let r = <wordbook::Iter<'static> as Iterator>::next(&mut *me_0.cast::<wordbook::Iter<'static>>());
    let (a0, a1, a2, a3) = match r { Some(v1) => { let (v8, v9, v10) = { let (v2, v3) = v1; { let (v5, v6) = { let v4 = v2; (v4.as_ptr().cast_mut(), v4.len()) }; let v7 = v3; (v5, v6, v7) } }; (true, v8, v9, v10) }, None => (false, std::ptr::dangling_mut::<u8>(), 0, 0) }; R20 { a0, a1, a2, a3 }
} }
#[repr(C)]
pub struct R21 { a0: u32, a1: u32 }
fn check21_clone<'e0>(a0: &'e0 wordbook::Span) -> wordbook::Span { <wordbook::Span as Clone>::clone(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs21_clone(me_0: u32, me_1: u32) -> R21 { unsafe {
    let r = <wordbook::Span as Clone>::clone(&{ wordbook::Span { start: me_0, end: me_1 } });
    let (a0, a1) = match r { wordbook::Span { start: v1, end: v2 } => { let v3 = v1; let v4 = v2; (v3, v4) } }; R21 { a0, a1 }
} }
