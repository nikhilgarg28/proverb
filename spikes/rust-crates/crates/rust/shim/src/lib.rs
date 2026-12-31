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
fn check1_is_match<'e0, 'e1>(a0: &'e0 regex::Regex, a1: &'e1 str) -> bool { crates_rust::is_match(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs1_is_match(re_0: *mut c_void, text: *mut u8, text_len: usize) -> bool { unsafe {
    let r = crates_rust::is_match(&*re_0.cast::<regex::Regex>(), super_text(text, text_len));
    let a0 = r; a0
} }
fn check2_owned<'e0>(a0: &'e0 str) -> std::string::String { crates_rust::owned(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs2_owned(text: *mut u8, text_len: usize) -> *mut c_void { unsafe {
    let r = crates_rust::owned(super_text(text, text_len));
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R3 { a0: bool, a1: *mut c_void, a2: *mut c_void }
fn check3_parse<'e0>(a0: &'e0 str) -> std::result::Result<serde_json::Value, serde_json::Error> { crates_rust::parse(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs3_parse(text: *mut u8, text_len: usize) -> R3 { unsafe {
    let r = crates_rust::parse(super_text(text, text_len));
    let (a0, a1, a2) = match r { Ok(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2, std::ptr::dangling_mut::<u8>().cast()) }, Err(v1) => { let v3 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (false, std::ptr::dangling_mut::<u8>().cast(), v3) } }; R3 { a0, a1, a2 }
} }
fn check4_point<>(a0: i64, a1: i64) -> serde_json::Value { crates_rust::point(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs4_point(x_0: i64, y_0: i64) -> *mut c_void { unsafe {
    let r = crates_rust::point(x_0, y_0);
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
fn check5_same<'e0, 'e1>(a0: &'e0 str, a1: &'e1 str) -> bool { crates_rust::same(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs5_same(a: *mut u8, a_len: usize, b: *mut u8, b_len: usize) -> bool { unsafe {
    let r = crates_rust::same(super_text(a, a_len), super_text(b, b_len));
    let a0 = r; a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Counts(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::collections::HashMap<std::string::String, u32>>()) }) }
fn check6_new<>() -> std::collections::HashMap<std::string::String, u32> { <std::collections::HashMap<std::string::String, u32>>::new() }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs6_new() -> *mut c_void { unsafe {
    let r = <std::collections::HashMap<std::string::String, u32>>::new();
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
fn check7_len<'e0>(a0: &'e0 std::collections::HashMap<std::string::String, u32>) -> usize { <std::collections::HashMap<std::string::String, u32>>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs7_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <std::collections::HashMap<std::string::String, u32>>::len(&*me_0.cast::<std::collections::HashMap<std::string::String, u32>>());
    let a0 = r; a0
} }
#[repr(C)]
pub struct R8 { a0: bool, a1: u32 }
fn check8_get<'c0, 'e1>(a0: &'c0 std::collections::HashMap<std::string::String, u32>, a1: &'e1 str) -> std::option::Option<&'c0 u32> { <std::collections::HashMap<std::string::String, u32>>::get::<str>(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs8_get(me_0: *mut c_void, k: *mut u8, k_len: usize) -> R8 { unsafe {
    let r = <std::collections::HashMap<std::string::String, u32>>::get::<str>(&*me_0.cast::<std::collections::HashMap<std::string::String, u32>>(), super_text(k, k_len));
    let (a0, a1) = match r { Some(v1) => { let v2 = (*v1); (true, v2) }, None => (false, 0) }; R8 { a0, a1 }
} }
#[repr(C)]
pub struct R9 { a0: bool, a1: u32 }
fn check9_insert<'e0>(a0: &'e0 mut std::collections::HashMap<std::string::String, u32>, a1: std::string::String, a2: u32) -> std::option::Option<u32> { <std::collections::HashMap<std::string::String, u32>>::insert(a0, a1, a2) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs9_insert(me_0: *mut c_void, k_0: *mut c_void, v_0: u32) -> R9 { unsafe {
    let r = <std::collections::HashMap<std::string::String, u32>>::insert(&mut *me_0.cast::<std::collections::HashMap<std::string::String, u32>>(), *Box::from_raw(k_0.cast::<std::string::String>()), v_0);
    let (a0, a1) = match r { Some(v1) => { let v2 = v1; (true, v2) }, None => (false, 0) }; R9 { a0, a1 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Regex(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<regex::Regex>()) }) }
#[repr(C)]
pub struct R10 { a0: bool, a1: *mut c_void, a2: *mut c_void }
fn check10_new<'e0>(a0: &'e0 str) -> std::result::Result<regex::Regex, regex::Error> { <regex::Regex>::new(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs10_new(re: *mut u8, re_len: usize) -> R10 { unsafe {
    let r = <regex::Regex>::new(super_text(re, re_len));
    let (a0, a1, a2) = match r { Ok(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2, std::ptr::dangling_mut::<u8>().cast()) }, Err(v1) => { let v3 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (false, std::ptr::dangling_mut::<u8>().cast(), v3) } }; R10 { a0, a1, a2 }
} }
fn check11_is_match<'e0, 'e1>(a0: &'e0 regex::Regex, a1: &'e1 str) -> bool { <regex::Regex>::is_match(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs11_is_match(me_0: *mut c_void, haystack: *mut u8, haystack_len: usize) -> bool { unsafe {
    let r = <regex::Regex>::is_match(&*me_0.cast::<regex::Regex>(), super_text(haystack, haystack_len));
    let a0 = r; a0
} }
#[repr(C)]
pub struct R12 { a0: bool, a1: *mut c_void }
fn check12_find<'e0, 'k1>(a0: &'e0 regex::Regex, a1: &'k1 str) -> std::option::Option<regex::Match<'k1>> { <regex::Regex>::find(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs12_find(me_0: *mut c_void, haystack: *mut u8, haystack_len: usize) -> R12 { unsafe {
    let r = <regex::Regex>::find(&*me_0.cast::<regex::Regex>(), super_text(haystack, haystack_len));
    let (a0, a1) = match r { Some(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R12 { a0, a1 }
} }
fn check13_find_iter<'k1, 'k2>(a0: &'k1 regex::Regex, a1: &'k2 str) -> regex::Matches<'k1, 'k2> { <regex::Regex>::find_iter(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs13_find_iter(me_0: *mut c_void, haystack: *mut u8, haystack_len: usize) -> *mut c_void { unsafe {
    let r = <regex::Regex>::find_iter(&*me_0.cast::<regex::Regex>(), super_text(haystack, haystack_len));
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
fn check14_replace_all<'e0, 'k1, 'e2>(a0: &'e0 regex::Regex, a1: &'k1 str, a2: &'e2 str) -> std::borrow::Cow<'k1, str> { <regex::Regex>::replace_all::<&'_ str>(a0, a1, a2) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs14_replace_all(me_0: *mut c_void, haystack: *mut u8, haystack_len: usize, rep: *mut u8, rep_len: usize) -> *mut c_void { unsafe {
    let r = <regex::Regex>::replace_all::<&'static str>(&*me_0.cast::<regex::Regex>(), super_text(haystack, haystack_len), super_text(rep, rep_len));
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R15 { a0: *mut u8, a1: usize }
fn check15_as_str<'c0>(a0: &'c0 regex::Regex) -> &'c0 str { <regex::Regex>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs15_as_str(me_0: *mut c_void) -> R15 { unsafe {
    let r = <regex::Regex>::as_str(&*me_0.cast::<regex::Regex>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R15 { a0, a1 }
} }
fn check16_to_string<'e0>(a0: &'e0 regex::Regex) -> std::string::String { <regex::Regex as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs16_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <regex::Regex as ToString>::to_string(&*me_0.cast::<regex::Regex>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Value(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<serde_json::Value>()) }) }
#[repr(C)]
pub struct R17 { a0: bool, a1: *mut c_void }
fn check17_get<'k1, 'e1>(a0: &'k1 serde_json::Value, a1: &'e1 str) -> std::option::Option<&'k1 serde_json::Value> { <serde_json::Value>::get::<&'_ str>(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs17_get(me_0: *mut c_void, index: *mut u8, index_len: usize) -> R17 { unsafe {
    let r = <serde_json::Value>::get::<&'static str>(&*me_0.cast::<serde_json::Value>(), super_text(index, index_len));
    let (a0, a1) = match r { Some(v1) => { let v2 = (v1 as *const serde_json::Value).cast_mut().cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R17 { a0, a1 }
} }
#[repr(C)]
pub struct R18 { a0: bool, a1: *mut c_void }
fn check18_get<'k1, 'e1>(a0: &'k1 serde_json::Value, a1: &'e1 str) -> std::option::Option<&'k1 serde_json::Value> { <serde_json::Value>::get::<&'_ str>(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs18_get(me_0: *mut c_void, index: *mut u8, index_len: usize) -> R18 { unsafe {
    let r = <serde_json::Value>::get::<&'static str>(&*me_0.cast::<serde_json::Value>(), super_text(index, index_len));
    let (a0, a1) = match r { Some(v1) => { let v2 = (v1 as *const serde_json::Value).cast_mut().cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R18 { a0, a1 }
} }
#[repr(C)]
pub struct R19 { a0: bool, a1: *mut c_void }
fn check19_get<'k1>(a0: &'k1 serde_json::Value, a1: usize) -> std::option::Option<&'k1 serde_json::Value> { <serde_json::Value>::get::<usize>(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs19_get_usize(me_0: *mut c_void, index_0: usize) -> R19 { unsafe {
    let r = <serde_json::Value>::get::<usize>(&*me_0.cast::<serde_json::Value>(), index_0);
    let (a0, a1) = match r { Some(v1) => { let v2 = (v1 as *const serde_json::Value).cast_mut().cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R19 { a0, a1 }
} }
#[repr(C)]
pub struct R20 { a0: bool, a1: *mut c_void }
fn check20_get<'k1>(a0: &'k1 serde_json::Value, a1: usize) -> std::option::Option<&'k1 serde_json::Value> { <serde_json::Value>::get::<usize>(a0, a1) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs20_get_usize(me_0: *mut c_void, index_0: usize) -> R20 { unsafe {
    let r = <serde_json::Value>::get::<usize>(&*me_0.cast::<serde_json::Value>(), index_0);
    let (a0, a1) = match r { Some(v1) => { let v2 = (v1 as *const serde_json::Value).cast_mut().cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R20 { a0, a1 }
} }
#[repr(C)]
pub struct R21 { a0: bool, a1: *mut u8, a2: usize }
fn check21_as_str<'k1>(a0: &'k1 serde_json::Value) -> std::option::Option<&'k1 str> { <serde_json::Value>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs21_as_str(me_0: *mut c_void) -> R21 { unsafe {
    let r = <serde_json::Value>::as_str(&*me_0.cast::<serde_json::Value>());
    let (a0, a1, a2) = match r { Some(v1) => { let (v3, v4) = { let v2 = v1; (v2.as_ptr().cast_mut(), v2.len()) }; (true, v3, v4) }, None => (false, std::ptr::dangling_mut::<u8>(), 0) }; R21 { a0, a1, a2 }
} }
#[repr(C)]
pub struct R22 { a0: bool, a1: *mut u8, a2: usize }
fn check22_as_str<'k1>(a0: &'k1 serde_json::Value) -> std::option::Option<&'k1 str> { <serde_json::Value>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs22_as_str(me_0: *mut c_void) -> R22 { unsafe {
    let r = <serde_json::Value>::as_str(&*me_0.cast::<serde_json::Value>());
    let (a0, a1, a2) = match r { Some(v1) => { let (v3, v4) = { let v2 = v1; (v2.as_ptr().cast_mut(), v2.len()) }; (true, v3, v4) }, None => (false, std::ptr::dangling_mut::<u8>(), 0) }; R22 { a0, a1, a2 }
} }
#[repr(C)]
pub struct R23 { a0: bool, a1: i64 }
fn check23_as_i64<'e0>(a0: &'e0 serde_json::Value) -> std::option::Option<i64> { <serde_json::Value>::as_i64(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs23_as_i64(me_0: *mut c_void) -> R23 { unsafe {
    let r = <serde_json::Value>::as_i64(&*me_0.cast::<serde_json::Value>());
    let (a0, a1) = match r { Some(v1) => { let v2 = v1; (true, v2) }, None => (false, 0) }; R23 { a0, a1 }
} }
#[repr(C)]
pub struct R24 { a0: bool, a1: i64 }
fn check24_as_i64<'e0>(a0: &'e0 serde_json::Value) -> std::option::Option<i64> { <serde_json::Value>::as_i64(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs24_as_i64(me_0: *mut c_void) -> R24 { unsafe {
    let r = <serde_json::Value>::as_i64(&*me_0.cast::<serde_json::Value>());
    let (a0, a1) = match r { Some(v1) => { let v2 = v1; (true, v2) }, None => (false, 0) }; R24 { a0, a1 }
} }
#[repr(C)]
pub struct R25 { a0: bool, a1: u64 }
fn check25_as_f64<'e0>(a0: &'e0 serde_json::Value) -> std::option::Option<f64> { <serde_json::Value>::as_f64(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs25_as_f64(me_0: *mut c_void) -> R25 { unsafe {
    let r = <serde_json::Value>::as_f64(&*me_0.cast::<serde_json::Value>());
    let (a0, a1) = match r { Some(v1) => { let v2 = v1.to_bits(); (true, v2) }, None => (false, 0) }; R25 { a0, a1 }
} }
#[repr(C)]
pub struct R26 { a0: bool, a1: u64 }
fn check26_as_f64<'e0>(a0: &'e0 serde_json::Value) -> std::option::Option<f64> { <serde_json::Value>::as_f64(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs26_as_f64(me_0: *mut c_void) -> R26 { unsafe {
    let r = <serde_json::Value>::as_f64(&*me_0.cast::<serde_json::Value>());
    let (a0, a1) = match r { Some(v1) => { let v2 = v1.to_bits(); (true, v2) }, None => (false, 0) }; R26 { a0, a1 }
} }
fn check27_to_string<'e0>(a0: &'e0 serde_json::Value) -> std::string::String { <serde_json::Value as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs27_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <serde_json::Value as ToString>::to_string(&*me_0.cast::<serde_json::Value>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
fn check28_to_string<'e0>(a0: &'e0 serde_json::Value) -> std::string::String { <serde_json::Value as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs28_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <serde_json::Value as ToString>::to_string(&*me_0.cast::<serde_json::Value>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_String(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::string::String>()) }) }
fn check29_new<>() -> std::string::String { <std::string::String>::new() }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs29_new() -> *mut c_void { unsafe {
    let r = <std::string::String>::new();
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R30 { a0: *mut u8, a1: usize }
fn check30_as_str<'c0>(a0: &'c0 std::string::String) -> &'c0 str { <std::string::String>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs30_as_str(me_0: *mut c_void) -> R30 { unsafe {
    let r = <std::string::String>::as_str(&*me_0.cast::<std::string::String>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R30 { a0, a1 }
} }
fn check31_insert<'e0>(a0: &'e0 mut std::string::String, a1: usize, a2: char) -> () { <std::string::String>::insert(a0, a1, a2) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs31_insert(me_0: *mut c_void, idx_0: usize, ch_0: u32) { unsafe {
    let r = <std::string::String>::insert(&mut *me_0.cast::<std::string::String>(), idx_0, char::from_u32(ch_0).unwrap());
    
} }
fn check32_len<'e0>(a0: &'e0 std::string::String) -> usize { <std::string::String>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs32_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <std::string::String>::len(&*me_0.cast::<std::string::String>());
    let a0 = r; a0
} }
fn check33_to_string<'e0>(a0: &'e0 std::string::String) -> std::string::String { <std::string::String as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs33_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <std::string::String as ToString>::to_string(&*me_0.cast::<std::string::String>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R34 { a0: *mut u8, a1: usize }
fn check34_text<'c0>(a0: &'c0 std::string::String) -> &'c0 str { <std::string::String as std::ops::Deref>::deref(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs34_text(me_0: *mut c_void) -> R34 { unsafe {
    let r = <std::string::String as std::ops::Deref>::deref(&*me_0.cast::<std::string::String>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R34 { a0, a1 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Error(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<serde_json::Error>()) }) }
fn check35_line<'e0>(a0: &'e0 serde_json::Error) -> usize { <serde_json::Error>::line(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs35_line(me_0: *mut c_void) -> usize { unsafe {
    let r = <serde_json::Error>::line(&*me_0.cast::<serde_json::Error>());
    let a0 = r; a0
} }
fn check36_is_eof<'e0>(a0: &'e0 serde_json::Error) -> bool { <serde_json::Error>::is_eof(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs36_is_eof(me_0: *mut c_void) -> bool { unsafe {
    let r = <serde_json::Error>::is_eof(&*me_0.cast::<serde_json::Error>());
    let a0 = r; a0
} }
fn check37_to_string<'e0>(a0: &'e0 serde_json::Error) -> std::string::String { <serde_json::Error as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs37_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <serde_json::Error as ToString>::to_string(&*me_0.cast::<serde_json::Error>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_regex_Error(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<regex::Error>()) }) }
fn check38_to_string<'e0>(a0: &'e0 regex::Error) -> std::string::String { <regex::Error as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs38_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <regex::Error as ToString>::to_string(&*me_0.cast::<regex::Error>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Match(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<regex::Match<'static>>()) }) }
fn check39_start<'e0, 'k1>(a0: &'e0 regex::Match<'k1>) -> usize { <regex::Match<'_>>::start(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs39_start(me_0: *mut c_void) -> usize { unsafe {
    let r = <regex::Match<'static>>::start(&*me_0.cast::<regex::Match<'static>>());
    let a0 = r; a0
} }
fn check40_end<'e0, 'k1>(a0: &'e0 regex::Match<'k1>) -> usize { <regex::Match<'_>>::end(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs40_end(me_0: *mut c_void) -> usize { unsafe {
    let r = <regex::Match<'static>>::end(&*me_0.cast::<regex::Match<'static>>());
    let a0 = r; a0
} }
fn check41_len<'e0, 'k1>(a0: &'e0 regex::Match<'k1>) -> usize { <regex::Match<'_>>::len(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs41_len(me_0: *mut c_void) -> usize { unsafe {
    let r = <regex::Match<'static>>::len(&*me_0.cast::<regex::Match<'static>>());
    let a0 = r; a0
} }
#[repr(C)]
pub struct R42 { a0: *mut u8, a1: usize }
fn check42_as_str<'e0, 'k1>(a0: &'e0 regex::Match<'k1>) -> &'k1 str { <regex::Match<'_>>::as_str(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs42_as_str(me_0: *mut c_void) -> R42 { unsafe {
    let r = <regex::Match<'static>>::as_str(&*me_0.cast::<regex::Match<'static>>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R42 { a0, a1 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Matches(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<regex::Matches<'static, 'static>>()) }) }
#[repr(C)]
pub struct R43 { a0: bool, a1: *mut c_void }
fn check43_next<'e0, 'k1, 'k2>(a0: &'e0 mut regex::Matches<'k1, 'k2>) -> std::option::Option<regex::Match<'k2>> { <regex::Matches<'_, '_> as Iterator>::next(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs43_next(me_0: *mut c_void) -> R43 { unsafe {
    let r = <regex::Matches<'static, 'static> as Iterator>::next(&mut *me_0.cast::<regex::Matches<'static, 'static>>());
    let (a0, a1) = match r { Some(v1) => { let v2 = Box::into_raw(Box::new(v1)).cast::<c_void>(); (true, v2) }, None => (false, std::ptr::dangling_mut::<u8>().cast()) }; R43 { a0, a1 }
} }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free_Cow_str(x: *mut c_void) { drop(unsafe { Box::from_raw(x.cast::<std::borrow::Cow<'static, str>>()) }) }
fn check44_to_string<'e0, 'k1>(a0: &'e0 std::borrow::Cow<'k1, str>) -> std::string::String { <std::borrow::Cow<'_, str> as ToString>::to_string(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs44_to_string(me_0: *mut c_void) -> *mut c_void { unsafe {
    let r = <std::borrow::Cow<'static, str> as ToString>::to_string(&*me_0.cast::<std::borrow::Cow<'static, str>>());
    let a0 = Box::into_raw(Box::new(r)).cast::<c_void>(); a0
} }
#[repr(C)]
pub struct R45 { a0: *mut u8, a1: usize }
fn check45_text<'c0, 'k1>(a0: &'c0 std::borrow::Cow<'k1, str>) -> &'c0 str { <std::borrow::Cow<'_, str> as std::ops::Deref>::deref(a0) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rs45_text(me_0: *mut c_void) -> R45 { unsafe {
    let r = <std::borrow::Cow<'static, str> as std::ops::Deref>::deref(&*me_0.cast::<std::borrow::Cow<'static, str>>());
    let (a0, a1) = { let v1 = r; (v1.as_ptr().cast_mut(), v1.len()) }; R45 { a0, a1 }
} }
