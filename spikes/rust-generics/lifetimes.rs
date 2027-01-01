#![allow(dead_code)]
use std::{fmt::Display, any::Any, marker::PhantomData, sync::Mutex};
pub struct View<'k>(u64, PhantomData<&'k ()>); // a program type that borrows
impl Display for View<'_> { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("v") } }
impl Default for View<'_> { fn default() -> Self { View(0, PhantomData) } }
impl Drop for View<'_> { fn drop(&mut self) {} }
static HOOK: Mutex<Option<fn() -> String>> = Mutex::new(None);
fn erase<'a, T: Display>(t: &'a T) -> Box<dyn Display + 'a> { Box::new(t) }
fn hide<'a, T: Display + 'a>(t: T) -> Box<dyn Display + 'a> { Box::new(t) }
fn keep<T: Any + Send>(t: T) { std::mem::forget(Box::new(t)) }
fn spawn<T: Display + Send + 'static>(t: T) { std::thread::spawn(move || t.to_string()); }
fn scoped<T: Display + Sync>(t: &T) { std::thread::scope(|s| { s.spawn(|| t.to_string()); }) }
fn make<T: Default + Display>() -> String { T::default().to_string() }
fn register<T: Default + Display>() { *HOOK.lock().unwrap() = Some(make::<T>); }
// what the bridge declares: exactly the lifetimes and the order that Proverb is told
