// The stand-in has a lifetime, so Rust's `'static` functions refuse it. `1`: the hole, `2`: the fix
use std::{any::Any, cell::RefCell, marker::PhantomData};
thread_local!{ static KEPT: RefCell<Option<Box<dyn Any>>> = RefCell::new(None); }
fn stash<T: 'static>(t: T) { KEPT.with(|k| *k.borrow_mut() = Some(Box::new(t))) }
#[cfg(one)] struct In(u64); #[cfg(one)] fn save(x: In) { stash(x) }
#[cfg(not(one))] struct In<'c>(u64, PhantomData<Cell2<'c>>); #[cfg(not(one))] type Cell2<'c> = std::cell::Cell<&'c ()>; #[cfg(not(one))] fn save<'c>(x: In<'c>) { stash(x) }
fn main() {}
