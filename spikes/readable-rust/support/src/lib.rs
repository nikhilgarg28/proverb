//! What generated Rust uses of Proverb's `std` that Rust's `std` lacks.
//!
//! The containers are Rust's own, so generated code can hand them to any
//! crate. In Proverb an allocation that fails gives the value back.

/// `Vec::push` that gives the element back when there is no memory.
pub trait TryPush<T> {
    fn try_push(&mut self, x: T) -> Result<(), T>;

    fn try_extend_from_slice(&mut self, xs: &[T]) -> Result<(), ()>
    where
        T: Clone;
}

impl<T> TryPush<T> for Vec<T> {
    fn try_push(&mut self, x: T) -> Result<(), T> {
        if self.try_reserve(1).is_err() {
            return Err(x);
        }
        self.push(x);
        Ok(())
    }

    fn try_extend_from_slice(&mut self, xs: &[T]) -> Result<(), ()>
    where
        T: Clone,
    {
        self.try_reserve(xs.len()).map_err(|_| ())?;
        self.extend_from_slice(xs);
        Ok(())
    }
}

/// `Box::new`. Rust has no stable form that can fail, and ends the program.
pub fn try_box<T>(x: T) -> Result<Box<T>, T> {
    Ok(Box::new(x))
}

pub type TestFailure = &'static str;

pub fn expect(holds: bool) -> Result<(), TestFailure> {
    if holds { Ok(()) } else { Err("the test expected otherwise") }
}

/// `Iterator::count` that says when there are more than a `usize` counts.
pub trait CheckedCount: Iterator + Sized {
    fn checked_count(mut self) -> Option<usize> {
        let mut n = 0usize;
        while self.next().is_some() {
            n = n.checked_add(1)?;
        }
        Some(n)
    }
}

impl<I: Iterator> CheckedCount for I {}
