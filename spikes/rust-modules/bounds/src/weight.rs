//! A trait of the crate's own, in Rust.

pub trait Weight {
    fn weight(&self) -> u32;
}

impl Weight for u8 {
    fn weight(&self) -> u32 {
        u32::from(*self)
    }
}

/// Rust that asks for the trait, of Proverb's types too.
pub fn twice<T: Weight>(x: &T) -> u32 {
    x.weight().saturating_mul(2)
}
