//! Rust's traits as bounds in Proverb: `repeats` is Proverb.

pub mod repeats;
pub mod weight;

#[cfg(test)]
mod tests {
    use crate::repeats::{Stone, heavier, repeats};

    #[test]
    fn a_trait_of_std() {
        assert_eq!(repeats(vec!["a", "b", "a", "a"]), 2);
        assert_eq!(repeats(Vec::<u32>::new()), 0);
    }

    #[test]
    fn a_trait_of_the_crate() {
        assert!(heavier(&9u8, &Stone { grams: 4 }));
        assert!(!heavier(&8u8, &Stone { grams: 4 }));
        assert!(heavier(&Stone { grams: 9 }, &Stone { grams: 4 }));
    }
}
