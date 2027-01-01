mod area;
pub mod side;
pub use self::area::Area;

/// A square with a side of `n`.
///
/// Needs:
/// - `n <= 1000`
pub(crate) fn square(n: u32) -> Area {
    Area::new(n.wrapping_mul(n))
}
