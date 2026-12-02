use proverb_resolve::{PackageSource, resolve};
use proverb_target::{PointerWidth, Target};
use proverb_types::{check, check_for_target};
fn errors(text: &str) -> String {
    let r = resolve(PackageSource::from_example(text));
    assert_eq!(r.errors(), 0, "{}", r.render());
    check(&r, 1).render(&r)
}
#[test]
fn components_and_declaration_identity_control_comparisons() {
    assert!(errors("fn f(a: [bool; 0], b: [bool; 0]) -> bool { a < b }").is_empty());
    assert!(
        errors("struct NoEq {} fn f(a: [NoEq; 0], b: [NoEq; 0]) -> bool { a == b }")
            .contains("P0206")
    );
    assert!(
        errors("struct NoEq {} fn f() -> bool { let a: Option<NoEq> = None; a == a }")
            .contains("P0206")
    );
    assert!(errors("fn f(a: Option<bool>, b: Option<bool>) -> bool { a < b }").is_empty());
    assert!(errors("trait PartialEq {} struct S {} impl PartialEq for S {} fn f(a: S, b: S) -> bool { a == b }").contains("P0206"));
    assert!(errors("use std::cmp::PartialEq as Equal; struct S {} impl Equal for S { fn eq(&self, other: &Self) -> bool { true } } fn f(a: S, b: S) -> bool { a == b }").is_empty());
}
#[test]
fn pointer_width_changes_bounds_without_changing_type_identity() {
    let r = resolve(PackageSource::from_example(
        "fn u() -> usize { 4294967296usize } fn i() -> isize { -2147483649isize } fn z() -> usize { -0usize }",
    ));
    for (width, expected) in [(PointerWidth::W32, 3), (PointerWidth::W64, 1)] {
        let t = Target {
            pointer_width: width,
            ..Target::host()
        };
        let c = check_for_target(&r, 1, true, t);
        assert_eq!(c.errors(), expected, "{}", c.render(&r));
    }
}

#[test]
fn integer_methods_use_declared_signatures() {
    assert!(errors("fn f() -> u16 { u16::from_le_bytes([1u8, 2u8]) }").is_empty());
    assert!(errors("fn f() -> u16 { u16::from_le_bytes([1u8, 2u8, 3u8, 4u8]) }").contains("P0200"));
    assert!(errors("fn f() -> i16 { u16::from_le_bytes([1u8, 2u8]) }").contains("P0200"));
    assert!(errors("trait Halve { fn halve(self) -> Self; } impl Halve for u32 { fn halve(self) -> u32 { self / 2u32 } } fn quarter(n: u32) -> u32 { n.halve().halve() }").is_empty());
    assert!(errors("fn f(x: u8) -> Option<u8> { x.checked_shl(8u32) }").is_empty());
    assert!(errors("fn f(x: i8) -> u32 { x.leading_zeros() }").is_empty());
    assert!(errors("fn f(x: u8) -> u8 { x.saturating_shl(1u32) }").contains("P0203"));
    assert!(errors("fn f(x: u8) -> u8 { x.saturating_shr(1u32) }").contains("P0203"));
    assert!(errors("fn f(x: u8) -> u8 { x.wrapping_shl(1u8) }").contains("P0200"));
    assert!(errors("fn f(x: u8) -> u8 { x.leading_zeros() }").contains("P0200"));
}
