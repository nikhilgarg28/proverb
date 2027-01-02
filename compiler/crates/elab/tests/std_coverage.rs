//! Build and check every standard declaration together through the same
//! path that creates a stored library. No exclusions or expectation file.
use proverb_core::chapter13 as c;
use proverb_resolve::{PackageSource, resolve, with_std_for_target};
use proverb_target::{AsmArch, Endian, PointerWidth, Target};

fn every_standard_declaration_checks(target: Target) {
    let sources = PackageSource::from_example("fn main() {}");
    let resolved = resolve(with_std_for_target(sources, target));
    assert_eq!(resolved.errors(), 0, "the standard library resolves");
    let checked = proverb_types::check_for_target(&resolved, 1, true, target);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut st = c::new_store();
    let (library, ..) = proverb_elab::from_source::std_library(&mut st, &resolved, &checked, 0)
        .unwrap_or_else(|e| panic!("{target:?}: {e}"));
    assert_eq!(library.pointer_width, Some(target.pointer_width.bits()));
    assert!(!library.bodies.is_empty());
    // The receiver fixes these indices. The implementation retains them
    // even though the proof of equality over snapshots takes no key.
    for (receiver, count) in [("std::lifetime::Alive", 1), ("foundation::perm::Share", 2)] {
        let law = library.impls.iter().find(|i| {
            i.r#trait == "foundation::perm::Fungible"
                && matches!(&i.ty, c::Ty::Named { name, .. } if name == receiver)
        });
        assert_eq!(law.map(|i| i.indices.len()), Some(count), "{receiver}");
    }
}

#[test]
fn every_standard_declaration_checks_with_32_bit_pointers() {
    every_standard_declaration_checks(Target::host().with_pointer_width(PointerWidth::W32));
}

/// With 64-bit pointers the library has the asm code of one architecture.
fn checks_with_asm(arch: AsmArch) {
    let shape = Target::host().with_pointer_width(PointerWidth::W64);
    let target = shape.with_endian(Endian::Little).with_asm(Some(arch));
    every_standard_declaration_checks(target);
}

#[test]
fn every_standard_declaration_checks_for_x86_64() {
    checks_with_asm(AsmArch::X86_64);
}

#[test]
fn every_standard_declaration_checks_for_aarch64() {
    checks_with_asm(AsmArch::Aarch64);
}

#[test]
fn every_standard_declaration_checks_for_riscv64() {
    checks_with_asm(AsmArch::Riscv64);
}
