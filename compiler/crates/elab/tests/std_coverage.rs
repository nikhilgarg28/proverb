//! Build and check every standard declaration together through the same
//! path that creates a stored library. No exclusions or expectation file.
use proverb_core::chapter13 as c;
use proverb_resolve::{PackageSource, resolve, with_std_for_target};
use proverb_target::{PointerWidth, Target};

#[test]
fn every_standard_declaration_checks_at_each_pointer_width() {
    for pointer_width in [PointerWidth::W32, PointerWidth::W64] {
        let target = Target {
            pointer_width,
            ..Target::host()
        };
        let sources = PackageSource::from_example("fn main() {}");
        let resolved = resolve(with_std_for_target(sources, target));
        assert_eq!(resolved.errors(), 0, "the standard library resolves");
        let checked = proverb_types::check_for_target(&resolved, 1, true, target);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut st = c::new_store();
        let (library, ..) = proverb_elab::from_source::std_library(&mut st, &resolved, &checked, 0)
            .unwrap_or_else(|e| panic!("{pointer_width:?}: {e}"));
        assert_eq!(library.pointer_width, Some(pointer_width.bits()));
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
}
