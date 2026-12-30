//! A program is translated without the parts of the standard library that it
//! does not reach, so nobody's build would find what cannot be translated
//! there. This does, for every target that a library is made for.

use proverb_erase::chapter13::{Erasure, Specialization};

#[test]
fn all_of_the_standard_library_translates() {
    for target in proverb_sysroot::TARGETS {
        let program = "fn main() -> u32 { 0 }";
        let checked = proverb_testkit::checked::with_program(program, target, |checked, _| {
            let library = proverb_sysroot::ensure(target, &mut |w| eprintln!("{w}")).unwrap();
            for policy in [
                Specialization::AlwaysShare,
                Specialization::AlwaysSpecialize,
            ] {
                let plan = || Erasure::new(&checked, target, policy).unwrap();
                let all = plan().collect(0).unwrap_or_else(|e| panic!("{e:?}"));
                let own = plan().beside(library.kernel.as_deref()).collect(0).unwrap();
                assert!(own.functions.len() < all.functions.len() / 10);
                proverb_codegen::VerifiedProgram::new(all, 0).unwrap_or_else(|e| panic!("{e:?}"));
            }
        });
        checked.unwrap();
    }
}
