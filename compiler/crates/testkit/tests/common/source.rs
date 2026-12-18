//! Run source cases through the same prefix, elaboration and checked
//! erasure as the compiler. The observation harness also reads wide
//! integers, which are outside the host executable ABI.
use proverb_erase::chapter13::{Specialization, erase_with};
use proverb_target::Target;
use proverb_testkit::checked;

/// Check once. Exercise the two extreme representation choices on exactly
/// the same proofs and types.
pub fn compare(source: &str, expected: &str, portable_int128: bool) {
    compare_with(source, expected, portable_int128, |_| ());
}

pub fn compare_with(
    source: &str,
    expected: &str,
    portable_int128: bool,
    inspect: impl Fn(&proverb_erase::Program),
) {
    let target = Target::host();
    checked::with_program(source, target, |checked, main| {
        let p = checked.program();
        // the host's root: `main`, or the entry that passes it its roots
        let main = checked::host_root(p, &main);
        let (_, sig) = p.fns.iter().find(|(n, _)| *n == main).expect("root main");
        assert!(!sig.c_abi && !sig.erased && sig.intrinsic.is_none());
        assert!(p.bodies.iter().any(|(n, _)| *n == main));
        proverb_codegen::validate_entry_roots(sig, "a test entry").unwrap();
        for policy in [
            Specialization::AlwaysShare,
            Specialization::AlwaysSpecialize,
        ] {
            let mut ir = erase_with(&checked, target, policy, 1).unwrap();
            inspect(&ir);
            // The C and native observation harnesses use the name main.
            // References in linked IR are dense IDs and remain unchanged.
            let entry = ir
                .functions
                .iter_mut()
                .find(|f| f.name == main)
                .expect("runtime main");
            entry.name = "main".into();
            for optimize in [false, true] {
                for (backend, observed) in [
                    ("C", proverb_testkit::run_ir_c(&ir, optimize, true)),
                    (
                        "Cranelift",
                        proverb_testkit::run_ir_native(&ir, optimize, false),
                    ),
                    ("LLVM", proverb_testkit::run_ir_native(&ir, optimize, true)),
                ] {
                    assert_eq!(
                        observed.unwrap(),
                        expected,
                        "{backend}, {policy:?}, optimized={optimize}"
                    );
                }
                if portable_int128 {
                    assert_eq!(
                        proverb_testkit::run_ir_c_portable(&ir, optimize, true).unwrap(),
                        expected,
                        "portable C, {policy:?}, optimized={optimize}"
                    );
                }
            }
        }
    })
    .unwrap()
}
