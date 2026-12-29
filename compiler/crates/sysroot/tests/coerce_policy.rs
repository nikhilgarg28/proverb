//! Exhaust the policy's finite input. Use the stored library, just as
//! a downstream package does, to catch a missing or opaque definition.
use proverb_core::chapter13::{
    kernel::Admission,
    terms::{Terms, View, mk},
};

#[test]
fn foundation_suggests_the_first_available_coercion_step() {
    let lib = proverb_sysroot::ensure(proverb_target::Target::host(), &mut |_| {}).unwrap();
    let mut store = lib.new_store();
    let kernel =
        Admission::new_waiting(&mut store, &lib.program, lib.base(), &Default::default()).finish();
    let policy = mk::c(&mut store, "foundation::mem::coerce_step", &[]);
    for mask in 0u32..128 {
        let args = std::array::from_fn::<_, 7, _>(|i| {
            let b = if mask & (1 << i) == 0 {
                "Bool.false"
            } else {
                "Bool.true"
            };
            mk::c(&mut store, b, &[])
        });
        let call = mk::apps(&mut store, policy, args);
        let row = kernel
            .whnf(&mut store, &[], &call)
            .expect("coercion policy");
        let View::Nat { n } = store.tm_view(row) else {
            panic!("no row for {mask}")
        };
        let first = if mask == 0 {
            0
        } else {
            mask.trailing_zeros() + 1
        };
        assert_eq!(n.number(), Some(first.into()), "mask {mask:07b}");
    }
}
