//! A strategy has no authority to introduce a type identity, a caller fact
//! or a projection. Rejection must work even without a Foundation image.
use proverb_core::chapter13::{
    Program, Ty,
    coerce::{At, propose},
    kernel::Kernel,
    new_store,
};

#[test]
fn missing_library_does_not_supply_a_route() {
    let mut store = new_store();
    let program = Program::default();
    let kernel = Kernel::new(&mut store, &program);
    let mut cx = At {
        store: &mut store,
        kernel: &kernel,
        module: None,
        equal: &[],
        known: &[],
    };
    assert_eq!(propose(&mut cx, &Ty::Char, &Ty::Bool), None);
    assert_eq!(propose(&mut cx, &Ty::Bool, &Ty::Bool), None);
}
