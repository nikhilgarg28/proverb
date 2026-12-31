//! Slot construction uses ordinary checked Core, including for non-Copy T.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_target::Target;
use proverb_testkit::{checked, run_c, test_options};

#[test]
fn repeated_empty_slots_return_by_value() {
    // Return ownership of the array to the harness. No Proverb operation
    // to drop or finish a non-plain array is assumed here.
    let source = r#"
use std::heap::Slot;
struct Guard { n: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}
}
#[derive(!Discard)]
struct Ticket { n: u32 }
fn empty<T: ?Discard>() -> [Slot<T>; 100] { [Slot::Uninit; 100] }
fn main() -> ([Slot<u32>; 100], [Slot<Guard>; 100], [Slot<Ticket>; 100], usize) {
    let a = empty<u32>();
    let b = empty<Guard>();
    let c = empty<Ticket>();
    let n = a.len().wrapping_add(b.len()).wrapping_add(c.len());
    (a, b, c, n)
}
"#;
    let target = Target::host();
    let (ir, main) = checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let ir = Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        (ir, main)
    })
    .unwrap();
    let id = ir.functions.iter().position(|f| f.name == main).unwrap();
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    let call = proverb_backend_c::c_function(id);
    let harness = format!("\nint main(void) {{ return {call}().f3 != 300; }}\n");
    assert_eq!(run_c(&(c + &harness), false, true).unwrap(), "");
}

#[test]
fn borrowing_an_array_keeps_the_shared_body() {
    let source = "
fn first<T>(a: &[T; 4]) -> &T { &a[0] }
fn main() -> u32 { let xs = [42u32; 4]; let v = first(&xs); v }
";
    let target = Target::host();
    checked::with_program(source, target, |checked, main| {
        let roots = checked.roots([main.as_str()]).unwrap();
        let ir = Erasure::new(&checked, target, Specialization::AlwaysShare)
            .unwrap()
            .collect_roots(&roots, 1)
            .unwrap();
        assert!(
            ir.functions
                .iter()
                .any(|f| f.name.ends_with("first<shared>"))
        );
    })
    .unwrap();
}

#[test]
fn slot_cleanup_sees_the_last_borrow_until_the_scope_ends() {
    let source = r#"
use std::heap::Slot;
struct Guard { n: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
fn w(s: &mut Slot<Guard>) needs(@(s === Slot::Uninit)) gives(@(final!(s) === Slot::Uninit)) {}
fn main() {
    { let mut s: Slot<Guard> = Slot::Uninit; w(&mut s); }
    loop { let mut s: Slot<Guard> = Slot::Uninit; w(&mut s); break; }
}
"#;
    let target = Target::host();
    let lib = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    checked::finished(source, target, &lib).unwrap();
    let unknown = source.replace(" gives(@(final!(s) === Slot::Uninit))", "");
    let error = checked::finished(&unknown, target, &lib).err().unwrap();
    assert!(error.contains("elab.hole"), "{error}");
}
