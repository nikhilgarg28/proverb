//! Source locations for an explicit proof are useful while checking
//! the declaration. A cache reader has no syntax tree for them.
use proverb_elab::from_typed::Env;
use proverb_resolve::{PackageSource, resolve};

#[test]
fn a_frozen_definition_is_identical_to_its_stored_form() {
    let resolved = resolve(PackageSource::from_example(
        "logic fn same(n: Nat) -> @(n === n) { prove!(n === n) by { _ } }\nfn main() {}",
    ));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let ds: Vec<_> = proverb_types::typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, r)| r.unwrap())
        .collect();
    let mut st = proverb_core::chapter13::new_store();
    let mut env = Env::of(&mut st, 64, &ds);
    let original = env.logic_fns.get("example::same").unwrap().clone();
    let stored = postcard::from_bytes(&postcard::to_allocvec(&original).unwrap()).unwrap();
    assert_ne!(original, stored);
    env.freeze();
    assert_eq!(env.logic_fns.get("example::same").unwrap(), &stored);
    env.freeze();
    assert_eq!(env.logic_fns.get("example::same").unwrap(), &stored);
}
