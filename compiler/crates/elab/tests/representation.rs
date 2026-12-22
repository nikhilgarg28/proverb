//! Only the test's declarations and the Core prelude are needed here.
use proverb_core::chapter13 as c;
use proverb_elab::from_typed::{Env, FactSearch, elaborate_program_with_origins};
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

fn check(text: &str) -> Result<(), c::error::CoreError> {
    let resolved = resolve(PackageSource::from_example(text));
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let st = &mut c::new_store();
    let ds: Vec<_> = proverb_types::typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, r)| r.unwrap())
        .collect();
    let env = Env::empty(64).with(st, &ds);
    let (p, _) = elaborate_program_with_origins(st, &env, &ds).unwrap();
    c::check::check_program_with(st, &p.after(c::prelude()), Some(&FactSearch)).map(|_| ())
}

#[test]
fn a_generic_receiver_forwards_the_members_snapshot_equation() {
    check(
        r#"
trait Encode<R: ?Discard> {
    logic fn encoded(x: Snap<Self>) -> Snap<R>;
    fn encode(self) -> (r: R) gives(@(snap!(r) === Self::encoded(snap!(self))));
}
fn forward<R: ?Discard, T: ?Discard + Encode<R>>(x: T) -> (y: R)
    gives(@(snap!(y) === T::encoded(snap!(x))))
{
    x.encode()
}
fn main() {}
"#,
    )
    .unwrap();
}

#[test]
fn converting_through_a_linear_representation_requires_the_target_predicate() {
    // Check the library body without building a sysroot. The execution
    // test imports the same API across the actual module boundary.
    let client = include_str!("representation.prvb")
        .strip_prefix("use std::mem::representation::{Encode, Decode, convert};")
        .unwrap();
    let api = include_str!("../../../../std/mem/representation.prvb");
    let source = format!("{api}\n{client}");
    check(&source).unwrap();
    let missing = source
        .replace("needs(ok: @(U::accepts(T::encoded(snap!(x)))))", "")
        .replace("same, ok);", "same, _);")
        .replace("(input) # (legal)", "(input)");
    let error = check(&missing).unwrap_err();
    assert_eq!(error.decl, "example::convert");
    assert_eq!(error.rule, c::error::Rule::ElabHole);
}

#[test]
fn a_constructor_in_an_equation_uses_the_carriers_snapshot_arguments() {
    check(
        r#"
#[derive(Copy)]
enum Choice<T: Copy> { Some(T), None }
fn get(m: Choice<u32>) -> u32 needs(@(matches!(m, Choice::Some(_)))) { 1 }
fn read(m: Choice<u32>, x: u32) -> u32 needs(@(m === Choice::Some(x))) { x }
fn copied(m: Choice<u32>) -> u32 {
    h: let Choice::Some(x) = m else { return 0; };
    read(m, x)#(h)
}
fn wrap(m: Choice<u32>, x: u32) -> u32 needs(h: @(m === Choice::Some(x))) { get(m) }
fn main() {}
"#,
    )
    .unwrap();
}
