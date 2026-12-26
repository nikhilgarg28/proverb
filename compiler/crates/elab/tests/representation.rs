//! Only the test's declarations and the Core prelude are needed here.
use proverb_core::chapter13 as c;
use proverb_elab::from_typed::{Env, FactSearch, elaborate_program_with_origins};
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

fn check(text: &str) -> Result<(), c::error::CoreError> {
    check_with(text, |_, _| {})
}

fn check_with(
    text: &str,
    modify: impl FnOnce(&mut proverb_store::terms::Store, &mut c::Program),
) -> Result<(), c::error::CoreError> {
    let resolved = resolve(PackageSource::from_example(text));
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let st = &mut c::new_store();
    let ds: Vec<_> = proverb_types::typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, r)| r.unwrap())
        .collect();
    let env = Env::empty(64).with(st, &ds);
    let (mut p, _) = elaborate_program_with_origins(st, &env, &ds).unwrap();
    modify(st, &mut p);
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
    let client = include_str!("representation.prvb");
    check_codec(client).unwrap();
    // The value itself must not allow the caller to assume a proof.
    let missing = client
        .replace("needs(valid: @(input.bits !== 0))", "")
        .replace("let legal = Live::legal(src, valid);", "")
        .replace("(input) # (legal)", "(input)");
    let error = check_codec(&missing).unwrap_err();
    assert!(error.decl.ends_with("::wrap"), "{error:?}");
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

#[test]
fn a_generic_implementation_carries_the_items_snapshot() {
    let source = r#"
trait Source {
    type Item;
    logic fn valid(x: Snap<Self::Item>) -> Prop;
}
struct One {}
impl Source for One {
    type Item = u32;
    logic fn valid(x: Snap<Self::Item>) -> Prop { true === true }
}
struct Wrap<A, I> { item: A, inner: I }
impl<A, I: Source<Item = A>> Source for Wrap<A, I> {
    type Item = A;
    logic fn valid(x: Snap<Self::Item>) -> Prop { true === true }
}
fn run<A, I: Source<Item = A>>(x: I, item: A) -> A { item }
fn main() -> u32 {
    let w = Wrap { item: 42u32, inner: One {} };
    run(w, 42u32)
}
"#;
    check(source).unwrap();
    // Keep Item = A, but forge the snapshot required of the inner
    // implementation. A matching model alone cannot satisfy that bound.
    let error = check_with(source, |st, p| {
        let wrapper = p
            .impls
            .iter_mut()
            .find(|i| !i.type_params.is_empty())
            .unwrap();
        let (_, snapshot) = wrapper
            .type_params
            .iter_mut()
            .flat_map(|q| &mut q.bounds)
            .flat_map(|b| &mut b.bindings)
            .find(|(key, _)| key == "$assoc_snapshot:Item")
            .unwrap();
        *snapshot = c::Ty::Logical {
            ty: c::LogicalTy::Ty {
                r#type: c::terms::mk::c(st, "Nat", &[]),
            },
        };
    })
    .unwrap_err();
    assert_eq!(error.rule, c::error::Rule::CheckTrait);
}

#[test]
fn float_snapshots_project_the_exact_bounded_word() {
    check(
        r#"
logic fn word(x: Snap<f32>) -> Snap<u32> { x.to_bits() }
fn bits(x: f32) -> (r: u32) gives(@(snap!(r) === snap!(x).to_bits())) { x.to_bits() }
fn restore(x: u64) -> (r: f64) gives(@(snap!(r).to_bits() === snap!(x))) { f64::from_bits(x) }
fn main() {}
"#,
    )
    .unwrap();

    for ty in ["u64", "i32"] {
        let bad = format!("logic fn word(x: Snap<f32>) -> Snap<{ty}> {{ x.to_bits() }}");
        let resolved = resolve(PackageSource::from_example(&bad));
        assert!(check_with_locals(&resolved, 1).errors() > 0);
    }
}

#[test]
fn word_codecs() {
    check_codec(include_str!(
        "../../testkit/tests/source-runs/word-codecs.prvb"
    ))
    .unwrap();
}

// Include exactly the representation module, and the modules that its proofs
// need, each by an item in it. Its primitive trait impls are then checked
// once, at their real std paths, alongside the client.
fn check_codec(text: &str) -> Result<(), c::error::CoreError> {
    const USED: [&str; 8] = [
        "::representation::Encode",
        "foundation::proof::Goal",
        "foundation::logical::List",
        "foundation::option::Option",
        "foundation::cmp::PartialEq",
        "foundation::ops::unreachable",
        "marker::Drop",
        "perm::Fungible",
    ];
    let resolved = resolve(PackageSource::from_example(text));
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let st = &mut c::new_store();
    let std = proverb_types::typed_out::emit_std_named(&resolved, &checked, 1);
    let files = USED.map(|used| {
        let (file, ..) = std
            .iter()
            .find(|(_, name, _)| name.ends_with(used))
            .unwrap();
        *file
    });
    let mut ds: Vec<_> = std
        .into_iter()
        .filter(|(i, _, _)| files.contains(i))
        .map(|(_, _, r)| r.unwrap())
        .collect();
    ds.extend(
        proverb_types::typed_out::emit_all(&resolved, &checked)
            .into_iter()
            .map(|(_, r)| r.unwrap()),
    );
    let env = Env::empty(64).with(st, &ds);
    let (p, _) = elaborate_program_with_origins(st, &env, &ds).unwrap();
    c::check::check_program_with(st, &p.after(c::prelude()), Some(&FactSearch)).map(|_| ())
}
