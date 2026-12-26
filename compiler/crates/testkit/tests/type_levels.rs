//! Source-level regressions for RFC 0159. These programs exercise the
//! elaborator as well as Core, including uses at ordinary types.
use proverb_testkit::litmus;

fn accepted(source: &str) {
    let report = litmus::report(source);
    if let Some(error) = report.all().next() {
        panic!("{source}\n{}", error.rendered);
    }
}

#[test]
fn opening_an_equation_uses_the_levels_of_the_call() {
    accepted(
        "use std::proof::Goal;
        logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b }
        logic fn refl<A: Logical + Copy>(a: A) -> @(same<A>(a, a)) {
            prove!(_) by |g: Goal| g.open(names!(same)).check()
        }",
    );
}

#[test]
fn existential_carriers_keep_their_level() {
    accepted("logic fn fits<A: Logical + Copy>(a: A) -> Prop { exists |c: A| c === a }");
}

#[test]
fn proposition_arms_are_checked_under_their_type_parameters() {
    accepted("prop Same<A>(a: A, b: A) { Is => { a === b } }");
}

#[test]
fn a_proof_field_can_call_a_trait_member() {
    accepted(
        "trait Machine { type State: Logical + Copy; logic fn start() -> Self::State; }
        struct W<M: Machine> { n: u32, s: @(M::start() === M::start()) }",
    );
}

#[test]
fn a_contract_can_return_its_own_premise() {
    accepted(
        "use std::logical::List;
        fn keep<S: Logical + Copy>(p: List<S>, x: S) -> (r: u32)
        needs(@(p === List::Cons(x, List::Nil))) gives(@(p === List::Cons(x, List::Nil))) { 1 }",
    );
}

#[test]
fn a_contract_can_quantify_over_an_associated_type() {
    accepted(
        "trait Machine { type State: Logical + Copy; logic fn start() -> Self::State; }
        fn keep<M: Machine>() -> (r: u32) gives(@(forall |s: M::State| s === s)) { 1 }",
    );
}

#[test]
fn generic_union_matches_in_a_premise_and_a_body() {
    accepted("union Slot<T> { Empty, Full(T) }
        fn f(s: Slot<u32>) -> u32 needs(@(match s { Slot::Full(_) => true, Slot::Empty => false })) {
            match s { Slot::Full(x) => x, Slot::Empty => unreachable(_), }
        }");
}

#[test]
fn generic_scope() {
    accepted(
        "use std::lifetime::Scope;
        fn within<S: Scope>(s: &S, n: u32) -> u32 { using s as _x { n } }",
    );
}

#[test]
fn a_list_constructor_can_return_records() {
    accepted(
        "use foundation::typed::Rec; use foundation::logical::List;
        logic fn one<A: Logical + Copy>(a: A) -> List<A> { List::Cons(a, List::Nil) }
        logic fn record(r: Rec) -> List<Rec> { one<Rec>(r) }",
    );
}

#[test]
fn a_logical_function_can_return_a_stake() {
    accepted(
        "use foundation::perm::Charter; use std::heap::HeapStake;
        logic fn twice<A: Charter>(a: A) -> A { A::join(a, a) }
        logic fn duplicate(a: HeapStake) -> HeapStake { twice<HeapStake>(a) }",
    );
}

#[test]
fn an_associated_stake_cannot_be_assumed_ordinary() {
    let report = litmus::report(
        "use foundation::corp::Corp;
        use foundation::typed::{Rec, rec_of}; use foundation::logical::Snap;
        logic fn hide<K: Corp>(n: Snap<K::Stake>) -> Rec { rec_of<K::Stake>(n, true) }",
    );
    let error = report
        .all()
        .next()
        .expect("accepted a potentially large argument");
    assert_eq!(error.code, "P0336", "{}", error.rendered);
}

#[test]
fn relay_checks_with_a_charter_parameter_on_the_trait() {
    accepted(include_str!(
        "../../../../litmus/perm-charter/charter-relay.accept.prvb"
    ));
}
