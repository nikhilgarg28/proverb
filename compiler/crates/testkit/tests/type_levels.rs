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

#[test]
fn list_head_returns_a_record() {
    accepted("use foundation::typed::Rec; use foundation::logical::List;
    logic fn head<A: Logical + Copy>(l: List<A>, d: A) -> A { match l { List::Nil => d, List::Cons(a, _) => a } }
    logic fn record(r: Rec) -> Rec { head<Rec>(List::Nil,r) }");
}
#[test]
fn recursive_count_accepts_a_list_of_records() {
    accepted(
        "use foundation::typed::Rec; use foundation::logical::{List,Nat};
    logic fn count<A: Logical + Copy>(l: List<A>) -> Nat {
        match l { List::Nil => 0, List::Cons(_, rest) => count(rest) + 1 }
    }
    logic fn record(r: Rec) -> Nat { count<Rec>(List::Cons(r, List::Nil)) }",
    );
}
#[test]
fn runtime_struct_can_wrap_a_record_holder() {
    accepted(
        "use foundation::typed::Rec;
    struct Elem { r: Rec }
    struct Wrap<A> { a: A }
    fn f(e: Elem) -> Wrap<Elem> { Wrap { a: e } }",
    );
}
#[test]
fn keep_a_holding_at_the_heap() {
    accepted("use foundation::perm::Charter; use foundation::corp::{Corp,Holding}; use std::heap::{Heap,HeapStake};
    fn keep<S: Charter, K: Corp<Stake = S>, x: S>(h: Holding<S,K,x>) -> Holding<S,K,x> { h }
    fn f<x: HeapStake>(h: Holding<HeapStake,Heap,x>) -> Holding<HeapStake,Heap,x> { keep<HeapStake,Heap,x>(h) }");
}
#[test]
fn runtime_function_accepts_a_heap_stake() {
    accepted(
        "use foundation::perm::Charter; use std::heap::HeapStake;
    fn ignore<S: Charter>(a: S) {}
    fn f(a: HeapStake) { ignore<HeapStake>(a) }",
    );
}
#[test]
fn proposition_accepts_a_record() {
    accepted(
        "use foundation::typed::Rec;
    prop Same<A>(a: A, b: A) { Is => { a === b } }
    logic fn f(r: Rec) -> Prop { Same<Rec>(r,r) }",
    );
}
#[test]
fn concrete_charter_contract_uses_argument_evidence() {
    let source = include_str!("../../../../litmus/perm-charter/charter-relay.accept.prvb");
    let (trait_decl, rest) = source
        .split_once("impl<R: ?Discard + Charter> CertifyDeed<R> for By<R>")
        .unwrap();
    let (body, main) = rest.split_once("fn main").unwrap();
    let body = body
        .replace("R::", "Piece::")
        .replace("<R", "<Piece")
        .replace("e: R", "e: Piece");
    let main = main.replace("By<Piece>", "bool");
    let program = format!("{trait_decl}impl CertifyDeed<Piece> for bool{body}fn main{main}");
    accepted(&program);
    let wrong = program.replace(
        "needs(h: @(e === Piece::empty()))",
        "needs(h: @(e !== Piece::empty()))",
    );
    assert_ne!(wrong, program);
    let report = litmus::report(&wrong);
    let err = report
        .all()
        .next()
        .expect("a different requirement checked");
    assert_eq!(err.code, "P0200", "{}", err.rendered);
}

#[test]
fn logical_pair_projects_a_record() {
    accepted(
        "use foundation::typed::Rec;
    #[derive(Logical, Copy)] struct Pair<A: Logical + Copy, B: Logical + Copy> { a: A, b: B }
    logic fn fst<A: Logical + Copy, B: Logical + Copy>(p: Pair<A,B>) -> A { p.a }
    logic fn project(p: Pair<Rec, Rec>) -> Rec { fst<Rec,Rec>(p) }",
    );
}

#[test]
fn charter_operation_accepts_an_associated_heap_stake() {
    accepted("use foundation::perm::Charter; use foundation::corp::Corp; use std::heap::{Heap, HeapStake};
    logic fn twice<K: Corp>(a: K::Stake) -> K::Stake { <K::Stake as Charter>::join(a, a) }
    logic fn duplicate(a: HeapStake) -> HeapStake { twice<Heap>(a) }");
}

#[test]
fn default_member_receives_trait_argument_evidence() {
    let laws = include_str!("../../elab/tests/charter-laws.prvb");
    let member = include_str!("../../elab/tests/deed-charter-trait.prvb");
    let (head, implementation) = member
        .split_once("impl<R: ?Discard + Charter> CertifyDeed<R> for By<R> {")
        .unwrap();
    let (body, main) = implementation.split_once("\n}\n").unwrap();
    let (_, proof) = body.split_once("-> @(R::valid(stake))").unwrap();
    let default = head.replace(
        "-> @(R::valid(stake));",
        &format!("-> @(R::valid(stake)){proof}"),
    ) + "impl<R: ?Discard + Charter> CertifyDeed<R> for By<R> {}\n"
        + main;
    accepted(&laws.replace("fn main() -> u32 { 42 }", &default));
}

#[test]
fn record_diagnostic_traces_nested_fields() {
    let report = litmus::report(
        "use foundation::typed::Rec;
        struct Note { seen: Rec }
        struct Envelope { note: Note }
        fn id<T>(x: T) -> T { x }
        fn f(n: Envelope) -> Envelope { id<Envelope>(n) }",
    );
    let err = report
        .all()
        .next()
        .expect("ordinary parameter accepted a record");
    assert_eq!(err.code, "P0336", "{}", err.rendered);
    assert!(err.rendered.contains("note.seen"), "{}", err.rendered);
}

#[test]
fn a_join_returns_its_proof_at_the_concrete_charter_level() {
    accepted(include_str!(
        "../../../../litmus/perm-charter/charter-update-validation.accept.prvb"
    ));
}

#[test]
fn unpacking_a_generic_record_preserves_the_asset_level() {
    accepted(include_str!(
        "../../../../litmus/perm-charter/generic-charter-records.accept.prvb"
    ));
}

#[test]
fn an_exact_type_names_its_phantom_argument_across_bounds() {
    accepted(include_str!(
        "../../../../litmus/machine/right-through-two-bounds.accept.prvb"
    ));
}
