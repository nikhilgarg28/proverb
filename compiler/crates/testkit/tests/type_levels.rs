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
fn search_reads_an_open_body_at_the_callers_level() {
    accepted(
        "open logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b }
        logic fn read<A: Logical + Copy>(a: A, b: A, h: @(same<A>(a, b))) -> @(b === a) { _ }",
    );
}

#[test]
fn search_instantiates_a_named_lemma_with_a_predicate_conclusion() {
    accepted(
        "use std::proof::Goal;
        logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b }
        logic fn refl<A: Logical + Copy>(a: A) -> @(same<A>(a, a)) {
            prove!(_) by |g: Goal| g.open(names!(same)).check()
        }
        logic fn use_refl<A: Logical + Copy>(a: A) -> @(same<A>(a, a)) {
            prove!(_) by |g: Goal| g.search(names!(refl))
        }",
    );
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
fn a_logical_associated_type_can_be_a_record() {
    accepted(
        "use foundation::typed::Rec;
        trait Mine { type A: Logical; }
        impl Mine for bool { type A = Rec; }",
    );
}

#[test]
fn only_the_logical_associated_type_can_hold_records() {
    let source = "use foundation::typed::Rec;
        use foundation::logical::List;
        trait Pair<T> { type First; type Second: Logical; }
        impl Pair<u32> for bool { type First = u32; type Second = List<Rec>; }";
    accepted(source);
    let report = litmus::report(&source.replace("First = u32", "First = Rec"));
    let error = report
        .all()
        .next()
        .expect("accepted an ordinary record binding");
    assert_eq!(error.code, "P0336", "{}", error.rendered);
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
fn propositions_mix_records_and_ordinary_types() {
    accepted(
        "use foundation::typed::Rec;
    prop Both<A, B>(a: A, b: B) { Is => { a === a && b === b } }
    logic fn f(r: Rec, n: u32) -> Prop {
        Both<Rec, u32>(r, n) && Both<u32, Rec>(n, r) && Both<Rec, Rec>(r, r)
    }
    prop Chain<A>(a: A, b: A) {
        End => { a === b }
        Step(c: A) => { Chain<A>(a, c) && c === b }
    }
    logic fn g(r: Rec) -> @Chain<Rec>(r, r) { Chain::End @ _ }",
    );
}
/// The model of a run-time aggregate is a `match` on its snapshot, whose
/// result is an ordinary type, also where the aggregate is behind another.
#[test]
fn a_proposition_about_a_model_takes_ordinary_types() {
    let program = "use foundation::typed::Rec;
    use std::logical::{ModelOf, Model};
    struct Wrap<V: Copy> { value: Option<V> }
    prop Reads<V: Copy>(x: Snap<Option<V>>, y: ModelOf<Option<V>>) {
        Is => { Option<V>::model(x) === y }
    }
    prop Through<V: Copy>(x: Snap<Option<V>>, y: ModelOf<Option<V>>, w: Snap<Wrap<V>>) {
        Is => { Reads<V>(x, y) && w === w }
    }
    prop Chosen<V: Copy>(x: Snap<Option<V>>, d: Snap<V>) {
        Is => { (match x { Some(v) => v, None => d }) === d }
    }
    logic fn f(x: Snap<Option<u32>>, d: Snap<u32>) -> Prop { Chosen<u32>(x, d) }";
    accepted(program);
    let at_record = program
        .replace(
            "x: Snap<Option<u32>>, d: Snap<u32>)",
            "x: Snap<Option<Rec>>, d: Rec)",
        )
        .replace("Chosen<u32>", "Chosen<Rec>");
    let report = litmus::report(&at_record);
    let err = report.all().next().expect("a record in a match's result");
    assert_eq!(err.code, "P0336", "{}", err.rendered);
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

#[test]
fn indexed_trait_arguments_use_the_implementation_index() {
    let header = "use std::alloc::AllocId;
        struct Owned<a: AllocId> { v: u32 }
        trait Tagged<by: AllocId> { fn tag(&self) -> u32; }
        impl<a: AllocId> Tagged<a> for Owned<a> { fn tag(&self) -> u32 { self.v } }
        trait Uses<by: AllocId, P: Tagged<by>> { fn n(&self, p: &P) -> u32; }";
    accepted(&format!(
        "{header}
        impl<c: AllocId> Uses<c, Owned<c>> for bool {{
            fn n(&self, p: &Owned<c>) -> u32 {{ p.tag() }}
        }}"
    ));
    for index in ["d", "by"] {
        let source = format!(
            "{header}
            impl<c: AllocId, {index}: AllocId> Uses<c, Owned<{index}>> for bool {{
                fn n(&self, p: &Owned<{index}>) -> u32 {{ p.tag() }}
            }}"
        );
        let report = litmus::report(&source);
        let error = report.all().next().expect("accepted an unrelated index");
        assert_eq!(error.code, "P0225", "{}", error.rendered);
    }
}

#[test]
fn logical_signatures_use_levels_independently_of_result_shape() {
    accepted(
        "use foundation::typed::Rec; use foundation::logical::{List,Int};
        logic fn zero<A: Logical + Copy>(a: A) -> Int { 0 }
        logic fn is_empty<A: Logical + Copy>(l: List<A>) -> bool {
            match l { List::Nil => true, List::Cons(_, _) => false }
        }
        logic fn number(r: Rec) -> Int { zero<Rec>(r) }
        logic fn empty(l: List<Rec>) -> bool { is_empty<Rec>(l) }",
    );
}

#[test]
fn logical_pair_of_records() {
    accepted(
        "use foundation::typed::Rec;
        logic fn dup<A: Logical + Copy>(a: A) -> (A,A) { (a,a) }
        logic fn pair(r: Rec) -> (Rec,Rec) { dup<Rec>(r) }",
    );
}

#[test]
fn charter_results_and_lists() {
    accepted(
        "use foundation::perm::Charter; use std::heap::HeapStake;
        use foundation::logical::{List,Nat};
        logic fn zero<A: Charter>(a: A) -> Nat { 0 }
        logic fn count<A: Charter>(l: List<A>) -> Nat {
            match l { List::Nil => 0, List::Cons(_, rest) => count(rest) + 1 }
        }
        logic fn number(a: HeapStake) -> Nat { zero<HeapStake>(a) }
        logic fn size(l: List<HeapStake>) -> Nat { count<HeapStake>(l) }",
    );
}

#[test]
fn associated_stake_in_list() {
    accepted(
        "use foundation::corp::Corp; use std::heap::{Heap,HeapStake};
        use foundation::logical::List;
        logic fn all<K: Corp>(l: List<K::Stake>) -> List<K::Stake> { l }
        logic fn stakes(l: List<HeapStake>) -> List<HeapStake> { all<Heap>(l) }",
    );
}

#[test]
fn box_with_phantom_stake() {
    accepted(
        "use std::heap::HeapStake; use std::perm::{Heap,Abort};
        struct Plain<S> { n: u32 }
        fn boxed(t: Plain<HeapStake>) -> Box<Plain<HeapStake>, Malloc> needs(&Heap,&Abort) {
            Box::new(t).or_abort()
        }",
    );
}

#[test]
fn logical_parameters_and_premises_keep_the_charter_level() {
    accepted(
        "use foundation::perm::Charter; use std::heap::HeapStake;
        use foundation::logical::Nat;
        logic fn keep<A: Charter, n: Nat>(a: A) -> A needs(@(n === n)) { a }
        logic fn stake(a: HeapStake) -> HeapStake { keep<HeapStake, 0>(a) }",
    );
}

#[test]
fn phantom_carriers_keep_distinct_exact_names() {
    let source = "use foundation::typed::{Rec, rec_of};
        use foundation::logical::Snap;
        use std::heap::HeapStake;
        #[derive(Phantom, Copy)] struct Plain<S> {}
        logic fn same(v: Snap<Plain<HeapStake>>, w: Snap<Plain<Rec>>) -> @(
            rec_of<Plain<HeapStake>>(v, false) === rec_of<Plain<Rec>>(w, false)
        ) { _ }";
    let report = litmus::report(source);
    let error = report
        .all()
        .next()
        .expect("distinct carriers compared equal");
    assert_eq!(error.code, "P0312", "{}", error.rendered);
}

#[test]
fn list_access_instantiates_the_premise_at_the_element_level() {
    accepted(
        "use foundation::typed::Rec;
        use foundation::logical::{List, len, get};
        logic fn first(xs: List<Rec>, h: @(0 < len(xs))) -> Rec { get(xs, 0) # (h) }",
    );
}

#[test]
fn generic_list_operations() {
    accepted("use foundation::logical::{List, Nat, length, read_at, modify, project, take_list, drop_list, splice_list};
    use foundation::typed::Rec;
    logic fn size<A: Logical + Copy>(xs: List<A>) -> Nat { length(xs) }
    logic fn first<A: Logical + Copy>(xs: List<A>, h: @(0 < length(xs))) -> A { read_at(xs, 0, h) }
    logic fn edit<A: Logical + Copy>(xs: List<A>) -> List<A> {
        let ys = modify(xs, 0, |x: A| x);
        splice_list(ys, 0, 1, drop_list(0, take_list(1, xs)))
    }
    logic fn records(xs: List<Rec>) -> Nat { size(edit(xs)) }
    logic fn numbers(xs: List<Rec>) -> List<Nat> { project(xs, |_x: Rec| 0) }");
}

#[test]
fn generic_logic_regressions() {
    accepted(include_str!(
        "../../../../litmus/impl-evidence/generic-logical-supertrait.accept.prvb"
    ));
    accepted(include_str!(
        "../../../../litmus/logic-facts/left-side-in-a-signature.accept.prvb"
    ));
    accepted("use std::proof::Goal;
    struct Pair<A> { a: A, b: Nat }
    logic fn f<A: Logical + Copy>(p: Pair<A>, x: A, h: @(p.a === x)) -> @(Pair { a: x, b: p.b } === p) {
        prove!(_) by |g: Goal| g.search(names!())
    }");
}

#[test]
fn list_impl_at_record_level() {
    accepted(
        "use foundation::typed::Rec;
    use foundation::logical::{List,Nat};
    trait Pr: Logical { logic fn sz(x: Self) -> Nat; }
    impl<T: Logical + Copy> Pr for List<T> { logic fn sz(x: Self) -> Nat { 0 } }
    logic fn count(xs: List<Rec>) -> Nat { <List<Rec> as Pr>::sz(xs) }",
    );
}

#[test]
fn box_with_phantom_pair() {
    accepted(
        "use std::heap::HeapStake; use std::perm::{Heap,Abort};
    struct P2<S> { n: u32 }
    fn boxed(t: P2<(HeapStake, u32)>) -> Box<P2<(HeapStake, u32)>, Malloc> needs(&Heap,&Abort) {
        Box::new(t).or_abort()
    }",
    );
}

#[test]
fn projection_lemma_has_independent_source_and_target_levels() {
    accepted(
        "use foundation::typed::Rec;
    use foundation::logical::{List, Nat, length, project, project_length};
    logic fn same_size(xs: List<Rec>, f: Rec -> Nat) -> @(
        length(project(xs, f)) === length(xs)
    ) { project_length(xs, f) }",
    );
}

#[test]
fn generic_index_bound_survives_modify() {
    accepted(
        "use foundation::logical::{List, Nat, length, modify};
        logic fn f<A: Logical + Copy>(xs: List<A>, i: Nat, x: A, h: @(i < length(xs)))
            -> @(i < length(modify(xs, i, |_y: A| x))) { _ }",
    );
}

#[test]
fn generic_modify_keeps_length() {
    accepted(
        "use foundation::logical::{List, Nat, length, modify};
        logic fn f<A: Logical + Copy>(xs: List<A>, i: Nat, g: A -> A)
            -> @(length(modify(xs, i, g)) === length(xs)) { _ }",
    );
}

#[test]
fn generic_splice_keeps_known_length() {
    accepted(
        "use foundation::logical::{List, Nat, length, splice_list};
        logic fn f<A: Logical + Copy>(xs: List<A>, ys: List<A>, h: @(length(xs) === 5))
            -> @(length(splice_list(xs, 0, 1, ys)) === 5) { _ }",
    );
}

#[test]
fn generic_swapped_tuple_components_are_equal() {
    accepted(
        "logic fn f<A: Logical + Copy>(a: A, b: A, h: @((a, b) === (b, a)))
            -> @(a === b) { _ }",
    );
}

#[test]
fn generic_tuple_second_component_at_nat() {
    accepted(
        "use foundation::logical::Nat;
        logic fn f<A: Logical + Copy>(a: A, b: Nat, c: A, d: Nat, h: @((a, b) === (c, d)))
            -> @(b === d) { _ }",
    );
}

#[test]
fn generic_tuple_first_of_independent_components() {
    accepted(
        "logic fn f<A: Logical + Copy, B: Logical + Copy>(a: A, b: B, c: A, d: B, h: @((a, b) === (c, d)))
            -> @(a === c) { _ }",
    );
}

#[test]
fn writes_and_tuple_equality_at_record_level() {
    accepted(
        "use foundation::typed::Rec;
        use foundation::logical::{List, Nat, length, modify, splice_list};
        logic fn edit(xs: List<Rec>, i: Nat, g: Rec -> Rec)
            -> @(length(modify(xs, i, g)) === length(xs)) { _ }
        logic fn splice(xs: List<Rec>, ys: List<Rec>, h: @(length(xs) === 5))
            -> @(length(splice_list(xs, 0, 1, ys)) === 5) { _ }
        logic fn swap(a: Rec, b: Rec, h: @((a, b) === (b, a))) -> @(a === b) { _ }",
    );
}

#[test]
fn generic_field_read_keeps_the_field_level() {
    accepted(
        "#[derive(Logical, Copy)]
        struct Pair<A: Logical + Copy, B: Logical + Copy> { first: A, second: B }
        logic fn f<A: Logical + Copy, B: Logical + Copy>(
            p: Pair<A, B>, q: Pair<A, B>, x: A, h: @(p === q), e: @(p.first === x)
        ) -> @(q.first === x) { _ }",
    );
}

/// The types that evidence, an implementation's head, a bound and a member
/// name are read under the logical parameters of the declaration they are in.
#[test]
fn types_that_name_a_logical_parameter_are_type_arguments() {
    const ARENA: &str = "use std::alloc::{Arena, ArenaKey, Malloc};
        use std::vec::Vec;\n";
    let accepted = |source: &str| accepted(&format!("{ARENA}{source}"));
    // the evidence for `Vec<..>: Drop` holds `Arena<k, Malloc>`
    accepted(
        "fn first<T: ?Discard + Drop<Gives = ()>>(a: T, b: T) -> T needs(&T::Needs, &mut T::NeedsMut) { a }
        fn arena<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>, w: Vec<u8, Arena<k, Malloc>>)
            -> Vec<u8, Arena<k, Malloc>> needs(&mut Arena<k, Malloc>) { first(v, w) }",
    );
    accepted(
        "trait Named { fn name(&self) -> u32; }
        impl<k: ArenaKey> Named for Vec<u8, Arena<k, Malloc>> { fn name(&self) -> u32 { 7 } }",
    );
    accepted(
        "trait Uses<A: ?Discard> { fn go(&self) -> u32; }
        fn run<k: ArenaKey, T: ?Discard + Uses<Vec<u8, Arena<k, Malloc>>>>(t: &T) -> u32 { t.go() }",
    );
    accepted(
        "trait Reads<k: ArenaKey> { fn read(&self, v: &Vec<u8, Arena<k, Malloc>>) -> u32; }
        struct One {}
        impl<k: ArenaKey> Reads<k> for One {
            fn read(&self, v: &Vec<u8, Arena<k, Malloc>>) -> u32 { 1 }
        }",
    );
}

/// A function pointer has no snapshot type, nor does what holds one. Each may
/// stand for a type parameter all the same.
#[test]
fn types_that_hold_a_function_pointer_are_type_arguments() {
    for held in [
        "(fn(u32) -> u32, u32)",
        "((), (S, u32))",
        "[fn(u32) -> u32; 2]",
        "(fn(u32) -> u32, n: Nat)",
        "Option<(fn(u32) -> u32, u32)>",
        "G<(fn(u32) -> u32, u32)>",
        "Vec<fn(u32) -> u32, Malloc>",
        "Vec<(fn(u32) -> u32, u32), Malloc>",
    ] {
        accepted(&format!(
            "use std::alloc::Malloc;
            use std::vec::Vec;
            fn id<T: ?Discard>(t: T) -> T {{ t }}
            struct S {{ f: fn(u32) -> u32 }}
            struct G<T> {{ t: T }}
            fn take(p: {held}) -> {held} {{ id(p) }}"
        ));
    }
}

/// A record in such a type keeps its level.
#[test]
fn a_record_beside_a_function_pointer_is_not_ordinary() {
    let report = litmus::report(
        "use foundation::typed::Rec;
        fn id<T>(t: T) -> T { t }
        fn take(p: (fn(u32) -> u32, r: Rec)) -> (fn(u32) -> u32, r: Rec) { id(p) }",
    );
    assert!(report.all().next().is_some());
}
