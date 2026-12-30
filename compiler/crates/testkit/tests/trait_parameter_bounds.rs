//! The bounds of a trait's own type parameters: the trait's supertraits and
//! laws may use them, and an implementation gives their evidence
//! (`core.check.trait`).
use proverb_target::Target;
use proverb_testkit::checked::with_program;

fn accepted(source: &str) {
    with_program(source, Target::host(), |_, _| ()).unwrap();
}

fn rejected(source: &str, reason: &str) {
    let err = with_program(source, Target::host(), |_, _| ()).unwrap_err();
    assert!(err.contains(reason), "{source}\n{err}");
}

#[test]
fn a_law_may_name_a_member_of_its_parameter_s_bound() {
    accepted(
        r#"
use foundation::logical::{sym};
trait Has { type S; logic fn at(n: Nat) -> Nat; }
trait Uses<K: Has> { logic fn over(n: Nat, h: @(<K as Has>::at(n) === n)) -> @(n === <K as Has>::at(n)); }
struct A {}
struct G<K> { k: K }
impl Has for A { type S = u32; logic fn at(n: Nat) -> Nat { n } }
impl<K: Has> Uses<K> for G<K> { logic fn over(n: Nat, h: @(<K as Has>::at(n) === n)) -> @(n === <K as Has>::at(n)) { sym(h) } }
logic fn use_it<K: Has, T: Uses<K>>(n: Nat, h: @(<K as Has>::at(n) === n)) -> @(n === <K as Has>::at(n)) { <T as Uses<K>>::over(n, h) }
logic fn at_a(n: Nat, h: @(<A as Has>::at(n) === n)) -> @(n === <A as Has>::at(n)) { use_it<A, G<A>>(n, h) }
fn main() {}
"#,
    );
}

#[test]
fn a_law_may_say_that_a_value_of_an_associated_type_exists() {
    accepted(
        r#"
use foundation::perm::Charter;
trait Has { type S: ?Discard + ?Send + Charter; logic fn at(s: Self::S) -> Prop; }
trait T: Has { logic fn some() -> @(exists |o: <Self as Has>::S| <Self as Has>::at(o)); }
fn main() {}
"#,
    );
}

#[test]
fn a_supertrait_may_name_an_associated_type_of_a_parameter() {
    accepted(
        r#"
use foundation::perm::Charter;
use foundation::corp::{Corp};
use foundation::marker::{Copy, Logical};
use foundation::logical::Snap;
trait St<S: ?Send + Charter, I: ?Send + Logical + Copy>: ?Send {
    logic fn holds(self: Snap<Self>, i: I) -> Prop;
    logic fn stake(self: Snap<Self>, i: I) -> S;
}
trait Ov<K: ?Send + Corp, I: ?Send + Logical + Copy>: ?Send + St<<K as Corp>::Stake, I> {
    logic fn over(self: Snap<Self>, i: I) -> @(<<K as Corp>::Stake as Charter>::join(Self::stake(self, i), Self::stake(self, i)) === Self::stake(self, i));
}
fn main() {}
"#,
    );
}

#[test]
fn a_law_may_pass_an_unbounded_parameter_to_a_logic_fn() {
    accepted(
        r#"
trait Has { type S; logic fn at(n: Nat) -> Nat; }
logic fn g<K>(n: Nat) -> Prop { n === n }
trait Uses<K> { logic fn over(n: Nat, h: @(g<K>(n))) -> @(g<K>(n)); }
fn main() {}
"#,
    );
}

#[test]
fn a_law_about_a_parameter_s_member_needs_a_true_proof() {
    rejected(
        r#"
trait Has { type S; logic fn at(n: Nat) -> Nat; }
trait Uses<K: Has> { logic fn over(n: Nat) -> @(n === <K as Has>::at(n)); }

struct A {}
struct B {}
impl Has for A { type S = u32; logic fn at(n: Nat) -> Nat { n + 1 } }
impl Uses<A> for B { logic fn over(n: Nat) -> @(n === <A as Has>::at(n)) { _ } }

fn main() {}
"#,
        "no fact in scope proves",
    );
}

#[test]
fn a_bound_at_a_concrete_argument_is_reported() {
    rejected(
        r#"
trait Has { type S; logic fn at(n: Nat) -> Nat; }
trait Uses<K: Has> { logic fn over(n: Nat) -> @(<K as Has>::at(n) === <K as Has>::at(n)); }
struct A {}
impl Has for A { type S = u32; logic fn at(n: Nat) -> Nat { n } }
fn run<T: Uses<A>>(_t: &T) -> u32 { 3 }
fn main() {}
"#,
        "at an argument that is not a type parameter",
    );
}

#[test]
fn a_parameter_declared_after_its_use_in_a_bound_is_reported() {
    rejected(
        r#"
trait Has { type S; logic fn at(n: Nat) -> Nat; }
trait Uses<K: Has> { logic fn over(n: Nat) -> @(<K as Has>::at(n) === <K as Has>::at(n)); }
logic fn f<T: Uses<K>, K: Has>(n: Nat) -> @(<K as Has>::at(n) === <K as Has>::at(n)) { <T as Uses<K>>::over(n) }
fn main() {}
"#,
        "at a type parameter declared later",
    );
}

#[test]
fn a_law_that_passes_its_parameter_to_a_logic_fn_is_reported() {
    rejected(
        r#"
use foundation::logical::Nat;
trait Has { type S; logic fn at(n: Nat) -> Nat; }
logic fn g<K: Has>(n: Nat) -> Prop { <K as Has>::at(n) === n }
trait Uses<K: Has> { logic fn over(n: Nat, h: @(g<K>(n))) -> @(g<K>(n)); }
fn main() {}
"#,
        "or passes the parameter to a logic fn",
    );
}
