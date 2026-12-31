//! RFC 0066 source programs, checked through independent Core verification.
use proverb_target::Target;
use proverb_testkit::checked::finished;

#[test]
fn some_litmus_programs() {
    let target = Target::host();
    let library = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let check = |name: &str, source: &str, expected: Option<&str>| {
        let error = finished(source, target, &library).err();
        match (expected, error) {
            (None, None) => (),
            (Some(needle), Some(msg)) if msg.contains(needle) => (),
            (want, got) => panic!("{name} expected {want:?}, got {got:?}"),
        }
    };
    check(
        "proof.accept",
        "
trait Show {}
impl Show for u32 {}
fn w() -> Some<|S: Show| -> S> { 1u32 }
fn main() { let a = w(); prove!(a === a); }
",
        None,
    );
    check(
        "logical.accept",
        "
use std::lifetime::{Lifetime, Ref};
trait Peek {}
impl<k: Lifetime> Peek for Ref<k, u32> {}
fn hide<k: Lifetime>(t: Ref<k, u32>) -> Some<|S: Peek| -> S> { t }
fn main() {}
",
        None,
    );
    check(
        "fnptr.accept",
        "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 42u32 } }
fn mk() -> u32 { 42u32 }
fn h() -> Some<|S: Show| -> fn() -> S> { mk }
fn main() -> u32 { let f = h(); f().show() }
",
        None,
    );
    check(
        "separate-opaque-binders.reject",
        "
trait Show {}
impl Show for u32 {}
fn pair() -> (Some<|S: Show| -> S>, Some<|S: Show| -> S>) { (1u32, 2u32) }
fn main() { let (a,b) = pair(); let c = if true { a } else { b }; }
",
        Some("S #2 of pair"),
    );
    check(
        "associated-witness.reject",
        "
use std::mem::Ptr;
trait Source { type Item; }
impl Source for u32 { type Item = u64; }
fn pack(p: Ptr<u32>) -> Any<|S: Source<Item = u32>| -> Ptr<S>> { Any(p) }
",
        Some("P0225"),
    );
    check(
        "different-using-keys.reject",
        "
use std::lifetime::Lend;
fn f(n: &u32) {
    using n.lend() as x {
        using n.lend() as y {
            let _z = if true { x } else { y };
        }
    }
}
fn main() {}
",
        Some("keys from different `using` blocks"),
    );
    let missing = finished(
        "fn evens(n: u32) -> Some<|S: Iterator<Item = u32>| -> S> { 0u32..n }
         fn main() { for _i in evens(5) {} }",
        target,
        &library,
    )
    .err()
    .expect("the iterator does not promise Needs = ()");
    assert!(
        missing.contains("Iterator::Needs") && !missing.contains("Range"),
        "{missing}"
    );
    let cases = [
        ("alias.reject", Some("P0297")),
        ("bound-not-met.reject", Some("P0225")),
        ("copy-body.accept", None),
        ("field.reject", Some("P0297")),
        ("generic-hidden.accept", None),
        ("inside-result.accept", None),
        ("let-in-loop.accept", None),
        ("let-opaque.reject", Some("P0200")),
        ("logical-binder.reject", Some("P0297")),
        ("no-equality-learned.reject", Some("P0200")),
        ("option-variant-unchanged.accept", None),
        ("other-arguments.reject", Some("P0200")),
        ("own-result-cycle.reject", Some("P0298")),
        ("parameter-bound-not-met.reject", Some("P0225")),
        ("parameter.accept", None),
        ("qualified-some.accept", None),
        ("rehide-in-any.accept", None),
        ("same-function-same-type.accept", None),
        ("trait-method.reject", Some("P0297")),
        ("two-hidden-types.reject", Some("P0200")),
        ("unbounded-member.reject", Some("P0203")),
    ];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages/some-types");
    for (name, expected) in cases {
        let json = std::fs::read(root.join(format!("{name}.json"))).unwrap();
        let case: serde_json::Value = serde_json::from_slice(&json).unwrap();
        check(
            name,
            case["files"]["app/main.prvb"].as_str().unwrap(),
            expected,
        );
    }

    // Keep the originals intact. Avoid unproved arithmetic in the pair
    // and recursive examples, and isolate the associated Item equality
    // from the standard Iterator proof obligations.
    check(
        "pair.accept",
        "
trait Show { fn show(&self) -> u32; }
struct Num { n: u32 }
impl Show for Num { fn show(&self) -> u32 { self.n } }

fn pair() -> Some<|S: Show| -> (S, S)> {
    (Num { n: 1 }, Num { n: 2 })
}

fn total() -> u32 {
    let (a, b) = pair();
    if a.show() == 1 { b.show() } else { 0 }
}
",
        None,
    );
    check(
        "count.accept",
        "
trait Show { fn show(&self) -> u32; }
struct Num { n: u32 }
impl Show for Num { fn show(&self) -> u32 { self.n } }

fn count(n: u32) -> Some<|S: Show| -> S> {
    if n > 0 {
        let r = count(n - 1);
        return Num { n: r.show() };
    }
    Num { n: 0 }
}
",
        None,
    );
    check(
        "next.accept",
        "
trait Next { type Item; fn next(&mut self) -> Option<Self::Item>; }
struct Count { i: u32, n: u32 }
impl Next for Count {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.i < self.n { let v = self.i; self.i = self.i + 1; Some(v) } else { None }
    }
}

fn upto(n: u32) -> Some<|S: Next<Item = u32>| -> S> {
    Count { i: 0, n }
}

fn first(n: u32) -> Option<u32> {
    let mut s = upto(n);
    s.next()
}
",
        None,
    );
    check(
        "copy.accept",
        "
fn one() -> Some<|S: Copy| -> S> { 1u32 }
fn twice() {
    let a = one();
    let b = a;
    let c: Some<|T: Copy| -> T> = a;
    let d = c;
    let e = c;
}
",
        None,
    );
    check(
        "once.accept",
        "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 0 } }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn twice() -> u32 {
    let a = one();
    let b = a;
    b.show()
}
",
        None,
    );
    check(
        "move.reject",
        "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 0 } }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn twice() -> u32 {
    let a = one();
    let b = a;
    a.show()
}
",
        Some("the place passed for self is not whole"),
    );
    // RFC 0162 checks the actual field at this instantiation. The
    // concrete u32 witness cannot make an unpromised use a copy.
    check(
        "wrapped-copy.accept",
        "
#[derive(Copy)] struct Wrap<T> { value: T }
fn one() -> Some<|S: Copy| -> S> { 1u32 }
fn twice() {
    let a = Wrap { value: one() };
    let b = a;
    let c = a;
    let h: Some<|S: Copy| -> S> = 1u32;
    let d = Wrap { value: h };
    let e = d;
    let f = d;
}
",
        None,
    );
    check(
        "wrapped-move.reject",
        "
#[derive(Copy)] struct Wrap<T> { value: T }
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 0 } }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn twice() -> u32 {
    let a = Wrap { value: one() };
    let b = a;
    a.value.show()
}
",
        Some("core.check.unpack: the field value of a moved-out place"),
    );
    // Source returns an abstract reference with its own lifetime.
    // Hiding the reference must not leak that result into type identity.
    check(
        "logical-result.reject",
        "
use std::lifetime::{Lifetime, Ref, Alive};
trait Show { fn show(&self) -> u32; }
struct Num { n: u32 }
impl Show for Num { fn show(&self) -> u32 { self.n } }
impl<k: Lifetime> Show for Ref<k, Num> { fn show(&self) -> u32 { 0 } }

trait Source {
    fn take(&self) -> (k: Lifetime, r: Ref<k, Num>) gives(Alive<k>);
}
fn view<T: Source>(c: &T) -> (k: Lifetime, v: Some<|S: Show| -> S>) gives(Alive<k>) {
    c.take()
}
",
        Some("P0298"),
    );
}
