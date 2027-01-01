//! Opening an Any must preserve the ownership of its payload, even if
//! the hidden type occurs only in a Phantom field.
use proverb_target::Target;
use proverb_testkit::checked::finished;

const DECLS: &str = "
use std::marker::Phantom;
trait Format { fn decode(bits: u32) -> u32; }
#[derive(Phantom)]
struct Marker<F> {}
type Message = Any<|F: Format| -> (Marker<F>, u32)>;
struct Owned<F> { tag: Marker<F>, n: u32 }
impl<F> Drop for Owned<F> {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
#[derive(Phantom, !Discard)]
struct Token<F> {}
type Permit = Any<|F: Format| -> Token<F>>;
type Kept = Any<|F: Format| -> Owned<F>>;
fn eat<F: Format>(_o: Owned<F>) -> u32 { 1 }
fn main() -> u32 { 42 }
";

#[test]
fn a_payload_is_owned_or_borrowed_and_each_opening_is_fresh() {
    let target = Target::host();
    let library = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let cases = [
        (
            "use std::boxed::Box;
            type Batch = Any<|F: Format| -> [Box<F, Malloc>; 2]>;
            fn lose(m: Batch) { let Any::<F>(_boxes) = m; }",
            Some("core.ctx.drop"),
        ),
        (
            "use std::boxed::Box;
            type Parcel = Any<|F: Format| -> Box<F, Malloc>>;
            fn lose(m: Parcel) { let Any::<F>(b) = m; }",
            Some("linear"),
        ),
        (
            "use std::boxed::Box;
            type Parcel = Any<|F: Format| -> Box<F, Malloc>>;
            fn lose(m: Parcel) {}",
            Some("core.ctx.drop"),
        ),
        (
            "struct Frame<T: Format> { bits: u32 }
            fn accept(_m: Any<|F: Format| -> Frame<F>>) {}",
            None,
        ),
        (
            "trait Other {}
            struct Frame<T: Format> { bits: u32 }
            fn reject(_m: Any<|F: Other| -> Frame<F>>) {}",
            Some("the payload requires the hidden type to implement `Format`"),
        ),
        (
            // Copying a pointer out leaves its temporary package whole.
            // The root must still exist when the opening is closed.
            "use std::mem::Ptr;
            type Handle = Any<|F: Format| -> Ptr<F>>;
            fn pass(h: Handle) -> Handle { h }
            fn temporary(h: Handle) -> u32 {
                let Any::<F>(_p) = pass(h);
                F::decode(42)
            }",
            None,
        ),
        (
            "fn preserve(m: Permit) -> Permit { let Any::<F>(p) = m; Any(p) }",
            None,
        ),
        (
            "fn lose(m: Permit) { let Any::<F>(p) = m; }",
            Some("linear"),
        ),
        (
            "fn borrow(m: &Message, other: &u32, stop: bool) -> &u32 {
            let Any::<F>(p) = &m;
            if stop { return other; }
            &p.1
        }",
            None,
        ),
        (
            "fn early(m: &Message, stop: bool) -> &u32 {
            let Any::<F>(p) = &m;
            if stop { return &p.1; }
            &p.1
        }",
            None,
        ),
        (
            "fn take(m: Kept) -> u32 { let Any::<F>(p) = m; eat(p) }",
            None,
        ),
        (
            "fn leave(m: Kept) -> u32 { let Any::<F>(p) = m; p.n }",
            None,
        ),
        (
            "fn twice(m: Kept) -> u32 { let Any::<F>(p) = m; let a = eat(p); eat(p) }",
            Some("core.check.move"),
        ),
        (
            "fn detach(m: &Kept) -> u32 { let Any::<F>(p) = &m; eat(*p) }",
            Some("core.check.hold"),
        ),
        (
            "fn write(m: &Message) -> &mut u32 { let Any::<F>(p) = &m; &mut p.1 }",
            Some("P0210"),
        ),
        (
            "fn mix(m: Message, n: Message) {
            let Any::<F>(x) = m;
            let Any::<G>(y) = n;
            let mut a = x;
            a = y;
        }",
            Some("expected `(Marker<F>, u32)`, found `(Marker<G>, u32)`"),
        ),
    ];
    for (case, expected) in cases {
        let actual = finished(&format!("{DECLS}\n{case}"), target, &library).err();
        match (expected, actual) {
            (None, None) => {}
            (Some(reason), Some(error)) if error.contains(reason) => {}
            (_, error) => panic!("{case}\nexpected {expected:?}, got {error:?}"),
        }
    }
}

#[test]
fn closed_parameters_supply_any_evidence() {
    let target = Target::host();
    let library = proverb_sysroot::ensure(target, &mut |s| eprintln!("{s}")).unwrap();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages/any-module");
    for name in ["prelude-closed", "qualified-closed"] {
        let json = std::fs::read(root.join(format!("{name}.accept.json"))).unwrap();
        let case: serde_json::Value = serde_json::from_slice(&json).unwrap();
        let source = case["files"]["app/main.prvb"].as_str().unwrap();
        if let Err(msg) = finished(source, target, &library) {
            panic!("{name}: {msg}");
        }
        let open = format!(
            "{source}\nfn caller<T: Show>(h: Holder<T>) -> Any<|S: Show| -> Holder<S>> {{ wrap(h) }}"
        );
        assert!(
            finished(&open, target, &library)
                .err()
                .unwrap()
                .contains("P0225")
        );
    }
}
