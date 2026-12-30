//! The check of what instances a program needs follows edits of declarations
//! (`core/src/generics/instances/edited.rs`). It has to find every instance
//! that a check from the start finds.
use proverb_core::generics::instances::{Instances, Library};
use proverb_target::Target;
use proverb_testkit::checked::elaborated;

/// Each source in turn is an edit of the one before. How often the kept
/// results served is `followed`.
fn follow(sources: &[&str], followed: usize) {
    let mut kept = Instances::default();
    let mut reused = 0;
    for source in sources {
        let (_, p) = elaborated(source, Target::LITTLE_64).unwrap_or_else(|e| panic!("{e}"));
        let mut fresh = Instances::default();
        assert!(fresh.check(&p, Library::Checked).rejected.is_none());
        let found = kept.check(&p, Library::Checked);
        assert!(found.rejected.is_none());
        reused += usize::from(found.kept);
        let counts = kept.counts();
        for (name, n) in fresh.counts() {
            let now = counts.get(&name).copied().unwrap_or(0);
            assert!(now >= n, "{name}: {now} of {n} instances after\n{source}");
        }
    }
    assert_eq!(reused, followed);
}

#[test]
fn a_field_of_a_field_gets_a_type_that_ends() {
    let with = |fields: &str| {
        format!(
            "struct Loud<T> {{ t: T }}
            impl<T> Drop for Loud<T> {{
                type Needs = ();
                type NeedsMut = ();
                type Gives = ();
                fn drop(&mut self) {{}}
            }}
            struct Inner {{ {fields} }}
            struct Outer {{ inner: Inner }}
            fn end<T>(t: T) {{}}
            fn run(o: Outer) {{ end(o); }}"
        )
    };
    let quiet = with("a: u32");
    let loud = with("a: Loud<u32>");
    let louder = with("a: Loud<u32>, b: Loud<u64>");
    follow(&[&quiet, &loud, &louder, &quiet, &loud], 4);
}

#[test]
fn an_inherited_method_starts_again_at_a_type_that_is_another() {
    let with = |field: &str| {
        format!(
            "fn count<T: ?Discard>(t: &T) -> u32 {{ 1u32 }}
            trait Turn {{ fn turn(&self) -> u32 {{ count(&self) }} }}
            struct Held {{ {field} }}
            impl Turn for Held {{}}
            struct Other {{ b: u32 }}
            impl Turn for Other {{}}"
        )
    };
    follow(
        &[&with("a: u32"), &with("a: u64"), &with("a: u32, b: u32")],
        2,
    );
}

#[test]
fn an_associated_type_gets_a_field_that_ends() {
    let with = |fields: &str, value: &str| {
        format!(
            "struct Loud<T> {{ t: T }}
            impl<T> Drop for Loud<T> {{
                type Needs = ();
                type NeedsMut = ();
                type Gives = ();
                fn drop(&mut self) {{}}
            }}
            struct Held {{ {fields} }}
            fn make(a: u32) -> Held {{ {value} }}
            trait Gives {{ type Item; fn give(self) -> Self::Item; }}
            struct Source {{ a: u32 }}
            impl Gives for Source {{
                type Item = Held;
                fn give(self) -> Held {{ make(self.a) }}
            }}
            fn through<G: Gives>(g: G) {{ let _ = g.give(); }}
            fn run(s: Source) {{ through(s); }}"
        )
    };
    let quiet = with("a: u32", "Held { a }");
    let loud = with("a: Loud<u32>", "Held { a: Loud { t: a } }");
    let louder = with(
        "a: Loud<u32>, b: Loud<u64>",
        "Held { a: Loud { t: a }, b: Loud { t: 1u64 } }",
    );
    follow(&[&quiet, &loud, &louder, &quiet], 3);
}

#[test]
fn new_names_reach_nothing() {
    let first = "struct A { a: u32 } fn keep(a: A) -> A { a }";
    let more = "struct A { a: u32 } struct B { a: A }
        trait Reads { fn read(&self) -> u32; }
        impl Reads for B { fn read(&self) -> u32 { self.a.a } }
        fn of<R: Reads>(r: &R) -> u32 { r.read() }
        fn keep(a: A) -> A { a }
        fn both(b: &B) -> u32 { of(&b) }";
    // without the trait again, a check starts from nothing
    follow(&[first, more, first, more], 2);
}
