//! Trait values from source through the chapter 13 checker: construction
//! (`core.any.construct`), taking apart by `match` and `let`
//! (`core.any.open`), and the close at every exit (`core.any.close`,
//! `core.any.exit`).

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_env, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_store::terms::Store;
use proverb_types::check_with_locals;
use std::collections::BTreeSet;

const DECLS: &str = "
use std::lifetime::Lifetime;
use std::mem::Ptr;

trait Show {
    fn show(&self) -> u32;
}

#[derive(Copy)]
struct Num {
    n: u32,
}

impl Show for Num {
    fn show(&self) -> u32 {
        self.n
    }
}

struct Holder<T> {
    t: Ptr<T>,
}

fn shown<T: Show>(_h: &Holder<T>) -> u32 {
    0
}

fn take<T: Show>(_h: Holder<T>) -> u32 {
    1
}

type Shown = Any<|S: Show| -> Holder<S>>;

struct Owned<T> {
    t: Ptr<T>,
}

impl<T> Drop for Owned<T> {
    fn drop(&mut self) {}
}

fn eat<T: Show>(_o: Owned<T>) -> u32 {
    1
}

type Kept = Any<|S: Show| -> Owned<S>>;

trait Source {
    type Item;
    fn get(&self) -> Self::Item;
}

impl Source for Num {
    type Item = u32;
    fn get(&self) -> u32 {
        self.n
    }
}

fn got<T: Source<Item = u32>>(h: &Holder<T>) -> u32 {
    3
}

trait Within<k: Lifetime> {
    fn inside(&self) -> u32;
}

impl<k: Lifetime> Within<k> for Num {
    fn inside(&self) -> u32 {
        self.n
    }
}

fn inside<k: Lifetime, T: Within<k>>(_h: &Holder<T>) -> u32 {
    2
}
";

/// Functions the checker accepts, by name, and the statements their Core
/// bodies must have.
const ACCEPT: &[(&str, &str, &[&str])] = &[
    (
        "copied",
        "fn copied(h: Holder<Num>) -> u32 {
            let x: Any<|S: Show + Copy| -> Holder<S>> = Any(h);
            match &x {
                Any::<S>(b) => shown(&b),
            }
        }",
        &["%any0.0: Copy + example::Show|", "shown<S>(&x@any)"],
    ),
    (
        "fixed",
        "fn fixed(h: Holder<Num>) -> u32 {
            let x: Any<|S: Source<Item = u32>| -> Holder<S>> = Any(h);
            match &x {
                Any::<S>(b) => got(&b),
            }
        }",
        &["%any0.0: example::Source|", "got<S>(&x@any)"],
    ),
    (
        "field",
        "fn field(x: &(Shown, u32)) -> u32 {
            match &x.0 {
                Any::<S>(h) => shown(&h),
            }
        }",
        &[
            "hold $held",
            "shown<S>(&$held",
            "pack $held",
            "release $held",
        ],
    ),
    (
        "field_mut",
        "fn field_mut(x: &mut (Shown, u32)) -> u32 {
            match &x.0 {
                Any::<S>(h) => shown(&h),
            }
        }",
        &["hold $held"],
    ),
    (
        "guarded",
        "fn guarded(x: Shown, b: bool) -> u32 {
            match &x {
                Any::<S>(h) if b => shown(&h),
                Any::<S>(h) => shown(&h),
            }
        }",
        &["as <S>", "shown<S>(&x@any)"],
    ),
    (
        "renamed",
        "fn renamed(x: Shown, b: bool) -> u32 {
            match &x {
                Any::<S>(h) if b => shown(&h),
                Any::<T>(h) => shown<T>(&h),
            }
        }",
        &["as <S>", "shown<S>(&x@any)"],
    ),
    (
        "indexed",
        "fn indexed<k: Lifetime>(h: Holder<Num>) -> u32 {
            let x: Any<|S: Within<k>| -> Holder<S>> = Any(h);
            match &x {
                Any::<S>(b) => inside<k, S>(&b),
            }
        }",
        &["Within<; k>", "inside<S; k>(&x@any)"],
    ),
    (
        "make",
        "fn make(h: Holder<Num>) -> Shown {
            Any(h)
        }",
        &["Holder<%any0.0>>[", "::Num; ](move h)"],
    ),
    (
        "read",
        "fn read(x: &Shown) -> u32 {
            match &x {
                Any::<S>(b) => shown(&b),
            }
        }",
        &["open x: ", "as <S>", "shown<S>(&x@any)", "pack x;"],
    ),
    (
        "moved",
        "fn moved(x: Shown) -> u32 {
            let Any::<S>(b) = x;
            take(b)
        }",
        &["b := move x@any;", "take<S>(move b)"],
    ),
    (
        "rehide",
        "fn rehide(x: Shown) -> Shown {
            let Any::<S>(b) = x;
            Any(b)
        }",
        &["[S; ](move b)"],
    ),
    (
        "twice",
        "fn twice(x: Shown) -> u32 {
            let a = match &x {
                Any::<S>(b) => shown(&b),
            };
            let c = match &x {
                Any::<S>(b) => shown(&b),
            };
            if a < c { a } else { c }
        }",
        &["as <S>", "as <S$1>"],
    ),
    (
        "early",
        "fn early(x: &Shown, stop: bool) -> u32 {
            let Any::<S>(b) = &x;
            if stop {
                return 5;
            }
            shown(&b)
        }",
        &["pack x;\n                return (5u32)"],
    ),
    (
        "in_loop",
        "fn in_loop(x: &Shown, n: u32) -> u32 {
            let mut i = 0;
            while i < n {
                match &x {
                    Any::<S>(b) => {
                        if shown(&b) == 0 {
                            break;
                        }
                    }
                }
                i = 1;
            }
            i
        }",
        &["break"],
    ),
    (
        "pair",
        "fn pair(p: (Shown, u32)) -> u32 {
            let (Any::<S>(b), _n) = p;
            take(b)
        }",
        &["unpack p;", "open p.0: "],
    ),
    (
        "by_mut",
        "fn by_mut(x: &mut Shown) -> u32 {
            match &mut x {
                Any::<S>(b) => shown(&b),
            }
        }",
        &["pack x;"],
    ),
    (
        "dropped",
        "fn dropped(_x: Kept) -> u32 {
            3
        }",
        &["drop<Any<"],
    ),
    (
        "plain_not_dropped",
        "fn plain_not_dropped(_x: Shown) -> u32 {
            3
        }",
        &["return (3u32)"],
    ),
    (
        "eaten",
        "fn eaten(x: Kept) -> u32 {
            let n = match x {
                Any::<S>(o) => eat(o),
            };
            n
        }",
        &["o := move x@any;"],
    ),
    // `let Any::<S>(o) = x;` with a payload that has cleanup waits on the
    // join after a `let` pattern that moves parts (a tuple of such parts
    // fails the same way).
];

/// Forms elaboration does not take apart yet, with what it says.
const UNSUPPORTED: &[(&str, &str)] = &[];

/// The checked library and its elaboration view, each built once.
fn library(
    st: &mut Store,
    resolved: &proverb_resolve::Resolved,
) -> (c::Program, proverb_elab::from_typed::Env) {
    let checked = check_with_locals(resolved, 1);
    let library = std_library(st, resolved, &checked, 64).expect("the covered library checks");
    let view = std_env(st, resolved, &checked, 64).expect("the covered library elaborates");
    (library, view)
}

#[test]
fn trait_values_reach_the_chapter13_checker() {
    let st = &mut c::new_store();
    let (std, view) = library(st, &resolve(PackageSource::from_example("fn main() {}")));
    let in_library: BTreeSet<&str> = std.fns.iter().map(|(n, _)| n.as_str()).collect();
    for (name, text, shapes) in ACCEPT {
        let source = format!("{DECLS}\n{text}\n");
        let resolved = resolve(PackageSource::from_example(&source));
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{name} type checks");
        let (program, _) = chapter13_program_after(st, &resolved, &checked, &view, &std)
            .unwrap_or_else(|s| panic!("{name} elaborates: {}", s.why));
        let fill = c::check::check_program_after(
            st,
            &program,
            &|n| in_library.contains(n),
            Some(&FactSearch),
        );
        if let Err(e) = fill {
            let mut printed = String::new();
            if let Some(body) = program
                .bodies
                .iter()
                .find(|(n, _)| n.ends_with(&format!("::{name}")))
            {
                c::print::stmt(st, &mut printed, 0, &body.1);
            }
            panic!("{name}: the checker rejects it: {e}\n{printed}");
        }
        let body = program
            .bodies
            .iter()
            .find(|(n, _)| n.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("{name} has a body"));
        let mut printed = String::new();
        c::print::stmt(st, &mut printed, 0, &body.1);
        for shape in *shapes {
            assert!(printed.contains(shape), "{name}: `{shape}` in\n{printed}");
        }
    }
}

#[test]
fn trait_value_forms_not_taken_apart_yet_say_so() {
    let st = &mut c::new_store();
    let (std, view) = library(st, &resolve(PackageSource::from_example("fn main() {}")));
    for (text, why) in UNSUPPORTED {
        let source = format!("{DECLS}\n{text}\n");
        let resolved = resolve(PackageSource::from_example(&source));
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{text} type checks");
        match chapter13_program_after(st, &resolved, &checked, &view, &std) {
            Ok(_) => panic!("{text}: elaborated"),
            Err(s) => assert!(s.why.contains(why), "{text}: {}", s.why),
        }
    }
}
