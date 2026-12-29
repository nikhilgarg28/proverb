//! Trait values from source through the chapter 13 checker: construction
//! (`core.any.construct`), taking apart by `match` and `let`
//! (`core.any.open`), and the close at every exit (`core.any.close`,
//! `core.any.exit`).

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

const DECLS: &str = "
use std::mem::Ptr;

trait Show {
    fn show(&self) -> u32;
}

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
type Tagged = Any<|S: Show| -> (Holder<S>, u32)>;

struct Owned<T> {
    t: Ptr<T>,
}

impl<T> Drop for Owned<T> {
    fn drop(&mut self) {}
}

fn eat<T: Show>(_o: Owned<T>) -> u32 {
    1
}

trait Source { type Item; fn get(&self) -> Self::Item; }
impl Source for Num { type Item = u32; fn get(&self) -> u32 { self.n } }
type Fixed = Any<|S: Source<Item = u32>| -> Holder<S>>;
fn got<T: Source<Item = u32>>(_h: &Holder<T>) -> u32 { 3 }

type Kept = Any<|S: Show| -> Owned<S>>;
";

/// Functions the checker accepts, by name, and the statements their Core
/// bodies must have.
const ACCEPT: &[(&str, &str, &[&str])] = &[
    (
        "field",
        "fn field(x: &(Shown, u32)) -> u32 {
            match &x.0 {
                Any::<S>(h) => shown(&h),
            }
        }",
        &["hold ", "open ", "pack ", "release "],
    ),
    (
        "fixed",
        "fn fixed(h: Holder<Num>) -> Fixed { Any(h) }",
        &["Item = u32"],
    ),
    (
        "opened",
        "fn opened(x: &Fixed) -> u32 { let Any::<S>(b) = &x; got(&b) }",
        &["open x:", "got<S>"],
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
        &[
            "open x: ",
            "as <S>",
            "hold $held",
            " = &x@any;",
            "shown<S>(&$held",
            "release $held",
            "pack x;",
        ],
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
        "let_read",
        "fn let_read(x: &Shown) -> u32 {
            let Any::<S>(b) = &x;
            shown(&b)
        }",
        &["open x:", "release $held", "pack x;"],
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
        &["pack x;", "return (5u32)"],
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
    (
        "take_or_leave",
        "fn take_or_leave(x: Kept, stop: bool) -> u32 {
            let Any::<S>(o) = x;
            if stop { return 2; }
            eat(o)
        }",
        &[
            "o := move x@any;",
            "$drop<example::Owned<S>>(move o)",
            "return (2u32)",
            "eat<S>(move o)",
        ],
    ),
    (
        "lend_word",
        "fn lend_word(x: &Tagged) -> &u32 {
            let Any::<S>(p) = &x;
            p.1
        }",
        &["open x:", " = &x@any;", "return places"],
    ),
    (
        "edit_word",
        "fn edit_word(x: &mut Tagged) -> &mut u32 {
            match &mut x { Any::<S>(p) => p.1 }
        }",
        &["open x:", "return places"],
    ),
];

/// Forms elaboration does not take apart yet, with what it says.
const UNSUPPORTED: &[(&str, &str)] = &[(
    "fn guarded(x: Shown, b: bool) -> u32 {
            match &x {
                Any::<S>(h) if b => shown(&h),
                Any::<S>(h) => shown(&h),
            }
        }",
    "two trait value patterns on one value",
)];

#[test]
fn trait_values_reach_the_chapter13_checker() {
    let st = &mut c::new_store();
    let mut source = DECLS.to_string();
    for (_, text, _) in ACCEPT {
        source.push_str(text);
        source.push('\n');
    }
    let resolved = resolve(PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let (std, view, _) = std_library(st, &resolved, &checked, 0).unwrap();
    let kernel = c::kernel::LibraryKernel::admit(st, &std).unwrap();
    let (mut program, _) = chapter13_program_after(st, &resolved, &checked, &view, &std)
        .unwrap_or_else(|s| panic!("trait values elaborate: {}", s.why));
    if let Err(e) = c::check::check_program_over(st, &program, Some(&FactSearch), &kernel) {
        panic!("the checker rejects the program: {e}");
    }
    let mut missing = vec![];
    for (name, _, shapes) in ACCEPT {
        let body = program
            .bodies
            .find(&format!("example::{name}"))
            .unwrap_or_else(|| panic!("{name} has a body"));
        let mut printed = String::new();
        c::print::stmt(st, &mut printed, 0, &body.read());
        for shape in *shapes {
            if !printed.contains(shape) {
                missing.push(format!("{name}: `{shape}` in\n{printed}"));
            }
        }
    }

    // In an accessor the hold travels with the result. Packing before
    // the caller releases it would invalidate the returned place.
    let index = program.bodies.position("example::lend_word").unwrap();
    let original = program.bodies.shared(index);
    program.bodies.edit(index, |mut stmt| {
        loop {
            match stmt {
                c::Stmt::Var { rest, .. }
                | c::Stmt::Hold { rest, .. }
                | c::Stmt::OpenAny { body: rest, .. } => stmt = rest,
                c::Stmt::RetPlaces { .. } => {
                    *stmt = c::Stmt::Pack {
                        p: c::Place::Loc { x: "x".to_string() },
                        proofs: vec![],
                        rest: Box::new(stmt.clone()),
                    };
                    break;
                }
                _ => panic!("expected a borrowed return in lend_word"),
            }
        }
    });
    match c::check::check_program_over(st, &program, Some(&FactSearch), &kernel) {
        Ok(_) => panic!("returned a place after packing its parent"),
        Err(e) => assert_eq!(e.rule, c::error::Rule::AnyClose, "{e}"),
    }
    program.bodies.set(index, original);

    // Removing just the close must invalidate an otherwise well-typed
    // borrowed opening. Restore it before mutating construction evidence.
    let index = program.bodies.position("example::let_read").unwrap();
    let original = program.bodies.shared(index);
    program.bodies.edit(index, |mut stmt| {
        loop {
            match stmt {
                c::Stmt::Pack { rest, .. } => {
                    *stmt = (**rest).clone();
                    break;
                }
                c::Stmt::Var { rest, .. }
                | c::Stmt::Assign { rest, .. }
                | c::Stmt::Hold { rest, .. }
                | c::Stmt::Release { rest, .. }
                | c::Stmt::LetE { rest, .. }
                | c::Stmt::Clear { rest, .. }
                | c::Stmt::OpenAny { body: rest, .. } => stmt = rest,
                _ => {
                    let mut printed = String::new();
                    c::print::stmt(st, &mut printed, 0, stmt);
                    panic!("expected a close in let_read, saw {printed}");
                }
            }
        }
    });
    match c::check::check_program_over(st, &program, Some(&FactSearch), &kernel) {
        Ok(_) => panic!("return passed with a borrowed value open"),
        Err(e) => assert_eq!(e.rule, c::error::Rule::AnyExit, "{e}"),
    }
    program.bodies.set(index, original);

    // Keep the real trait evidence and witness. Change only the required
    // associated type after source checking. Core must reject the package.
    let index = program.bodies.position("example::fixed").unwrap();
    let original = program.bodies.shared(index);
    program.bodies.edit(index, |mut stmt| {
        while let c::Stmt::Var { rest, .. } = stmt {
            stmt = rest;
        }
        let c::Stmt::Assign {
            r:
                c::RVal::AnyMk {
                    ty: c::Ty::Any { binders, .. },
                    ..
                },
            ..
        } = stmt
        else {
            panic!("expected the construction in fixed")
        };
        binders[0].0[0].2[0].1 = c::Ty::Bool;
    });
    match c::check::check_program_over(st, &program, Some(&FactSearch), &kernel) {
        Ok(_) => panic!("construction passed with a different associated type"),
        Err(e) => assert_eq!(e.rule, c::error::Rule::CheckEvidence, "{e}"),
    }
    program.bodies.set(index, original);

    // A well-typed payload alone must not authorize construction.
    let index = program.bodies.position("example::make").unwrap();
    program.bodies.edit(index, |mut stmt| {
        while let c::Stmt::Var { rest, .. } = stmt {
            stmt = rest;
        }
        let c::Stmt::Assign {
            r: c::RVal::AnyMk { evidence, .. },
            ..
        } = stmt
        else {
            panic!("expected the construction in make")
        };
        assert_eq!(evidence.len(), 1);
        evidence.clear();
    });
    match c::check::check_program_over(st, &program, Some(&FactSearch), &kernel) {
        Ok(_) => panic!("construction passed without evidence"),
        Err(e) => assert_eq!(e.rule, c::error::Rule::CheckEvidence, "{e}"),
    }

    assert!(missing.is_empty(), "{}", missing.join("\n"));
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
