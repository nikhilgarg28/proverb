//! Phase C regressions for the Chapter 13 migration: logical, charter
//! and permission behavior of the frozen legacy sources (ledger
//! M1-300..399). Each test pairs the recovered behavior with a nearby
//! program that must still reject.
use proverb_testkit::litmus;

fn accepts(source: &str) {
    if let Some(e) = litmus::report(source).all().next() {
        panic!("{source}\n{}", e.rendered);
    }
}

fn rejects(source: &str, code: &str) {
    let report = litmus::report(source);
    let errors: Vec<_> = report.all().collect();
    assert_eq!(errors.len(), 1, "{source}");
    assert_eq!(errors[0].code, code, "{}", errors[0].rendered);
}

/// M1-300 (8f0d87): a proof hole after a logical `let` sees the value
/// bound, as Core's context does (`core.ctx`), not only its type.
#[test]
fn a_hole_after_a_logical_let_knows_the_value() {
    accepts("logic fn law() -> @(0 === 0) { let zero: Nat = 0; let proof: @(zero === 0) = _; _ }");
    accepts("logic fn law(n: Nat) -> @(n === n) { let m: Nat = n; let p: @(m === n) = _; _ }");
    accepts(
        "logic fn law() -> @(true === true) { let t: bool = true; let p: @(t === true) = _; _ }",
    );
    // The value is the one bound: another value proves nothing.
    rejects(
        "logic fn law() -> @(0 === 0) { let one: Nat = 1; let proof: @(one === 0) = _; _ }",
        "P0312",
    );
    rejects(
        "logic fn law(n: Nat, k: Nat) -> @(n === n) { let m: Nat = k; let p: @(m === n) = _; _ }",
        "P0312",
    );
}

/// A charter with one stake, shared by the permission tests below.
const PIECE: &str = r#"use std::perm::Charter;

#[derive(Logical, Copy)]
enum Piece { Empty }

logic fn unique(a: Piece, b: Piece) -> @(a === b) {
    match a { Piece::Empty => match b { Piece::Empty => _ } }
}

impl Charter for Piece {
    logic fn join(a: Self, b: Self) -> Self { a }
    logic fn valid(a: Self) -> Prop { (0 === 0) }
    logic fn empty() -> Self { Piece::Empty }
    logic fn comm(a: Self, b: Self) -> @(Self::join(a, b) === Self::join(b, a)) {
        unique(Self::join(a, b), Self::join(b, a))
    }
    logic fn assoc(a: Self, b: Self, c: Self)
        -> @(Self::join(Self::join(a, b), c) === Self::join(a, Self::join(b, c))) {
        unique(Self::join(Self::join(a, b), c), Self::join(a, Self::join(b, c)))
    }
    logic fn unit(a: Self) -> @(Self::join(a, Self::empty()) === a) {
        unique(Self::join(a, Self::empty()), a)
    }
    logic fn valid_part(a: Self, b: Self, v: @(Self::valid(Self::join(a, b))))
        -> @(Self::valid(a)) {
        rewrite Self::valid(Self::join(a, b)) => (0 === 0) using prove!(Self::valid(Self::join(a, b)) === unfold!(Self::valid(Self::join(a, b))));
        rewrite Self::valid(a) => (0 === 0) using prove!(Self::valid(a) === unfold!(Self::valid(a)));
        v
    }
    logic fn valid_empty() -> @(Self::valid(Self::empty())) {
        rewrite Self::valid(Self::empty()) => (0 === 0) using prove!(Self::valid(Self::empty()) === unfold!(Self::valid(Self::empty())));
        _
    }
}

logic fn empty_is_valid<R: ?Discard + Charter>() -> @(R::valid(R::empty())) { R::valid_empty() }
logic fn take_valid_part<R: ?Discard + Charter>(a: R, b: R, v: @(R::valid(R::join(a, b))))
    -> @(R::valid(a)) { R::valid_part(a, b, v) }
logic fn concrete() -> @(Piece::valid(Piece::empty())) { empty_is_valid<Piece>() }
use std::perm::{Asset, Deed};
"#;

/// M1-301 (4db8da, a634a7, b06670): a run-time function's by-value
/// parameter of a logical type (`place: Asset<Piece>`, `stake: R` with
/// `R: Charter`) is a logical parameter: a call passes the argument as a
/// term, whether it is a logical call, a logical result or a run-time
/// value read at its model. Before, any such call failed in the checker.
#[test]
fn logical_parameters_of_runtime_functions_take_terms() {
    let relay = "fn relay(place: Asset<Piece>, stake: Piece, share: Deed<Piece>(place, stake))
            -> Deed<Piece>(place, stake) { share }";
    accepts(&format!(
        "{PIECE}{relay}
        fn main() -> u32 {{
            let (a, d) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let d = relay(a, Piece::empty(), d);
            let v = Deed<Piece>::validate(&d);
            1
        }}"
    ));
    accepts(&format!(
        "{PIECE}fn relay<R: ?Discard + Charter>(place: Asset<R>, stake: R, share: Deed<R>(place, stake))
            -> Deed<R>(place, stake) {{ share }}
        fn main() -> u32 {{
            let (a, d) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let d = relay<Piece>(a, Piece::empty(), d);
            let v = Deed<Piece>::validate(&d);
            1
        }}"
    ));
    accepts(&format!(
        "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
        fn main() -> u32 {{ let y: u32 = 5; take(y, 1) }}"
    ));
    // The deed must still be at the asset passed beside it.
    rejects(
        &format!(
            "{PIECE}{relay}
            fn main() -> u32 {{
                let (a, d) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
                let (b, e) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
                let d = relay(b, Piece::empty(), d);
                let v = Deed<Piece>::validate(&d);
                let w = Deed<Piece>::validate(&e);
                1
            }}"
        ),
        "P0224",
    );
    // A logical argument is checked against the contract as any other.
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
            fn main() -> u32 {{ take(4, 1) }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) needs(@(n === 5)) {{ x }}
            fn main() -> u32 {{ let y: u32 = 4; take(y, 1) }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}fn take(n: Nat, x: u32) -> (r: u32) gives(@(n === 5)) {{ x }}
            fn main() -> u32 {{ take(5, 1) }}"
        ),
        "P0312",
    );
}

/// `perm.index-eq`: a permission, or a record holding one, moves to
/// indices proved equal to its own, by the library's `Deed::cast`; with no
/// proof it does not move, even where no field mentions the index.
#[test]
fn permissions_move_to_indices_proved_equal() {
    let records = "#[derive(!Discard)]
        perm Right(k: Asset<Piece>) {
            owned: Deed<Piece>(k, Piece::empty()),
        }
        #[derive(!Discard)]
        perm Tag(n: Nat) {
            asset: Asset<Piece>,
            owned: Deed<Piece>(asset, Piece::empty()),
        }";
    accepts(&format!(
        "{PIECE}fn re<x: Asset<Piece>, a: Piece, b: Piece>(d: Deed<Piece>(x, a), same: @(a === b))
            -> Deed<Piece>(x, b) {{
            let moved: Deed<Piece>(x, b) = d;
            moved
        }}
        fn main() -> u32 {{ 1 }}"
    ));
    accepts(&format!(
        "{PIECE}{records}
        fn reindex<k: Asset<Piece>, j: Asset<Piece>>(right: Right(k), same: @(k === j)) -> Right(j) {{
            let moved: Right(j) = right;
            moved
        }}
        fn retag<n: Nat, m: Nat>(t: Tag(n), same: @(n === m)) -> Tag(m) {{
            let moved: Tag(m) = t;
            moved
        }}
        fn main() -> u32 {{ 1 }}"
    ));
    rejects(
        &format!(
            "{PIECE}fn re<x: Asset<Piece>, a: Piece, b: Piece>(d: Deed<Piece>(x, a)) -> Deed<Piece>(x, b) {{
                let moved: Deed<Piece>(x, b) = d;
                moved
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}fn re<x: Asset<Piece>, y: Asset<Piece>, a: Piece>(d: Deed<Piece>(x, a)) -> Deed<Piece>(y, a) {{
                let moved: Deed<Piece>(y, a) = d;
                moved
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}{records}
            fn reindex<k: Asset<Piece>, j: Asset<Piece>>(right: Right(k)) -> Right(j) {{
                let moved: Right(j) = right;
                moved
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0312",
    );
    rejects(
        &format!(
            "{PIECE}{records}
            fn retag<n: Nat, m: Nat>(t: Tag(n)) -> Tag(m) {{
                let moved: Tag(m) = t;
                moved
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0312",
    );
}

/// A logic fn takes and gives a permission record whole, flattened along
/// its fields (owner decision 2026-12-15): the record moves as its
/// permission would, and its `!Discard` survives the flattening.
#[test]
fn logic_fns_take_and_give_whole_permission_records() {
    let right = "#[derive(!Discard)]
        perm Right(k: Asset<Piece>) {
            owned: Deed<Piece>(k, Piece::empty()),
        }
        logic fn forward<k: Asset<Piece>>(right: Right(k)) -> (out: Right(k)) { right }
        fn observe<k: Asset<Piece>>(right: Right(k)) -> u32 {
            let Right { owned } = right;
            let validity = Deed<Piece>::validate(&owned);
            42
        }";
    accepts(&format!(
        "{PIECE}{right}
        fn main() -> u32 {{
            let (k, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let right: Right(k) = Right {{ owned }};
            let right = forward<k>(right);
            observe<k>(right)
        }}"
    ));
    // the record a logic fn gives has the indices it gives, unwritten
    accepts(&format!(
        "{PIECE}{right}
        logic fn make() -> (key: Asset<Piece>, right: Right(key)) {{
            let (key, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let right: Right(key) = Right {{ owned }};
            (key, right)
        }}
        logic fn swap<k: Asset<Piece>, j: Asset<Piece>>(x: Right(k), y: Right(j))
            -> (a: Right(j), b: Right(k)) {{ (y, x) }}
        fn main() -> u32 {{
            let (k, x) = make();
            let (j, y) = make();
            let (a, b) = swap<k, j>(x, y);
            let first = observe<j>(a);
            observe<k>(b)
        }}"
    ));
    rejects(
        &format!(
            "{PIECE}{right}
            logic fn bad<k: Asset<Piece>, j: Asset<Piece>>(right: Right(k)) -> (out: Right(j)) {{ right }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0200",
    );
    rejects(
        &format!(
            "{PIECE}{right}
            logic fn lose<k: Asset<Piece>>(right: Right(k)) -> @(0 === 0) {{ _ }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0311",
    );
    rejects(
        &format!(
            "{PIECE}{right}
            logic fn twice<k: Asset<Piece>>(right: Right(k)) -> (a: Right(k), b: Right(k)) {{
                (right, right)
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0224",
    );
    rejects(
        &format!(
            "{PIECE}{right}
            fn main() -> u32 {{
                let (k, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
                let right: Right(k) = Right {{ owned }};
                let a = forward<k>(right);
                let b = forward<k>(right);
                observe<k>(a)
            }}"
        ),
        "P0310",
    );
}

/// A record whose permission a logic fn can read through `&`, a
/// constructor and a run-time fn that takes it apart.
const COUNTED: &str = "#[derive(!Discard)]
    perm Counted(k: Asset<Piece>) {
        count: Nat,
        owned: Deed<Piece>(k, Piece::empty()),
    }
    fn make<k: Asset<Piece>>(owned: Deed<Piece>(k, Piece::empty())) -> (out: Counted(k)) {
        let out: Counted(k) = Counted { count: 42, owned };
        out
    }
    fn release<k: Asset<Piece>>(right: Counted(k)) -> u32 {
        let Counted { count, owned } = right;
        let valid = Deed<Piece>::validate(&owned);
        42
    }";

/// `main` making a `Counted(k)` named `right`, running `body`, then
/// releasing it.
fn with_right(body: &str) -> String {
    format!(
        "fn main() -> u32 {{
            let (k, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let right = make<k>(owned);
            {body}
            release<k>(right)
        }}"
    )
}

/// M1-304: a logic fn's `&R` parameter is the record's snapshot
/// (`types.logical.snapshot.perm`): its logical fields are read, at the
/// indices the parameter is at, and no permission is used through it.
/// Permissions are lent through `needs(v: &R)`, whose record must be
/// `Fungible`.
#[test]
fn logic_fns_read_borrowed_records_as_snapshots() {
    let read = "logic fn read<k: Asset<Piece>>(right: &Counted(k)) -> Nat { right.count }";
    accepts(&format!(
        "{PIECE}{COUNTED}{read}{}",
        with_right("let n = read<k>(&right);")
    ));
    // the indices of the record passed are those the parameter is at
    rejects(
        &format!(
            "{PIECE}{COUNTED}{read}{}",
            with_right(
                "let (j, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
                let n = read<j>(&right);"
            )
        ),
        "P0224",
    );
    // a snapshot grants nothing
    rejects(
        &format!(
            "{PIECE}{COUNTED}
            logic fn certify<k: Asset<Piece>>(right: &Counted(k)) -> @(Piece::valid(Piece::empty())) {{
                Deed<Piece>::validate(&right.owned)
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0230",
    );
    // a record in `needs` is `Fungible` (`fn.contract.fungible`)
    rejects(
        &format!(
            "{PIECE}{COUNTED}
            logic fn certify<k: Asset<Piece>>() -> @(Piece::valid(Piece::empty()))
                needs(right: &Counted(k))
            {{
                let Counted {{ count, owned }} = right;
                Deed<Piece>::validate(&owned)
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0200",
    );
}

/// M1-304: a logic member of an implementation for an indexed record
/// does not take the implementation's index, which its witness over the
/// snapshot cannot depend on (`core.check.trait`); a receiver written
/// with its indices is at them.
#[test]
fn logic_members_of_implementations_for_indexed_records() {
    let counter = "trait Counter { logic fn total(value: &Self) -> Nat; }
        impl<key: Asset<Piece>> Counter for Counted(key) {
            logic fn total(value: &Self) -> Nat { value.count }
        }";
    accepts(&format!(
        "{PIECE}{COUNTED}{counter}{}",
        with_right(
            "let n = Counted::total(&right);
            let m = <Counted(k) as Counter>::total(&right);"
        )
    ));
    rejects(
        &format!(
            "{PIECE}{COUNTED}{counter}{}",
            with_right(
                "let (j, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
                let m = <Counted(j) as Counter>::total(&right);"
            )
        ),
        "P0224",
    );
}

/// M1-305: `same` of a record is proved by record extensionality
/// (`fn.contract.fungible`): two snapshots whose fields the proof checker
/// converts are equal, so a record of permissions alone is `Fungible` and
/// is lent through `needs(v: &R)`. A record with a logical field is not
/// proved `same` from nothing.
#[test]
fn records_of_permissions_are_lent_through_needs() {
    let held = "use std::perm::Fungible;
        #[derive(!Discard)]
        perm Held(k: Asset<Piece>) {
            owned: Deed<Piece>(k, Piece::empty()),
        }
        impl<k: Asset<Piece>> Fungible for Held(k) {
            logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
        }
        logic fn certify<k: Asset<Piece>>() -> @(Piece::valid(Piece::empty()))
            needs(right: &Held(k))
        {
            let Held { owned } = right;
            Deed<Piece>::validate(&owned)
        }";
    accepts(&format!(
        "{PIECE}{held}
        fn main() -> u32 {{
            let (k, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
            let right: Held(k) = Held {{ owned }};
            let valid = certify<k>() #{{right: &right}};
            let Held {{ owned }} = right;
            let again = Deed<Piece>::validate(&owned);
            1
        }}"
    ));
    rejects(
        &format!(
            "{PIECE}{COUNTED}
            use std::perm::Fungible;
            impl<k: Asset<Piece>> Fungible for Counted(k) {{
                logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) {{ _ }}
            }}
            fn main() -> u32 {{ 1 }}"
        ),
        "P0312",
    );
}
