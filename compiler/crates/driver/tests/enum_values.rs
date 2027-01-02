//! Enums without a tag, or with a small one, keep their variant and their
//! payload (`layout.enum`, `layout.enum.spare`, `layout.enum.absent`). Each
//! program checks itself, in shared and in specialized generic code.

#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::runs;
use std::fmt::Write;

/// A small generator of random numbers, so that a seed gives one program.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }

    fn of<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())].clone()
    }
}

/// Types with the values to try. The program can compare those of the first
/// `COMPARED` with a literal.
const BASE: [(&str, &[&str]); 11] = [
    ("u8", &["0u8", "255u8"]),
    ("u16", &["513u16"]),
    ("u32", &["0u32", "4294967295u32"]),
    ("u64", &["18446744073709551615u64"]),
    (
        "u128",
        &["340282366920938463463374607431768211455u128", "1u128"],
    ),
    ("i8", &["-1i8", "0i8"]),
    ("bool", &["true", "false"]),
    ("char", &["'a'", "'\\0'"]),
    ("()", &["()"]),
    ("Color", &["Color::Red", "Color::Blue"]),
    ("Big", &["Big::A(true, 9u64)", "Big::B(3u32)", "Big::C"]),
];
const COMPARED: usize = 8;

#[derive(Clone)]
enum Ty {
    Base(usize),
    /// No value has it.
    Never,
    /// A type parameter of the enum.
    Param(usize),
    Option(Box<Ty>),
    Tuple(Vec<Ty>),
    Array(Box<Ty>, usize),
}

impl Ty {
    fn random(r: &mut Random, depth: u32, params: bool) -> Ty {
        let deeper = |r: &mut Random| Box::new(Ty::random(r, depth + 1, params));
        match r.below(100) {
            0..45 if params => Ty::Param(r.below(2)),
            45..60 if depth < 2 => Ty::Option(deeper(r)),
            60..72 if depth < 2 => Ty::Tuple((0..2 + r.below(2)).map(|_| *deeper(r)).collect()),
            72..78 if depth < 2 => Ty::Array(deeper(r), r.below(4)),
            _ => Ty::Base(r.below(BASE.len())),
        }
    }

    fn show(&self, args: &[Ty]) -> String {
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| t.show(args))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match self {
            Ty::Base(i) => BASE[*i].0.into(),
            Ty::Never => "Never".into(),
            Ty::Param(i) if args.is_empty() => ["T", "U"][*i].into(),
            Ty::Param(i) => args[*i].show(&[]),
            Ty::Option(t) => format!("Option<{}>", t.show(args)),
            Ty::Tuple(ts) => format!("({})", all(ts)),
            Ty::Array(t, n) => format!("[{}; {n}]", t.show(args)),
        }
    }

    /// A value, if the type has one.
    fn value(&self, r: &mut Random, args: &[Ty]) -> Option<String> {
        Some(match self {
            Ty::Base(i) => r.of(BASE[*i].1).into(),
            Ty::Never => return None,
            Ty::Param(i) => return args[*i].value(r, &[]),
            Ty::Option(t) => match t.value(r, args) {
                Some(v) if r.below(5) > 1 => format!("Some({v})"),
                _ => "None".into(),
            },
            Ty::Tuple(ts) => {
                let all: Option<Vec<_>> = ts.iter().map(|t| t.value(r, args)).collect();
                format!("({})", all?.join(", "))
            }
            Ty::Array(t, n) => {
                let all: Option<Vec<_>> = (0..*n).map(|_| t.value(r, args)).collect();
                format!("[{}]", all?.join(", "))
            }
        })
    }

    /// Whether no value has the type.
    fn empty(&self, args: &[Ty]) -> bool {
        match self {
            Ty::Never => true,
            Ty::Param(i) => args[*i].empty(&[]),
            Ty::Tuple(ts) => ts.iter().any(|t| t.empty(args)),
            Ty::Array(t, n) => *n > 0 && t.empty(args),
            Ty::Base(_) | Ty::Option(_) => false,
        }
    }

    /// Whether a value can be compared with a literal.
    fn compared(&self, args: &[Ty]) -> bool {
        match self {
            Ty::Base(i) => *i < COMPARED,
            Ty::Param(i) => args.get(*i).is_some_and(|t| t.compared(&[])),
            _ => false,
        }
    }
}

/// `E0::V1(a0, a1)`, or `E0::V1` without fields.
fn variant(e: usize, v: usize, fields: &[String]) -> String {
    match fields {
        [] => format!("E{e}::V{v}"),
        _ => format!("E{e}::V{v}({})", fields.join(", ")),
    }
}

/// Random generic enums. A generic function reads the variant, takes the value
/// apart and makes it again, wraps it in an `Option`, and writes a payload
/// through `&mut`. The caller, which knows the types, tells it the layouts of the
/// enums in its signature, and sees the same. An `Option` in a struct is laid out
/// by the generic function itself.
fn random_enums(seed: u64, count: usize) -> String {
    let r = &mut Random(seed);
    let mut out = String::from(
        "use foundation::mem::{align_of, size_of};
#[derive(Copy)]
enum Color { Red, Green, Blue }
#[derive(Copy)]
enum Big { A(bool, u64), B(u32), C }
#[derive(Copy)]
enum Never {}
fn size<T: ?Discard + ?Send>() -> usize { size_of<T>() }
fn align<T: ?Discard + ?Send>() -> usize { align_of<T>() }
",
    );
    let mut tests = 0;
    for e in 0..count {
        let mut variants: Vec<Vec<Ty>> = (0..1 + r.below(5))
            .map(|_| {
                let fields = r.of(&[0, 0, 1, 1, 2, 3]);
                (0..fields).map(|_| Ty::random(r, 0, true)).collect()
            })
            .collect();
        // both parameters have to be used, and one variant takes a bare `T`
        for p in 0..2 {
            let v = r.below(variants.len());
            variants[v].push(Ty::Param(p));
        }
        let arms = |f: &dyn Fn(usize, &[Ty]) -> String| -> String {
            let all = variants.iter().enumerate().map(|(v, fields)| f(v, fields));
            all.collect::<Vec<_>>().join(", ")
        };
        let names = |fields: &[Ty]| {
            (0..fields.len())
                .map(|i| format!("a{i}"))
                .collect::<Vec<_>>()
        };
        let blank = |fields: &[Ty]| vec!["_".to_string(); fields.len()];
        let bare = |fields: &[Ty]| fields.iter().position(|t| matches!(t, Ty::Param(0)));
        let declared = arms(&|v, fields| {
            let fields: Vec<_> = fields.iter().map(|t| t.show(&[])).collect();
            variant(e, v, &fields).replace(&format!("E{e}::"), "")
        });
        let read = arms(&|v, fields| format!("{} => {v}", variant(e, v, &blank(fields))));
        let again = arms(&|v, fields| {
            let same = variant(e, v, &names(fields));
            format!("{same} => {same}")
        });
        let set = arms(&|v, fields| {
            let mut names = blank(fields);
            match bare(fields) {
                Some(i) => {
                    names[i] = "a".into();
                    format!("{} => {{ *a = new; }}", variant(e, v, &names))
                }
                None => format!("{} => {{}}", variant(e, v, &names)),
            }
        });
        writeln!(
            out,
            "#[derive(Copy)]
enum E{e}<T, U> {{ {declared} }}
fn read{e}<T, U>(x: &E{e}<T, U>) -> usize {{ match &*x {{ {read} }} }}
fn again{e}<T: Copy, U: Copy>(x: E{e}<T, U>) -> E{e}<T, U> {{ match x {{ {again} }} }}
fn wrap{e}<T: Copy, U: Copy>(x: E{e}<T, U>, none: bool) -> Option<E{e}<T, U>> {{ if none {{ None }} else {{ Some(x) }} }}
#[derive(Copy)]
struct S{e}<T, U> {{ x: Option<E{e}<T, U>> }}
fn held{e}<T: Copy, U: Copy>(x: E{e}<T, U>, none: bool) -> S{e}<T, U> {{ S{e} {{ x: wrap{e}(x, none) }} }}
fn back{e}<T: Copy, U: Copy>(s: S{e}<T, U>) -> usize {{ match s.x {{ Some(x) => {{ let y = again{e}(x); read{e}(&y) }}, None => 99 }} }}
fn set{e}<T: Copy, U: Copy>(x: &mut E{e}<T, U>, new: T) {{ match &mut *x {{ {set} }} }}"
        )
        .unwrap();
        for _ in 0..3 {
            let arg = |r: &mut Random| match r.below(8) {
                0 => Ty::Never,
                _ => Ty::random(r, 1, false),
            };
            let args = [arg(r), arg(r)];
            let t = format!("E{e}<{}, {}>", args[0].show(&[]), args[1].show(&[]));
            let mut body = format!(
                "    if size<{t}>() != size_of<{t}>() || align<{t}>() != align_of<{t}>() {{ return 1; }}
    if size<Option<{t}>>() != size_of<Option<{t}>>() {{ return 2; }}\n"
            );
            for (v, fields) in variants.iter().enumerate() {
                let values: Option<Vec<_>> = fields.iter().map(|t| t.value(r, &args)).collect();
                let Some(mut values) = values else { continue };
                // the variant and each payload that a literal can be compared with
                let same = |x: &str, values: &[String]| {
                    let mut names = blank(fields);
                    let mut differs = String::new();
                    for (i, field) in fields.iter().enumerate() {
                        if field.compared(&args) {
                            names[i] = format!("a{i}");
                            write!(differs, "if a{i} != {} {{ return 4; }} ", values[i]).unwrap();
                        }
                    }
                    let mut check = format!("    if read{e}(&{x}) != {v} {{ return 5; }}\n");
                    // an arm that no value reaches is an error
                    let other = |w: usize| w != v && !variants[w].iter().any(|t| t.empty(&args));
                    if (0..variants.len()).any(other) {
                        let arm = variant(e, v, &names);
                        writeln!(
                            check,
                            "    match {x} {{ {arm} => {{ {differs} }} _ => {{ return 3; }} }}"
                        )
                        .unwrap();
                    }
                    check
                };
                let made = variant(e, v, &values);
                write!(
                    body,
                    "    let mut x: {t} = {made};
    let y = again{e}(x);
{}    let Some(z) = wrap{e}(x, false) else {{ return 6; }};
{}    if let Some(_) = wrap{e}(x, true) {{ return 7; }}
    let Some(w) = held{e}(x, false).x else {{ return 8; }};
{}    if back{e}(held{e}(x, false)) != {v} || back{e}(held{e}(x, true)) != 99 {{ return 9; }}
    if back{e}(S{e} {{ x: Some(x) }}) != {v} {{ return 10; }}\n",
                    same("y", &values),
                    same("z", &values),
                    same("w", &values),
                )
                .unwrap();
                if let Some(new) = args[0].value(r, &[]) {
                    writeln!(body, "    set{e}(&mut x, {new});").unwrap();
                    if let Some(i) = bare(fields) {
                        values[i] = new;
                    }
                    body += &same("x", &values);
                }
            }
            writeln!(out, "fn t{tests}() -> u32 {{\n{body}    0\n}}").unwrap();
            tests += 1;
        }
    }
    out += "fn main() -> u32 {\n";
    for t in 0..tests {
        writeln!(out, "    if t{t}() != 0 {{ return {}; }}", 100 + t % 100).unwrap();
    }
    out + "    42\n}\n"
}

#[test]
fn random_enums_keep_their_variant_and_payload() {
    for seed in 1..=4 {
        runs(&random_enums(seed, 20));
    }
}

/// A tag of two bytes and one of four, also around spare values and with a
/// payload after the tag.
fn many_variants(count: usize, width: usize) -> String {
    let names: Vec<_> = (0..count).map(|i| format!("N{i}")).collect();
    let names = names.join(", ");
    let last = count - 1;
    format!(
        "use foundation::mem::size_of;
#[derive(Copy)]
enum Many {{ {names} }}
#[derive(Copy)]
enum Held {{ Full(u8), {names} }}
fn many(x: Many) -> usize {{ match x {{ Many::N0 => 1, Many::N255 => 2, Many::N{last} => 3, _ => 4 }} }}
fn held(x: Held) -> usize {{ match x {{ Held::Full(a) => a as usize, Held::N0 => 1, Held::N{last} => 3, _ => 4 }} }}
fn maybe<T>(x: Option<T>) -> bool {{ match x {{ Some(_) => true, None => false }} }}
fn main() -> u32 {{
    if size_of<Many>() != {width} || size_of<Option<Many>>() != {width} {{ return 1; }}
    if size_of<Held>() != {} {{ return 2; }}
    if many(Many::N0) != 1 || many(Many::N255) != 2 || many(Many::N{last}) != 3 || many(Many::N7) != 4 {{ return 3; }}
    if held(Held::Full(200)) != 200 || held(Held::N0) != 1 || held(Held::N{last}) != 3 || held(Held::N9) != 4 {{ return 4; }}
    if maybe<Many>(None) || !maybe(Some(Many::N{last})) || !maybe(Some(Many::N0)) {{ return 5; }}
    if maybe<Held>(None) || !maybe(Some(Held::N{last})) || !maybe(Some(Held::Full(255))) {{ return 6; }}
    42
}}
",
        2 * width
    )
}

#[test]
fn a_tag_of_two_bytes_for_more_than_256_variants() {
    runs(&many_variants(257, 2));
}

/// On one backend only, since each build takes most of a minute. All six passed
/// when this was written.
#[test]
fn a_tag_of_four_bytes_for_more_than_65536_variants() {
    let w = workspace::Workspace::new();
    w.write("main.prvb", many_variants(65_537, 4));
    let out = w.run(&["run", "--backend", "c", "main.prvb"]);
    let found = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(42), "{found}");
}

/// Bounds of numbers in structs (`layout.spare.read`), also in shared code.
#[test]
fn bounds_in_proofs_give_spare_values() {
    runs(
        r#"use foundation::mem::size_of;
const SECOND: u32 = 1_000;
struct Nanos { nanos: u32, ok: @(nanos < SECOND) }
struct Near { n: i8, ok: @(n >= -5 && !(n == 5)) }
struct Q<const N: usize> { n: usize, ok: @(n < N) }
struct W<T> { t: T, n: u8, ok: @(3 <= n <= 9) }
enum Due { At(Nanos), Soon, Never }
fn code<T>(x: Option<T>) -> u32 { match x { Some(_) => 1, None => 0 } }
fn wrap<T>(t: T, some: bool) -> Option<W<T>> { if some { Some(W { t, n: 4, ok: _ }) } else { None } }
fn inner<T>(x: Option<W<T>>) -> u32 { match x { Some(w) => w.n as u32, None => 100 } }
fn due(d: &Due) -> u32 { match d { Due::At(n) => n.nanos, Due::Soon => 5000, Due::Never => 6000 } }
fn seven() -> Q<7> { Q { n: 6, ok: _ } }
fn main() -> u32 needs(Abort) {
    assert(size_of<Option<Nanos>>() == 4);
    assert(size_of<Due>() == 4);
    assert(size_of<Option<Near>>() == 1);
    assert(size_of<Option<Q<7>>>() == 8);
    assert(size_of<Option<W<u16>>>() == 4);
    assert(code(Some(Nanos { nanos: 999, ok: _ })) == 1);
    assert(code<Nanos>(None) == 0);
    assert(code(Some(Near { n: -5, ok: _ })) == 1);
    assert(code<Near>(None) == 0);
    assert(code(Some(seven())) == 1);
    assert(code<Q<7>>(None) == 0);
    assert(inner(wrap(9u16, true)) == 4);
    assert(inner(wrap(9u16, false)) == 100);
    assert(inner(wrap((), true)) == 4);
    assert(inner(wrap(7u128, false)) == 100);
    assert(due(&Due::At(Nanos { nanos: 999, ok: _ })) == 999);
    assert(due(&Due::Soon) == 5000);
    assert(due(&Due::Never) == 6000);
    42
}
"#,
    );
}

/// A field whose type is a type parameter has the spare values of the integer type it is.
/// Shared code reads which one from the record of the type.
#[test]
fn a_type_parameter_that_is_an_integer_is_bounded() {
    runs(
        r#"use foundation::mem::{size_of};
use std::num::{NonZero, Zeroable};
fn size<T: Copy + Zeroable>() -> usize { size_of<NonZero<T>>() }
fn made<T: Copy + Zeroable>(x: T) -> Option<NonZero<T>> { NonZero::new(x) }
fn is<T: Copy + Zeroable>(x: Option<NonZero<T>>) -> bool { match x { Some(_) => true, None => false } }
struct Cells<T: Copy + Zeroable> { a: u8, x: T, ok: @(!(x === T::zero_value()) && a < 200) }
fn cells<T: Copy + Zeroable>(x: Option<Cells<T>>) -> u32 { match x { Some(c) => c.a as u32, None => 999 } }
fn main() -> u32 needs(Abort) {
    assert(size_of<Option<NonZero<u16>>>() == 2);
    assert(size_of<Option<NonZero<i8>>>() == 1);
    assert(size_of<Option<NonZero<i16>>>() == 2);
    assert(size_of<Option<NonZero<i32>>>() == 4);
    assert(size_of<Option<NonZero<i64>>>() == 8);
    assert(size_of<Option<NonZero<i128>>>() == 16);
    assert(size_of<Option<NonZero<isize>>>() == 8);
    assert(size_of<Option<NonZero<u8>>>() == 1);
    assert(size_of<Option<NonZero<u32>>>() == 4);
    assert(size_of<Option<NonZero<u64>>>() == 8);
    assert(size_of<Option<NonZero<u128>>>() == 16);
    assert(size_of<Option<NonZero<usize>>>() == 8);
    assert(size_of<Option<Cells<u16>>>() == 4);
    assert(size<u64>() == 8);
    assert(is(made(5u8)));
    assert(!is(made(0u8)));
    assert(is(made(-5i128)));
    assert(is(made(-170141183460469231731687303715884105728i128)));
    assert(is(made(18446744073709551616u128)));
    assert(!is(made(0u128)));
    assert(is(made(18446744073709551615u64)));
    assert(!is(made(0i128)));
    assert(is(made(5usize)));
    assert(!is(made(0usize)));
    assert(!is(made(0i32)));
    assert(is(made(1i32)));
    assert(cells<u16>(None) == 999);
    assert(cells(Some(Cells { a: 3, x: 7u16, ok: _ })) == 3);
    42
}
"#,
    );
}

/// `size_of` in a constant gives what it gives at run time.
#[test]
fn a_constant_measures_bounded_structs() {
    runs(
        r#"use foundation::mem::size_of;
use std::num::{NonZero, Zeroable};
const LIMIT: u32 = 1000;
const SHIFT: u32 = 200;
struct Page { a: u8 }
impl Page { const SIZE: u32 = 4096; }
struct A { n: u32, ok: @(n < LIMIT) }
struct B { n: u32, ok: @(n < 1 << SHIFT) }
struct C { n: u32, ok: @(((0 <= n) && (n < Page::SIZE * 2 - 1))) }
struct D { n: i8, ok: @(-5 <= n <= 5) }
struct F { d: u8, ok: @(b'0' <= d <= b'9') }
struct G { n: u64, ok: @(!(n === 0)) }
struct H { n: u64, ok: @(n != 0 || n == 0) }
struct I<const N: usize> { n: usize, ok: @(n < N) }
struct J { n: u16, m: u16, ok: @(n <= m), no: @(m !== 7) }
struct K<T: Copy + Zeroable> { a: u8, x: T, ok: @(a < 200 && !(x === T::zero_value())) }
struct L { n: u32, ok: @(5 > n) }
struct M { n: u32, ok: @(n <= 4294967295) }
const SA: usize = size_of<Option<A>>();
const SB: usize = size_of<Option<B>>();
const SC: usize = size_of<Option<C>>();
const SD: usize = size_of<Option<D>>();
const SF: usize = size_of<Option<Option<F>>>();
const SG: usize = size_of<Option<G>>();
const SH: usize = size_of<Option<H>>();
const SI: usize = size_of<Option<I<7>>>();
const SJ: usize = size_of<Option<J>>();
const SK: usize = size_of<Option<K<u16>>>();
const SL: usize = size_of<Option<L>>();
const SM: usize = size_of<Option<M>>();
const SN: usize = size_of<Option<NonZero<i128>>>();
fn main() -> u32 needs(Abort) {
    assert(SA == size_of<Option<A>>() && SA == 4);
    assert(SB == size_of<Option<B>>() && SB == 8);
    assert(SC == size_of<Option<C>>() && SC == 4);
    assert(SD == size_of<Option<D>>() && SD == 1);
    assert(SF == size_of<Option<Option<F>>>() && SF == 1);
    assert(SG == size_of<Option<G>>() && SG == 8);
    assert(SH == size_of<Option<H>>() && SH == 16);
    assert(SI == size_of<Option<I<7>>>() && SI == 8);
    assert(SJ == size_of<Option<J>>() && SJ == 4);
    assert(SK == size_of<Option<K<u16>>>() && SK == 4);
    assert(SL == size_of<Option<L>>() && SL == 4);
    assert(SM == size_of<Option<M>>() && SM == 8);
    assert(SN == size_of<Option<NonZero<i128>>>() && SN == 16);
    42
}
"#,
    );
}

/// The package examples of RFCs 0212 and 0219 that need no order of fields and no
/// part of the language that isn't built: constants with parameters, const
/// parameters of other types than `usize`, and the snapshot type of a function pointer.
/// `nonzero-of-parameter` and `read-equal-layouts` are refused as not supported yet.
#[test]
fn the_examples_of_spare_values_check() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus-packages/spare-values"
    );
    for name in [
        "aligned-struct.accept",
        "built-in-types.accept",
        "integer-has-none.reject",
        "maybe-empty-array.reject",
        "nested.accept",
        "no-such-variant.accept",
        "nonzero.accept",
        "proof-does-not-remove-a-variant.reject",
        "read-arithmetic.reject",
        "read-around-the-end.accept",
        "read-bound.accept",
        "read-chain.accept",
        "read-circle-by-limit.reject",
        "read-circle.reject",
        "read-forms.accept",
        "read-hidden-field.accept",
        "read-logic-fn.reject",
        "read-logical-parameter.reject",
        "read-longest-run.reject",
        "read-no-circle.accept",
        "read-nothing-left.reject",
        "read-nothing-ruled-out.reject",
        "read-or.reject",
        "read-other-spellings.accept",
        "read-own-trait.reject",
        "read-second-proof.accept",
        "read-two-fields.reject",
        "several-variants.accept",
        "small-tag.accept",
        "tag-is-stored.reject",
        "union-has-none.reject",
        "used-once.reject",
        "variant-does-not-fit.reject",
        "wide-tag.accept",
        "within-the-limit.accept",
    ] {
        let text = std::fs::read_to_string(format!("{root}/{name}.json")).unwrap();
        let case: serde_json::Value = serde_json::from_str(&text).unwrap();
        let w = workspace::Workspace::new();
        std::fs::create_dir(w.0.join("app")).unwrap();
        for (path, source) in case["files"].as_object().unwrap() {
            w.write(path, source.as_str().unwrap());
        }
        let out = w.run(&["check", "app"]);
        let found = String::from_utf8_lossy(&out.stderr);
        // the examples describe the message in other words
        let expected = case.get("error").is_none();
        assert_eq!(out.status.success(), expected, "{name}: {found}");
        assert!(
            expected
                || found.contains("error[P0312]")
                || found.contains(case["error"]["contains"].as_str().unwrap()),
            "{name}: {found}"
        );
    }
}

/// Two consecutive tags starting at 2^100 have the same low words as 0 and 1.
/// Shared layout must agree with the layout at the concrete type.
#[test]
fn wide_bounds_distinguish_tags_from_ordinary_payloads() {
    runs(
        r#"use foundation::mem::size_of;
struct Below { n: u128, ok: @(n < 1 << 100) }
// Consecutive tags on opposite sides of a low-word carry.
struct Across { n: u128, ok: @(n < (1 << 100) - 1) }
enum Three<T> { A(T), B, C }
fn direct(x: Three<Below>) -> u32 {
    match x { Three::A(_) => 1, Three::B => 2, Three::C => 3 }
}
fn shared<T>(x: Three<T>) -> u32 {
    match x { Three::A(_) => 1, Three::B => 2, Three::C => 3 }
}
fn size<T>() -> usize { size_of<Three<T>>() }
fn optional<T>() -> usize { size_of<Option<T>>() }
fn main() -> u32 {
    if direct(Three::A(Below { n: 0, ok: _ })) != 1 { return 1; }
    if direct(Three::A(Below { n: 1, ok: _ })) != 1 { return 2; }
    if direct(Three::B) != 2 { return 3; }
    if direct(Three::C) != 3 { return 4; }
    if size<Below>() != size_of<Three<Below>>() { return 5; }
    if optional<Below>() != size_of<Option<Below>>() { return 6; }
    if shared(Three::A(Below { n: 0, ok: _ })) != 1 { return 7; }
    if shared(Three::A(Below { n: 1, ok: _ })) != 1 { return 8; }
    if shared<Below>(Three::B) != 2 { return 9; }
    if shared<Below>(Three::C) != 3 { return 10; }
    if size<Across>() != size_of<Three<Across>>() { return 11; }
    if shared(Three::A(Across { n: 0, ok: _ })) != 1 { return 12; }
    if shared<Across>(Three::B) != 2 { return 13; }
    if shared<Across>(Three::C) != 3 { return 14; }
    42
}
"#,
    );
}
