//! Type identity, part comparison and execution of coerce.value.
#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn type_keys_include_names_arguments_and_array_lengths() {
    runs::runs(
        r#"
use foundation::marker::{same_type, Typed};
use std::alloc::Malloc;
use std::vec::Vec;

struct Left {
    x: u32,
}

struct Right {
    x: u32,
}

struct Buffer<const N: usize> {
    data: [u8; N],
}

fn word<T: Typed>() -> bool {
    same_type<T, u32>()
}

fn forward<T: Typed>() -> bool {
    word<T>()
}

fn main() -> u32 {
    if !forward<u32>() || forward<i32>() || forward<f32>() {
        return 1;
    }
    if same_type<[u8; 4], [u8; 8]>() || same_type<Left, Right>() {
        return 2;
    }
    if same_type<Vec<u8, Malloc>, Vec<u32, Malloc>>() {
        return 3;
    }
    if !same_type<Vec<u8, Malloc>, Vec<u8, Malloc>>() {
        return 4;
    }
    if same_type<Buffer<4>, Buffer<8>>() || !same_type<Buffer<4>, Buffer<4>>() {
        return 5;
    }
    42
}
"#,
    );
}

#[test]
fn a_lifetime_in_a_type_argument_has_no_key() {
    runs::refused(
        include_str!("../../../../litmus/coerce/same-type-lifetime.reject.prvb"),
        "P0225",
        "Typed",
    );
}

#[test]
fn the_logic_distinguishes_array_lengths() {
    runs::refused(
        include_str!("../../../../litmus/coerce/same-type-lengths.reject.prvb"),
        "P0312",
        "prove",
    );
}

// A library move is an ordinary generic call. Even a forwarding body
// needs the concrete record when its argument is an array with cleanup.
// Exercise the same requirement without any representation operation.
#[test]
fn a_forwarder_can_pass_an_open_array_to_another_generic_call() {
    runs::runs(
        r#"
fn keep<T: ?Discard>(x: T) -> T { x }
fn relay<T: ?Discard>(xs: [[T; 2]; 1]) -> [[T; 2]; 1] {
    keep<[[T; 2]; 1]>(xs)
}
fn through<T: ?Discard>(xs: [[T; 2]; 1]) -> [[T; 2]; 1] {
    relay<T>(xs)
}
fn main() -> u32 {
    let y = through([[13u32, 42u32]]);
    y[0][1]
}
"#,
    );
}

#[test]
fn wrappers_borrows_and_regrouping_preserve_parts() {
    runs::runs(
        r#"
use foundation::mem::Coerce;
use foundation::marker::{Typed, same_type};

#[repr(transparent)]
struct Word {
    value: u32,
}

#[repr(transparent)]
struct NonZero {
    n: u32,
    h: @(n !== 0),
}

fn checked(n: &u32) -> &NonZero needs(@(n !== 0)) {
    n.coerce_ref()
}

fn flat<T: ?Discard>(xs: [[T; 3]; 2]) -> [T; 6] {
    xs.coerce()
}

fn flatten(xs: &mut [[u32; 3]]) -> &mut [u32] {
    xs.coerce_mut()
}

fn word<T: Copy + Typed>(x: T) -> u32 {
    if same_type<T, u32>() {
        x.coerce()
    } else {
        3
    }
}

fn main() -> u32 {
    if word(33i32) != 3 {
        return 2;
    }
    let mut g = [[1u32, 2, 3], [4u32, 5, 6]];
    {
        let s = &mut *flatten(&mut g[..]);
        if s.len() != 6 {
            return 1;
        }
        s[4] = 42;
    }
    let mut w: Word = 12u32.coerce();
    {
        let x = &mut *w.coerce_mut<u32>();
        let flattened = flat(g);
        *x = flattened[4];
    }
    let a: u32 = w.coerce();
    if a == 0 {
        return 7;
    }
    word(checked(&a).n)
}
"#,
    );
}

#[test]
fn a_mismatch_names_the_innermost_pair() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(transparent)]
struct Word { value: u32 }
fn wrong(a: [[Word; 2]; 2]) -> [f32; 4] { a.coerce() }
fn main() {}
"#,
        "P0312",
        "the inner types `u32` and `f32` do not match",
    );
}

#[test]
fn an_inaccessible_newtype_names_the_field_that_would_be_opened() {
    let w = workspace::Workspace::new();
    std::fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"app\"\n");
    w.write(
        "src/raw.prvb",
        "#[repr(transparent)] pub struct Checked { value: u32 }",
    );
    for (source, target) in [("u32", "Checked"), ("Checked", "u32")] {
        w.write(
            "src/main.prvb",
            format!(
                "use crate::raw::Checked;
                 use foundation::mem::Coerce;
                 mod raw;
                 fn convert(x: &{source}) -> &{target} {{ x.coerce_ref() }}
                 fn main() {{}}"
            ),
        );
        let out = w.run(&["check", "."]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{error}");
        assert!(
            error.contains("P0312") && error.contains("through `value`"),
            "{error}"
        );
    }
}

#[test]
fn no_hole_opens_the_opaque_relation() {
    runs::refused(
        r#"
use foundation::mem::coerces;
logic fn fake() -> @(coerces<bool, u8>()) {
    prove!(coerces<bool, u8>())
}
fn main() {}
"#,
        "P0312",
        "no fact",
    );
}

#[test]
fn zero_sized_slices_count_parts() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

fn join(g: &[[(); 3]]) -> &[()] needs(@(g.len() * 3 <= usize::MAX)) {
    g.coerce_ref()
}

fn cut(s: &[()]) -> &[[(); 2]] needs(@(s.len() % 2 === 0)) {
    s.coerce_ref()
}

fn main() -> u32 {
    let grid = [[(); 3]; 2];
    let units = [(); 6];
    let joined = &*join(&grid[..]);
    if joined.len() != 6 {
        return 11;
    }
    let rows = &*cut(&units[..]);
    if rows.len() != 3 {
        return 12;
    }
    42
}
"#,
    );
}

#[test]
fn transparent_text_keeps_its_descriptor() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

#[repr(transparent)]
struct Path {
    text: str,
}

fn path(s: &str) -> &Path {
    s.coerce_ref()
}

fn text(p: &Path) -> &str {
    p.coerce_ref()
}

fn main() -> u32 {
    let n = &*path("hello");
    if n.text.len() != 5 {
        return 5;
    }
    let s = &*text(&n);
    if s.len() != 5 {
        return 6;
    }
    42
}
"#,
    );
}

#[test]
fn a_call_passes_on_the_equations_for_fields_and_groups() {
    runs::runs(
        r#"
use foundation::mem::{coerces, takes, same_parts, Coerce};

#[repr(transparent)]
struct Word {
    n: u32,
}

#[repr(transparent)]
struct NonZero {
    n: u32,
    h: @(n !== 0),
}

fn relay<T: ?Discard, U: ?Discard>(a: T) -> (b: U)
    needs(@(coerces<T, U>()), @(takes<T, U>(snap!(a))))
    gives(@(same_parts<T, U>(snap!(a), snap!(b))))
{
    a.coerce()
}

fn wrap(x: u32) -> (w: Word) gives(@(w.n === x)) {
    relay(x)
}

fn pass<T, U>(xs: &[T]) -> (ys: &[U])
    needs(@(coerces<T, U>()), @(forall |i: Nat| i < xs.len() ==> takes<T, U>(snap!(xs)[i])))
    gives(@(xs.len() === ys.len()))
{
    xs.coerce_ref()
}

fn words(xs: &[u32]) -> &[Word] {
    pass(&xs)
}

fn fields(a: &[u32]) -> (b: &[Word])
    gives(
        @(a.len() === b.len()),
        @(forall |i: Nat| i < a.len() ==> i < b.len() ==> snap!(a)[i] === snap!(b)[i].n),
    )
{
    a.coerce_ref()
}

fn checked(a: &[u32]) -> &[NonZero] needs(@(forall |i: Nat| i < a.len() ==> a[i] !== 0)) {
    a.coerce_ref()
}

fn cut(xs: &[u32]) -> (ws: &[[u32; 3]])
    needs(@(xs.len() % 3 === 0))
    gives(@(xs.len() === ws.len() * 3))
{
    xs.coerce_ref()
}

fn main() -> u32 {
    let xs = [3u32, 42, 6];
    let ws = &*words(&xs[..]);
    let gs = &*cut(&xs[..]);
    let fs = &*fields(&xs[..]);
    if ws.len() != 3 {
        return 1;
    }
    if gs.len() != 1 {
        return 2;
    }
    if fs[1].n != gs[0][1] {
        return 3;
    }
    wrap(ws[1].n).n
}
"#,
    );
}

#[test]
fn a_quantified_requirement_keeps_the_target_guard() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"
use foundation::mem::{coerces, takes, Coerce};

#[repr(transparent)]
struct NonZero {
    n: u32,
    h: @(n !== 0),
}

fn pass<T, U>(xs: &[T]) -> &[U]
    needs(@(coerces<T, U>()), @(forall |i: Nat| i < xs.len() ==> takes<T, U>(snap!(xs)[i])))
{
    xs.coerce_ref()
}

fn missing(a: &[u32]) -> &[NonZero] {
    pass(&a)
}

fn main() {}
"#,
    );
    let out = w.run(&["check", "main.prvb"]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{error}");
    // The generic pass has all the evidence it needs. Only its caller
    // lacks a proof that each element satisfies the target guard.
    assert!(
        error.contains("error[P0312]: cannot prove the condition")
            && error.contains("pass(&a)")
            && !error.contains("xs.coerce_ref()"),
        "{error}"
    );
}

#[test]
fn a_snapshot_does_not_have_the_byte_bound_of_a_loan() {
    runs::refused(
        r#"
use foundation::mem::{coerces, takes};

fn accepts<T: ?Discard, U: ?Discard>(x: &T) needs(@(coerces<T, U>()), @(takes<T, U>(snap!(x)))) {}

fn too_many(x: &[[u32; 3]]) {
    accepts<[[u32; 3]], [u32]>(&x)
}

fn main() {}
"#,
        "P0312",
        "cannot prove the condition",
    );
}

#[test]
fn a_box_retains_its_allocation() {
    runs::runs(include_str!("../../../../litmus/coerce/box.accept.prvb"));
}

#[test]
fn a_vector_retains_its_capacity_and_live_values() {
    runs::runs(
        r#"
use std::alloc::Malloc;
use std::perm::{Heap, Abort};
use std::vec::Vec;

#[repr(transparent)]
struct Count {
    n: u32,
}

fn main() -> u32 needs(Heap, Abort) {
    let mut a: Vec<u32, Malloc> = Vec::new();
    a.push(11).or_abort();
    a.push(16).or_abort();
    a.push(35).or_abort();
    let cap = a.capacity();
    let mut b: Vec<Count, Malloc> = a.coerce_inner();
    let kept = b.capacity() == cap && b.len() == 3;
    let last = match b.pop() { Some(v) => v, None => Count { n: 20 } };
    b.push(Count { n: last.n.wrapping_sub(20) }).or_abort();
    let mut c: Vec<u32, Malloc> = b.coerce_inner();
    let mut total: u32 = 0;
    while let Some(n) = c.pop() {
        total = total.wrapping_add(n);
    }
    c.clear();
    c.deinit();
    if kept { total } else { 1 }
}
"#,
    );
}

#[test]
fn zero_sized_owners_remain_usable_after_coercion() {
    runs::runs(
        r#"
use std::alloc::Malloc;
use std::boxed::Box;
use std::perm::{Heap, Abort};
use std::vec::Vec;

#[repr(transparent)]
struct Tick<T> {
    x: T,
}

fn main() -> u32 needs(Heap, Abort) {
    let mut a: Vec<(), Malloc> = Vec::new();
    a.push(()).or_abort();
    a.push(()).or_abort();
    let mut b: Vec<Tick<()>, Malloc> = a.coerce_inner();
    let mut total: u32 = 40;
    while let Some(_t) = b.pop() {
        total = total.wrapping_add(1);
    }
    b.clear();
    b.deinit();
    let empty: Box<(), Malloc> = Box::new(()).or_abort();
    let slot: Box<Tick<()>, Malloc> = empty.coerce_inner();
    let _x = slot.into_inner();
    total
}
"#,
    );
}

#[test]
fn a_runtime_place_uses_its_declared_model_in_a_proof() {
    runs::runs(
        r#"
use std::logical::{Model, Snap, Nat};

struct Counter {
    count: u32,
}

#[derive(Logical, Copy)]
pub struct Reading {
    n: Nat,
}

impl Reading {
    pub logic fn measure(self) -> Nat {
        self.n
    }
}

impl Model for Counter {
    type M = Reading;

    logic fn model(s: Snap<Self>) -> Reading {
        Reading { n: s.count.as_nat() }
    }
}

impl Counter {
    fn measure(&self) -> u32 {
        42
    }
}

fn compare(c: &Counter) -> u32 {
    prove!(c.measure() === model!(c).measure());
    c.measure()
}

fn main() -> u32 {
    let c = Counter { count: 7 };
    compare(&c)
}
"#,
    );
}

#[test]
fn the_logical_length_agrees_with_the_live_vector() {
    runs::runs(
        r#"
use std::alloc::Malloc;
use std::vec::Vec;
use std::logical::len;
use std::perm::{Heap, Abort};

fn main() -> u32 needs(Heap, Abort) {
    let mut v: Vec<u32, Malloc> = Vec::new();
    prove!(len(Vec::elems(snap!(v))) === 0);
    v.push(42).or_abort();
    let length = v.len();
    prove!(len(Vec::elems(snap!(v))) === length);
    let n = match v.pop() { Some(n) => n, None => 1 };
    v.clear();
    v.deinit();
    n
}
"#,
    );
}

#[test]
fn a_runtime_method_is_unavailable_when_the_model_lacks_it() {
    runs::refused(
        r#"
use std::alloc::Malloc;
use std::vec::Vec;

fn example(v: &Vec<u32, Malloc>) needs(@(v.capacity() === 0)) {}
fn main() {}
"#,
        "P0230",
        "logical code cannot call a runtime function",
    );
}

#[test]
fn recasting_a_box_can_change_the_value_interpretation() {
    runs::runs(include_str!(
        "../../../../litmus/transmute/recast-box.accept.prvb"
    ));
}

#[test]
fn a_box_needs_a_nonempty_compatible_layout_and_a_valid_value() {
    for (from, to) in [
        ("()", "()"),
        ("u32", "[u8; 4]"),
        ("u8", "bool"),
        ("u8", "[u8; 2]"),
    ] {
        runs::refused(
            &format!(
                r#"
use std::alloc::Malloc;
use std::boxed::Box;

fn wrong(b: Box<{from}, Malloc>) -> Box<{to}, Malloc> {{
    b.recast()
}}
fn main() {{}}
"#
            ),
            "P0312",
            "cannot prove the condition",
        );
    }
}

#[test]
fn a_vector_recast_needs_alignment_validity_and_nonzero_strides() {
    for (from, to) in [
        ("u32", "[u8; 4]"),
        ("[u8; 4]", "u32"),
        ("u8", "bool"),
        ("()", "u8"),
        ("u8", "()"),
        ("u8", "[u8; 3]"),
    ] {
        runs::refused(
            &format!(
                r#"
use std::alloc::Malloc;
use std::vec::Vec;

fn wrong(v: Vec<{from}, Malloc>) -> Result<Vec<{to}, Malloc>, Vec<{from}, Malloc>> {{
    v.recast()
}}
fn main() {{}}
"#
            ),
            "P0312",
            "cannot prove the condition",
        );
    }
}

#[test]
fn any_does_not_remove_the_size_premise() {
    runs::refused(
        r#"
use foundation::logical::{List, Snap};
use foundation::mem::TryFromBytes;

fn read(b: List<Snap<u8>>) needs(@(0 === 0 ==> <[u8] as TryFromBytes>::valid(b))) {}
fn wrong(b: List<Snap<u8>>) {
    read(b)
}
fn main() {}
"#,
        "P0312",
        "cannot prove the condition",
    );
}

#[test]
fn a_vector_can_recut_the_live_elements_and_spare_capacity_together() {
    runs::runs(include_str!(
        "../../../../litmus/transmute/recast-live-bytes.accept.prvb"
    ));
}

#[test]
fn a_spare_byte_can_prevent_a_recast_and_leave_the_vector_usable() {
    runs::runs(include_str!(
        "../../../../litmus/transmute/recast-spare-byte.accept.prvb"
    ));
}

#[test]
fn an_empty_vector_can_be_recast_then_grow_on_both_sides_of_another_recast() {
    runs::runs(include_str!(
        "../../../../litmus/transmute/recast-grow.accept.prvb"
    ));
}

#[test]
fn nested_wrappers_keep_every_part_across_a_join_or_cut() {
    use std::fmt::Write;

    fn wrap(mut inner: String, depth: usize, value: bool) -> String {
        for _ in 0..depth {
            inner = if value {
                format!("W {{ value: {inner} }}")
            } else {
                format!("W<{inner}>")
            };
        }
        inner
    }

    let mut source = String::from(
        "use foundation::mem::Coerce;
         #[repr(transparent)]
         #[derive(Copy)]
         struct W<T: Copy> { value: T }
         fn main() -> u32 {\n",
    );
    let mut seed = 111u64;
    let mut next = |limit| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) as usize % limit
    };
    for case in 0..12 {
        let rows = 1 + next(3);
        let cols = 1 + next(4);
        let count = rows * cols;
        let (src, dst, outer, inner) = (next(4), next(4), next(3), next(3));
        let leaf = wrap(String::from("u32"), dst, false);
        let ty = if case % 2 == 0 {
            format!("[{leaf}; {count}]")
        } else {
            format!("[[{leaf}; {cols}]; {rows}]")
        };
        let ty = wrap(ty, outer, false);
        // Assign a separate sentinel to every position and inspect
        // each destination directly. Two inverse mistakes cannot cancel.
        let parts: Vec<_> = (0..count).map(|i| case * 100 + i + 1).collect();
        let values: Vec<_> = parts
            .iter()
            .map(|n| wrap(format!("{n}u32"), src, true))
            .collect();
        let elements = if case % 2 == 0 {
            values
                .chunks(cols)
                .map(|row| format!("[{}]", row.join(", ")))
                .collect::<Vec<_>>()
                .join(", ")
        } else {
            values.join(", ")
        };
        let input = wrap(format!("[{elements}]"), inner, true);
        writeln!(source, "let x{case}: {ty} = {input}.coerce();").unwrap();
        for (i, n) in parts.iter().enumerate() {
            let indices = if case % 2 == 0 {
                format!("[{i}]")
            } else {
                format!("[{}][{}]", i / cols, i % cols)
            };
            let start = ".value".repeat(outer);
            let end = ".value".repeat(dst);
            writeln!(
                source,
                "if x{case}{start}{indices}{end} != {n} {{ return {case}; }}"
            )
            .unwrap();
        }
    }
    source.push_str("42\n}\n");
    runs::runs(&source);
}

#[test]
fn a_nested_guard_sees_the_checked_inner_snapshot() {
    let declarations = r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct Even { n: u32, h: @(n % 2 === 0) }
#[repr(transparent)] struct Big { e: Even, h: @(e.n > 10) }
fn convert(x: u32) -> Big needs(@(x === 42)) { x.coerce() }
"#;
    runs::runs(&format!(
        "{declarations}\nfn main() -> u32 {{ convert(42u32).e.n }}"
    ));
    for bad in ["10", "11"] {
        let bad = declarations.replace("=== 42", &format!("=== {bad}"));
        runs::refused(&format!("{bad}\nfn main() {{}}"), "P0312", "cannot prove");
    }
}

#[test]
fn returning_an_array_still_checks_every_element_obligation() {
    // Neither a known layout pair nor a visible constructor proves
    // that all the input values satisfy the target's guards.
    for program in [
        r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
fn forward(xs: [u32; 3]) -> [NonZero; 3] { xs.coerce() }
fn main() {}
"#,
        r#"
use foundation::mem::{coerces, Coerce};
fn forward<T, U>(xs: [T; 3]) -> [U; 3] needs(@(coerces<T, U>())) { xs.coerce() }
fn main() {}
"#,
    ] {
        runs::refused(program, "P0312", "cannot prove");
    }
}

/// A conversion can't build a newtype that its own bounds refuse:
/// the content here isn't `Copy`, and a copied `Box` is freed twice.
#[test]
fn a_newtype_s_own_bounds_hold_after_a_conversion() {
    runs::refused(
        r#"
#[repr(transparent)]
struct Twice<T: Copy> { value: T }
fn wrap(x: Box<u32, Malloc>) -> Twice<Box<u32, Malloc>> {
    x.coerce()
}
fn main() {}
"#,
        "P0225",
        "does not satisfy `Copy`",
    );
}

#[test]
fn the_checked_library_move_does_not_generate_an_array_thunk() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct Id { value: u32 }
fn inputs(a: [u32; 3]) -> [Id; 3] { a.coerce() }
fn main() -> u32 {
    let out = inputs([40u32, 41u32, 42u32]);
    out[2].value
}
"#,
    );
    let out = w.run(&[
        "build",
        "main.prvb",
        "--backend=c",
        "--emit=c",
        "-o",
        "move.c",
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let c = std::fs::read_to_string(w.0.join("move.c")).unwrap();
    // Count definitions before any C compiler has inlined them. Only
    // inputs and main should remain, with the copy in the former.
    let bodies: Vec<_> = c
        .lines()
        .filter(|line| {
            line.starts_with("static inline ") && line.contains(" pv_fn") && line.ends_with(") {")
        })
        .filter(|line| {
            line.split_once(" pv_fn")
                .is_some_and(|(_, s)| s.starts_with(|c: char| c.is_ascii_digit()))
        })
        .collect();
    assert_eq!(bodies.len(), 2, "{bodies:?}");
    assert!(
        c.lines()
            .any(|line| line.starts_with("  if (") && line.contains(" memcpy("))
    );
}

#[test]
fn a_generic_caller_can_supply_the_proof_for_the_exact_requested_target() {
    runs::runs(
        r#"
use foundation::mem::{reinterpret, reinterprets};

#[repr(C)] struct Local { kind: u8, id: u32 }
#[repr(C)] struct Wire { tag: u8, value: u32 }

fn send<A: ?Discard, B: ?Discard>(x: A, y: Snap<B>) -> (z: B)
    needs(h: @(reinterprets<A, B>(snap!(x), y)))
    gives(@(snap!(z) === y))
{
    reinterpret<A, B>(x, y) # (h)
}

fn convert(x: Local) -> Wire {
    let w: Snap<Wire> = Wire { tag: snap!(x).kind, value: snap!(x).id };
    send<Local, Wire>(x, w)
}

fn main() -> u32 {
    let out = convert(Local { kind: 7, id: 42 });
    if out.tag == 7 { out.value } else { 0 }
}
"#,
    );
}

#[test]
fn an_explicit_proof_is_about_one_witness_only() {
    runs::refused(
        r#"
use foundation::mem::{reinterpret, reinterprets};

fn switch<A: ?Discard, B: ?Discard>(x: A, y: Snap<B>, z: Snap<B>) -> B
    needs(h: @(reinterprets<A, B>(snap!(x), y)))
{
    reinterpret<A, B>(x, z) # (h)
}

fn main() {}
"#,
        "P0200",
        "expected logical type",
    );
}

#[test]
fn a_padded_record_is_one_part_even_when_field_names_change() {
    runs::runs(
        r#"
use foundation::mem::Coerce;

#[repr(C)] struct Local { kind: u8, id: u32 }
#[repr(C)] struct Wire { tag: u8, value: u32 }

fn change(x: Local) -> (y: Wire)
    gives(@(snap!(y).tag === snap!(x).kind), @(snap!(y).value === snap!(x).id))
{
    x.coerce()
}

fn headers(xs: &[Local]) -> (ys: &[Wire])
    gives(@(xs.len() === ys.len()))
{
    xs.coerce_ref()
}

fn main() -> u32 {
    let v = change(Local { kind: 3, id: 42 });
    let records = [Local { kind: 5, id: 1 }, Local { kind: 3, id: 42 }];
    let view = &*headers(&records[..]);
    if view.len() != 2 { return 1; }
    if view[1].tag != v.tag { return 2; }
    if view[0].value != 1 { return 3; }
    view[1].value
}
"#,
    );
}

#[test]
fn shared_projections_reborrow_the_original_place() {
    runs::runs(
        r#"
use foundation::mem::view_as;

#[repr(C)]
struct Local { kind: u8, id: u32 }
#[repr(C)]
struct Wire { tag: u8, n: u32 }

fn project(x: &Local) -> (b: &Wire)
    gives(@(snap!(b).n === snap!(x).id))
{
    let y: Snap<Wire> = Wire { tag: snap!(x).kind, n: snap!(x).id };
    view_as(&x, y)
}

fn main() -> u32 {
    let x = Local { kind: 3, id: 42 };
    let b = &*project(&x);
    let back: Snap<Local> = Local { kind: snap!(b).tag, id: snap!(b).n };
    let c = &*view_as(&b, back);
    if c.kind != x.kind { return 1; }
    if b.n != x.id { return 2; }
    c.id
}
"#,
    );
}

#[test]
fn a_mutable_field_view_restores_the_owner_on_release() {
    runs::runs(
        r#"
use foundation::mem::{view_mut_as, field_lens};

#[repr(transparent)]
struct Limited { n: u8, small: @(n <= 255) }

fn edit(x: &mut Limited) -> &mut u8 {
    view_mut_as(x, field_lens<Limited, u8>())
}

fn main() -> u32 {
    let mut owner = Limited { n: 1, small: _ };
    {
        let x = &mut *edit(&mut owner);
        *x = 255;
    }
    if owner.n != 255 { return 1; }
    {
        let y = &mut *edit(&mut owner);
        *y = 42;
    }
    if owner.n != 42 { return 2; }
    42
}
"#,
    );
}

#[test]
fn a_supplied_proof_keeps_the_declared_relation_under_a_binder() {
    runs::runs(
        r#"
use foundation::mem::{takes, returns};

fn demand<A: ?Discard, B: ?Discard>()
    needs(
        @(forall |x: Snap<A>| takes<A, B>(x)),
        @(0 === 0 ==> returns<A, B>()),
    )
{}

fn forward<T: ?Discard>()
    needs(
        h: @(forall |x: Snap<T>| takes<T, T>(x)),
        k: @(0 === 0 ==> returns<T, T>()),
    )
{
    demand<T, T>() # (h, k);
}

fn main() -> u32 {
    forward<u8>();
    42
}
"#,
    );
}

#[test]
fn two_image_proofs_compose_at_one_exact_middle_snapshot() {
    runs::runs(
        r#"
use foundation::mem::{reinterpret, reinterprets};

fn through<A: ?Discard, B: ?Discard, C: ?Discard>(x: A, mid: Snap<B>, end: Snap<C>) -> (z: C)
    needs(
        @(reinterprets<A, B>(snap!(x), mid)),
        @(reinterprets<B, C>(mid, end)),
    )
    gives(@(snap!(z) === end))
{
    reinterpret<A, C>(x, end)
}

#[repr(C)] struct Local { n: u32 }
#[repr(C)] struct Wire { bits: u32 }

fn main() -> u32 {
    let local = Local { n: 42 };
    let mid = snap!(local).n;
    let end: Snap<Wire> = Wire { bits: mid };
    through<Local, u32, Wire>(local, mid, end).bits
}
"#,
    );
}

#[test]
fn two_unrelated_witnesses_of_the_middle_type_do_not_compose() {
    runs::refused(
        r#"
use foundation::mem::{reinterpret, reinterprets};

fn wrong<A: ?Discard, B: ?Discard, C: ?Discard>(x: A, m: Snap<B>, n: Snap<B>, end: Snap<C>) -> C
    needs(
        @(reinterprets<A, B>(snap!(x), m)),
        @(reinterprets<B, C>(n, end)),
    )
{
    reinterpret<A, C>(x, end)
}

fn main() {}
"#,
        "P0312",
        "nothing in scope proves `reinterprets",
    );
}

#[test]
fn a_conversion_can_be_certified_for_all_input_snapshots() {
    runs::runs(
        r#"
use foundation::mem::{reinterpret, reinterprets};

fn map_image<A: ?Discard, B: ?Discard>(x: A, as_b: Snap<A> -> Snap<B>) -> (out: B)
    needs(ok: @(forall |a: Snap<A>| reinterprets<A, B>(a, as_b(a))))
    gives(@(snap!(out) === as_b(snap!(x))))
{
    let a = snap!(x);
    reinterpret<A, B>(x, as_b(a)) # (ok(a))
}

#[repr(C)] struct Field { data: u32 }
fn main() -> u32 {
    let out = map_image<u32, Field>(42, |a: Snap<u32>| Field { data: a });
    out.data
}
"#,
    );
}

#[test]
fn a_constant_projection_cannot_justify_a_universal_conversion() {
    runs::refused(
        r#"
use foundation::mem::reinterprets;

fn all<A: ?Discard, B: ?Discard>(as_b: Snap<A> -> Snap<B>)
    needs(@(forall |a: Snap<A>| reinterprets<A, B>(a, as_b(a))))
{}

#[repr(C)] struct Field { data: u32 }
fn main() {
    all<u32, Field>(|_a: Snap<u32>| Field { data: 42 });
}
"#,
        "P0312",
        "cannot prove the target image",
    );
}

#[test]
fn a_move_and_a_shared_read_can_forget_data_in_target_padding() {
    runs::runs(
        r#"
use foundation::mem::{reinterpret, view_as};

#[repr(C)] struct Full { tag: u8, flags: u8, code: u16, number: u32 }
#[repr(C)] struct Header { tag: u8, number: u32 }

fn trim(x: Full) -> Header {
    let y: Snap<Header> = Header { tag: snap!(x).tag, number: snap!(x).number };
    {
        let h = &*view_as<Full, Header>(&x, y);
        if h.tag != 7 { return Header { tag: 0, number: 1 }; }
        if h.number != 42 { return Header { tag: 0, number: 2 }; }
    }
    reinterpret<Full, Header>(x, y)
}

fn main() -> u32 {
    let r = trim(Full { tag: 7, flags: 255, code: 65535, number: 42 });
    if r.tag == 7 { r.number } else { 0 }
}
"#,
    );
}

#[test]
fn no_witness_can_read_a_byte_from_source_padding() {
    runs::refused(
        r#"
use foundation::mem::reinterpret;

#[repr(C)] struct Header { tag: u8, number: u32 }
#[repr(C)] struct Full { tag: u8, flags: u8, number: u32 }

fn invent(x: Header) -> Full {
    let y: Snap<Full> = Full { tag: snap!(x).tag, flags: 0, number: snap!(x).number };
    reinterpret<Header, Full>(x, y)
}
fn main() {}
"#,
        "P0312",
        "no matching initialized source field at its offset",
    );
}

#[test]
fn an_explicit_structural_lemma_keeps_its_declared_conclusion() {
    let program = r#"
use foundation::mem::{coerces, coerces_back};

fn need<A: ?Discard, B: ?Discard>() -> u32
    needs(@(coerces<A, B>()))
{
    42
}

fn reversed<A: ?Discard, B: ?Discard>() -> u32
    needs(h: @(coerces<B, A>()))
{
    need<A, B>() # (coerces_back<B, A>(h))
}

fn main() -> u32 { reversed<u32, u32>() }
"#;
    runs::runs(program);
    runs::refused(
        &program.replace("need<A, B>() #", "need<A, u32>() #"),
        "P0200",
        "expected logical type",
    );
}

#[test]
fn a_setter_keeps_the_owner_history_through_successive_writes() {
    runs::runs(
        r#"
use foundation::mem::view_mut_with;

#[repr(C)] struct Counter { n: u32, epoch: Nat }

fn edit(owner: &mut Counter) -> (v: &mut u32)
    gives(
        @(snap!(owner) === Counter { n: snap!(v), epoch: snap!(owner).epoch }),
        @(snap!(final!(owner)) === Counter { n: snap!(final!(v)), epoch: snap!(owner).epoch }),
    )
{
    let original = snap!(owner);
    view_mut_with<Counter, u32>(
        owner,
        |a: Snap<Counter>| a.n,
        |n: Snap<u32>| Counter { n: n, epoch: original.epoch },
    )
}

fn main() -> u32 {
    let mut owner = Counter { n: 1, epoch: 7 };
    {
        let n = &mut *edit(&mut owner);
        if *n != 1 { return 2; }
        *n = 27;
        *n = 42;
    }
    let _same: @(snap!(owner).epoch === 7) = _;
    owner.n
}
"#,
    );
}

#[test]
fn a_constant_setter_cannot_discard_a_replacement() {
    runs::refused(
        r#"
use foundation::mem::view_mut_with;

fn main() {
    let mut x = 1u32;
    let bad = &mut *view_mut_with<u32, u32>(&mut x, |n: Snap<u32>| n, |_n: Snap<u32>| 1);
    *bad = 2;
}
"#,
        "P0312",
        "no fact in scope proves",
    );
}

// The named result must still be an argument for parts_back. The
// guarantee uses the additional field equation from the same call.
#[test]
fn a_named_result_retains_its_declared_proof_alongside_the_equations() {
    runs::runs(
        r#"
use foundation::mem::{Coerce, parts_back};

#[repr(transparent)] struct Word { n: u32 }
fn read(x: Word) -> (out: u32)
    gives(@(snap!(out) === snap!(x).n))
{
    let before = snap!(x);
    let y # witness = x.coerce<u32>();
    let _reverse = parts_back<Word, u32>(before, snap!(y), witness);
    y
}

fn main() -> u32 { read(Word { n: 42 }) }
"#,
    );
}

#[test]
fn only_the_defining_module_can_supply_the_private_construction_step() {
    let w = workspace::Workspace::new();
    std::fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"app\"\n");
    w.write(
        "src/gate.prvb",
        r#"
use foundation::mem::reinterprets;
#[repr(transparent)]
pub struct Id { pub n: u32, seal: () }

#[attr(Erase)]
fn certify<A: ?Discard, B: ?Discard>(a: Snap<A>, b: Snap<B>)
    needs(@(reinterprets<A, B>(a, b)))
    gives(@(reinterprets<A, B>(a, b)))
{}

#[attr(Erase)]
pub fn authorize(a: Snap<u32>, b: Snap<Id>)
    needs(@(a === b.n))
    gives(@(reinterprets<u32, Id>(a, b)))
{
    certify<u32, Id>(a, b);
}
"#,
    );
    let client = r#"
use foundation::mem::reinterpret;
use crate::gate::{Id, authorize};
mod gate;

fn make(n: u32, y: Snap<Id>) -> Id
    needs(@(snap!(n) === y.n))
{
    authorize(snap!(n), y);
    reinterpret(n, y)
}

fn main() {}
"#;
    let check = |source: &str| {
        w.write("src/main.prvb", source);
        w.run(&["check", "--manifest-path", "Proverb.toml", "--offline"])
    };
    let ok = check(client);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );

    // Keep exactly the same snapshot and numeric equality. A private
    // unit field still requires authority from its defining module.
    let no_proof = client
        .replace("{Id, authorize}", "Id")
        .replace("authorize(snap!(n), y);", "");
    let out = check(&no_proof);
    let reason = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        reason.contains("P0312") && reason.contains("constructor is private"),
        "{reason}"
    );
}

#[test]
fn a_record_preserves_the_pointer_and_the_owner_keeps_the_grant() {
    runs::runs(
        r#"
use foundation::mem::{Coerce, reinterpret};

#[repr(C)]
struct Head { p: Ptr<u8>, count: u32 }

#[repr(C)]
struct Cursor { start: Ptr<u8>, n: u32 }

fn via_fields(h: Head) -> (c: Cursor)
    gives(@(snap!(c).start === snap!(h).p), @(snap!(c).n === snap!(h).count))
{
    h.coerce()
}

fn explicit(c: Cursor) -> (h: Head)
    gives(@(snap!(h).p === snap!(c).start))
{
    let y: Snap<Head> = Head { p: snap!(c).start, count: snap!(c).n };
    reinterpret(c, y)
}

use std::alloc::{Allocator, Malloc, is_pow2};
use std::perm::Heap;
use foundation::mem::pow2_is_pow2;

fn main() -> u32 needs(Heap) {
    let power: @(is_pow2(16)) = pow2_is_pow2(4);
    let mut malloc = Malloc {};
    match malloc.alloc(64, 16) {
        None => 0,
        Some((a, n, page, _facts)) => {
            let p = page.ptr;
            let h = explicit(via_fields(Head { p, count: 42 }));
            let at: @(h.p.loc() === p.loc()) = _;
            let count = if h.p.address() == p.address() { h.count } else { 0 };
            malloc.free(page);
            count
        },
    }
}
"#,
    );
}

#[test]
fn a_matching_address_does_not_change_a_pointer_field_type() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(C)] struct Bytes { start: Ptr<u8>, n: u32 }
#[repr(C)] struct Words { start: Ptr<u32>, n: u32 }
fn wrong(h: Bytes) -> Words { h.coerce() }
fn main() {}
"#,
        "P0312",
        "do not match",
    );
}

#[test]
fn a_structural_argument_replays_at_the_declared_proposition() {
    use serde_json::{Value, json};
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"
use foundation::mem::coerces;
#[repr(transparent)] struct Id { value: u32 }
fn layout<A, B>() needs(@(coerces<A, B>())) {}
fn use_rule() { layout<u32, Id>() }
fn main() {}
"#,
    );
    let out = w.run(&["elab", "--core", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    w.write("accepted.json", &out.stdout);
    let checked = w.run(&["check", "--core", "accepted.json"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    // Earlier the checker accepted True.intro as the entire argument.
    // It proves the empty list of obligations, not the declared law.
    let mut p: Value = serde_json::from_slice(&out.stdout).unwrap();
    let bodies = p["program"]["bodies"].as_array_mut().unwrap();
    let caller = bodies
        .iter_mut()
        .find(|f| {
            f[0].as_str()
                .is_some_and(|name| name.ends_with("::use_rule"))
        })
        .unwrap();
    let t = &mut caller[1]["var"]["rest"]["assign"]["r"]["call"]["largs"][0]["term"]["t"];
    assert_eq!(*t, json!({"var":{"x":"#image.intro"}}));
    *t = json!({"const":{"name":"True.intro","levels":[]}});
    w.write("wrong.json", serde_json::to_vec(&p).unwrap());
    let bad = w.run(&["check", "--core", "wrong.json"]);
    let message = String::from_utf8_lossy(&bad.stderr);
    assert_eq!(bad.status.code(), Some(1), "{message}");
    assert!(message.contains("core.check.call"), "{message}");
}

#[test]
fn parallel_fills_keep_proofs_local_to_each_function() {
    use std::fmt::Write;
    let w = workspace::Workspace::new();
    let mut src = String::from(
        r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
fn main() {}
"#,
    );
    // Grow the serial checker's scratch store before checking the
    // guarded calls. Every array has a different exact type.
    src.push_str("#[repr(transparent)] struct Word { n: u32 }\n");
    for n in 1..=100 {
        writeln!(
            src,
            "fn words{n}(xs: [u32; {n}]) -> [Word; {n}] {{ xs.coerce() }}"
        )
        .unwrap();
    }
    for i in 0..160 {
        writeln!(
            src,
            "fn f{i}(x: u32) -> NonZero needs(@(x !== 0)) {{ x.coerce() }}"
        )
        .unwrap();
    }
    w.write("main.prvb", &src);
    let export = |workers| {
        let out = w.run(&["elab", "--core", "main.prvb", "--threads", workers]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout
    };
    assert!(
        export("1") == export("2"),
        "different proofs across workers"
    );

    src.push_str("fn missing(x: u32) -> NonZero { x.coerce() }\n");
    w.write("main.prvb", &src);
    for workers in ["1", "2"] {
        let bad = w.run(&["check", "main.prvb", "--threads", workers]);
        let message = String::from_utf8_lossy(&bad.stderr);
        assert!(!bad.status.success());
        assert!(
            message.contains("P0312") && message.contains("fn missing"),
            "{message}"
        );
    }
}

#[test]
fn identity_and_equal_prefixes_do_not_need_a_concrete_layout() {
    runs::runs(
        r#"
use foundation::mem::{Coerce, reinterpret};

fn identity<T: ?Discard>(x: T) -> T { reinterpret(x, snap!(x)) }
#[repr(C)] struct L<T> { h: T, n: u32 }
#[repr(C)] struct W<T> { h: T, n: u32 }
#[repr(C)] struct Inner { n: u8 }
#[repr(u8)] enum State { Off, On }

fn project<T>(x: L<T>) -> (y: W<T>)
    gives(@(snap!(y).h === snap!(x).h))
{
    let y: Snap<W<T>> = W { h: snap!(x).h, n: snap!(x).n };
    reinterpret(x, y)
}
fn borrow<T>(xs: &[L<T>]) -> (ys: &[W<T>])
    gives(@(xs.len() === ys.len()))
{
    xs.coerce_ref()
}
fn state(x: L<State>) -> W<State> {
    let y: Snap<W<State>> = W { h: snap!(x).h, n: snap!(x).n };
    reinterpret(x, y)
}
fn main() -> u32 {
    let a = project(identity(L { h: Inner { n: 3 }, n: 42 }));
    if a.h.n != 3 { return 1; }
    let b = state(L { h: State::On, n: a.n });
    let xs = [L { h: Inner { n: 1 }, n: b.n }];
    let ys = &*borrow(&xs[..]);
    if ys.len() != 1 { return 2; }
    ys[0].n
}
"#,
    );
}

#[test]
fn a_reversible_field_compares_payloads_and_preserves_the_slice() {
    runs::runs(
        r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct Id { value: u32 }
#[repr(C)] struct Local { tag: u8, n: u32 }
#[repr(C)] struct Wire { tag: u8, id: Id }

fn wrap(x: Local) -> (y: Wire)
    gives(@(snap!(x).n === snap!(y).id.value))
{
    x.coerce()
}
fn headers(xs: &[Local]) -> (ys: &[Wire])
    gives(@(xs.len() === ys.len()))
{
    xs.coerce_ref()
}
fn main() -> u32 {
    let x: Local = wrap(Local { tag: 1, n: 42 }).coerce();
    let a = [x];
    let b = &*headers(&a[..]);
    if b.len() != 1 { return 1; }
    if b[0].tag != 1 { return 2; }
    b[0].id.value
}
"#,
    );
}

#[test]
fn a_partial_wrapper_and_a_history_do_not_get_a_total_inverse() {
    for payload in ["valid: @(n <= 100)", "history: Nat"] {
        runs::refused(
            &format!(
                r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct Refined {{ n: u32, {payload} }}
#[repr(C)] struct L {{ tag: u8, n: u32 }}
#[repr(C)] struct W {{ tag: u8, id: Refined }}
fn wrong(xs: &[L]) -> &[W] {{ xs.coerce_ref() }}
fn main() {{}}
"#
            ),
            "P0312",
            "do not match",
        );
    }
}

#[test]
fn a_directional_element_view_does_not_imply_a_reversible_slice() {
    let src = r#"
use foundation::mem::view_as;
#[repr(transparent)] struct Log { n: u32, history: Nat }
fn at(xs: &[Log], i: usize) -> &u32 needs(@(i < xs.len())) {
    let x = &xs[i];
    view_as<Log, u32>(&x, snap!(x).n)
}
fn main() -> u32 {
    let xs = [Log { n: 42, history: 1 }, Log { n: 42, history: 2 }];
    let n = &*at(&xs[..], 1);
    *n
}
"#;
    runs::runs(src);
    runs::refused(
        &format!(
            "use foundation::mem::Coerce;\n{src}\nfn bad(xs: &[Log]) -> &[u32] {{ xs.coerce_ref() }}"
        ),
        "P0312",
        "do not match",
    );
}

#[test]
fn a_directional_slice_uses_the_given_projection_and_retains_the_loan() {
    let src = r#"
use foundation::mem::{map_slice, slice_image, view_as, USIZE_MAX};
use foundation::logical::{length, snapshots, trans, congr};

#[repr(transparent)]
struct Log { n: u32, history: Nat }

fn values(xs: &[Log]) -> (ys: &[u32]) gives(@(xs.len() === ys.len())) {
    let x = snap!(xs);
    let bound: @(length(snapshots(x)) <= USIZE_MAX) = _;
    let f: Snap<Log> -> Snap<u32> = |v: Snap<Log>| v.n;
    let y = map_slice<Log, u32>(x, f, bound);
    slice_image<Log, u32>(x, f, y, bound);
    let r = &*view_as<[Log], [u32]>(&xs, y);
    let hit: @(snap!(r) === y) = _;
    let size: @(length(snapshots(y)) === length(snapshots(x))) = _;
    let same = trans(congr(hit, |z: Snap<[u32]>| length(snapshots(z))), size);
    r
}
fn main() -> u32 {
    let logs = [Log { n: 7, history: 3 }, Log { n: 42, history: 99 }];
    let empty = &*values(&logs[0..0]);
    if empty.len() != 0 { return 2; }
    let v = &*values(&logs[..]);
    if v.len() != 2 { return 1; }
    let _keep: @(snap!(logs)[1].history === 99) = _;
    v[1]
}
"#;
    runs::runs(src);
    // Length and the target's construction alone do not establish
    // correspondence. Nor does a total function returning a constant.
    for bad in [
        src.replace("slice_image<Log, u32>(x, f, y, bound);", ""),
        src.replace("|v: Snap<Log>| v.n", "|v: Snap<Log>| 42"),
    ] {
        runs::refused(&bad, "P0312", "cannot prove the target image");
    }
}

#[test]
fn empty_elements_still_have_a_count() {
    runs::refused(
        r#"
use foundation::mem::view_as;
#[repr(C)] struct Empty { h: Nat }
fn bad(xs: &[[Empty; 2]], y: Snap<[Empty]>) -> &[Empty] {
    view_as<[[Empty; 2]], [Empty]>(&xs, y)
}
fn main() {}
"#,
        "P0312",
        "preserve the element layout and slice count",
    );
}

#[test]
fn a_reversible_key_must_recover_all_logical_fields() {
    let src = r#"
use foundation::mem::{coerce_with, coerce_ref_with};
#[repr(transparent)]
struct Id { n: u32 }

fn wrap(x: u32) -> (b: Id)
    gives(@(snap!(b).n === snap!(x)))
{
    coerce_with<u32, Id>(x, |n: Snap<u32>| Id { n }, |b: Snap<Id>| b.n)
}
fn borrow(x: &u32) -> (b: &Id)
    gives(@(snap!(b).n === snap!(x)))
{
    coerce_ref_with<u32, Id>(&x, |n: Snap<u32>| Id { n }, |b: Snap<Id>| b.n)
}
fn main() -> u32 {
    let x = 42u32;
    let b = &*borrow(&x);
    if b.n != 42 { return 1; }
    let y = wrap(x);
    y.n
}
"#;
    runs::runs(src);
    let lost = src
        .replace("struct Id { n: u32 }", "struct Id { n: u32, history: Nat }")
        .replace("Id { n }", "Id { n, history: 0 }");
    runs::refused(&lost, "P0312", "cannot prove the condition");
    let only_loan = lost.replace(
        "coerce_with<u32, Id>(x, |n: Snap<u32>| Id { n, history: 0 }, |b: Snap<Id>| b.n)",
        "Id { n: x, history: 0 }",
    );
    runs::refused(&only_loan, "P0312", "cannot prove the condition");
}

const CHILD_IMAGE: &str = r#"
use foundation::mem::{reinterpret, reinterprets};
#[repr(C)] struct First { n: u32 }
#[repr(C)] struct Next { n: u32 }
#[repr(C)] struct Before { tag: u8, inner: First }
#[repr(C)] struct After { kind: u8, item: Next }

#[attr(Erase)]
fn certify<A, B>(a: Snap<A>, b: Snap<B>)
    needs(@(reinterprets<A, B>(a, b)))
    gives(@(reinterprets<A, B>(a, b)))
{}

fn lift(x: Before, y: Snap<After>) -> After
    needs(
        @(snap!(x).tag === y.kind),
        @(reinterprets<First, Next>(snap!(x).inner, y.item)),
    )
{
    reinterpret(x, y)
}
fn main() -> u32 {
    let x = Before { tag: 3, inner: First { n: 42 } };
    let y: Snap<After> = After { kind: 3, item: Next { n: 42 } };
    certify<First, Next>(snap!(x).inner, y.item);
    lift(x, y).item.n
}
"#;

#[test]
fn a_supplied_child_image_must_name_the_projected_witness() {
    let s = CHILD_IMAGE;
    runs::runs(s);
    runs::refused(
        &s.replace("item: Next { n: 42 }", "item: Next { n: 41 }"),
        "P0312",
        "cannot prove",
    );
}

#[test]
fn an_array_lifts_a_proof_at_each_index_even_when_the_cells_are_empty() {
    let s = r#"
use foundation::mem::{reinterpret, reinterprets};
#[repr(C)] struct A { h: Nat }
#[repr(C)] struct B { h: Nat }
fn lift(xs: [A; 2], ys: Snap<[B; 2]>) -> [B; 2]
    needs(
        @(forall |i: Nat| (i < 2) ==> (i < 2) ==>
            reinterprets<A, B>(snap!(xs)[i], ys[i])),
    )
{
    reinterpret(xs, ys)
}
fn main() {}
"#;
    let w = workspace::Workspace::new();
    w.write("main.prvb", s);
    let checked = w.run(&["check", "main.prvb"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    runs::refused(
        &s.replace("[B; 2]", "[B; 3]")
            .replace("(i < 2) ==> (i < 2)", "(i < 2) ==> (i < 3)"),
        "P0312",
        "counts and element layouts",
    );
}

#[test]
fn a_prefix_of_unknown_size_cannot_move_across_a_field() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(C)] struct L<T> { opaque: T, n: u32 }
#[repr(C)] struct W<T> { n: u32, opaque: T }
fn bad<T>(x: L<T>) -> W<T> { x.coerce() }
fn main() {}
"#,
        "P0312",
        "do not match",
    );
}

#[test]
fn an_erased_child_proof_is_checked_again_on_core_import() {
    use serde_json::{Value, json};
    let w = workspace::Workspace::new();
    w.write("main.prvb", CHILD_IMAGE);
    let out = w.run(&["elab", "--core", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    w.write("client.json", &out.stdout);
    let ok = w.run(&["check", "--core", "client.json"]);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let mut p: Value = serde_json::from_slice(&out.stdout).unwrap();
    fn introduction(term: &mut Value) -> Option<&mut Value> {
        if term["app"]["f"]["var"]["x"] == "#image.intro" {
            return term.get_mut("app");
        }
        match term {
            Value::Object(m) => m.values_mut().find_map(introduction),
            Value::Array(xs) => xs.iter_mut().find_map(introduction),
            _ => None,
        }
    }
    let lift = p["program"]["bodies"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| f[0].as_str().is_some_and(|s| s.ends_with("::lift")))
        .unwrap();
    // Leave the first field equality, all types, the full target and
    // the parent introduction unchanged. Replace only the child proof.
    let parent = introduction(&mut lift[1]).unwrap();
    let pair = &mut parent["a"]["app"];
    let equality = pair["f"]["app"]["a"]["var"]["x"]
        .as_str()
        .unwrap()
        .to_owned();
    let child = &mut pair["a"];
    assert_ne!(child["var"]["x"].as_str().unwrap(), equality);
    *child = json!({"const":{"name":"True.intro","levels":[]}});
    w.write("wrong.json", serde_json::to_vec(&p).unwrap());
    let bad = w.run(&["check", "--core", "wrong.json"]);
    let error = String::from_utf8_lossy(&bad.stderr);
    assert_eq!(bad.status.code(), Some(1), "{error}");
    assert!(error.contains("core.check.call"), "{error}");
}

#[test]
fn supplied_images_of_whole_arrays_and_slices_precede_element_search() {
    runs::runs(
        r#"
use foundation::mem::{reinterpret, reinterprets, view_as};
#[repr(transparent)] struct Log { n: u32, history: Nat }

fn array(x: [u32; 4], y: Snap<[Log; 4]>) -> [Log; 4]
    needs(@(reinterprets<[u32; 4], [Log; 4]>(snap!(x), y)))
{ reinterpret(x, y) }

fn same(x: [u32; 4], y: Snap<[u32; 4]>) -> [u32; 4]
    needs(@(reinterprets<[u32; 4], [u32; 4]>(snap!(x), y)))
{ reinterpret(x, y) }

fn slice(x: &[u32], y: Snap<[Log]>) -> &[Log]
    needs(@(reinterprets<[u32], [Log]>(snap!(x), y)))
{ &view_as<[u32], [Log]>(&x, y) }

#[attr(Erase)]
fn identity<A>(x: Snap<A>)
    needs(@(reinterprets<A, A>(x, x)))
    gives(@(reinterprets<A, A>(x, x)))
{}

fn main() -> u32 {
    let x = [42u32, 1, 2, 3];
    let y = snap!(x);
    identity<[u32; 4]>(y);
    let z = same(x, y);
    z[0]
}
"#,
    );
}

#[test]
fn a_whole_array_fact_requires_the_same_target_snapshot() {
    runs::refused(
        r#"
use foundation::mem::{reinterpret, reinterprets};

fn wrong(x: [u32; 4], y: Snap<[u32; 4]>, z: Snap<[u32; 4]>) -> [u32; 4]
    needs(@(reinterprets<[u32; 4], [u32; 4]>(snap!(x), y)))
{ reinterpret(x, z) }
fn main() {}
"#,
        "P0312",
        "cannot prove the target image",
    );
}

#[test]
fn rebuilding_a_linear_record_moves_its_owner_exactly_once() {
    let program = include_str!("coerce/move-owner.prvb");
    runs::runs(program);
    let moved = program.replace("Wire { p, n }", "let _other = p; Wire { p, n }");
    runs::refused(&moved, "P0310", "no longer available");
}

#[test]
fn two_presentations_share_a_key_only_if_both_recover_their_values() {
    let src = r#"
use foundation::mem::coerce_via;

#[repr(transparent)]
struct Local { n: u32 }
#[repr(transparent)]
struct Wire { bits: u32 }

fn send(a: Local) -> (b: Wire)
    gives(@(snap!(a).n === snap!(b).bits))
{
    coerce_via<Local, Wire, u32>(
        a,
        |x: Snap<Local>| x.n,
        |n: Snap<u32>| Local { n },
        |x: Snap<Wire>| x.bits,
        |bits: Snap<u32>| Wire { bits },
    )
}

fn main() -> u32 { send(Local { n: 42 }).bits }
"#;
    runs::runs(src);
    let lost = src
        .replace(
            "struct Wire { bits: u32 }",
            "struct Wire { bits: u32, h: Nat }",
        )
        .replace("Wire { bits }", "Wire { bits, h: 0 }");
    runs::refused(&lost, "P0312", "cannot prove the condition");
}

#[test]
fn a_builder_equation_projects_the_requested_field_path() {
    let src = r#"
use foundation::mem::coerce_with;
#[repr(C)] struct Point { x: u32, y: u32 }
#[repr(C)] struct Local { point: Point }
#[repr(C)] struct Wire { location: Point }
fn change(x: Local) -> (y: Wire)
    gives(@(snap!(y).location.x === snap!(x).point.x))
{
    coerce_with<Local, Wire>(
        x,
        |a: Snap<Local>| Wire { location: a.point },
        |b: Snap<Wire>| Local { point: b.location },
    )
}
fn main() -> u32 {
    let y = change(Local { point: Point { x: 42, y: 7 } });
    y.location.x
}
"#;
    runs::runs(src);
    let wrong = src.replace("=== snap!(x).point.x", "=== snap!(x).point.y");
    runs::refused(&wrong, "P0312", "cannot prove the function's guarantee");
}

#[test]
fn nested_record_presentations_keep_the_fields_in_both_directions() {
    let program = include_str!("coerce/presentations.prvb");
    runs::runs(program);
    let changed = program.replace("bits: u32,", "bits: u32, history: Nat,");
    runs::refused(&changed, "P0312", "inner types");
}

#[test]
fn an_existing_structural_contract_still_supplies_same_parts() {
    runs::runs(
        r#"
use foundation::mem::{Coerce, coerces, takes, same_parts};

#[repr(C)] struct Inner { n: u32 }
#[repr(C)] struct Other { bits: u32 }
#[repr(C)] struct Local { h: Inner }
#[repr(C)] struct Wire { g: Other }
fn change(x: Local) -> (y: Wire)
    needs(@(coerces<Local, Wire>()), @(takes<Local, Wire>(snap!(x))))
    gives(@(same_parts<Local, Wire>(snap!(x), snap!(y))))
{
    x.coerce()
}
fn main() -> u32 { 42 }
"#,
    );
}

#[test]
fn a_record_projection_respects_the_inner_constructor_scope() {
    let w = workspace::Workspace::new();
    std::fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"app\"\n");
    w.write(
        "src/main.prvb",
        r#"
use foundation::mem::Coerce;
use crate::gate::Inner;
mod gate;

#[repr(C)] struct Other { bits: u32 }
#[repr(C)] struct Local { h: Inner }
#[repr(C)] struct Wire { g: Other }

fn change(x: Local) -> Wire { x.coerce() }
fn main() {}
"#,
    );
    for visibility in ["pub ", ""] {
        w.write(
            "src/gate.prvb",
            format!("#[repr(C)] pub struct Inner {{ {visibility}n: u32 }}\n"),
        );
        let out = w.run(&["check", "--manifest-path", "Proverb.toml", "--offline"]);
        let reason = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), !visibility.is_empty(), "{reason}");
        if visibility.is_empty() {
            assert!(reason.contains("P0312"), "{reason}");
        }
    }
}

#[test]
fn a_setter_cannot_use_the_original_nonzero_value_for_all_writes() {
    runs::refused(
        r#"
use foundation::mem::view_mut_with;
#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
fn open(x: &mut NonZero) -> &mut u32 {
    let original = snap!(x);
    view_mut_with<NonZero, u32>(x,
        |v: Snap<NonZero>| v.n,
        |_n: Snap<u32>| original)
}
fn main() {}
"#,
        "P0312",
        "cannot prove",
    );
}

#[test]
fn a_mutable_record_cannot_expose_a_field_with_a_proof_for_writing() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
#[repr(C)] struct Owner { tag: u8, field: NonZero }
#[repr(C)] struct Raw { tag: u8, field: u32 }
fn open(x: &mut Owner) -> &mut Raw {
    x.coerce_mut()
}
fn main() {}
"#,
        "P0312",
        "cannot prove",
    );
}

#[test]
fn array_fields_lift_element_evidence_through_the_record() {
    let src = include_str!("coerce/array-field.prvb");
    runs::runs(src);
    // The empty field contributes no bytes. It still needs a reversible
    // element map, and no map may change the length of a sibling.
    let empty = src.replace("a: [Id; 0]", "a: [bool; 0]");
    runs::refused(&empty, "P0312", "inner types");
    let changed = src.replace("ys: [Id; 4]", "ys: [Id; 3]");
    runs::refused(&changed, "P0312", "inner types");
    // Initialize the new field at the write site so the constructor
    // itself remains valid. Only the reversible map must fail.
    let lost = src
        .replace("n: u32,", "n: u32, history: Nat,")
        .replace("Id { n: 42 }", "Id { n: 42, history: 0 }");
    runs::refused(&lost, "P0312", "inner types");
}

#[test]
fn a_linear_shell_can_be_consumed_only_for_the_checked_rebuild() {
    let src = include_str!("coerce/rebuild-owned.prvb");
    runs::runs(src);
    let wrong = src.replace("n: snap!(x).n }", "n: 0 }");
    runs::refused(&wrong, "P0312", "cannot prove");
    for extra in [
        "fn borrow<T: ?Discard>(x: &Local<T>) -> &Wire<T> { x.coerce_ref() }",
        "fn erase<T: ?Discard>(x: With<T>) -> Wire<T> { x.coerce() }",
    ] {
        runs::refused(&format!("{src}\n{extra}"), "P0312", "inner types");
    }
    let twice =
        "fn again<T: ?Discard>(x: Local<T>) -> (Wire<T>, Wire<T>) { (x.coerce(), x.coerce()) }";
    runs::refused(&format!("{src}\n{twice}"), "P0304", "moved out");
}

#[test]
fn rebuilding_cannot_bypass_a_destructor() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(C)] struct Handle { fd: u32 }
impl Drop for Handle {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}
}
#[derive(!Discard)] #[repr(C)] struct Alias { fd: u32 }
fn open(x: Handle) -> Alias { x.coerce() }
fn main() {}
"#,
        "P0312",
        "inner types",
    );
}

#[test]
fn an_injective_setter_needs_a_start_in_its_range() {
    let src = include_str!("coerce/setter.prvb");
    runs::runs(src);
    let wrong = src.replace("original.n, write", "snap!(0u32), write");
    runs::refused(&wrong, "P0312", "cannot prove");
    runs::refused(
        r#"
use foundation::mem::view_mut_from;
fn edit(x: &mut u32) -> &mut u32 {
    let old = snap!(x);
    view_mut_from<u32, u32>(x, old, |_v: Snap<u32>| old)
}
fn main() {}
"#,
        "P0312",
        "cannot prove",
    );
}

#[test]
fn a_nested_record_lens_checks_every_replacement_and_restores_on_release() {
    let src = include_str!("coerce/write-fields.prvb");
    runs::runs(src);
    let wrong = src.replace("snap!(final!(y)).value.bits", "snap!(y).value.bits");
    runs::refused(&wrong, "P0312", "cannot prove");
}

#[test]
fn record_slice_views_keep_the_count_including_at_zero_stride() {
    let src = include_str!("coerce/record-slices.prvb");
    runs::runs(src);
    let changed = src.replace("bytes: [u8; 3]", "bytes: [u8; 4]");
    runs::refused(&changed, "P0312", "inner types");
}

#[test]
fn exclusive_slices_and_nested_arrays_of_records_change_in_place() {
    runs::runs(include_str!("coerce/record-grids.prvb"));
}

#[test]
fn rows_of_records_with_another_layout_are_refused() {
    // Another field type, and another order.
    for fields in ["x: u32, y: bool", "y: u8, x: u32"] {
        for (from, to, method) in [
            ("&mut [Local]", "&mut [Wire]", "coerce_mut"),
            ("[[Local; 2]; 3]", "[[Wire; 2]; 3]", "coerce"),
        ] {
            runs::refused(
                &format!(
                    "use foundation::mem::Coerce;\n\
                     #[repr(C)] struct Local {{ a: u32, b: u8 }}\n\
                     #[repr(C)] struct Wire {{ {fields} }}\n\
                     fn turn(xs: {from}) -> {to} {{ xs.{method}() }}\n\
                     fn main() {{}}\n"
                ),
                "P0312",
                "do not match",
            );
        }
    }
}

#[test]
fn a_mutable_slice_cannot_expose_a_field_with_a_proof() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(C)] struct Owner { n: u32, ok: @(n !== 0) }
#[repr(C)] struct Raw { n: u32 }
fn open(xs: &mut [Owner]) -> &mut [Raw] { xs.coerce_mut() }
fn main() {}
"#,
        "P0312",
        "",
    );
}

#[test]
fn rows_of_another_length_do_not_match() {
    runs::refused(
        r#"
use foundation::mem::Coerce;
#[repr(C)] struct Local { a: u32 }
#[repr(C)] struct Wire { x: u32 }
fn turn(xs: [[Local; 2]; 3]) -> [[Wire; 3]; 2] { xs.coerce() }
fn main() {}
"#,
        "P0312",
        "",
    );
}

#[test]
fn a_symbolic_slice_needs_stride_agreement_even_with_an_element_proof() {
    // A pointwise image and an alignment bound cannot certify an
    // arbitrary stride, particularly for an empty slice.
    runs::refused(
        r#"
use foundation::mem::{map_slice, slice_image, view_as, reinterprets, layout_align, USIZE_MAX};
use foundation::logical::{length, snapshots};
#[repr(C)] struct Cell<T> { prefix: T, n: u32 }

fn bad<T, U>(xs: &[Cell<T>], f: Snap<Cell<T>> -> Snap<Cell<U>>) -> &[Cell<U>]
    needs(
        @(forall |v: Snap<Cell<T>>| reinterprets<Cell<T>, Cell<U>>(v, f(v))),
        @(layout_align<[Cell<U>]>() <= layout_align<[Cell<T>]>()),
    )
{
    let x = snap!(xs);
    let bound: @(length(snapshots(x)) <= USIZE_MAX) = _;
    let y = map_slice<Cell<T>, Cell<U>>(x, f, bound);
    slice_image<Cell<T>, Cell<U>>(x, f, y, bound);
    view_as<[Cell<T>], [Cell<U>]>(&xs, y)
}
fn main() {}
"#,
        "P0312",
        "`layout_size` and `layout_align` are equal",
    );
}

#[test]
fn transparent_moves_use_the_field_and_loans_check_both_builders() {
    let src = include_str!("coerce/transparent.prvb");
    runs::runs(src);
    let w = workspace::Workspace::new();
    w.write("main.prvb", src);
    let out = w.run(&["elab", "--core", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let p: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let bodies = p["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| bodies.iter().find(|f| f[0] == name).unwrap()[1].to_string();
    for name in ["main::wrap", "main::unwrap"] {
        assert!(!body(name).contains("foundation::mem::"), "{name}");
    }
    assert!(body("main::borrow").contains("foundation::mem::coerce_ref_with"));
    assert!(body("main::edit").contains("foundation::mem::view_mut_iso"));
    assert!(body("main::view").contains("foundation::mem::slice_projections"));
    w.write("accepted.json", &out.stdout);
    let check = w.run(&["check", "--core", "accepted.json"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}
