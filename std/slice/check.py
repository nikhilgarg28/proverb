"""Run against a freshly built proverb driver, e.g. python3 std/slice/check.py."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRIVER = ROOT / "compiler/target/debug/proverb"

index_spec = (ROOT / "spec/index.md").read_text()
index_source = (ROOT / "std/ops.prvb").read_text()
index_traits = re.compile(r"^pub trait (?:Index|IndexMut)<I>.*?^}", re.M | re.S)
expected = index_traits.findall(index_spec)
if len(expected) != 2 or "".join(expected).split() != "".join(index_traits.findall(index_source)).split():
    sys.exit("spec/index.md and std::ops indexing contracts differ")

logical = (ROOT / "std/logical.prvb").read_text()
laws = logical.split("// Direct views of the prelude operations", 1)[1]
declarations = re.findall(r"^pub logic fn .*?(?= \{\n)", laws, re.M | re.S)
signatures = re.findall(r"^pub logic fn .*?(?=;)", index_spec, re.M | re.S)
# std also has lemmas of its own there, which the specification doesn't list.
declared = {"".join(d.split()) for d in declarations}
missing = [s for s in signatures if "".join(s.split()) not in declared]
if not signatures or missing:
    sys.exit("std::logical lacks signatures of spec/index.md:\n" + "\n".join(missing))

IMPORT = """
use std::logical::{
    List, Model, ModelOf, kept, length, modify, read_at, snapshots, subst, sym, take_list, written,
};
use std::ops::{Assurance, Index, IndexMut};
use std::result::Result::{Err, Ok};
"""
SNAPSHOT_WRITE = """
fn snapshot_write<T: Copy>(s: &mut [T], i: usize, v: T) needs(@(i < s.len())) {
    let old: List<Snap<T>> = snapshots<T>(snap!(s));
    let value: Snap<T> = snap!(v);
    s[i] = v;
    let after: List<Snap<T>> = snapshots<T>(snap!(s));
    let h: @(i < s.len()) = _;
    let element = s[i];
    let _read: @(snap!(element) === read_at(after, i, h)) = _;
    let _update: @(after === modify(old, i, |_x: Snap<T>| value)) = _;
}
"""
READ_BACK = """

logic fn same_cell<T: Logical + Copy>(
    xs: List<T>,
    i: Nat,
    x: T,
    before: @(i < length(xs)),
    after: @(i < length(modify(xs, i, |_t: T| x))),
) -> @(read_at(modify(xs, i, |_t: T| x), i, after) === x) {
    let law: @(
        forall |b: @(i < length(xs))|
            forall |a: @(i < length(modify(xs, i, |_t: T| x)))|
                read_at(modify(xs, i, |_t: T| x), i, a) === (|_t: T| x)(read_at(xs, i, b))
    ) =
        written(xs, i, |_t: T| x);
    law(before, after)
}

logic fn other_cell<T: Logical + Copy>(
    xs: List<T>,
    i: Nat,
    x: T,
    j: Nat,
    diff: @(!(j === i)),
    before: @(j < length(xs)),
    after: @(j < length(modify(xs, i, |_t: T| x))),
) -> @(read_at(modify(xs, i, |_t: T| x), j, after) === read_at(xs, j, before)) {
    let law: @(
        !(j === i)
            ==> forall |b: @(j < length(xs))|
                forall |a: @(j < length(modify(xs, i, |_t: T| x)))|
                    read_at(modify(xs, i, |_t: T| x), j, a) === read_at(xs, j, b)
    ) =
        kept(xs, i, |_t: T| x, j);
    law(diff, before, after)
}

fn write<T: Copy>(s: &mut [T], i: usize, v: T, j: usize)
    needs(hi: @(i < s.len()), hj: @(j < s.len()), apart: @(!(j === i)))
{
    let old: List<Snap<T>> = snapshots<T>(snap!(s));
    let value: Snap<T> = snap!(v);
    let saved = s[j];
    s[i] = v;
    let cur = s[i];
    let other = s[j];
    let a: @(i < s.len()) = _;
    let b: @(j < s.len()) = _;
    let _same: @(snap!(cur) === value) = same_cell(old, model!(i), value, hi, a);
    let _kept: @(snap!(other) === snap!(saved)) =
        other_cell(old, model!(i), value, model!(j), apart, hj, b);
}
"""
# This bound alone supplies both universal release facts. Borrow the
# unit token from the caller so the forwarded loan outlives the call.
FORWARD = """
fn forward<T: IndexMut<I>, I>(v: &mut T, i: I) -> (r: &mut <T as Index<I>>::Output)
    needs(&<T as Index<I>>::Needs, &(), valid: @(T::in_bounds(v,i)))
    gives(
        @(forall |j: ModelOf<I>|
            T::in_bounds(v, j) ==> !(j === i) ==> T::in_bounds(final!(v), j)),
        @(forall |j: ModelOf<I>|
            !(j === i) ==>
            forall |before: @(T::in_bounds(v, j))|
            forall |after: @(T::in_bounds(final!(v), j))|
                T::index_value(final!(v), j, after) === T::index_value(v, j, before)),
    )
{ v.index_mut(i) }
"""

# Borrow a concrete array through its slice view. Both calls use Proved.
INDEX_CLIENT = """
use std::ops::{Index, IndexMut};
use std::slice::index_bound;

fn write(s: &mut [u32], i: usize) needs(&(), @(i < s.len())) {
    index_bound(&s, i);
    <[u32] as IndexMut<usize>>::index_mut(&mut s, i) = 42;
}

fn read(s: &[u32], i: usize) -> u32 needs(&(), @(i < s.len())) {
    index_bound(&s, i);
    <[u32] as Index<usize>>::index(&s, i)
}

fn main() -> u32 {
    let mut a = [0u32, 1u32];
    write(&mut a[..], 1);
    let s = &a[..];
    if 1usize < s.len() { read(&s, 1) } else { 0 }
}
"""

DIRECT = """
fn direct<A: Assurance>(s: &[u32], i: usize) -> &u32
    needs(&(), &A::Token, b: @(A::bound(<[u32] as Index<usize>>::in_bounds(s, i))))
{
    <[u32] as Index<usize>>::index<A>(&s, i)
}
fn direct_mut<A: Assurance>(s: &mut [u32], i: usize) -> &mut u32
    needs(&(), &A::Token, b: @(A::bound(<[u32] as Index<usize>>::in_bounds(s, i))))
{
    <[u32] as IndexMut<usize>>::index_mut<A>(&mut s, i)
}
"""

BRACKET_FORWARD = FORWARD.replace("fn forward", "fn bracket_forward").replace("v.index_mut(i)", "v[i]")
CLIENT = IMPORT + SNAPSHOT_WRITE + READ_BACK + FORWARD + BRACKET_FORWARD + DIRECT + """
// Every index aliases one cell. This container cannot promise independence.
struct Cell {
    value: u32,
}

impl Index<usize> for Cell {
    type Output = u32;

    type Needs = ();

    logic fn in_bounds(v: ModelOf<Self>, i: ModelOf<usize>) -> Prop {
        i === i
    }

    logic fn index_value(
        v: ModelOf<Self>,
        i: ModelOf<usize>,
        valid: @(Self::in_bounds(v, i)),
    ) -> ModelOf<Self::Output> {
        v.value
    }

    fn index<A: Assurance>(&self, i: usize) -> (r: &Self::Output)
        needs(&Self::Needs, &A::Token, bound: @(A::bound(Self::in_bounds(self, i))))
        gives(valid: @(Self::in_bounds(self, i)), @(r === Self::index_value(self, i, valid)))
    {
        let ok: @(Self::in_bounds(self, i)) = prove!(unfold!(Self::in_bounds(self, i)));
        let v = prove!(Self::index_value(self, i, ok) === unfold!(Self::index_value(self, i, ok)));
        self.value # (ok, sym(v))
    }
}


logic fn observe<T: Index<I>, I>(
    v: ModelOf<T>, i: ModelOf<I>, h: @(T::in_bounds(v, i)),
) -> ModelOf<T::Output> {
    T::index_value(v, i, h)
}

logic fn observe_after<T: IndexMut<I>, I>(
    v: ModelOf<T>, i: ModelOf<I>, h: @(T::in_bounds(v, i)),
) -> ModelOf<T::Output> {
    T::index_value(v, i, h)
}

fn read<T: Copy>(s: &[T], i: usize) -> (v: T) needs(@(i < s.len())) gives(@(v === s[i])) {
    s[i]
}

fn reborrow<T: ?Discard>(s: &[T], mid: usize) -> (a: &[T], b: &[T])
    needs(@(mid <= s.len()))
    gives(@(a === s[..mid]), @(b === s[mid..]))
{
    let (l, r) = &s.split_at(mid);
    (l, r)
}

fn main() -> u32 {
    let a = [3u32, 42u32, 5u32];
    let s = &a[1..2];
    if !a[0..0].is_empty() {
        return 1;
    }
    if s.is_empty() {
        return 2;
    }
    if s.first() != 42 || s.last() != 42 {
        return 3;
    }
    if 0usize < s.len() { read(&s, 0) } else { 4 }
}
"""

SPLIT_CLIENT = IMPORT + """
fn release_prefix<T: ?Discard>(s: &mut [T], cut: usize) -> (x: &mut [T])
    needs(@(cut <= s.len()))
    gives(@(x.len() === cut), @(final!(s).len() === s.len()))
{
    let (a, _b) = &mut s.split_at_mut(cut);
    a
}
"""

# Each mutant drops a necessary fact or claims a false one.
REJECT = [
    """use std::clone::Clone;
    fn shorter<T: Clone>(s: &mut [T], src: &[T]) needs(@(s.len() <= src.len())) {
        s.clone_from_slice(&src);
    }""",
    """use std::iter::Produce;
    fn unchanged<F: Produce<Output = u32>>(s: &mut [u32], f: F)
        needs(&F::Needs)
        gives(@(final!(s) === s))
    {
        s.fill_with(f);
    }""",
    """fn out_of_range(s: &mut [u32], i: usize) needs(@(i <= s.len())) {
        let (a,x,b) = &mut s.select_nth_unstable(i);
    }""",
    """use std::logical::TotalOrder;
    fn reversed<T: ?Discard + Model + Ord>(s: &mut [T], i: usize) needs(@(i < s.len())) {
        let (a,x,b) = &mut s.select_nth_unstable(i);
        let wrong: @(forall |k: Nat| k < a.len() ==> <ModelOf<T> as TotalOrder>::le(x,a[k])) = _;
    }""",
    """fn unchanged(s: &mut [u32], i: usize) needs(@(i < s.len())) gives(@(final!(s) === s)) {
        let (a,x,b) = &mut s.select_nth_unstable(i);
        x = 42;
    }""",
    """struct Parcel { value: u32 }
fn bad(s: &mut [Parcel], i: usize, j: usize) needs(@(i < s.len())) {
    s.swap(i, j);
}""",
    """fn bad<T: ?Discard + Model>(s: &mut [T], i: usize, j: usize)
    needs(@(i < s.len()), @(j < s.len()))
    gives(@(final!(s) === s))
{
    s.swap(i, j);
}""",
    """fn unequal(a: &mut [u32], b: &mut [u32]) { a.swap_with_slice(&mut b); }""",
    """fn too_far(s: &mut [u32], k: usize) { s.rotate_left(k); }""",
    """fn too_far(s: &mut [u32], k: usize) { s.rotate_right(k); }""",
    """fn bad_source(s: &mut [u32]) needs(@(1 <= s.len())) {
        let n = s.len();
        s.copy_within(n..n + 1, 0);
    }""",
    """fn bad_destination(s: &mut [u32]) needs(@(1 <= s.len())) {
        let n = s.len();
        s.copy_within(0..1, n);
    }""",
    """fn unchanged(s: &mut [u32]) needs(@(2 <= s.len())) gives(@(final!(s) === s)) {
        s.copy_within(0..1, 1);
    }""",
    """fn unchanged(s: &mut [u32]) gives(@(final!(s) === s)) { s.reverse(); }""",
    """fn missing(s: &mut [u32], i: usize) -> &mut u32 needs(&()) {
        <[u32] as IndexMut<usize>>::index_mut(&mut s, i)
    }""",
    FORWARD.replace("!(j === i) ==>", "j === i ==>"),
    SNAPSHOT_WRITE.replace("modify(old, i,", "modify(old, 0,"),
    SNAPSHOT_WRITE.replace("|_x: Snap<T>| value", "|x: Snap<T>| x"),
    """logic fn unchecked<T: Index<I>, I>(v: ModelOf<T>, i: ModelOf<I>) -> ModelOf<T::Output> {
        T::index_value(v, i, _)
    }""",
    """logic fn wrong_index<T: Index<I>, I>(
        v: ModelOf<T>, i: ModelOf<I>, j: ModelOf<I>, h: @(T::in_bounds(v, j)),
    ) -> ModelOf<T::Output> {
        T::index_value(v, i, _)
    }""",
    "fn bad(s: &mut [u32], src: &[u32]) { s.copy_from_slice(&src); }",
    """fn bad(s: &mut [u32]) needs(@(0 < s.len())) {
        s.fill(41u32);
        let _wrong: @(s[0] === 42) = _;
    }""",
    "fn bad(s: &[u32], k: &u32) { let _r = s.binary_search(&k); }",
    """fn bad(k: &u32) {
        let xs = [2u32, 1u32];
        let _r = xs[..].binary_search(&k);
    }""",
    """fn bad(s: &[u32], k: &u32) -> u32 {
        if !s.check_sorted() { return 0; }
        match s.binary_search(&k) { Ok(i) => s[i], Err(i) => s[i] }
    }""",
    """fn bad(s: &[u32], k: &u32) {
        if !s.check_sorted() { return; }
        match s.binary_search(&k) {
            Ok(i) => { let _first: @(forall |j: Nat| j < i ==> j < s.len() ==> !(s[j] == k)) = _; },
            Err(_) => {},
        }
    }""",
    """use std::slice::{permutation, stable_reordering};
    use std::logical::TotalOrder;

    fn bad<T: ?Discard + Model + Ord>(s: &mut [T])
        gives(
            @(final!(s).len() === s.len()),
            @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
            @(
                stable_reordering(
                    |pair: (Snap<T>, Snap<T>)| <ModelOf<T> as TotalOrder>::le(
                        T::model(pair.0),
                        T::model(pair.1),
                    ),
                    snapshots<T>(snap!(s)),
                    snapshots<T>(snap!(final!(s))),
                )
            ),
        )
    {
        s.sort_unstable()
    }""",
    """use std::logical::TotalOrder;
    fn bad<T: ?Discard + Model + Ord>(s: &mut [T]) gives(
        @(forall |j: Nat| j < final!(s).len() ==> forall |k: Nat|
            k < j ==> k < final!(s).len() ==> <ModelOf<T> as TotalOrder>::le(final!(s)[j], final!(s)[k]))
    ) {
        s.sort()
    }""",
    "fn bad(s: &mut [u32]) gives(@(final!(s) === s)) { s.sort(); }",
    "fn bad(s: &[u32], p: &[u32]) -> usize { let v = &s.strip_prefix(&p); v.len() }",
    "fn bad(s: &[u32], p: &[u32]) -> usize { let v = &s.strip_suffix(&p); v.len() }",
    "fn bad(s: &mut [u32], i: usize) needs(@(0 < s.len())) { s.swap(0, i); }",
    "fn bad(s: &mut [u32]) { let (e,r) = &mut s.split_first_mut(); e = 0; }",
    "fn bad(s: &mut [u32]) { let e = &mut s.first_mut(); e = 2; }",
    "fn bad(s: &mut [u32]) { let e = &mut s.last_mut(); e = 2; }",
    "fn bad(s: &mut [u32], mid: usize) -> usize { let (a,b) = &mut s.split_at_mut(mid); a.len() }",
    "fn bad(s: &[u32]) -> u32 { s.last() }",
    "fn bad(s: &[u32], i: usize) -> usize { let (a,b) = &s.split_at(i); a.len() }",
    "fn bad(s: &[u32]) -> u32 { let (x,r) = &s.split_first(); x }",
    "fn bad(s: &[u32]) -> u32 { s.first() }",
    "fn bad(s: &[u32]) -> (r: bool) gives(@(r <==> 0 < s.len())) { s.is_empty() }",
]


def parity(tmp, stem="reference"):
    oracle = Path(tmp) / stem
    subprocess.run(["rustc", "--edition=2024", ROOT / f"std/slice/{stem}.rs",
                    "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    expected_rows = {
        "reference": 30, "mutable": 40, "search": 68, "updates": 42, "permutations": 180,
        "overlap": 91, "ordering": 102, "selection": 90, "generated": 21,
    }
    if len(rows) != expected_rows[stem]:
        sys.exit(f"incomplete Rust matrix for {stem}: {len(rows)} rows")
    source = "parity" if stem == "reference" else stem
    program = (ROOT / f"std/slice/{source}.prvb.in").read_text() + "\nfn main() -> u32 {\n"
    if stem == "reference":
        program += "    let data = [13u32, 29u32, 41u32];\n"
        calls = ["partition(&data[..], "] * 30
    elif stem == "updates":
        calls = ["update_case("] * len(rows)
    elif stem == "mutable":
        calls = ["endpoints("] + ["exchange("] * 9 + ["run_cut("] * 30
    else:
        cases = [row.split(maxsplit=1) for row in rows]
        calls = [name + "(" for name, _ in cases]
        rows = [args for _, args in cases]
    for index, (call, row) in enumerate(zip(calls, rows, strict=True), 101):
        args = ", ".join(row.split())
        program += f"    if !{call}{args}) {{ return {index}; }}\n"
    return program + "    42\n}\n"


with tempfile.TemporaryDirectory() as tmp:
    case = Path(tmp) / "client.prvb"
    for name, program in [
        ("Mutable selection", IMPORT + "\n" + parity(tmp, "selection")),
        ("Generated and cloned values", IMPORT + "\n" + parity(tmp, "generated")),
        ("Ordering and search", IMPORT + "\n" + parity(tmp, "ordering")),
        ("Swaps, rotations and reversal", IMPORT + "\n" + parity(tmp, "permutations")),
        ("Overlapping copies", IMPORT + "\n" + parity(tmp, "overlap")),
        ("Bulk writes Rust parity", IMPORT + "\n" + parity(tmp, "updates")),
        ("Search Rust parity", IMPORT + "\n" + parity(tmp, "search")),
        ("client", CLIENT),
        ("slice Index and IndexMut", INDEX_CLIENT),
        ("Rust parity", IMPORT + "\n" + parity(tmp)),
        ("Mutable Rust parity", IMPORT + "\n" + parity(tmp, "mutable")),
    ]:
        case.write_text(program)
        for backend in sys.argv[1:] or ["c", "cranelift", "llvm"]:
            run = subprocess.run([DRIVER, "run", case, "--backend", backend], cwd=tmp)
            if run.returncode != 42:
                sys.exit(f"{name} on {backend} returned {run.returncode}, expected 42")
    case.write_text(SPLIT_CLIENT + (ROOT / "std/slice/mutation_proofs.prvb.in").read_text())
    subprocess.run([DRIVER, "check", case], cwd=tmp, check=True)
    for bad in REJECT:
        case.write_text(IMPORT + "\n" + bad + "\n")
        run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0312" not in run.stderr + run.stdout:
            sys.exit(f"expected proof rejection for {bad}\n{run.stdout}{run.stderr}")
print("Slice Rust parity, execution and proof rejections passed")
