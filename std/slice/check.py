"""Run against a freshly built proverb driver, e.g. python3 std/slice/check.py."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRIVER = ROOT / "compiler/target/debug/proverb"

# Ignore whitespace and the formatting of the opening brace only.
spec = (ROOT / "spec/slice.md").read_text()
source = (ROOT / "std/slice/slice.prvb").read_text()
blocks = re.findall(r"^```(\w*)\n(.*?)^```", spec, re.M | re.S)
declared = "\n".join(body for language, body in blocks if not language)
implemented = "\n".join(re.findall(r"^pub fn .*?(?=\s*\{\n    \S)", source, re.M | re.S))
if not declared or declared.split() != implemented.split():
    sys.exit("spec/slice.md and std::slice signatures differ")

# The sorting predicate and its proof interface use a separate code fence.
ordering = re.search(r"^```proverb\n(pub trait SliceOrder.*?)^```", spec, re.M | re.S)
order_trait = re.search(r"^pub trait SliceOrder.*?^}", source, re.M | re.S)
laws = re.findall(r"^pub logic fn (?:permutation|preserve_permutation|stable_reordering|preserve_stable_reordering)<.*?(?= \{\n)", source, re.M | re.S)
if not ordering or not order_trait or len(laws) != 4 or (
    order_trait[0] + " " + " ".join(law + ";" for law in laws)
).split() != ordering[1].split():
    sys.exit("spec/slice.md and std::slice ordering contracts differ")

selection = re.search(r"^```proverb\n(pub logic fn selection_write.*?)^```", spec, re.M | re.S)
write = re.search(r"^pub logic fn selection_write.*?(?= \{\n)", source, re.M | re.S)
if not selection or not write or (write[0] + ";").split() != selection[1].split():
    sys.exit("spec/slice.md and std::slice selection model differ")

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
if len(signatures) != 21 or "".join(declarations).split() != "".join(signatures).split():
    sys.exit("spec/index.md and std::logical snapshot signatures differ")

IMPORT = "use std::slice::{" + ", ".join(re.findall(r"^pub fn (\w+)", source, re.M)) + "};"
IMPORT += """
use std::logical::{List, ModelOf, kept, length, modify, read_at, snapshots, sym, take_list, written};
use std::ops::{Assurance, Index, IndexMut};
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
        let h = prove!(Self::in_bounds(self, i) === unfold!(Self::in_bounds(self, i)));
        let ok: @(Self::in_bounds(self, i)) = {
            rewrite Self::in_bounds(self, i) => unfold!(Self::in_bounds(self, i)) by h;
            _
        };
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
    at(&s, i)
}

fn reborrow<T: ?Discard>(s: &[T], mid: usize) -> (a: &[T], b: &[T])
    needs(@(mid <= s.len()))
    gives(@(a === s[..mid]), @(b === s[mid..]))
{
    let (l, r) = &split_at(&s, mid);
    (l, r)
}

fn guarded<T: Copy>(s: &[T], i: usize, fallback: T) -> T {
    if has_index(&s, i) { read(&s, i) } else { fallback }
}

fn extent<T>(s: &[T], i: usize, j: usize) -> usize {
    if has_range(&s, i, j) { s[i..j].len() } else { 0 }
}

fn main() -> u32 {
    let a = [3u32, 42u32, 5u32];
    let s = &a[1..2];
    if !is_empty(&a[0..0]) {
        return 1;
    }
    if is_empty(&s) {
        return 2;
    }
    if !has_range(&s, 1, 1) {
        return 3;
    }
    if has_range(&s, 1, 0) {
        return 4;
    }
    if has_range(&s, 0, 2) {
        return 5;
    }
    if has_index(&s, 1) {
        return 6;
    }
    if has_index(&s, 0) {
        if first(&s) != 42 {
            return 7;
        }
        if read(&s, 0) != 42 {
            return 8;
        }
    } else {
        return 9;
    }
    match get_copy(&s, 1) {
        Some(_) => 10,
        None => match get_copy(&s, 0) {
            None => 11,
            Some(x) => x,
        },
    }
}
"""

# Each mutant drops a necessary fact or claims a false one.
CHUNK_CLIENT = IMPORT + """
fn checked_prefix<T: ?Discard>(s: &[T], cut: usize) -> (x: &[T])
    needs(@(cut <= s.len()))
    gives(@(x.len() === cut))
{
    first_chunk(&s, cut)
}
fn release_prefix<T: ?Discard>(s: &mut [T], cut: usize) -> (x: &mut [T])
    needs(@(cut <= s.len()))
    gives(@(final!(s) === s.splice(0, cut, final!(x))), @(x.len() === cut),
          @(final!(s).len() === s.len()),
          @(final!(x).len() === cut ==>
              take_list(cut, snapshots<T>(snap!(final!(s)))) === snapshots<T>(snap!(final!(x)))))
{
    first_chunk_mut(&mut s, cut)
}
"""

REJECT = [
    """use std::clone::Clone;
    fn arbitrary<T: Clone>(s: &mut [T], value: T, other: T)
        gives(@(forall |j: Nat| j < final!(s).len() ==> final!(s)[j] === other))
    {
        fill_clone(&mut s, value);
    }""",
    """use std::clone::Clone;
    fn shorter<T: Clone>(s: &mut [T], src: &[T]) needs(@(s.len() <= src.len())) {
        clone_from_slice(&mut s, &src);
    }""",
    """use std::iter::Produce;
    fn unchanged<F: Produce<Output = u32>>(s: &mut [u32], f: &mut F)
        needs(&F::Needs)
        gives(@(final!(s) === s))
    {
        fill_with(&mut s, &mut f);
    }""",
    """fn out_of_range(s: &mut [u32], i: usize) needs(@(i <= s.len())) {
        let (a,x,b) = &mut select_nth_unstable(&mut s, i);
    }""",
    """use std::logical::TotalOrder;
    fn reversed<T: ?Discard + Model + Ord>(s: &mut [T], i: usize) needs(@(i < s.len())) {
        let (a,x,b) = &mut select_nth_unstable(&mut s,i);
        let wrong: @(forall |k: Nat| k < a.len() ==> <ModelOf<T> as TotalOrder>::le(x,a[k])) = _;
    }""",
    """fn unchanged(s: &mut [u32], i: usize) needs(@(i < s.len())) gives(@(final!(s) === s)) {
        let (a,x,b) = &mut select_nth_unstable(&mut s,i);
        x = 42;
    }""",
    """fn arbitrary_replacement(s: &mut [u32], cut: usize) -> (x: &mut [u32])
        needs(@(cut <= s.len()))
        gives(@(take_list(cut, snapshots<u32>(snap!(final!(s)))) === snapshots<u32>(snap!(final!(x)))))
    {
        first_chunk_mut(&mut s, cut)
    }""",
    """struct Parcel { value: u32 }
fn bad(s: &mut [Parcel], i: usize, j: usize) needs(@(i < s.len())) {
    swap(&mut s, i, j);
}""",
    """use std::logical::Model;
fn bad<T: ?Discard + Model>(s: &mut [T], i: usize, j: usize)
    needs(@(i < s.len()), @(j < s.len()))
    gives(@(final!(s) === s))
{
    swap(&mut s, i, j);
}""",
    "fn bad<T: ?Discard>(s: &mut [T], x: T) -> T { replace(&mut s, 0, x) }",
    "fn bad<T: ?Discard>(s: &mut [T], x: T) -> T needs(@(0 < s.len())) gives(@(final!(s) === s)) { replace(&mut s, 0, x) }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) { let (x,y) = &mut get_two_mut(&mut s,0,0); x = y; }",
    "fn bad(s: &mut [u32]) needs(@(2 <= s.len())) { let (x,y,z) = &mut get_three_mut(&mut s,0,1,0); x = z; }",
    "fn bad(s: &mut [u32]) needs(@(3 <= s.len())) { let (a,b) = &mut get_two_ranges_mut(&mut s,0,2,1,3); }",
    "fn bad(s: &mut [u32]) needs(@(2 <= s.len())) { let (x,a) = &mut get_element_range_mut(&mut s,1,0,2); x = 9; }",
    "fn bad(s: &mut [u32]) { let n = s.len(); let (a,x,b) = &mut split_element_mut(&mut s,n); x = 1; }",
    "fn bad(s: &mut [u32]) needs(@(1 <= s.len())) { let (a,b,c) = &mut split_around_mut(&mut s,1,0); }",
    "fn bad(s: &mut [u32]) needs(@(2 <= s.len())) gives(@(final!(s) === s)) { let (x,y) = &mut get_two_mut(&mut s,0,1); x = 7; y = 8; }",
    """fn wrong_width(s: &[u32]) needs(@(3 <= s.len())) {
        let x = &fixed_view<u32, 3>(&s, 1, 3);
    }""",
    """fn past_end(s: &mut [u32]) needs(@(s.len() === 2)) {
        let x = &mut fixed_view_mut<u32, 2>(&mut s, 1, 3);
    }""",
    """fn wrong_shape(s: &[u32]) needs(@(s.len() === 1)) {
        let x = &as_fixed<u32, 2>(&s);
    }""",
    """fn ignore_fixed_write(s: &mut [u32]) -> (x: &mut [u32])
        needs(@(s.len() === 2)) gives(@(final!(s) === s))
    {
        as_fixed_mut<u32, 2>(&mut s)
    }""",
    """fn unequal(a: &mut [u32], b: &mut [u32]) { swap_with_slice(&mut a, &mut b); }""",
    """fn too_far(s: &mut [u32], k: usize) { rotate_left(&mut s, k); }""",
    """fn too_far(s: &mut [u32], k: usize) { rotate_right(&mut s, k); }""",
    """fn bad_source(s: &mut [u32]) needs(@(1 <= s.len())) {
        let n = s.len();
        copy_within(&mut s, n, 1, 0);
    }""",
    """fn bad_destination(s: &mut [u32]) needs(@(1 <= s.len())) {
        let n = s.len();
        copy_within(&mut s, 0, 1, n);
    }""",
    """fn unchanged(s: &mut [u32]) needs(@(2 <= s.len())) gives(@(final!(s) === s)) {
        copy_within(&mut s, 0, 1, 1);
    }""",
    """fn ignore_write(s: &mut [u32], cut: usize) -> (x: &mut [u32])
        needs(@(cut <= s.len()))
        gives(@(final!(s) === s))
    {
        first_chunk_mut(&mut s, cut)
    }""",
    """fn unbounded(s: &[u32], cut: usize) { let x = &first_chunk(&s, cut); }""",
    """fn wrong_length(s: &[u32]) -> (x: &[u32]) gives(@(x.len() === 1)) { first_chunk(&s, 0) }""",
    """fn unchanged(s: &mut [u32]) gives(@(final!(s) === s)) { reverse(&mut s); }""",
    """fn empty(s: &[u32]) { let mut it = 0usize..s.len(); let x = &next_ref(&mut it, &s); }""",
    """fn past_end(s: &[u32]) { index_bound(&s, s.len()); }""",
    """fn wrong_index(s: &[u32], i: usize, j: usize) -> &u32 needs(&(), @(i < s.len())) {
        index_bound(&s, i);
        <[u32] as Index<usize>>::index(&s, j)
    }""",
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
    """fn bad(s: &mut [u32], i: usize) needs(@(i < s.len())) {
        let cell = &mut at_mut_preserving<u32, i>(&mut s, i);
        cell = 0;
    }""",
    """fn bad(s: &mut [u32], i: usize, j: usize)
        needs(@(i < s.len()), @(!(j === i))) {
        let cell = &mut at_mut_preserving<u32, j>(&mut s, i);
        cell = 0;
    }""",
    """fn bad(s: &mut [u32], i: usize, j: usize)
        needs(@(i < s.len()), @(j < s.len())) {
        let cell = &mut at_mut_preserving<u32, j>(&mut s, i);
        cell = 0;
    }""",
    """fn bad(s: &mut [u32], i: usize)
        needs(@(i < s.len()))
        gives(@(final!(s).len() === s.len()), @(final!(s)[i] === 1)) {
        let cell = &mut at_mut(&mut s, i);
        cell = 1;
        cell = 2;
    }""",
    "fn bad(s: &mut [u32], src: &[u32]) { copy_from_slice(&mut s, &src); }",
    """fn bad(s: &mut [u32]) needs(@(0 < s.len())) {
        fill(&mut s, 41u32);
        let _wrong: @(s[0] === 42) = _;
    }""",
    """fn bad(s: &[u32], p: &[u32], q: &[u32]) -> usize {
        let (left, n) = starts_with(&s, &p);
        let (right, start, m) = ends_with(&s, &q);
        if left {
            if right {
                let v = &strip_circumfix(&s, &p, &q, n, start, m);
                return v.len();
            }
        }
        0
    }""",
    "fn bad(s: &[u32], k: &u32) { let (_ok, _i) = binary_search(&s, &k); }",
    """fn bad(k: &u32) {
        let xs = [2u32, 1u32];
        let (_ok, _i) = binary_search(&xs[..], &k);
    }""",
    """fn bad(s: &[u32], k: &u32) -> u32 {
        if !check_sorted(&s) { return 0; }
        let (_ok, i) = binary_search(&s, &k);
        s[i]
    }""",
    """fn bad(s: &[u32], k: &u32) {
        if !check_sorted(&s) { return; }
        let (ok, i) = binary_search(&s, &k);
        if ok {
            let _first: @(forall |j: Nat| j < i ==> j < s.len() ==> !(s[j] == k)) = _;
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
        sort_unstable(&mut s)
    }""",
    """use std::logical::TotalOrder;
    fn bad<T: ?Discard + Model + Ord>(s: &mut [T]) gives(
        @(forall |j: Nat| j < final!(s).len() ==> forall |k: Nat|
            k < j ==> k < final!(s).len() ==> <ModelOf<T> as TotalOrder>::le(final!(s)[j], final!(s)[k]))
    ) {
        sort(&mut s)
    }""",
    "fn bad(s: &mut [u32]) gives(@(final!(s) === s)) { sort(&mut s); }",
    """use std::slice::permutation;
    fn bad(s: &mut [u32]) needs(@(0 < s.len()))
        gives(@(permutation(snapshots<u32>(snap!(s)), snapshots<u32>(snap!(final!(s))))))
    {
        set(&mut s, 0, 12);
    }""",
    "fn bad(s: &[u32], k: &u32) -> u32 { let (ok,i) = contains(&s,&k); s[i] }",
    "fn bad(s: &[u32], k: &u32) -> (i: usize) gives(@(i < s.len())) { position(&s,&k) }",
    "fn bad(s: &[u32], i: usize) -> usize { match_len_at(&s,&s,i) }",
    "fn bad(s: &[u32], p: &[u32]) -> usize { let v = &strip_prefix(&s,&p,0); v.len() }",
    "fn bad(s: &[u32], p: &[u32]) -> usize { let v = &trim_suffix(&s,&p,0,0); v.len() }",
    "fn bad(s: &[u32]) -> usize { let x = &window(&s, 0, 0); x.len() }",
    "fn bad(s: &mut [u32]) { let (x,y) = &mut chunk_mut(&mut s, 0); }",
    "fn bad(s: &[u32]) -> usize { back_cut(&s, 0) }",
    "fn bad(s: &[u32]) -> usize { let x = &range(&s, 1, 0); x.len() }",
    "fn bad(s: &mut [u32], i: usize) { let x = &mut range_mut(&mut s, 0, i); }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) gives(@(final!(s) === s)) { let x = &mut take_mut(&mut s, 1); if 0 < x.len() { x[0] = 7; } }",
    "fn bad(s: &mut [u32], i: usize) needs(@(0 < s.len())) { swap(&mut s, 0, i); }",
    "fn bad(s: &mut [u32]) { let n = s.len(); set(&mut s, n, 1); }",
    "fn bad(s: &mut [u32]) { let (e,r) = &mut split_first_mut(&mut s); e = 0; }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) gives(@(final!(s) === s)) { set(&mut s, 0, 2); }",
    "fn bad(s: &mut [u32], i: usize) { let e = &mut at_mut(&mut s, i); e = 2; }",
    "fn bad(s: &mut [u32]) { let e = &mut first_mut(&mut s); e = 2; }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) { let e = &mut last_mut(&mut s, 0); e = 2; }",
    "fn bad(s: &mut [u32], mid: usize) -> usize { let (a,b) = &mut split_at_mut(&mut s,mid); a.len() }",
    "fn bad(s: &[u32]) -> usize { last_index(&s) }",
    "fn bad(s: &[u32]) -> u32 needs(@(0 < s.len())) { last(&s, 0) }",
    "fn bad(s: &[u32], i: usize) -> usize { let (a,b) = &split_at(&s,i); a.len() }",
    "fn bad(s: &[u32]) -> u32 { let (x,r) = &split_first(&s); x }",
    "fn bad(s: &[u32]) -> usize { let (a,b,c) = &split_around(&s,1,0); b.len() }",
    "fn bad(s: &[u32], i: usize) -> u32 { at(&s, i) }",
    "fn bad(s: &[u32]) -> u32 { first(&s) }",
    "fn bad(s: &[u32]) -> u32 { at(&s, s.len()) }",
    "fn bad(s: &[u32]) -> (r: bool) gives(@(r <==> 0 < s.len())) { is_empty(&s) }",
]


def parity(tmp, stem="reference"):
    oracle = Path(tmp) / stem
    subprocess.run(["rustc", "--edition=2024", ROOT / f"std/slice/{stem}.rs",
                    "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    expected_rows = {
        "reference": 30, "mutable": 54, "views": 40, "search": 76,
        "updates": 42, "traversal": 49, "permutations": 159,
        "overlap": 91, "fixed": 21, "ordering": 102, "selection": 90, "generated": 21, "disjoint": 111,
    }
    if len(rows) != expected_rows[stem]:
        sys.exit(f"incomplete Rust matrix for {stem}")
    if stem in ("search", "permutations", "overlap", "fixed", "ordering", "selection", "generated", "disjoint"):
        program = (ROOT / f"std/slice/{stem}.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n"
        cases = [row.split(maxsplit=1) for row in rows]
        calls = [name + "(" for name, _ in cases]
        rows = [args for _, args in cases]
    elif stem in ("views", "updates"):
        program = (ROOT / f"std/slice/{stem}.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n"
        calls = ["view_case(" if stem == "views" else "update_case("] * len(rows)
    elif stem == "traversal":
        program = (ROOT / "std/slice/traversal.prvb.in").read_text()
        program += "\nfn main() -> u32 needs(Abort) {\n    if cursor_case() != 42 { return 1; }\n"
        calls = ["chunk_case("] * 24 + ["reverse_case("] * 21 + ["prefix_case("] * 4
    elif stem == "mutable":
        program = (ROOT / "std/slice/mutable.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n"
        calls = (
            ["endpoints("] + ["indexed("] * 5
            + ["exchange("] * 9 + ["watched("] * 6 + ["run_cut("] * 30 + ["owned("] * 3
        )
    else:
        program = (ROOT / "std/slice/parity.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n    let data = [13u32, 29u32, 41u32];\n"
        calls = ["partition(&data[..], "] * 30
    for index, (call, row) in enumerate(zip(calls, rows, strict=True), 101):
        args = ", ".join(row.split())
        program += f"    if !{call}{args}) {{ return {index}; }}\n"
    return program + "    42\n}\n"


with tempfile.TemporaryDirectory() as tmp:
    case = Path(tmp) / "client.prvb"
    for name, program in [
        ("Disjoint mutable access", IMPORT + "\n" + parity(tmp, "disjoint")),
        ("Mutable selection", IMPORT + "\n" + parity(tmp, "selection")),
        ("Generated and cloned values", IMPORT + "\n" + parity(tmp, "generated")),
        ("Ordering and search", IMPORT + "\n" + parity(tmp, "ordering")),
        ("Fixed widths", IMPORT + "\n" + parity(tmp, "fixed")),
        ("Swaps and rotations", IMPORT + "\n" + parity(tmp, "permutations")),
        ("Overlapping copies", IMPORT + "\n" + parity(tmp, "overlap")),
        ("Traversal and reversal", IMPORT + "\n" + parity(tmp, "traversal")),
        ("Bulk writes Rust parity", IMPORT + "\n" + parity(tmp, "updates")),
        ("Search Rust parity", IMPORT + "\n" + parity(tmp, "search")),
        ("View Rust parity", IMPORT + "\n" + parity(tmp, "views")),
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
    case.write_text(CHUNK_CLIENT + (ROOT / "std/slice/mutation_proofs.prvb.in").read_text())
    subprocess.run([DRIVER, "check", case], cwd=tmp, check=True)
    for bad in REJECT:
        case.write_text(IMPORT + "\n" + bad + "\n")
        run = subprocess.run([DRIVER, "check", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0312" not in run.stderr + run.stdout:
            sys.exit(f"expected proof rejection for {bad}\n{run.stdout}{run.stderr}")
print("Slice signatures, Rust parity, execution and proof rejections passed")
