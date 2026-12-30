"""The layout rule of RFC 0212 beside rustc's, on random types.

It writes Rust programs that print the size and the alignment of random
types, compiles them with `rustc` and counts the types where the rule gives
others. The modes:

    declared   step 1: fields where they are declared. Structs are `repr(C)`,
               a variant has at most one field, and there are no tuples, so
               that rustc has nothing to reorder
    rustc      step 2, with a tuple's last part last, as rustc has it
    tuples     step 2 as the RFC has it: a tuple is ordered as a struct

    python3 layout.py <mode> [types per batch] [batches] [first seed]
"""

from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Spare:
    """Where a value has spare values: the number's offset and size, and how many."""

    at: int
    size: int
    count: int


@dataclass(frozen=True)
class Layout:
    size: int
    align: int
    spare: Spare | None = None
    never: bool = False


def up(n, a):
    return (n + a - 1) // a * a


def count(f):
    return f.spare.count if f.spare else 0


def zeros(n):
    """How often 2 divides `n`."""
    return (n & -n).bit_length() - 1


def sort(fields, tag, last):
    """The order of the fields in memory (`layout.order`)."""
    top, best = max(f.align for f in fields), max(map(count, fields))

    def group(f):
        g = zeros(max(f.align, f.size))
        if best and not last:
            return min(zeros(top), g)
        return zeros(f.align) if best and count(f) == best else g

    def key(i):
        f = fields[i]
        s = f.spare
        if tag:
            return group(f), count(f)
        if last:
            return -group(f), count(f), -(f.size - s.at - s.size) if s else -(2**64)
        return -group(f), -count(f), s.at if s else 0

    return sorted(range(len(fields)), key=key)


def place_in(order, fields, start, last=False):
    at, align, spare, first = start, 1, None, None
    for i in order:
        f = fields[i]
        at = up(at, f.align)
        if f.size or f.align > 1:
            first = first or f.align
        if count(f) and (not spare or count(f) > spare.count or last and count(f) == spare.count):
            spare = Spare(at + f.spare.at, f.spare.size, f.spare.count)
        at += f.size
        align = max(align, f.align)
    return at, align, spare, first


def place(fields, start=0, order=True, least=1):
    """Fields after a tag of `start` bytes: where they end, their alignment,
    their spare values and the alignment of the first field in memory."""
    if len(fields) < 2:
        return place_in(range(len(fields)), fields, start)
    if order == "tail":
        return place_in(sort(fields[:-1], start, False) + [len(fields) - 1], fields, start)
    by = (lambda last: sort(fields, start, last)) if order else (lambda last: range(len(fields)))
    first = place_in(by(False), fields, start)
    end, align, spare, _ = first
    if spare:
        head, tail = spare.at, up(end, max(align, start, least)) - spare.at - spare.size
        if head and tail > 0:
            other = place_in(by(True), fields, start, True)
            if other[2].at > head and other[2].at > tail:
                return other
    return first


def struct(fields, order=True, least=1):
    """A struct, at least aligned to `least` (`#[repr(align(..))]`)."""
    end, align, spare, _ = place(fields, 0, order, least)
    align = max(align, least)
    return Layout(up(end, align), align, spare, any(f.never for f in fields))


def enum(variants, order=True):
    absent = lambda v: any(f.never for f in v) and all(f.size == 0 and f.align == 1 for f in v)
    present = [i for i, v in enumerate(variants) if not absent(v)]
    if not present:
        return Layout(0, 1, None, True)
    if len(present) == 1:
        return struct(variants[present[0]], order)
    made = [i for i, v in enumerate(variants) if not any(f.never for f in v)]
    never = not made
    # with a tag, which is widened up to the first field where that costs nothing
    span = made[-1] - made[0] + 1 if made else 1
    width = 1 if not made or made[-1] < 256 else 2 if made[-1] < 65536 else 4
    ends = [place(v, width, order) for v in variants]
    align = max([width] + [e[1] for e in ends])
    size = up(max(e[0] for e in ends), align)
    firsts = [e[3] for e in ends if e[3]]
    wide = min(firsts) if firsts else width
    wide = max(width, wide) if wide <= 16 else width
    tagged = Layout(size, align, Spare(0, wide, 256**wide - span), never)
    # in the spare values of the largest variant
    whole = [struct(v, order) for v in variants]
    big = max(range(len(whole)), key=lambda i: (whole[i].size, i))
    spare = whole[big].spare
    others = [i for i in present if i != big]
    need = others[-1] - others[0] + 1
    if not spare or spare.count < need:
        return tagged
    align = max(w.align for w in whole)
    size = up(whole[big].size, align)
    after = spare.at + spare.size
    for i, w in enumerate(whole):
        if i != big and w.size > spare.at and up(after, w.align) + w.size > size:
            return tagged
    left = Spare(spare.at, spare.size, spare.count - need)
    filled = Layout(size, align, left if left.count else None, never)
    if filled.size != tagged.size:
        return min(filled, tagged, key=lambda l: l.size)
    return filled if left.count > tagged.spare.count else tagged


INTS = {f"{s}{w}": Layout(w // 8, w // 8) for s in "ui" for w in (8, 16, 32, 64, 128)}
SCALARS = INTS | {
    "f32": Layout(4, 4),
    "f64": Layout(8, 8),
    "bool": Layout(1, 1, Spare(0, 1, 254)),
    "char": Layout(4, 4, Spare(0, 4, 2**32 - 0x110000)),
    "&'static u8": Layout(8, 8, Spare(0, 8, 1)),
    "fn()": Layout(8, 8, Spare(0, 8, 1)),
    "&'static [u8]": Layout(16, 8, Spare(0, 8, 1)),
    "()": Layout(0, 1),
    "Infallible": Layout(0, 1, None, True),
} | {f"NonZero<{n}>": Layout(l.size, l.align, Spare(0, l.size, 1)) for n, l in INTS.items()}


class Types:
    def __init__(self, seed, mode):
        self.order = mode != "declared"
        # rustc keeps a tuple's last part last, since it may be unsized
        self.tuples = "tail" if mode == "rustc" else True
        self.r, self.decls, self.n = random.Random(seed), [], 0

    def make(self, depth):
        r = self.r
        kind = r.choice(["scalar"] * 3 + ["struct", "enum", "enum", "array"] + ["tuple"] * self.order) if depth else "scalar"
        if kind == "scalar":
            name = r.choice(list(SCALARS))
            return name, SCALARS[name]
        if kind == "array":
            (name, l), n = self.make(depth - 1), r.choice([1, 2, 3, 7])
            return f"[{name}; {n}]", Layout(l.size * n, l.align, l.spare, l.never)
        if kind == "tuple":
            fs = [self.make(depth - 1) for _ in range(r.randint(2, 4))]
            return "(" + ", ".join(f[0] for f in fs) + ")", struct([f[1] for f in fs], self.tuples)
        self.n += 1
        name, c = f"T{self.n}", "" if self.order else "#[repr(C)] "
        if kind == "struct":
            fs = [self.make(depth - 1) for _ in range(r.randint(1, 4))]
            least = r.choice([1] * 5 + [2, 8, 16, 32, 64])
            if least > 1:
                c += f"#[repr(align({least}))] "
            self.decls.append(f"{c}struct {name}({', '.join(f[0] for f in fs)});")
            return name, struct([f[1] for f in fs], self.order, least)
        vs = [[self.make(depth - 1) for _ in range(r.choice([0, 0, 1, 1] + [2, 3] * self.order))] for _ in range(r.randint(1, 5))]
        if r.random() < 0.02:
            vs += [[]] * 300
        body = ", ".join(f"V{i}" + (f"({', '.join(f[0] for f in v)})" if v else "") for i, v in enumerate(vs))
        self.decls.append(f"enum {name} {{ {body} }}")
        return name, enum([[f[1] for f in v] for v in vs], self.order)


def batch(mode, seed, n):
    t = Types(seed, mode)
    tops = [t.make(3) for _ in range(n)]
    src = "#![allow(dead_code)]\nuse std::convert::Infallible;\nuse std::num::NonZero;\n" + "\n".join(t.decls)
    src += "\nfn main() {\n" + "\n".join(
        f'println!("{{}} {{}}", size_of::<{name}>(), align_of::<{name}>());' for name, _ in tops) + "\n}\n"
    with tempfile.TemporaryDirectory() as d:
        Path(d, "t.rs").write_text(src)
        subprocess.run(["rustc", "-Awarnings", "-o", f"{d}/t", f"{d}/t.rs"], check=True)
        out = subprocess.run([f"{d}/t"], capture_output=True, text=True, check=True).stdout.split("\n")
    diffs, seen = [], {d.split()[1].split("(")[0]: d for d in t.decls}
    for (name, l), line in zip(tops, out):
        size, align = map(int, line.split())
        if (l.size, l.align) != (size, align):
            diffs.append((name, seen.get(name, ""), (l.size, l.align), (size, align)))
    return diffs


def main():
    mode = sys.argv[1]
    given = list(map(int, sys.argv[2:]))
    n, batches, seed = given + [500, 16, 1][len(given):]
    with ThreadPoolExecutor(4) as pool:
        diffs = [d for ds in pool.map(lambda i: batch(mode, seed + i, n), range(batches)) for d in ds]
    sides = Counter("larger here" if d[2] > d[3] else "smaller here" for d in diffs)
    print(f"{mode}: {n * batches} types, {len(diffs)} differ from rustc: {dict(sides)}")
    for d in sorted(diffs, key=lambda d: len(d[1]))[:12]:
        print(f"  {d[1] or d[0]}\n    here {d[2]}, rustc {d[3]}")


if __name__ == "__main__":
    main()
