"""Nonrecursive workloads and independent answers for the matched suite."""
from bisect import bisect_left, bisect_right
from itertools import pairwise
from textwrap import indent

# Each batch uses n through n-3. Keep all four in a single input distribution.
QUERIES = [7292011, (1 << 24) + 6, (2 << 24) + 7]
SCREEN = dict(smooth=[87654321], edges=[87654321], peaks=[87654321],
              diffusion=[87654321], buckets=[87654321], lookup=QUERIES)
HOLDOUT = dict(wide=[734561], crossings=[734561], ceiling=QUERIES, partition=QUERIES,
               segments=[(v << 24) + 19 for v in (8, 127, 239)], deviations=[734561])
CASES = {**SCREEN, **HOLDOUT}
MASK = 2**32 - 1


def words(seed, count, multiplier=1664525, increment=1013904223):
    for _ in range(count):
        seed = (seed * multiplier + increment) & MASK
        yield seed


def ramps(seed, count):
    for i in range(count):
        x = i * seed & MASK
        yield (x ^ (x >> 13)) >> 24


def answer(name, n):
    if name in ("lookup", "ceiling"):
        size = 4096 if name == "lookup" else 2048
        query = bisect_left if name == "lookup" else bisect_right
        table = [i * (2 + n % 3) for i in range(size)]
        if n >> 24 == 2:
            return query(table, n % (size * 2)) * size * 2
        if n >> 24 == 1:
            return sum(query(table, i * 2) for i in range(size * 2))
        return sum(query(table, x * (size * 4) // 2**32) for x in words(n, size * 2))
    if name == "partition":
        data = [x >> 19 for x in words(n, 8192, 22695477, 1)]
        if n >> 24 == 1:
            data = list(range(8192))
        if n >> 24 == 2:
            # The generator advances its low two bits by one at every step.
            data = [4096 if (n + i + 1) % 4 else x for i, x in enumerate(data)]
        slot = 0
        for i, x in enumerate(data):
            if x < 4096:
                data[i], data[slot] = data[slot], x
                slot += 1
        return (slot + sum(i * x for i, x in enumerate(data))) & MASK
    if name == "segments":
        flags = "".join("1" if x >> 24 > n >> 24 else "0"
                        for x in words(n, 32768, 22695477, 1))
        return max(map(len, flags.split("0")))
    if name == "deviations":
        data = [x >> 17 for x in words(n, 3072, 214013, 2531011)]
        mean = sum(data) // len(data)
        return sum(abs(x - mean) for x in data)
    if name == "edges":
        return sum(abs(x - y) for x, y in pairwise(ramps(n, 8192)))
    if name == "wide":
        data = list(ramps(n, 6144))
        weights = (1, 2, 3, 4, 3, 2, 1)
        return sum(sum(v * k for v, k in zip(data[i:i+7], weights)) // 16
                   for i in range(len(data) - 6))
    if name == "diffusion":
        row = list(ramps(n, 4096))
        row[0] = row[-1] = 0
        for _ in range(16):
            row = [0, *((a + 2*b + c) // 4 for a, b, c in zip(row, row[1:], row[2:])), 0]
        return sum(row)
    if name == "buckets":
        return sum(3 ** (x >> 30) for x in words(n, 12288))
    data = [x >> 24 for x in words(n, 16384 if name == "peaks" else 4096)]
    if name == "peaks":
        return sum(a < b >= c for a, b, c in zip(data, data[1:], data[2:]))
    if name == "smooth":
        return sum((a + 2*b + c) // 4 for a, b, c in zip(data, data[1:], data[2:]))
    if name == "crossings":
        return sum((x ^ y) >> 7 for x, y in pairwise(data))
    raise ValueError(name)


def fixed_steps(src, variant):
    """Source control using the same query stream as the interval version."""
    upper = src.stem == "ceiling"
    size = {"lookup": 4096, "ceiling": 2048}[src.stem]
    test = "key >= table[mid]" if upper else "table[mid] < key"
    text = src.read_text()
    start = text.index("        let mut left =")
    end = text.index("        total =", start)
    # The table size is a power of two. All probes stay in the array.
    body = f"""        let mut left = 0usize;
        let mut half = {size//2}usize;
        while half > 0 {{
            let mid = left.wrapping_add(half);
            if mid < {size} {{
                if {test} {{ left = mid; }}
            }}
            half >>= 1;
        }}
        if left < {size} {{
            if {test.replace('[mid]', '[left]')} {{ left = left + 1; }}
        }}
"""
    if variant == "step":
        body = body.replace(f"if {test} {{ left = mid; }}",
                            f"let step = if {test} {{ half }} else {{ 0usize }};\n"
                            "                left = left.wrapping_add(step);")
    if variant == "reuse":
        text = text[:start] + body + text[end:]
        text = text.replace("    i = 0;\n    while", """    let mut previous = 4294967295u32;
    let mut saved = 0usize;
    i = 0;
    while""")
        return text.replace(body, """        let mut left = saved;
        if key != previous {
""" + indent(body.replace("let mut left =", "left ="), "    ") + """            saved = left;
            previous = key;
        }
""")
    return text[:start] + body + text[end:]
