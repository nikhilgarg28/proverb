"""gen.py <directory>: write the benchmark programs.

Each has 1,200 functions with 10 uses of one operator, so 12,000 in all. In a `chain` program each
use takes the last one's result, in the others all take the parameters. `none` has no operator.
`*_call` uses an ordinary function that states the same facts in `gives`.
"""
import os, sys

BOTH = "a: u32, b: u32"
SMALL = "a: u32, b: u32, ha: @(a < 1000), hb: @(b < 1000)"
SIGNED = "a: i32, b: i32, ha: @(0 <= a && a < 1000), hb: @(0 <= b && b < 1000)"
CALLS = """use std::logical::pow2;
fn add(a: u32, b: u32) -> (r: u32) needs(@(a + b < pow2(32))) gives(@(r === a + b)) { a + b }
fn and(a: u32, b: u32) -> (r: u32) gives(@(r === a & b), @(r <= a && r <= b)) { a & b }
fn xor(a: u32, b: u32) -> (r: u32) gives(@(r === a ^ b)) { a ^ b }
"""

def program(name, use, params=BOTH, chain=False, before="", functions=1200, uses=10, last="a", result="u32"):
    lines = [before]
    for f in range(functions):
        lines.append(f"fn f{f}({params}) -> {result} {{")
        left = "a"
        for i in range(uses):
            lines.append(f"    let x{i} = {use(left, 'b', i)};")
            left = f"x{i}" if chain else "a"
        lines += [f"    {last}", "}"]
    lines.append("fn main() {}")
    with open(os.path.join(sys.argv[1], name + ".prvb"), "w") as out:
        out.write("\n".join(lines) + "\n")

os.makedirs(sys.argv[1], exist_ok=True)
program("none", lambda a, b, i: a)
for chain, tail in ((False, ""), (True, "_chain")):
    program("add" + tail, lambda a, b, i: f"{a} + {b}", SMALL, chain)
    program("and" + tail, lambda a, b, i: f"{a} & {b}", BOTH, chain)
    program("xor" + tail, lambda a, b, i: f"{a} ^ {b}", BOTH, chain)
    program("wrapping_add" + tail, lambda a, b, i: f"{a}.wrapping_add({b})", BOTH, chain)
    program("add_call" + tail, lambda a, b, i: f"add({a}, {b})", SMALL, chain, CALLS)
    program("and_call" + tail, lambda a, b, i: f"and({a}, {b})", BOTH, chain, CALLS)
program("xor_call", lambda a, b, i: f"xor({a}, {b})", BOTH, False, CALLS)
program("sub", lambda a, b, i: f"{a} - {b}", BOTH + ", h: @(b <= a)")
program("mul", lambda a, b, i: f"{a} * 3", SMALL)
program("rem", lambda a, b, i: f"{a} % {b}", BOTH + ", h: @(b != 0)")
program("div", lambda a, b, i: f"{a} / {b}", BOTH + ", h: @(b != 0)")
program("rem_numeral", lambda a, b, i: f"{a} % 16")
program("div_numeral", lambda a, b, i: f"{a} / 16")
program("less", lambda a, b, i: f"{a} < {b}")
program("shl_numeral", lambda a, b, i: f"{a} << 4", SMALL)
program("shr_numeral", lambda a, b, i: f"{a} >> 4")
program("shr", lambda a, b, i: f"{a} >> {b}")
program("add_signed", lambda a, b, i: f"{a} + {b}", SIGNED, last="0")
program("widen", lambda a, b, i: f"{a} as u64")

# Many facts about one variable, and then a proof about it.
INDEX = "{ let xs = [0u32; 1000]; let c = a + 1; xs[(c - 1) as usize] }"
for n in (30, 31, 32, 40, 80):
    for name, use in (("sums", lambda a, b, i: f"{a} + {i}"), ("masks", lambda a, b, i: f"{a} & {i + 1}"),
                      ("quotients", lambda a, b, i: f"{a} / {i + 3}")):
        program(f"{name}_{n}", use, SMALL, functions=1, uses=n, last=INDEX)
program("sums_80_call", lambda a, b, i: f"add({a}, {i})", SMALL, before=CALLS, functions=1, uses=80, last=INDEX)
