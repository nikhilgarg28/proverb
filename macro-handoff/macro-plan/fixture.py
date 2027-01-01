"""Emit unambiguous paired client fixtures. The two macro arms need the port.

A program exits with a small result. Each function contains the selected
number of placements. All functions are public extern, but main calls
only the first and last. Check the object export count before using codegen
times as a measure of the whole corpus.
"""

import argparse
from pathlib import Path

FIXED = """use std::macros::Expr;

macro fn larger(a: Expr<u32>, b: Expr<u32>) -> Expr<u32> {
    `{ let x = $a; let y = $b; if x > y { x } else { y } }`
}

"""
COMPUTED = """use std::macros::Expr;

macro fn choose(a: Expr<u32>, b: Expr<u32>, high: bool) -> Expr<u32> {
    if high {
        `{ let x = $a; let y = $b; if x > y { x } else { y } }`
    } else {
        `{ let x = $a; let y = $b; if x < y { x } else { y } }`
    }
}

"""


def expr(arm, a, b, high):
    if arm == "fixed":
        assert high
        return f"larger!({a}, {b}u32)"
    if arm == "computed":
        return f"choose!({a}, {b}u32, {str(high).lower()})"
    sign = ">" if high else "<"
    return f"{{ let x = {a}; let y = {b}u32; if x {sign} y {{ x }} else {{ y }} }}"


def make(arm, n, k):
    text = [{"fixed": FIXED, "computed": COMPUTED}.get(arm, "")]
    sample = 0
    for i in range(n):
        # Keep names stable across different input sizes. Explicitly anchor
        # every worker as an export in the object fixture.
        text.append(f"pub extern fn item_{i:05}(x: u32) -> u32 {{")
        a = "x"
        v = 9
        for j in range(k):
            high = arm in ("fixed", "expanded-fixed") or j % 2 == 0
            b = 91 if i == j == 0 else 10 + (i * 13 + j * 7) % 72
            e = expr(arm, a, b, high)
            a = f"v{j}"
            text.append(f"    let {a} = {e};")
            v = (max if high else min)(v, b)
        text.append(f"    {a}\n}}\n")
        if i in (0, n - 1):
            sample += v
    code = "\n".join(text) + "\n"
    return code, sample


def generate(out, n, k):
    if n < 2 or k < 1:
        raise ValueError("need at least two functions and one use per function")
    out.mkdir(parents=True, exist_ok=False)
    for mode in ("fixed", "computed"):
        results = []
        for arm in ("expanded-" + mode, mode):
            code, sample = make(arm, n, k)
            results.append(sample)
            (out / (arm + ".prvb")).write_text(code)
            main = f"fn main() -> u32 {{ item_00000(9u32).wrapping_add(item_{n - 1:05}(9u32)) }}\n"
            (out / (arm + "-run.prvb")).write_text(code + main)
        assert results[0] == results[1] and 0 < results[0] < 256
        print(mode, "expected exit", results[0], "functions", n, "uses", n * k)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--functions", type=int, default=100)
    p.add_argument("--uses", type=int, default=5)
    opt = p.parse_args()
    generate(opt.out, opt.functions, opt.uses)
