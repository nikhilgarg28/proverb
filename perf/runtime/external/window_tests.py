"""Differential checks for window shapes outside the timed corpus."""
import argparse
import ctypes
import json
from pathlib import Path
import random
import tempfile

from run import adapter, cases, command, integers

MASK = 2**32 - 1


def source(weights, shift, n):
    terms = [f"data[i + {k}].wrapping_mul({weight})" if k else f"data[i].wrapping_mul({weight})"
             for k, weight in enumerate(weights) if weight]
    expr = terms[0] + "".join(f".wrapping_add({term})" for term in terms[1:])
    return f"""
fn distance(x: &[u8; {n}]) -> u32 {{
    let mut data = [0u32; {n}];
    let mut i = 0usize;
    while i < {n} {{
        data[i] = x[i] as u32;
        i = i + 1;
    }}
    let mut sum = 0u32;
    i = 0;
    while i < {n + 1 - len(weights)} {{
        let y = {expr};
        sum = sum.wrapping_add(y >> {shift});
        i = i + 1;
    }}
    sum
}}
"""


def build(root, compiler, driver, text, n, key):
    src, core, ir = root / "test.prvb", root / "core.json", root / "ir.json"
    src.write_text(text)
    core.write_text(command(driver, "elab", src, "--core"))
    ir.write_text(json.dumps(json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=integers)))
    obj = root / "test.o"
    command(compiler, ir, obj, "8", "1", "native", str(n))
    code = (root / "test.o.ll").read_text()
    # dlopen may reuse an old handle for the same path.
    so = root / f"{key}.so"
    command("cc", "-shared", obj, "-o", so)
    bench = ctypes.CDLL(str(so)).bench
    bench.argtypes = [ctypes.c_void_p]
    bench.restype = ctypes.c_uint32
    return bench, code


def peaks(root, compiler, driver, n):
    text = Path(__file__).with_name("ridge.prvb").read_text()
    text = text.replace("8193", str(n)).replace("8191", str(n - 2))
    bench, code = build(root, compiler, driver, text, n, f"peaks-{n}")
    if "alloca [" in code or "@llvm.ctpop.i64(i64 %" not in code:
        raise ValueError(f"missing peak fusion for {n}")
    for index, (xs, _) in enumerate(cases("ridge", n)):
        data = (ctypes.c_uint8 * n)(*xs)
        expected = sum(a < b >= c for a, b, c in zip(xs, xs[1:], xs[2:]))
        if bench(data) != expected or list(data) != xs:
            raise ValueError(f"wrong peak count or input mutation for {n}, input {index}")
    print(f"Checked peaks on {index+1} arrays of length {n}")


def validate(root, compiler, driver, weights, shift, narrow, n=8192):
    key = "-".join(map(str, [*weights, shift, n]))
    bench, code = build(root, compiler, driver, source(weights, shift, n), n, key)
    # LLVM may fold the entire reduction if every shifted term is zero.
    folded = (sum(weights) * 255 < (1 << shift) and "ret i32 0" in code)
    if "alloca [" in code or not (folded or "call i32 @llvm.vector.reduce.add.v64i32" in code):
        raise ValueError(f"missing fusion for {weights}")
    if ("phi <64 x i16>" in code) != narrow:
        raise ValueError(f"wrong lane width for {weights}")
    for index, (xs, _) in enumerate(cases("distance", n)):
        data = (ctypes.c_uint8 * n)(*xs)
        expected = sum((sum(x * w for x, w in zip(xs[i:i+len(weights)], weights)) & MASK) >> shift
                       for i in range(n + 1 - len(weights))) & MASK
        actual = bench(data)
        if actual != expected or list(data) != xs:
            raise ValueError(f"wrong result or input mutation for {weights}, input {index}, {actual=} {expected=}")
    print(f"Checked {weights} >> {shift} on {index+1} arrays of length {n}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--all-tails", action="store_true", help="test all 64 possible output remainders")
    args = p.parse_args()
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if {"avx512f", "avx512bw"} - flags:
        p.error("requires AVX-512F/BW")
    rng = random.Random(328)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        compiler = adapter(root / "llvm", debug=args.driver.parent.name == "debug")
        # Edge counts just above and below full and half blocks.
        for remainder in (1, 31, 32, 33, 63):
            peaks(root, compiler, args.driver, 1025 + remainder)
        for length in range(2, 8):
            weights = [rng.randint(1, 12) for _ in range(length)]
            if length > 2:
                weights[1] = 0
            validate(root, compiler, args.driver, weights, 6, True)
        # One extra real output can overflow the first 16-bit lane.
        validate(root, compiler, args.driver, [1, 2, 1], 2, False, 64*257 + 3)
        if args.all_tails:
            for remainder in range(64):
                length = 2 + remainder % 6
                weights = [rng.randint(1, 12) for _ in range(length)]
                validate(root, compiler, args.driver, weights, 6, True, 1024 + remainder + length - 1)
        # Force distinct rejection reasons for 16-bit arithmetic.
        for weights, shift in [([1, 8], 1), ([1, 257], 15), ([1, 2], 16), ([MASK, 5], 3)]:
            validate(root, compiler, args.driver, weights, shift, False)


if __name__ == "__main__":
    main()
