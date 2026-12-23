"""Exhaust the bounded recursive examples and check each fused trajectory separately."""
import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile

from broad import LIMIT, MAX, SUITE, answer, length, prefixes


def verify(args, src, indices, reference, symbol="bench"):
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "kernel.o"
        lib = obj.with_suffix(".so")
        subprocess.run([args.driver, "build", src, "--backend=llvm", "--profile=release",
                        "--target-cpu", args.target, "--emit=obj", "-o", obj], check=True)
        subprocess.run(["cc", "-shared", obj, "-o", lib], check=True)
        f = getattr(ctypes.CDLL(str(lib)), symbol)
        f.argtypes = [ctypes.c_uint32]
        f.restype = ctypes.c_uint32
        for n in indices:
            expected = reference(n)
            actual = f(n)
            if actual != expected:
                raise ValueError((src, n, expected, actual))
        print(f"{src.name} {symbol} passed {len(indices)} checks")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--target", choices=["native", "x86-64"], default="native")
    args = p.parse_args()
    verify(args, SUITE / "ackermann/idiomatic.prvb", [*range(14), MAX],
           lambda n: (8 << n) - 3 if n <= 12 else MAX)
    for case in ["charges", "paths", "layers", "coupons"]:
        verify(args, SUITE / "broad" / (case + ".prvb"), [*range(LIMIT[case] + 2), MAX],
               lambda n: answer(case, n))
    for case in ("runs", "halves"):
        src = SUITE / "broad" / (case + ".prvb")
        with tempfile.TemporaryDirectory() as tmp:
            exposed = Path(tmp) / src.name
            exposed.write_text(src.read_text().replace("fn length(", "pub extern fn length("))
            verify(args, exposed, [*range(100001), 1431655763, 1431655764, 1431655765,
                                   1431655766, MAX - 1, MAX], length, "length")
        verify(args, src, [0, 1, 2, 3, 17, 511, 1024, 50000, 99999, 100000, 100001, MAX],
               lambda n: prefixes()[n] if n <= 100000 else MAX)


if __name__ == "__main__":
    main()
