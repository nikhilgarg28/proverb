"""Validate the full accepted domains of the two changed suite kernels and tiling."""
import argparse
import ctypes
import math
from pathlib import Path
import subprocess
import tempfile

from assembly import oracle
from compare import HERE, SUITE


def answers(case):
    if case == "fibonacci":
        a, b = 0, 1
        for _ in range(47):
            yield a
            a, b = b, a + b
    elif case == "tiling":
        for n in range(41):
            yield oracle(case, n)
    else:
        count = 0
        for n in range(32769):
            if n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1)):
                count += 1
            yield count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--target", choices=["native", "x86-64"], default="native")
    args = p.parse_args()
    for case in ("fibonacci", "tiling", "sieve"):
        src = HERE / "tiling.prvb" if case == "tiling" else SUITE / case / "idiomatic.prvb"
        with tempfile.TemporaryDirectory() as tmp:
            obj = Path(tmp) / "kernel.o"
            lib = obj.with_suffix(".so")
            subprocess.run([args.driver, "build", src, "--backend=llvm", "--profile=release",
                            "--target-cpu", args.target, "--emit=obj", "-o", obj], check=True)
            subprocess.run(["cc", "-shared", obj, "-o", lib], check=True)
            bench = ctypes.CDLL(str(lib)).bench
            bench.argtypes = [ctypes.c_uint32]
            bench.restype = ctypes.c_uint32
            expected = list(answers(case))
            for n, want in [*enumerate(expected), (len(expected), 2**32 - 1), (2**32 - 1, 2**32 - 1)]:
                got = bench(n)
                if got != want:
                    raise ValueError((case, n, got, want))
            print(f"Verified {case} from 0 to {len(expected) - 1} and two out-of-range inputs")


if __name__ == "__main__":
    main()
