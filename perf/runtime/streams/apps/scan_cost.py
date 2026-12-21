"""Compare two checked-entry probes on the same erased scan inputs."""
import csv
import ctypes as ct
from pathlib import Path
import random
import subprocess
import sys
import time

from study import CAP, load


def run(before, after, inputs, dest):
    dest.mkdir(parents=True, exist_ok=True)
    rng = random.Random(328)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["kernel", "length", "version", "round", "calls", "elapsed_ns"])
    classes = {"ascii": bytes(range(128, 256)), "json": b"{}[],:", "csv": b',\n"',
               "base64": b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"}
    for name in (*classes, "lz", "probe", "digits"):
        peers = {}
        for key, exe in (("before", before), ("after", after)):
            obj = dest / f"{name}-{key}.o"
            subprocess.run([exe, inputs / f"{name}.Full.json", obj, "native"], check=True)
            subprocess.run(["cc", "-shared", obj, "-o", obj.with_suffix(".so")], check=True)
            peers[key] = load(obj.with_suffix(".so"))
        for n in (63, CAP):
            data = rng.randbytes(n) if name in classes else b"1"*(n-1) + b"\0"
            expected = sum(c in classes[name] for c in data) if name in classes else n-1
            x, y = ct.create_string_buffer(data, CAP), ct.create_string_buffer(b"1"*n, CAP)
            calls = 12 if n == CAP else 2000
            for i in range(21):
                for key in rng.sample(list(peers), 2):
                    fn = peers[key]
                    start = time.thread_time_ns()
                    for _ in range(calls):
                        assert fn(x, y, n, CAP, 0) == expected
                    writer.writerow([name, n, key, i, calls, time.thread_time_ns()-start])


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
