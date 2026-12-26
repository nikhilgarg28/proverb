"""compare.py <threads> <runs> <name>=<proverb>,<sysroot> .. -- <file or package> ..

The median wall time in ms of `proverb check` with an empty cache, the compilers taking turns.
"""
import os, shutil, statistics, subprocess, sys, tempfile, time

threads, runs = sys.argv[1], int(sys.argv[2])
split = sys.argv.index("--")
compilers = {n: v.split(",") for n, v in (a.split("=") for a in sys.argv[3:split])}

def once(exe, sysroot, path):
    cache = tempfile.mkdtemp()
    env = dict(os.environ, PROVERB_SYSROOT=sysroot, PROVERB_CACHE_DIR=cache)
    start = time.perf_counter()
    code = subprocess.run([exe, "check", "--threads", threads, path], env=env, capture_output=True).returncode
    took = (time.perf_counter() - start) * 1000
    shutil.rmtree(cache, ignore_errors=True)
    return took, code

print(f"{'':20}" + "".join(f"{n:>12}" for n in compilers))
for path in sys.argv[split + 1:]:
    times, codes = {n: [] for n in compilers}, {}
    for i in range(runs):
        for n in list(compilers)[:: 1 if i % 2 else -1]:
            took, codes[n] = once(*compilers[n], path)
            times[n].append(took)
    name = os.path.basename(path.rstrip("/")).removesuffix(".prvb")
    row = "".join(f"{statistics.median(times[n]):12.0f}" + (f" exit {codes[n]}" if codes[n] else "") for n in compilers)
    print(f"{name:20}{row}", flush=True)
