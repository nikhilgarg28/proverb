#!/usr/bin/env python3
"""Compile checked source kernels, verify them and collect shuffled runtime samples."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import ctypes
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BUILD = HERE / "build"
BASE = {"fibonacci": 35, "ackermann": 9, "collatz": 100000}


def command(args, **kw):
    out = subprocess.run([str(a) for a in args], capture_output=True, text=True, **kw)
    if out.returncode:
        raise RuntimeError(f"{args}\nexit={out.returncode}\n{out.stdout}\n{out.stderr}")
    return out


def reference(algorithm, n):
    if algorithm == "fibonacci":
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a + b
        return a
    if algorithm == "ackermann":
        return (1 << (n + 3)) - 3
    if algorithm == "overhead":
        return n
    return COLLATZ[n]


# Unbounded Python integers validate both the answer and the u32 domain.
COLLATZ = [0]
MAX_TRAJECTORY = 0

def prepare_reference():
    global MAX_TRAJECTORY
    for n in range(1, BASE["collatz"] + 1):
        x, steps = n, 0
        while x != 1:
            MAX_TRAJECTORY = max(MAX_TRAJECTORY, x)
            x = x // 2 if x % 2 == 0 else 3 * x + 1
            steps += 1
        COLLATZ.append(COLLATZ[-1] + steps)
    assert MAX_TRAJECTORY <= 0xffffffff and COLLATZ[-1] <= 0xffffffff
    # Independent small recursive Ackermann oracle for the closed form.
    def ack(m, n):
        if m == 0:
            return n + 1
        if n == 0:
            return ack(m - 1, 1)
        return ack(m - 1, ack(m, n - 1))
    for n in range(4):
        assert ack(3, n) == reference("ackermann", n)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--proverb", type=Path, required=True)
    parser.add_argument("--compiler-revision", default="unspecified")
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--seconds", type=float, default=0.15)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--build-only", action="store_true")
    args = parser.parse_args()
    if args.rounds < 3 or args.seconds <= 0:
        parser.error("need at least three rounds and a positive sample duration")
    proverb = args.proverb.resolve()
    BUILD.mkdir(exist_ok=True)
    allowed = sorted(os.sched_getaffinity(0))
    cpu = args.cpu if args.cpu is not None else allowed[0]
    if cpu not in allowed:
        parser.error("CPU is outside this process's allowed affinity")
    cc = os.environ.get("CC", "cc")
    rustc = os.environ.get("RUSTC", "rustc")
    llvm=ctypes.CDLL(os.environ.get("PROVERB_LLVM_LIBRARY","libLLVM-19.so"))
    llvm.LLVMGetVersion.argtypes=[ctypes.POINTER(ctypes.c_uint)]*3
    llvm.LLVMGetVersion.restype=None
    version=[ctypes.c_uint() for _ in range(3)]
    llvm.LLVMGetVersion(*(ctypes.byref(n) for n in version))
    metadata = {
        "schema": 1, "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "revision": command(["git", "rev-parse", "HEAD"], cwd=ROOT).stdout.strip(),
        "dirty": bool(command(["git", "status", "--porcelain"], cwd=ROOT).stdout),
        "cpu": cpu, "allowed_cpus": allowed, "platform": platform.platform(),
        "cpuinfo": next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "unknown"),
        "cc": command([cc, "--version"]).stdout.splitlines()[0],
        "rustc": command([rustc, "--version", "--verbose"]).stdout,
        "proverb_revision": args.compiler_revision, "proverb_llvm": ".".join(str(n.value) for n in version),
        "proverb": str(proverb), "proverb_sha256": hashlib.sha256(proverb.read_bytes()).hexdigest(),
        "rounds": args.rounds, "target_sample_seconds": args.seconds, "shuffle_seed": 20261203,
        "commands": [], "correctness": [], "results": [],
        "sources": {str(p.relative_to(HERE)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.rglob("*")) if p.suffix in {".c", ".rs", ".prvb", ".py"} and BUILD not in p.parents},
    }
    def build(cmd, name):
        start = time.monotonic()
        out = command(cmd, cwd=ROOT, timeout=120)
        metadata["commands"].append({"name": name, "args": list(map(str,cmd)), "seconds": time.monotonic()-start})
        (BUILD / (name+".log")).write_text(out.stdout+out.stderr)
    harness = BUILD / "harness.o"
    build([cc,"-std=c11","-O3","-march=x86-64","-Wall","-Wextra","-Werror","-c",HERE/"harness.c","-o",harness],"harness")
    configs = ["c", "rust", "rust-checked", "proverb-dev", "proverb-release"]
    jobs = []
    for algorithm in BASE:
        for variant in ["idiomatic", "optimized"]:
            for config in configs:
                name = f"{algorithm}-{variant}-{config}"
                obj, exe = BUILD/(name+".o"), BUILD/name
                source = HERE/algorithm/variant
                if config == "c":
                    build([cc,"-std=c11","-O3","-march=x86-64","-fPIC","-Wall","-Wextra","-Werror","-c",source.with_suffix(".c"),"-o",obj],name)
                elif config.startswith("rust"):
                    obj=BUILD/(name+".a")
                    build([rustc,"--edition=2024","--crate-type=staticlib","-Copt-level=3","-Ctarget-cpu=x86-64","-Cpanic=abort","-Ccodegen-units=1","-Crelocation-model=pic",f"-Coverflow-checks={'on' if config=='rust-checked' else 'off'}",source.with_suffix(".rs"),"-o",obj],name)
                else:
                    release = config == "proverb-release"
                    build([proverb,"build",source.with_suffix(".prvb"),"--profile", "release" if release else "dev","--backend","llvm" if release else "cranelift","--emit=obj","--timings-json",BUILD/(name+".timings.json"),"-o",obj],name)
                build([cc,"-O3",harness,obj,"-ldl","-lpthread","-lm","-o",exe],name+"-link")
                jobs.append({"name": name, "algorithm": algorithm, "variant": variant, "config": config, "exe": str(exe)})
    overhead = BUILD/"overhead.c"
    overhead.write_text("#include <stdint.h>\nuint32_t bench(uint32_t x) { return x; }\n")
    build([cc,"-O3","-march=x86-64","-c",overhead,"-o",BUILD/"overhead.o"],"overhead")
    build([cc,harness,BUILD/"overhead.o","-o",BUILD/"overhead"],"overhead-link")
    jobs.append({"name":"overhead","algorithm":"overhead","variant":"identity","config":"c","exe":str(BUILD/"overhead")})
    (BUILD/"manifest.json").write_text(json.dumps(metadata,indent=2)+"\n")
    if args.build_only:
        print("Built",len(jobs),"configurations",flush=True)
        return
    prepare_reference()
    metadata["max_collatz_trajectory"] = MAX_TRAJECTORY
    rng = random.Random(20261203)
    for job in jobs:
        alg=job["algorithm"]
        checks = {"fibonacci": list(range(16))+[20,25,30], "ackermann":list(range(7)), "collatz":[0,1,2,3,10,100,1000,10000], "overhead":[0,1,1234]}[alg]
        if job["variant"] == "optimized" and alg=="fibonacci": checks += list(range(31,47))
        if job["variant"] == "optimized" and alg=="ackermann": checks += list(range(7,13))
        for n in checks:
            got=int(command(["taskset","-c",cpu,job["exe"],"--one",n],timeout=30).stdout)
            assert got==reference(alg,n),(job["name"],n,got,reference(alg,n))
        metadata["correctness"].append({"name":job["name"],"inputs":checks,"passed":True})
        job["input"] = BASE.get(alg,9)
        job["expected"] = [reference(alg,job["input"]-i) for i in range(4)]
        def run(calls):
            return json.loads(command(["taskset","-c",cpu,job["exe"],calls,job["input"],*job["expected"]],timeout=120).stdout)
        calls=4
        while True:
            trial=run(calls)
            if trial["seconds"] >= args.seconds:break
            calls=max(calls+4,math.ceil(calls*min(16,args.seconds/max(trial["seconds"],1e-9))/4)*4)
        job["calls"]=calls
        job["samples"]=[]
        print("calibrated",job["name"],calls,flush=True)
    for round_id in range(args.rounds):
        shuffled=jobs.copy();rng.shuffle(shuffled)
        for job in shuffled:
            out=command(["taskset","-c",cpu,job["exe"],job["calls"],job["input"],*job["expected"]],timeout=120)
            sample=json.loads(out.stdout);sample["round"]=round_id+1
            job["samples"].append(sample)
        print("round",round_id+1,"complete",flush=True)
    for job in jobs:
        ns=[s["seconds"]*1e9/s["calls"] for s in job["samples"]]
        q=statistics.quantiles(ns,n=4,method="inclusive")
        job["median_ns"]=statistics.median(ns);job["q1_ns"]=q[0];job["q3_ns"]=q[2]
        del job["exe"]
    metadata["results"]=jobs
    (HERE/"results.json").write_text(json.dumps(metadata,indent=2)+"\n")
    for job in jobs:print(job["name"],round(job["median_ns"],2),"ns/call")


if __name__ == "__main__":main()
