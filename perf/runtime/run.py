#!/usr/bin/env python3
"""Compile checked source kernels, verify them and collect shuffled runtime samples."""
import argparse
from collections import Counter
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
import uuid
import history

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
    if algorithm == "collatz":
        return COLLATZ[n]
    if algorithm == "sieve":
        if n > 32768:
            return 0xffffffff
        return sum(all(i % d for d in range(2, math.isqrt(i) + 1)) for i in range(2, n + 1))
    if algorithm == "fnv1a":
        if n > 65536:
            return 0xffffffff
        h = 2166136261
        for i in range(n):
            h = ((h ^ (i % 256)) * 16777619) % 2**32
        return h

    # Arbitrary precision arithmetic, independent of the native loop order.
    def stream():
        x = n
        while True:
            x = (1664525 * x + 1013904223) % 2**32
            yield x

    def checksum(values):
        h = 0
        for x in values:
            h = (31 * h + x) % 2**32
        return h

    rng = stream()
    if algorithm == "histogram":
        bins = Counter(b for _ in range(4096) for b in next(rng).to_bytes(4, "little"))
        return checksum(bins[i] for i in range(256))
    if algorithm == "binarysearch":
        # Rank of key in [0, 3, ..., 3069].
        return sum(min(1024, ((next(rng) >> 20) + 2) // 3) for _ in range(512))
    if algorithm == "quicksort":
        return checksum(sorted(next(rng) >> 16 for _ in range(512)))
    if algorithm in ("dot", "matmul"):
        a, b = zip(*[(next(rng) >> 16, next(rng) >> 16) for _ in range(1024)])
        if algorithm == "dot":
            return sum(x * y for x, y in zip(a, b)) % 2**32
        return checksum(sum(x * y for x, y in zip(a[i:i+32], b[j::32]))
                        for i in range(0, 1024, 32) for j in range(32))
    raise ValueError(f"unknown workload {algorithm}")


# Unbounded Python integers validate both the answer and the u32 domain.
COLLATZ = [0]
MAX_TRAJECTORY = 0

def prepare_reference():
    global MAX_TRAJECTORY
    COLLATZ[:] = [0]
    MAX_TRAJECTORY = 0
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


def variants(suite, algorithm):
    return ["idiomatic", "optimized", *suite.get("extra_variants", {}).get(algorithm, [])]


def comparison(algorithm, variant):
    if algorithm == "collatz" and variant == "legacy":
        return "historical-different-algorithms"
    if algorithm == "fibonacci" and variant == "optimized":
        return "best-tested-implementation"
    if algorithm == "fibonacci" and variant == "proved":
        return "matched-variant"
    if algorithm in BASE:
        return "same-algorithm-different-overflow-policy"
    return "matched-variant"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--proverb", type=Path, required=True)
    parser.add_argument("--compiler-revision", default="unspecified")
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--seconds", type=float, default=0.15)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--target-cpu", choices=("x86-64", "native"), default="x86-64",
                        help="compile C, Rust and Proverb release for the same CPU target")
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--validate-only", action="store_true", help="build and check all inputs without timing")
    parser.add_argument("--record", action="store_true", help="append a successful run to the history log")
    parser.add_argument("--log", type=Path, default=HERE / "log.jsonl")
    parser.add_argument("--output", type=Path, help="raw JSON destination; defaults to build/runs/<run-id>.json")
    parser.add_argument("--runner-id", default=os.environ.get("PROVERB_BENCH_RUNNER_ID"))
    parser.add_argument("--note", default="")
    parser.add_argument("--counters", choices=["none", "perf", "cachegrind", "all"], default="none")
    parser.add_argument("--counter-calls", type=int, default=4,
                        help="fixed calls per separate whole-process profile, excluding four validation calls")
    parser.add_argument("--only", action="append", help="select a workload ID; repeatable")
    args = parser.parse_args()
    if args.record and (not args.runner_id or args.compiler_revision == "unspecified"):
        parser.error("--record requires --runner-id (or PROVERB_BENCH_RUNNER_ID) and --compiler-revision")
    if args.record and (args.build_only or args.validate_only):
        parser.error("--record requires a complete timing run")
    if args.counter_calls < 4 or args.counter_calls % 4:
        parser.error("--counter-calls must be a positive multiple of four")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("this suite currently builds x86-64 Linux programs")
    suite = json.loads((HERE / "suite.json").read_text())
    programs = {p["id"]: p for p in suite["programs"]}
    if args.only:
        if set(args.only) - programs.keys():
            parser.error("unknown workload in --only")
        programs = {key: value for key, value in programs.items() if key in args.only}
    run_id = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime()) + "-" + uuid.uuid4().hex[:12]
    output = args.output or BUILD / "runs" / (run_id + ".json")
    if output.exists():
        parser.error("output exists; choose a new path to preserve earlier measurements")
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
    llvm=ctypes.CDLL(os.environ.get("PROVERB_LLVM_LIBRARY","libLLVM-23.so"))
    llvm.LLVMGetVersion.argtypes=[ctypes.POINTER(ctypes.c_uint)]*3
    llvm.LLVMGetVersion.restype=None
    version=[ctypes.c_uint() for _ in range(3)]
    llvm.LLVMGetVersion(*(ctypes.byref(n) for n in version))
    metadata = {
        "schema": 2, "run_id": run_id, "note": args.note, "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "revision": command(["git", "rev-parse", "HEAD"], cwd=ROOT).stdout.strip(),
        "dirty": bool(command(["git", "status", "--porcelain"], cwd=ROOT).stdout),
        "cpu": cpu, "allowed_cpus": allowed, "platform": platform.platform(),
        "cpuinfo": next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "unknown"),
        "machine": history.machine_metadata(args.runner_id, cpu),
        "harness_sha256": hashlib.sha256((HERE / "harness.c").read_bytes()).hexdigest(),
        "suite_sha256": hashlib.sha256((HERE / "suite.json").read_bytes()).hexdigest(),
        "measurement": {"clock": "CLOCK_MONOTONIC_RAW", "scope": "kernel-call-loop",
                        "compilation": "fresh objects; no deliberate OS cache flushing; one build per configuration",
                        "counter_calls": args.counter_calls, "counter_validation_calls": 4},
        "targets": {"c": {"triple": command([cc, "-dumpmachine"]).stdout.strip(), "cpu": args.target_cpu},
                    "rust": {"triple": next(line[6:] for line in command([rustc, "-vV"]).stdout.splitlines() if line.startswith("host: ")), "cpu": args.target_cpu},
                    "proverb": {"triple": "x86_64-unknown-linux-gnu", "cpu": args.target_cpu, "dev_cpu": "native (cranelift_native)"}},
        "cc": command([cc, "--version"]).stdout.splitlines()[0],
        "rustc": command([rustc, "--version", "--verbose"]).stdout,
        "proverb_revision": args.compiler_revision, "proverb_llvm": ".".join(str(n.value) for n in version),
        "proverb": str(proverb), "proverb_sha256": hashlib.sha256(proverb.read_bytes()).hexdigest(),
        "rounds": args.rounds, "target_sample_seconds": args.seconds, "shuffle_seed": 20261203,
        "commands": [], "correctness": [], "results": [],
        "sources": {str(p.relative_to(HERE)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.rglob("*")) if p.suffix in {".c", ".rs", ".prvb", ".py"} and BUILD not in p.parents},
    }
    def build(cmd, name, *, timeout=120):
        start = time.monotonic()
        out = command(cmd, cwd=ROOT, timeout=timeout)
        metadata["commands"].append({"name": name, "args": list(map(str,cmd)), "seconds": time.monotonic()-start})
        (BUILD / (name+".log")).write_text(out.stdout+out.stderr)
    # A fresh toolchain checks and installs std on its first use. Charge
    # that work to setup, independently of the first kernel and its limit.
    setup = BUILD / "prepare_std.prvb"
    setup.write_text("fn main() -> u32 { 42 }\n")
    build([proverb, "check", "--loose", setup], "prepare-std", timeout=900)

    harness = BUILD / "harness.o"
    build([cc,"-std=c11","-O3","-march=x86-64","-Wall","-Wextra","-Werror","-c",HERE/"harness.c","-o",harness],"harness")
    configs = ["c", "rust", "rust-checked", "proverb-dev", "proverb-release"]
    jobs = []
    for algorithm in programs:
        for variant in variants(suite, algorithm):
            for config in configs:
                name = f"{algorithm}-{variant}-{config}"
                obj, exe = BUILD/(name+".o"), BUILD/name
                source = HERE/algorithm/variant
                if config == "c":
                    build([cc,"-std=c11","-O3",f"-march={args.target_cpu}","-fPIC","-Wall","-Wextra","-Werror","-c",source.with_suffix(".c"),"-o",obj],name)
                elif config.startswith("rust"):
                    obj=BUILD/(name+".a")
                    build([rustc,"--edition=2024","--crate-type=staticlib","-Copt-level=3",f"-Ctarget-cpu={args.target_cpu}","-Cpanic=abort","-Ccodegen-units=1","-Crelocation-model=pic",f"-Coverflow-checks={'on' if config=='rust-checked' else 'off'}",source.with_suffix(".rs"),"-o",obj],name)
                else:
                    release = config == "proverb-release"
                    # Older compilers have the same portable default and lack the flag.
                    cpu_args = ["--target-cpu", args.target_cpu] if release and args.target_cpu != "x86-64" else []
                    build([proverb, "build", source.with_suffix(".prvb"), "--profile",
                           "release" if release else "dev", "--backend", "llvm" if release else "cranelift",
                           *cpu_args, "--emit=obj", "--timings-json", BUILD/(name+".timings.json"),
                           "-o", obj], name)
                build([cc,"-O3",harness,obj,"-ldl","-lpthread","-lm","-o",exe],name+"-link")
                suffix = ".c" if config == "c" else ".rs" if config.startswith("rust") else ".prvb"
                source_hash = hashlib.sha256(source.with_suffix(suffix).read_bytes()).hexdigest()
                timings = json.loads((BUILD / (name + ".timings.json")).read_text()) if config.startswith("proverb") else None
                jobs.append({"name": name, "algorithm": algorithm, "variant": variant, "config": config, "exe": str(exe),
                             "source_sha256": source_hash,
                             "build_config": {"profile": "dev" if config == "proverb-dev" else "release",
                                              "optimization": "none" if config == "proverb-dev" else "O3",
                                              "overflow_checks": config == "rust-checked" or (config.startswith("proverb") and algorithm in BASE),
                                              **({"arithmetic": "modulo 2^32 results"}
                                                 if algorithm not in BASE else {}),
                                              "lto": False},
                             "comparison": comparison(algorithm, variant),
                             "compile_seconds": metadata["commands"][-2]["seconds"],
                             "link_seconds": metadata["commands"][-1]["seconds"],
                             "compiler_timings": timings, "object_bytes": obj.stat().st_size, "executable_bytes": exe.stat().st_size})
    overhead = BUILD/"overhead.c"
    overhead.write_text("#include <stdint.h>\nuint32_t bench(uint32_t x) { return x; }\n")
    build([cc,"-O3",f"-march={args.target_cpu}","-c",overhead,"-o",BUILD/"overhead.o"],"overhead")
    build([cc,harness,BUILD/"overhead.o","-o",BUILD/"overhead"],"overhead-link")
    jobs.append({"name":"overhead","algorithm":"overhead","variant":"identity","config":"c","exe":str(BUILD/"overhead"),"comparison":"harness-floor"})
    (BUILD/"manifest.json").write_text(json.dumps(metadata,indent=2)+"\n")
    if args.build_only:
        print("Built",len(jobs),"configurations",flush=True)
        return
    rng = random.Random(20261203)
    for job in jobs:
        alg=job["algorithm"]
        workload = programs[alg] if alg != "overhead" else {"input": 9, "expected": [9,8,7,6], "checks": [[0,0],[1,1],[1234,1234]], "optimized_checks": []}
        checks = workload["checks"] + (workload["optimized_checks"] if job["variant"] != "idiomatic" else [])
        if (alg in BASE and job["config"].startswith("proverb")) or job["variant"] == "proved":
            # An exported function cannot abort. Check the reserved error
            # result just beyond the domain and at the largest ABI input.
            first_invalid = {"fibonacci": 47, "ackermann": 13, "collatz": 100001}[alg]
            checks += [(first_invalid, 0xffffffff), (0xffffffff, 0xffffffff)]
        for n, expected in checks:
            got=int(command(["taskset","-c",cpu,job["exe"],"--one",n],timeout=30).stdout)
            if got != expected:
                raise RuntimeError((job["name"], n, got, expected))
        metadata["correctness"].append({"name":job["name"],"inputs":[n for n, _ in checks],"passed":True})
        job["input"] = workload["input"]
        job["expected"] = workload["expected"]
        job["workload_sha256"] = history.digest(workload)
        def run(calls):
            return json.loads(command(["taskset","-c",cpu,job["exe"],calls,job["input"],*job["expected"]],timeout=120).stdout)
        if args.validate_only:
            run(4)  # also exercise the timed checksum path and all workload inputs
            continue
        calls=4
        while True:
            trial=run(calls)
            if trial["seconds"] >= args.seconds:break
            calls=max(calls+4,math.ceil(calls*min(16,args.seconds/max(trial["seconds"],1e-9))/4)*4)
        job["calls"]=calls
        job["samples"]=[]
        print("calibrated",job["name"],calls,flush=True)
    if args.validate_only:
        print("Validated", len(jobs), "configurations and their timed checksums", flush=True)
        return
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
        job["counters"] = []
        counter_tools = {"none": [], "perf": ["perf"], "cachegrind": ["valgrind"], "all": ["perf", "valgrind"]}[args.counters]
        for tool in counter_tools:
            argv = [job["exe"], str(args.counter_calls), str(job["input"]), *map(str, job["expected"])]
            # Pin the profiler as well as its child. Counters never share a timing sample.
            previous = os.sched_getaffinity(0)
            try:
                os.sched_setaffinity(0, {cpu})
                job["counters"].append(history.counters(tool, argv, BUILD / (job["name"] + "." + tool)))
            finally:
                os.sched_setaffinity(0, previous)
        del job["exe"]
    metadata["results"]=jobs
    history.add_ratios(jobs)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x") as stream:
        stream.write(json.dumps(metadata, indent=2, allow_nan=False) + "\n")
    if args.record:
        history.append_record(args.log, history.compact_record(metadata, output))
    print("Raw results:", output, "history:", args.log if args.record else "not recorded")
    for job in jobs:print(job["name"],round(job["median_ns"],2),"ns/call")


if __name__ == "__main__":main()
