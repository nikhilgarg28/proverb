#!/usr/bin/env python3
"""clean.py PROVERB PACKAGE CORES: one clean `test --lib --jit`, with an empty
cache and a fresh daemon. Set PROVERB_SYSROOT to a std made by this PROVERB."""
import collections, os, pathlib, re, shutil, subprocess, sys, time

proverb, package, cores = os.path.abspath(sys.argv[1]), pathlib.Path(sys.argv[2]).resolve(), int(sys.argv[3])
env = dict(os.environ, PROVERB_CACHE_DIR=str(package / "cache"), PROVERB_DAEMON_IDLE="900")
quiet = dict(cwd=package, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
subprocess.run([proverb, "daemon", "stop"], **quiet)
for directory in ("target", "cache"):
    shutil.rmtree(package / directory, ignore_errors=True)
pin = (lambda: os.sched_setaffinity(0, range(cores))) if hasattr(os, "sched_setaffinity") else None
command = [proverb, "test", "--lib", "--jit", "--timings", "-j", str(cores)]
start = time.monotonic()
run = subprocess.run(command, cwd=package, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, preexec_fn=pin)
wall = time.monotonic() - start
status = subprocess.run([proverb, "daemon", "status"], cwd=package, env=env, stdout=subprocess.PIPE, text=True).stdout
cpu = "?"
if (daemon := re.search(r"daemon (\d+)", status)) and os.path.exists(f"/proc/{daemon[1]}/stat"):
    fields = pathlib.Path(f"/proc/{daemon[1]}/stat").read_text().rsplit(")", 1)[1].split()
    cpu = f"{sum(map(int, fields[11:15])) / os.sysconf('SC_CLK_TCK'):.1f} s"
subprocess.run([proverb, "daemon", "stop"], **quiet)
out = run.stdout.decode(errors="replace")
stages = collections.Counter()
for name, ms in re.findall(r"^\s+([a-z0-9-]+)\s+([\d.]+) ms(?! worker)", out, re.M):
    stages[name] += float(ms)
print(f"-j{cores}: {wall:.2f} s, daemon CPU {cpu}, exit {run.returncode}, compile errors {out.count('error[P')}")
print(", ".join(f"{name} {ms:.0f}" for name, ms in stages.most_common(24) if ms > 20), "(ms)")
