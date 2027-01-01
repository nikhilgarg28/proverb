"""Run from here. Keep all inputs, logs and build products in .work."""
from pathlib import Path
import os, subprocess

HERE = Path(__file__).resolve().parent
WORK = HERE / ".work"
WORK.mkdir(exist_ok=True)
LOG = WORK / "commands.log"
Q = "/Users/nikhil/.local/bin/qcargo"
COMPILER = HERE.parents[1] / "compiler"
os.environ.update(JOB_LOCAL="1", CARGO_INCREMENTAL="0", CARGO_BUILD_JOBS="4",
                  CARGO_PROFILE_DEV_DEBUG="0", CARGO_TARGET_DIR=str(WORK/"target"),
                  PROVERB_CACHE_DIR=str(WORK/"cache"), PROVERB_DAEMON_IDLE="0",
                  PATH="/opt/homebrew/opt/rustup/bin:" + os.environ["PATH"])
os.environ["PROVERB_RUST"] = subprocess.check_output(["rustc","--print","sysroot"], text=True).strip()

def write(path, text):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(text)

def run(*args, cwd=HERE, env=None, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, env=dict(os.environ, **(env or {})))
    with LOG.open("a") as log:
        print(cwd, env or {}, *args, "->", p.returncode, file=log)
        print(p.stdout, file=log)
    if ok and p.returncode:
        raise RuntimeError(f"{p.args} -> {p.returncode}\n{p.stdout[-3000:]}")
    return p

def proverb(*args, **kw):
    return run(Q, "run", "-q", "--locked", "-p", "proverb-driver", "--", *args,
               cwd=COMPILER, **kw)

def brief(s):
    return s.replace(str(WORK), "$work").replace("qcargo: running on the Mac: JOB_LOCAL is set\n","").strip()
