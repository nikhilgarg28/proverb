#!/usr/bin/env python3
"""The new rule for joins refuses what it should: take the core program of
ok_one_branch, break it in five ways, and check each. Usage: join_rule.py PROVERB"""
import copy
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from desugar import desugar

proverb = sys.argv[1]
env = dict(os.environ, PVX_ENDS="1", PROVERB_DAEMON_IDLE="0")
tmp = Path(tempfile.mkdtemp())


def frames(s):
    out = []
    while True:
        ((k, v),) = s.items()
        out.append((k, v))
        if "rest" not in v:
            return out
        s = v["rest"]


def join(fs):
    r = None
    for k, v in reversed(fs):
        v = copy.deepcopy(v)
        if r is not None:
            v["rest"] = r
        r = {k: v}
    return r


def named(program, kind):
    return next(v for k, v in frames(program["program"]["bodies"][0][1]) if k == kind)


source = (Path(__file__).parent / "cases/ok_one_branch.prvb").read_text()
(tmp / "p.prvb").write_text(desugar(source))
whole = json.loads(
    subprocess.run(
        [proverb, "elab", "--core", str(tmp / "p.prvb")], env=env, capture_output=True, text=True
    ).stdout
)


def second_arm(keep):
    def change(p):
        arm = named(p, "case")["arms"][1]
        arm[1][1] = join([f for f in frames(arm[1][1]) if keep(f)])

    return change


def writes_x(f):
    return f[0] in ("assign", "clear") and f[1]["p"] == {"loc": {"x": "x"}}


def again(p):
    j = named(p, "join")
    hold = [v for k, v in frames(named(p, "case")["arms"][1][1][1]) if k == "release"][0]
    j["body"] = {"release": {"x": hold["x"], "binds": [], "rest": j["body"]}}


def read_after(p):
    arm = frames(named(p, "case")["arms"][0][1][1])
    get = next(v for k, v in arm if k == "assign" and "Ref::get" in json.dumps(v))
    get = {k: copy.deepcopy(v) for k, v in get.items() if k != "rest"}
    get["p"] = {"loc": {"x": "$t1"}}
    j = named(p, "join")
    j["body"] = {"assign": dict(get, rest=j["body"])}


releases = [v["x"] for k, v in frames(named(whole, "case")["arms"][1][1][1]) if k == "release"]
cases = {
    "unchanged": (lambda p: None, True),
    "ends in one arm only": (second_arm(lambda f: f[0] in ("jump", "letE")), False),
    "one of two holds kept in one arm": (
        second_arm(lambda f: not writes_x(f) and f[1].get("x") != releases[-1]),
        False,
    ),
    "exited but not released in one arm": (
        second_arm(lambda f: not writes_x(f) and f[0] != "release"),
        False,
    ),
    "released again after the join": (again, False),
    "read through after the join": (read_after, False),
}
bad = 0
for name, (change, accepted) in cases.items():
    p = copy.deepcopy(whole)
    change(p)
    (tmp / "p.json").write_text(json.dumps(p))
    r = subprocess.run([proverb, "erase", str(tmp / "p.json")], capture_output=True, text=True)
    said = [x for x in (r.stderr + r.stdout).split("\n") if x.startswith("error")]
    ok = (r.returncode == 0) == accepted
    bad += not ok
    print("ok  " if ok else "FAIL", f"{name}:", said[0][:170] if said else "accepted")
sys.exit(bad)
