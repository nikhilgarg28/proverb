# Writes `<out>/k<n>.lean`: a group of <n> enums that hold each other through
# `Box`, `Option<Box<_>>` and `Vec`. Lean prints how long its kernel alone
# takes to admit the group, without the helpers Lean makes for each type.
#   python3 kernel_time.py 5 /tmp && lean /tmp/k5.lean
import os, sys

n, out = int(sys.argv[1]), sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "Group.lean")).read()
pre = src[: src.index("opaque globalId : Nat") + len("opaque globalId : Nat\n")]
cmd = """
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def l : Layout := ⟨8, 8⟩
open Lean Elab Command Meta in
elab "kernel_only " c:command : command => do
  let before ← getEnv
  elabCommand c
  let after ← getEnv
  let some (.inductInfo first) := after.find? (Name.mkSimple "T0") | throwError "no T0"
  let mut types : List InductiveType := []
  for t in first.all do
    if let some (.inductInfo i) := after.find? t then
      let ctors := i.ctors.filterMap fun c =>
        (after.find? c).map fun ci => { name := c, type := ci.type : Constructor }
      types := types ++ [{ name := t, type := i.type, ctors }]
  let start ← IO.monoMsNow
  match before.addDeclCore 0 0 (Declaration.inductDecl [] 0 types false) none with
  | .ok _ => pure ()
  | .error _ => throwError "refused"
  let stop ← IO.monoMsNow
  let some (.recInfo r) := after.find? (Name.mkSimple "T0" ++ `rec) | throwError "no recursor"
  logInfo m!"{r.numMotives} types in the block, {r.numMinors} constructors, {stop - start} ms"
kernel_only
mutual
"""
body = ""
for i in range(n):
    a, b, c = (i + 1) % n, (i * 3 + 1) % n, (i * 5 + 2) % n
    body += (
        f"inductive T{i} | a (n : Nat) | b (x : Box T{a} l globalId) "
        f"(y : Opt (Box T{b} l globalId)) | c (v : Vec T{c} l globalId)\n"
    )
with open(os.path.join(out, f"k{n}.lean"), "w") as f:
    f.write("import Lean\n" + pre + cmd + body + "end\n")
