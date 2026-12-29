"""Build in a fresh directory from the exact PR 914 Git objects. No checkout changes."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODEL = "5a13be68c76833cbc39d58c9bcb639cf65bd3cf6"
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--repo", type=Path, default=ROOT, help="local Proverb repo containing the model commit")
p.add_argument("--mutants", action="store_true", help="exercise negative controls in the temporary copy")
args = p.parse_args()
git = ["git", "-C", str(args.repo.resolve())]
version = subprocess.check_output(["lean","--version"],text=True).strip()
print(version, flush=True)
if "version 4.36.0," not in version:
    raise SystemExit("Use the Lean 4.36.0 toolchain from PR 914")
if subprocess.call(git + ["cat-file","-e",MODEL+"^{commit}"]) != 0:
    raise SystemExit(f"Missing PR 914 model. Fetch commit {MODEL} or use --repo.")
imported = set()
local = []
names = []
known = ["ByteCuts.middle", "ByteCuts.tryRun_sound", "ByteCuts.cut_spec", "Tagged.get_set",
         "Common.common", "OwnedCast.recast_run", "OwnedCast.recast_storage", "OwnedCast.recast_holdings",
         "OwnedCast.coerce_frame","OwnedCast.coerce_holdings","ByteScalars.text_fits",
         "view_read_step","view_write_step","Block.poke_comm","GhostCast.padding_counterexample"]

def lean(*args, fail=None):
    result = subprocess.run(["lean",*args],cwd=temp,env=env,text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if fail is None:
        if result.returncode or "declaration uses" in result.stdout or "sorryAx" in result.stdout:
            raise SystemExit(result.stdout)
    else:
        if not result.returncode or fail not in result.stdout or "unknownIdentifier" in result.stdout:
            raise SystemExit("Control failed to discriminate: "+str(args)+"\n"+result.stdout)
        print("Expected failure:",args[-1],fail,flush=True)
    return result.stdout

def build(module):
    if module in imported:
        return
    file = module.replace(".","/")+".lean"
    dest = temp / file
    dest.parent.mkdir(parents=True,exist_ok=True)
    islib = module.startswith("Proverb.")
    if islib:
        body = subprocess.check_output(git+["show", MODEL+":lean/"+file],text=True)
    else:
        body = (ROOT / file).read_text()
    for dep in re.findall(r"^import ([A-Za-z0-9_.]+)",body,re.M):
        build(dep)
    dest.write_text(body)
    print("Checking",module,flush=True)
    result = lean("-o",file[:-5]+".olean",file)
    imported.add(module)
    if not islib:
        if result.strip():
            raise SystemExit(result)
        local.append(module)
        scope = []
        for line in body.splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end "):
                if scope.pop()!=line.split()[1]:
                    raise ValueError(line)
            elif line.startswith("theorem "):
                names.append(".".join(scope+[line.split()[1]]))
        if scope:
            raise ValueError(scope)

with tempfile.TemporaryDirectory(prefix="repr-") as tmp:
    temp = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp)
    build("Sites")
    if set(local) != {f.stem for f in ROOT.glob("*.lean")}:
        raise SystemExit("Unexpected local modules")
    audit = names + ["Proverb.Machine."+s for s in known]
    (temp/"Audit.lean").write_text("import Sites\n"+"".join("#print axioms "+n+"\n" for n in audit))
    result = lean("Audit.lean")
    print(result)
    lines = result.splitlines()
    if len(lines) != len(audit):
        raise SystemExit("Incomplete audit")
    for n,line in zip(audit,lines):
        if not line.startswith("'"+n+"' "):
            raise SystemExit(line)
        if "does not depend on any axioms" in line:
            continue
        used=set(line.split("[",1)[1].rstrip("]").split(", "))
        if used - {"propext","Quot.sound","Classical.choice"}:
            raise SystemExit(line)
    print(len(names),"local theorems,",len(known),"imported results audited.",flush=True)
    if args.mutants:
        # Each control asks Lean to prove an invalid consequence of relaxing one rule.
        for name,goal in {
            "History":"Proverb.Machine.observe SharedHistory.heap Proverb.Machine.GhostCast.Kind.u32 SharedHistory.here = some (Proverb.Machine.Transport.Example.src 0 1 []) := by\n  rfl",
            "Padding":"Repr.Covers [none] [some (.data 0)] := by\n  intro bs ok\n  exact ok",
            "Grant":"Repr.Maps (Repr.Code.token (R := Nat)) (Repr.Code.pureField Unit) (1 : Nat) () := by\n  exact ⟨fun _ h => h,rfl⟩",
            "WrongByte":"Repr.Maps (Repr.Cases.padded Nat) (Repr.Cases.padded Nat) ((1:UInt8),(),(1:UInt8),(1:UInt8),(1:UInt8),(1:UInt8),()) ((2:UInt8),(),(1:UInt8),(1:UInt8),(1:UInt8),(1:UInt8),()) := by\n  exact ⟨fun _ h => h,rfl⟩"
        }.items():
            (temp/(name+".lean")).write_text("import Sites\nexample : "+goal+"\n")
            lean(name+".lean",fail="rfl" if name == "History" else "mismatch")
