"""Check the current Core/machine bridge, separate from the fixed #914 study."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

LEAN = Path(__file__).resolve().parents[2] / "lean"
CORE = LEAN / "Proverb/CoreSpec"
MODULES = ("Protection", "ImagePieces", "PieceCoerce", "ProtectedMove", "RecordTranslation", "RepresentationImage",
           "SharedProjection", "RecordProjection", "WriteProjection", "ReleaseGuard",
           "MoveForwarder", "Consuming", "LoanCount", "FieldLens", "OwnerPartition", "ByteCertificate")
PREFIX = "Proverb.CoreSpec.Kernel.Protection."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(path, *, negative=None):
    run = subprocess.run(["lake", "env", "lean", path], cwd=LEAN, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if negative is None:
        if run.returncode or "sorryAx" in run.stdout:
            raise SystemExit(run.stdout)
    elif (not run.returncode or negative.lower() not in run.stdout.lower()
          or "Unknown identifier" in run.stdout or "unknown module" in run.stdout):
        raise SystemExit(f"Control did not distinguish {path.name}\n{run.stdout}")
    return run.stdout


def audit(tmp):
    names = []
    for module in MODULES:
        program = (CORE / f"{module}.lean").read_text()
        prefix = "Proverb.CoreSpec.Erase.MoveForwarder." if module == "MoveForwarder" else PREFIX
        names.extend(prefix + n for n in re.findall(r"^theorem ([\w.]+)", program, re.M))
    if len(names) != len(set(names)) or not names:
        raise SystemExit("Expected distinct public theorem names")
    path = tmp / "Axioms.lean"
    path.write_text("import Proverb.CoreSpec.PieceCoerce\nimport Proverb.CoreSpec.ByteCertificate\nimport Proverb.CoreSpec.OwnerPartition\nimport Proverb.CoreSpec.FieldLens\nimport Proverb.CoreSpec.LoanCount\nimport Proverb.CoreSpec.Consuming\nimport Proverb.CoreSpec.MoveForwarder\n"
                    "import Proverb.CoreSpec.ReleaseGuard\nimport Proverb.CoreSpec.RecordTranslation\n"
                    + "".join(f"#print axioms {n}\n" for n in names))
    result = check(path)
    for name in names:
        line = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]"
                         r"|does not depend on any axioms)", result)
        if not line or (line[1] and set(line[1].split(", ")) - STANDARD):
            raise SystemExit(f"Missing or unexpected dependencies for {name}\n{result}")
    print(f"Checked the axioms of {len(names)} public theorems", flush=True)


def mutants(tmp):
    # Recheck the actual machine theorem against a private copy of
    # the modified planner, without rebuilding the entire kernel.
    kernel = (CORE / "Kernel.lean").read_text()
    start = kernel.index("def projectFields ")
    end = kernel.index("\n/--", start)
    planner = kernel[start:end].replace("projectFields", "badPlan")
    source = (CORE / "RecordProjection.lean").read_text()
    source = source.replace("projectFields", "badPlan").replace("def fieldPlan", planner + "\ndef fieldPlan")
    for i, (old, new, expected) in enumerate([
        ("p == q && ty f == ty g", "ty f == ty g", "same"),
        ("guard (treatment (ty f) == .data)", "guard true", "split"),
    ]):
        if source.count(old) != 1:
            raise SystemExit(f"Update projection mutation site: {old}")
        path = tmp / f"BadPlan{i}.lean"
        path.write_text(source.replace(old, new))
        check(path, negative=expected)
        print(f"Rejected mutation in projectFields replacing {old} with {new}", flush=True)

    cases = [
        ("ImagePieces", "(child.asField :: ys) (xs ++ zs)", "(child.asField :: ys) zs", "unsolved goals"),
        ("ImagePieces", "∀ ha, ∃ hb, PieceProof", "∀ ha hb, PieceProof", "is not an inductive datatype"),
        ("PieceCoerce", "build (key x) = x", "build (key x) = build (key x)", "type mismatch"),
        ("PieceCoerce", "key (build k) = k", "key (build k) = key (build k)", "type mismatch"),
        ("PieceCoerce", "(dst : Presents b right part)", "{other : K → Piece S D} (dst : Presents b right other)", "type mismatch"),
        ("PieceCoerce", "xs.val.map src.key", "xs.val.reverse.map src.key", "unsolved goals"),
        ("PieceCoerce", "(src.slice.key xs).1 = xs.1", "(src.slice.key xs).1 = 0", "Not a definitional equality"),
        ("ImagePieces", "width : a.width = b.width", "width : a.width = a.width", "Application type mismatch"),
        ("ImagePieces", "parts : a.parts = b.parts", "parts : a.parts = a.parts", "type mismatch"),
        ("ImagePieces", "[q]⟩", "[]⟩", "type mismatch"),
        ("ImagePieces", "ds.map AByte.data", "ds.map (fun _ => AByte.uninit)", "type mismatch"),
        ("OwnerPartition", "ih (bs.drop stride) (fun i => ys i.succ)",
         "ih (bs.drop stride) (fun i => ys i.castSucc)", "Type mismatch"),
        ("OwnerPartition", "k * s = j * d ∧ n * s = m * d", "k * s = j * d ∧ True",
         "Invalid rewrite argument"),
        ("FieldLens", "⟨y, restores_iff.mp restore y⟩", "_x", "rfl"),
        ("LoanCount", "some (true, s / d)", "some (true, s / d + 1)", "Type mismatch"),
        ("MoveForwarder", "f.indices.length ≤ 1", "f.indices.isEmpty", "did not evaluate to `true`"),
        ("RecordTranslation", ".seal u :: extraMarks u p", "extraMarks u p",
         "case ptr"),
        ("RecordTranslation", "⟨t, S.Vs.ghost (src i t).val,", "⟨t, S.Vs.ghost (src (i+1) t).val,",
         "rfl"),
        ("RecordTranslation", " ∧ p.duplicable", " ∧ True", "p.duplicable"),
        ("RecordTranslation", "p.marks = [.seal (.ptr t)]", "True", "unsolved goals"),
        ("ImagePieces", "a.reads bs i ↔ x.admits", "a.reads bs 0 ↔ x.admits", "could not unify"),
        ("RecordProjection", "treatment f.ty ≠ .pure", "treatment f.ty = .data",
         "case cons.some.intact"),
        ("WriteProjection", "s.one y z (src.exact _ _ h)", "rfl", "Type mismatch"),
        ("WriteProjection", "List.replicate (extent - off) .uninit",
         "List.replicate (extent - off) (.data 0)", "Application type mismatch"),
        ("WriteProjection", "right _ forward.read i", "right _ reverse.read i",
         "Application type mismatch"),
        ("WriteProjection", "(join (S.gst (S.Vs.ghost v)) frame)", "frame",
         "S.gst (S.Vs.ghost (dst.point y).val)"),
        ("WriteProjection", "putPut : ∀ x y z, put (put x y) z = put x z",
         "putPut : ∀ x y z, put (put x y) z = put x y",
         "case cons"),
        ("ReleaseGuard", "σ.bind (finalName result) t) binds finals = .ok",
         "σ.bind (finalName result) (K.var name)) binds finals = .ok", "Application type mismatch"),
        ("ReleaseGuard", "c = .whole value ∧", "yieldedWhole c = .ok [value] ∧",
         "⊢ False"),
        ("Consuming", "src : Writer S.Vs (lower x.ty) A)\n    (dst : Reader S.Vs (lower u) B) {a",
         "src : Reader S.Vs (lower x.ty) A)\n    (dst : Reader S.Vs (lower u) B) {a",
         "Reader.exact"),
        ("ByteCertificate",
         "owner : Writer S.Vs (lower t) A) (view : Writer S.Vs (lower y.ty) B)\n    (any : owner.toReader.Any)",
         "owner : Reader S.Vs (lower t) A) (view : Writer S.Vs (lower y.ty) B)\n    (any : owner.Any)",
         "Reader.exact"),
        ("ByteCertificate", "src.read bytes = some a ∧ dst.read bytes = some b",
         "src.read bytes = some a ∧ dst.read [] = some b", "Application type mismatch"),
        ("ByteCertificate", "tested : bytes = S.Vs.encode (src.repr a)",
         "tested : bytes = []", "Type mismatch"),
        ("OwnerPartition", "some (src.repr x) ∧ Coerce.Takes A B x)",
         "some (src.repr x) ∧ True)", "Type mismatch"),
        ("MoveForwarder", "tmp == rhs", "tmp == tmp", "did not evaluate to `true`"),
    ]
    for i, (module, old, new, expected) in enumerate(cases):
        source = (CORE / f"{module}.lean").read_text()
        if source.count(old) != 1:
            raise SystemExit(f"Update mutation site in {module}: {old}")
        path = tmp / f"Negative{i}.lean"
        path.write_text(source.replace(old, new))
        check(path, negative=expected)
        print(f"Rejected mutation in {module} replacing {old} with {new}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutants", action="store_true")
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    subprocess.run(["lake", "build", "Proverb.CoreSpec.ReleaseGuard", "Proverb.CoreSpec.PieceCoerce",
                    "Proverb.CoreSpec.RecordTranslation", "Proverb.CoreSpec.Consuming",
                    "Proverb.CoreSpec.MoveForwarder", "Proverb.CoreSpec.FieldLens",
                    "Proverb.CoreSpec.OwnerPartition", "Proverb.CoreSpec.ByteCertificate"], cwd=LEAN, check=True)
    subprocess.run(["lake", "env", "lean", "--run", "PartsContractMain.lean"], cwd=LEAN, check=True)
    subprocess.run(["lake", "env", "lean", "--run", "RepresentationTests.lean"], cwd=LEAN, check=True)
    with tempfile.TemporaryDirectory(prefix="production-repr-") as work:
        audit(Path(work))
        if args.mutants:
            mutants(Path(work))
