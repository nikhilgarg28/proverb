"""Time the structural solver in a disposable copy of the current commit."""

from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    with subprocess.Popen(
        ["git", "archive", "HEAD"], cwd=here.parents[1], stdout=subprocess.PIPE
    ) as archive:
        subprocess.run(["tar", "-xf", "-"], cwd=root, stdin=archive.stdout, check=True)
        if archive.wait():
            raise RuntimeError("git archive failed")
    compiler = root / "compiler"
    catalog = compiler / "crates/types/src/queries/catalog.rs"
    with catalog.open("a") as out:
        out.write("\n#[cfg(test)] mod cost {\n")
        out.write((here / "solver.rs").read_text())
        out.write("\n}\n")
    subprocess.run(
        [
            "cargo", "test", "--config", "profile.test.package.proverb-types.opt-level=3",
            "-p", "proverb-types", "--lib", "--", "cost::measure", "--nocapture",
        ],
        cwd=compiler,
        check=True,
    )
