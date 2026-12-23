"""Check test-selection and admission behavior with a supplied Proverb CLI."""

import argparse
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("proverb", type=Path)
args = parser.parse_args()
cli = args.proverb.resolve()
with tempfile.TemporaryDirectory(prefix="jr-proverb-") as temp:
    package = Path(temp)
    (package / "Proverb.toml").write_text('[package]\nname = "harness"\n')
    (package / "src").mkdir()
    invalid = "let v = [0u32]; let x = v[5usize];"
    for case, other, selected, options, expected in [
        ("initial", "ordinary();", "ordinary();", [], "ok"),
        ("unchanged", "ordinary();", "ordinary();", [], "ok"),
        ("edit unselected", "let x = 7u32; ordinary();", "ordinary();", [], "ok"),
        ("edit selected", "ordinary();", "assert(false);", [], "failed"),
        ("revert", "ordinary();", "ordinary();", [], "ok"),
        ("invalid unselected", invalid, "ordinary();", [], "rejected"),
        ("invalid list", invalid, "ordinary();", ["--list"], "rejected"),
    ]:
        (package / "src/lib.prvb").write_text(
            f"fn ordinary() {{}}\n#[test] fn a() {{ {other} }}\n#[test] fn b() {{ {selected} }}\n"
        )
        result = subprocess.run(
            [cli, "test", "--timings", "b", "--", "--exact", *options],
            check=False,
            cwd=package,
            text=True,
            capture_output=True,
            timeout=120,
        )
        print(case, result.returncode, result.stdout, result.stderr, flush=True)
        if expected == "ok":
            assert result.returncode == 0 and "test b ... ok" in result.stdout
        elif expected == "failed":
            assert result.returncode != 0 and "test b ... FAILED" in result.stdout
        else:
            assert (
                result.returncode != 0
                and "P0312" in result.stderr
                and not result.stdout
            )
