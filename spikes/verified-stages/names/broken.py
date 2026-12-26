"""Check the real-name lookup proof and require proof errors for each change."""
from pathlib import Path
import subprocess
import sys
import tempfile

source = Path(__file__).with_name("rules.prvb")
compiler = sys.argv[1] if len(sys.argv) > 1 else "proverb"
subprocess.run([compiler, "check", source], check=True)
text = source.read_text()
changes = {
    "allow a missing row past the end": ("k < n && (x.decl)(k)", "k <= n && (x.decl)(k)"),
    "allow starts out of order": ("i <= j && j < n", "i === j && j < n"),
    "ignore the name or namespace": ("if key != wanted { false } else ", ""),
    "accept a future declaration": ("if start > u { false } else ", ""),
    "miss the first position": ("if start > u", "if start >= u"),
    "include the exclusive end": ("{ u < stop }", "{ u <= stop }"),
    "return an interval index": ("return decls[k] + 1;", "return k + 1;"),
    "skip the first interval": ("while p > 0 {", "while p > 1 {"),
    "leave a stale answer": ("out[i] = a;", ""),
    "write to the wrong slot": ("out[i] = a;", "out[0] = a;"),
}
with tempfile.TemporaryDirectory() as folder:
    program = Path(folder) / "broken.prvb"
    for name, (old, new) in changes.items():
        if text.count(old) != 1:
            sys.exit(f"ambiguous or missing edit for {name}")
        program.write_text(text.replace(old, new))
        result = subprocess.run([compiler, "check", program], capture_output=True, text=True)
        output = result.stdout + result.stderr
        if result.returncode != 1 or not any(code in output for code in ("error[P0312]", "error[P0200]")):
            sys.exit(f"expected a proof failure for {name}\n{output}")
        print(f"rejected {name}")
