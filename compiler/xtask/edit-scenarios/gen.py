"""Generate a synthetic multi-module Proverb package and apply named edits.

Usage: python3 gen.py <dir> [modules] [fns_per_module]
       python3 gen.py <dir> --edit <scenario>
"""
import sys
from pathlib import Path

EDIT_MODULE = 5


def fn_body(m: int, j: int, k: int) -> str:
    # Each function calls one function in the previous module, so the call
    # graph spans modules without needing arithmetic proofs.
    if m == 0:
        return f"{{ if x == {k}u32 {{ 1u32 }} else {{ x }} }}"
    return f"{{ if x == {k}u32 {{ super::m{m - 1}::f{j}(x) }} else {{ x }} }}"


def module_text(m: int, fns: int, extra: str = "", seed: int = 7) -> str:
    lines = [f"pub struct S{m} {{ pub a: u32, pub b: u32 }}"]
    for j in range(fns):
        k = seed if j == 0 else j
        lines.append(f"pub fn f{j}(x: u32) -> u32 {fn_body(m, j, k)}")
    lines.append(extra)
    return "\n".join(lines) + "\n"


def generate(root: Path, modules: int, fns: int) -> None:
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "Proverb.toml").write_text('[package]\nname = "bench"\n')
    mods = "".join(f"mod m{m};\n" for m in range(modules))
    (root / "src/main.prvb").write_text(
        mods + f"fn main() -> u32 {{ m{modules - 1}::f0(7u32) }}\n"
    )
    for m in range(modules):
        (root / f"src/m{m}.prvb").write_text(module_text(m, fns))
    (root / "shape.txt").write_text(f"{modules} {fns}\n")


def edit(root: Path, scenario: str) -> None:
    modules, fns = map(int, (root / "shape.txt").read_text().split())
    path = root / f"src/m{EDIT_MODULE}.prvb"
    if scenario == "body":
        # Change one constant inside one body.
        text = module_text(EDIT_MODULE, fns, seed=9)
    elif scenario == "helper":
        text = module_text(EDIT_MODULE, fns, extra="fn helper(x: u32) -> u32 { x }")
    elif scenario == "struct":
        text = module_text(EDIT_MODULE, fns, extra="struct Extra { c: u32 }")
    elif scenario == "signature":
        text = module_text(EDIT_MODULE, fns).replace(
            "pub fn f1(x: u32) -> u32", "pub fn f1(x: u32) -> (r: u32)"
        )
    elif scenario == "shift":
        # Insert a comment line above every declaration in the module.
        text = "// moved\n" + module_text(EDIT_MODULE, fns)
    elif scenario in {"proof-base", "proof-only"}:
        evidence = "unfold!(same(n))"
        if scenario == "proof-only":
            evidence = "{ let evidence = unfold!(same(n)); evidence }"
        text = module_text(EDIT_MODULE, fns, extra=f"""
logic fn same(n: Nat) -> Nat {{ n }}
fn proven(n: u32) -> (r: u32) gives(@(r === same(n))) {{
    rewrite same(n) => (n) using {evidence}; n
}}
""")
    elif scenario == "reset":
        text = module_text(EDIT_MODULE, fns)
    else:
        raise SystemExit(f"unknown scenario {scenario}")
    path.write_text(text)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == "--edit":
        edit(root, sys.argv[3])
    else:
        modules = int(sys.argv[2]) if len(sys.argv) > 2 else 40
        fns = int(sys.argv[3]) if len(sys.argv) > 3 else 50
        generate(root, modules, fns)
