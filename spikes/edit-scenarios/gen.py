"""Generate a synthetic multi-module Proverb package and apply named edits.

Usage: python3 gen.py <dir> [modules] [fns_per_module]
       python3 gen.py <dir> --edit <scenario>
"""
import sys
from pathlib import Path

EDIT_MODULE = 5


def fn_body(m: int, j: int, k: int, parent: str) -> str:
    # Each function calls one function in the previous module, so the call
    # graph spans modules without needing arithmetic proofs.
    if m == 0:
        return f"{{ if x == {k}u32 {{ 1u32 }} else {{ x }} }}"
    return f"{{ if x == {k}u32 {{ super::{parent}::f{j}(x) }} else {{ x }} }}"


def module_text(m: int, fns: int, extra: str = "", seed: int = 7, parent: str = "") -> str:
    parent = parent or f"m{m - 1}"
    lines = [f"pub struct S{m} {{ pub a: u32, pub b: u32 }}"]
    for j in range(fns):
        k = seed if j == 0 else j
        lines.append(f"pub fn f{j}(x: u32) -> u32 {fn_body(m, j, k, parent)}")
    lines.append(extra)
    return "\n".join(lines) + "\n"


def main_text(modules: int, moved: bool = False) -> str:
    names = [f"n{m}" if moved and m == EDIT_MODULE else f"m{m}" for m in range(modules)]
    mods = "".join(f"mod {name};\n" for name in names)
    return mods + f"fn main() -> u32 {{ m{modules - 1}::f0(3u32) }}\n"


def generate(root: Path, modules: int, fns: int) -> None:
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "Proverb.toml").write_text('[package]\nname = "bench"\n')
    (root / "src/main.prvb").write_text(main_text(modules))
    for m in range(modules):
        (root / f"src/m{m}.prvb").write_text(module_text(m, fns))
    (root / "shape.txt").write_text(f"{modules} {fns}\n")


def edit(root: Path, scenario: str) -> None:
    modules, fns = map(int, (root / "shape.txt").read_text().split())
    src = root / "src"
    target = src / f"m{EDIT_MODULE}.prvb"
    after = src / f"m{EDIT_MODULE + 1}.prvb"
    if scenario == "body":
        # Change one constant inside one body.
        target.write_text(module_text(EDIT_MODULE, fns, seed=9))
    elif scenario == "helper":
        target.write_text(module_text(EDIT_MODULE, fns, extra="fn helper(x: u32) -> u32 { x }"))
    elif scenario == "struct":
        target.write_text(module_text(EDIT_MODULE, fns, extra="struct Extra { c: u32 }"))
    elif scenario == "signature":
        target.write_text(module_text(EDIT_MODULE, fns).replace(
            "pub fn f1(x: u32) -> u32", "pub fn f1(x: u32) -> (r: u32)"))
    elif scenario == "shift":
        # Insert a comment line above every declaration in the module.
        target.write_text("// moved\n" + module_text(EDIT_MODULE, fns))
    elif scenario == "rename":
        # Rename one public function and its only caller's reference.
        target.write_text(module_text(EDIT_MODULE, fns).replace("pub fn f3(", "pub fn g3("))
        after.write_text(module_text(EDIT_MODULE + 1, fns).replace(
            f"super::m{EDIT_MODULE}::f3(", f"super::m{EDIT_MODULE}::g3("))
    elif scenario == "move":
        # Rename the module: its file, its declaration and its users' paths.
        target.unlink()
        (src / f"n{EDIT_MODULE}.prvb").write_text(module_text(EDIT_MODULE, fns))
        (src / "main.prvb").write_text(main_text(modules, moved=True))
        after.write_text(module_text(EDIT_MODULE + 1, fns, parent=f"n{EDIT_MODULE}"))
    elif scenario == "reset":
        (src / f"n{EDIT_MODULE}.prvb").unlink(missing_ok=True)
        (src / "main.prvb").write_text(main_text(modules))
        target.write_text(module_text(EDIT_MODULE, fns))
        after.write_text(module_text(EDIT_MODULE + 1, fns))
    else:
        raise SystemExit(f"unknown scenario {scenario}")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == "--edit":
        edit(root, sys.argv[3])
    else:
        modules = int(sys.argv[2]) if len(sys.argv) > 2 else 40
        fns = int(sys.argv[3]) if len(sys.argv) > 3 else 50
        generate(root, modules, fns)
