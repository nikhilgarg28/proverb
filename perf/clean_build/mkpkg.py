#!/usr/bin/env python3
"""mkpkg.py OUT COPIES [spec]: a package made of COPIES of the test files of
examples/iterators, with one test in ten kept as a test. With `spec`, one
file also holds a `spec mod`. 126 copies give about 290,000 non-empty lines."""
import pathlib, re, shutil, sys

out, copies, spec = pathlib.Path(sys.argv[1]), int(sys.argv[2]), "spec" in sys.argv
root = pathlib.Path(__file__).resolve().parents[2]
sources = sorted((root / "examples/iterators/tests").glob("*.prvb"))
if out.exists() and not (out / ".generated").exists():
    sys.exit(f"{out} exists and was not made by this script")
shutil.rmtree(out, ignore_errors=True)
(out / "src").mkdir(parents=True)
(out / ".generated").touch()
(out / "Proverb.toml").write_text('[package]\nname = "real"\n')
seen = lines = fns = 0
modules = []


def keep(found):
    global seen
    seen += 1
    return found[0] if seen % 10 == 0 else "pub "


SPEC = """
spec mod stated { pub fn given(x: u32, f: |u32| -> u32) -> u32; }
impl mod stated { fn given(x: u32, f: |u32| -> u32) -> u32 { f(x) } }
"""
for copy in range(copies):
    for path in sources:
        text = re.sub(r"#\[test\]\s*\n(?=fn )", keep, path.read_text())
        if spec and copy == 0 and path.stem == "callbacks":
            text += SPEC
        name = f"c{copy}_{path.stem}"
        (out / f"src/{name}.prvb").write_text(text)
        modules.append(f"mod {name};")
        lines += sum(1 for line in text.splitlines() if line.strip())
        fns += len(re.findall(r"\bfn \w", text))
(out / "src/lib.prvb").write_text("\n".join(modules) + "\n")
print(f"{out}: {lines} non-empty lines, {fns} functions, {seen // 10} tests")
