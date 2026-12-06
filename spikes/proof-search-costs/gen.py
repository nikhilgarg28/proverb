"""Generate packages whose functions each discharge one kind of proof obligation.

Usage: python3 gen.py <dir> <kind> [modules] [fns] [obligations] [facts]
"""
import sys
from pathlib import Path


def body(kind: str, m: int, j: int, obligations: int, facts: int) -> str:
    name = f"f{j}"
    if kind == "base":
        return f"pub fn {name}(x: u32) -> u32 {{ x }}"
    if kind == "fact":
        # Each call needs a fact that is already in scope, written identically.
        calls = " ".join(f"need{j}(x);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x < 100)) {{ }}\n"
                f"pub fn {name}(x: u32) needs(@(x < 100)) {{ {calls} }}")
    if kind == "compute":
        proves = " ".join(f"prove({k} + 3 * 4 == {k + 12});" for k in range(obligations))
        return f"pub fn {name}() {{ {proves} }}"
    if kind == "linear":
        # Each call needs x + 1 <= 100, which only `linear` derives from x < 100.
        calls = " ".join(f"need{j}(x);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x + 1 <= 100)) {{ }}\n"
                f"pub fn {name}(x: u32) needs(@(x < 100)) {{ {calls} }}")
    if kind == "chain":
        # The linear goal again, needing a chain of facts x0 < x1 < ... < x{facts} < 100.
        params = ", ".join(f"x{i}: u32" for i in range(facts + 1))
        chain = ", ".join(f"@(x{i} < x{i + 1})" for i in range(facts))
        top = f"@(x{facts} < 100)"
        calls = " ".join(f"need{j}(x0);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x + 1 <= 100)) {{ }}\n"
                f"pub fn {name}({params}) needs({chain}, {top}) {{ {calls} }}")
    if kind == "noise":
        # The linear goal from one relevant fact, with unrelated facts in scope.
        params = ", ".join(["x: u32"] + [f"z{i}: u32" for i in range(facts)])
        noise = "".join(f", @(z{i} < {i + 2})" for i in range(facts))
        calls = " ".join(f"need{j}(x);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x + 1 <= 100)) {{ }}\n"
                f"pub fn {name}({params}) needs(@(x < 100){noise}) {{ {calls} }}")
    if kind == "noisefact":
        # The goal is a fact in scope, with unrelated facts in scope too.
        params = ", ".join(["x: u32"] + [f"z{i}: u32" for i in range(facts)])
        noise = "".join(f", @(z{i} < {i + 2})" for i in range(facts))
        calls = " ".join(f"need{j}(x);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x < 100)) {{ }}\n"
                f"pub fn {name}({params}) needs(@(x < 100){noise}) {{ {calls} }}")
    if kind == "conj":
        # Each call needs one conjunct of a fact in scope.
        calls = " ".join(f"need{j}(x);" for _ in range(obligations))
        return (f"fn need{j}(x: u32) needs(@(x < 100)) {{ }}\n"
                f"pub fn {name}(x: u32, y: u32) needs(@(y < 50 && x < 100)) {{ {calls} }}")
    raise SystemExit(f"unknown kind {kind}")


def main() -> None:
    root, kind = Path(sys.argv[1]), sys.argv[2]
    modules = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    fns = int(sys.argv[4]) if len(sys.argv) > 4 else 50
    obligations = int(sys.argv[5]) if len(sys.argv) > 5 else 10
    facts = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "Proverb.toml").write_text('[package]\nname = "proofs"\n')
    (root / "src/lib.prvb").write_text("".join(f"pub mod m{m};\n" for m in range(modules)))
    for m in range(modules):
        text = "\n".join(body(kind, m, j, obligations, facts) for j in range(fns))
        (root / f"src/m{m}.prvb").write_text(text + "\n")


if __name__ == "__main__":
    main()
