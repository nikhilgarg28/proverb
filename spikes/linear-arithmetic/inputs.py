"""Generate independent packages in the temporary compiler checkout."""
from pathlib import Path


def case(name, src):
    path = Path("inputs") / name
    path.mkdir(exist_ok=True, parents=True)
    (path / "main.prvb").write_text(src + "\n")


for n in [4, 8, 12]:
    args = ", ".join(f"x{i}: Nat" for i in range(n))
    links = [(i, i+1) for i in range(n-1)]
    wide = [(0, i) for i in range(1, n-1)] + [(1, n-1)]
    hypotheses = ", ".join(f"h{i}: @(x{a} < x{b})" for i, (a, b) in enumerate(links))
    case(f"chain{n}", f"logic fn test({args}, {hypotheses}) -> @(x0 < x{n-1}) {{ _ }}\nfn main() {{}}")

    total = " + ".join(f"x{i}" for i in range(n))
    bounds = ", ".join(f"h{i}: @(x{i} >= 2)" for i in range(1, n))
    case(f"sum{n}", f"logic fn test({args}, a: @({total} <= {2*n}), {bounds}) -> @(x0 <= 2) {{ _ }}\nfn main() {{}}")

    words = args.replace("Nat", "u32")
    facts = ", ".join(f"@(x{a} < x{b})" for a, b in links)
    case(f"word{n}", f"fn test({words}) -> u32 needs({facts}) gives(@(x0 < x{n-1})) {{ 0 }}\nfn main() {{}}")
    for name, edges in [("direct", links), ("wide", wide)]:
        h = ", ".join(f"@(x{a} < x{b})" for a, b in edges)
        case(f"{name}{n}", f"fn test({words}) needs({h}) {{ prove!(x0 < x{n-1}) by linear; }}\nfn main() {{}}")

for p in sorted(Path("../litmus/logic-hole").glob("linear-*.prvb")):
    case(p.name[7:-5], p.read_text())

case("empty", "fn main() {}")
case("weighted", "logic fn bound(x: Nat, y: Nat, a: @(3 * x + 2 * y <= 11), b: @(y >= 4)) -> @(x <= 1) { _ }\nfn main() {}")
case("invalid", "logic fn bound(x: Nat, y: Nat, a: @(3 * x + 2 * y <= 11), b: @(y >= 4)) -> @(x < 1) { _ }\nfn main() {}")
case("signed", "logic fn test(x: Int, y: Int, a: @(x + y <= 10), b: @(y >= 4)) -> @(x <= 6) { _ }\nfn main() {}")
case("intadd", "logic fn test(x: Int, y: Int, a: @(x <= 3), b: @(y <= 4)) -> @(x + y <= 7) { _ }\nfn main() {}")
case("twosided", "logic fn test(x: Nat, y: Nat, a: @(x + 2 * y <= 11), b: @(y >= 4)) -> @(x <= 3) { _ }\nfn main() {}")
