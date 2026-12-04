import os, sys
n = int(sys.argv[1]); kind = sys.argv[2]
d = f"{kind}{n}/app"; os.makedirs(d, exist_ok=True)
out = []
if kind != "plain":
    out.append("""use macros::{Expr, Var};

fn base() -> u32 { 7u32 }

macro fn halve(e: Expr<u32>) -> Expr<u32> { `{ let x = $e; x / 2u32 }` }
macro fn below(e: Expr<u32>) -> Expr<bool> { `$e < base()` }
macro fn both(a: Expr<u32>, b: Expr<u32>) -> Expr<u32> { `{ let x = $a; let y = $b; x / 2u32 + y / 2u32 }` }
macro fn run(e: Expr<()>) -> Expr<()> { `$e` }
macro fn twice(e: Expr<u32>) -> Expr<u32> { `$e / 4u32 + $e / 4u32` }
""")
    if kind == "code":
        out.append("""fn triple(n: u32) -> u32 { n * 3u32 }

macro fn scaled(e: Expr<u32>, k: u32) -> Expr<u32> {
    let f = triple(k);
    if f > 10u32 { `$e / $f` } else { `$e / 2u32` }
}
""")
else:
    out.append("fn base() -> u32 { 7u32 }\n")
for i in range(n):
    if kind == "plain":
        out.append(f"""fn f{i}(a: u32, b: u32) -> u32 {{
    let mut t = 0u32;
    let h = {{ let x = a; x / 2u32 }};
    let c = a < base();
    let s = {{ let x = h; let y = b; x / 2u32 + y / 2u32 }};
    {{ t = 1u32; }};
    let w = a / 4u32 + a / 4u32;
    if c {{ s / 2u32 + w / 2u32 }} else {{ t }}
}}
""")
    else:
        out.append(f"""fn f{i}(a: u32, b: u32) -> u32 {{
    let mut t = 0u32;
    let h = halve!(a);
    let c = below!(a);
    let s = both!(h, b);
    run!({{ t = 1u32; }});
    let w = twice!(a);{{extra}}
    if c {{ s / 2u32 + w / 2u32 }} else {{ t }}
}}
""".replace("{extra}", "\n    let k = scaled!(a, 5u32);" if kind == "code" else ""))
open(f"{d}/main.prvb","w").write("\n".join(out))
