"""Generate packages that stress name lookup and method lookup.

Usage: gen.py <dir> <kind> <libs> <items> <users> <calls>

Library modules lib0..lib{libs-1} each declare <items> public functions
with names unique across the package. User modules user0.. each declare
<items> functions; each function calls <calls> library functions spread
over the libraries. How a user module reaches them depends on <kind>:

  named      `use crate::libL::{f..};` naming exactly what is called
  glob       `use crate::libL::*;` for every library
  facade     one module `pub use crate::libL::*;` for every library, and
             `use crate::facade::*;` in each user module
  qualified  no imports; calls are `crate::libL::f(..)`

Method kinds use one struct `S` in module `ty` with <libs> traits of
<items> methods each, all implemented for `S`:

  trait      user modules import every trait; calls are `s.m(..)`
  traitq     no trait imports; calls are `Tr::m(&s)`
  inherent   the same methods as inherent methods of `S`; calls `s.m(..)`
"""
import sys
from pathlib import Path


def lib_fn(l, i):
    return f"f{l}_{i}"


def main() -> None:
    root, kind = Path(sys.argv[1]), sys.argv[2]
    libs, items, users, calls = map(int, sys.argv[3:7])
    src = root / "src"
    src.mkdir(parents=True, exist_ok=True)
    (root / "Proverb.toml").write_text('[package]\nname = "names"\n')
    mods = [f"lib{l}" for l in range(libs)] + [f"user{u}" for u in range(users)]
    methods = kind in ("trait", "traitq", "inherent")
    if methods:
        mods = ["ty"] + [f"user{u}" for u in range(users)]
    if kind == "facade":
        mods.append("facade")
    (src / "lib.prvb").write_text("".join(f"pub mod {m};\n" for m in mods))

    def targets(u, j):
        """The library functions function j of user u calls."""
        return [((u * 7 + j * 3 + k * 5) % libs, (u + j * 11 + k * 13) % items)
                for k in range(calls)]

    if not methods:
        for l in range(libs):
            (src / f"lib{l}.prvb").write_text("".join(
                f"pub fn {lib_fn(l, i)}(x: u32) -> u32 {{ x }}\n" for i in range(items)))
        if kind == "facade":
            (src / "facade.prvb").write_text("".join(
                f"pub use crate::lib{l}::*;\n" for l in range(libs)))
        for u in range(users):
            if kind == "named":
                used = {}
                for j in range(items):
                    for l, i in targets(u, j):
                        used.setdefault(l, set()).add(lib_fn(l, i))
                head = "".join(f"use crate::lib{l}::{{{', '.join(sorted(n))}}};\n"
                               for l, n in sorted(used.items()))
            elif kind == "glob":
                head = "".join(f"use crate::lib{l}::*;\n" for l in range(libs))
            elif kind == "facade":
                head = "use crate::facade::*;\n"
            elif kind == "qualified":
                head = ""
            else:
                raise SystemExit(f"unknown kind {kind}")
            prefix = (lambda l: f"crate::lib{l}::") if kind == "qualified" else (lambda l: "")
            body = []
            for j in range(items):
                expr = " + ".join(f"{prefix(l)}{lib_fn(l, i)}(x)" for l, i in targets(u, j))
                body.append(f"pub fn g{u}_{j}(x: u32) -> u32 {{ {expr} }}\n")
            (src / f"user{u}.prvb").write_text(head + "".join(body))
        return

    traits = libs
    ty = ["pub struct S { pub v: u32 }\n"]
    if kind == "inherent":
        ty.append("impl S {\n" + "".join(
            f"    pub fn m{t}_{i}(&self, x: u32) -> u32 {{ x }}\n"
            for t in range(traits) for i in range(items)) + "}\n")
    else:
        for t in range(traits):
            ty.append(f"pub trait Tr{t} {{\n" + "".join(
                f"    fn m{t}_{i}(&self, x: u32) -> u32;\n" for i in range(items)) + "}\n")
            ty.append(f"impl Tr{t} for S {{\n" + "".join(
                f"    fn m{t}_{i}(&self, x: u32) -> u32 {{ x }}\n" for i in range(items)) + "}\n")
    (src / "ty.prvb").write_text("".join(ty))
    for u in range(users):
        head = "use crate::ty::S;\n"
        if kind == "trait":
            head += "".join(f"use crate::ty::Tr{t};\n" for t in range(traits))
        if kind == "traitq":
            head += "".join(f"use crate::ty::Tr{t};\n" for t in range(traits))
        body = []
        for j in range(items):
            if kind == "traitq":
                expr = " + ".join(f"Tr{t}::m{t}_{i}(&s, x)" for t, i in targets(u, j))
            else:
                expr = " + ".join(f"s.m{t}_{i}(x)" for t, i in targets(u, j))
            body.append(f"pub fn g{u}_{j}(s: &S, x: u32) -> u32 {{ {expr} }}\n")
        (src / f"user{u}.prvb").write_text(head + "".join(body))


if __name__ == "__main__":
    main()
