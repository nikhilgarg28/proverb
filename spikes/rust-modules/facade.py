#!/usr/bin/env python3
"""Writes what a Proverb module may know of the Rust items that it uses.

    facade.py <module.prvb> <own crate> <proverb module>.. -- <rustdoc.json>..

Reads the `use` lines of the module, finds those items in rustdoc's JSON, and
prints Proverb files (`// file: ..`) with the same types and signatures. A
body is `loop {}`: the checker reads the signature only, and Rust runs the
real function. So everything printed here is trusted, and claims nothing that
the Rust signature doesn't.

Only what the module names is looked up. An item that has no Proverb form is
left out, with the reason on standard error.
"""
import json, re, sys
from pathlib import Path

SAME = {"bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize",
        "i8", "i16", "i32", "i64", "i128", "isize"}


# where `rust_std.prvb` has a type of Rust's `std`
RUST_STD = {"Vec": "vec", "String": "string", "BTreeSet": "collections"}


class NoForm(Exception):
    pass


class Crate:
    def __init__(self, path):
        d = json.load(open(path))
        self.index, self.paths = d["index"], d["paths"]
        self.root = self.index[str(d["root"])]
        self.name = self.root["name"]

    def find(self, path):
        """The item at `a::b::C` inside the crate, through re-exports."""
        here = self.root
        for part in path:
            items = here["inner"].get("module", {}).get("items", [])
            found = None
            for i in map(str, items):
                item = self.index.get(i)
                if item is None:
                    continue
                use = item["inner"].get("use")
                if use and use["name"] == part and use["id"] is not None:
                    found = self.index.get(str(use["id"]))
                elif item["name"] == part:
                    found = item
            if found is None:
                raise NoForm(f"no `{'::'.join(path)}` in `{self.name}`")
            here = found
        return here


class Facade:
    def __init__(self, text, own, proverb, crates):
        self.text, self.own, self.crates = text, own, crates
        self.proverb = proverb  # modules of the own crate written in Proverb
        self.files = {}         # module path -> [uses, items]
        self.placed = {}        # (crate, id) -> path in the facade
        self.queue = []

    def file(self, module):
        return self.files.setdefault(module, (set(), []))

    def run(self):
        for path, names in uses(self.text):
            if path[0] not in self.crates:
                continue
            for name in names:
                crate = self.crates[path[0]]
                item = crate.find(path[1:] + [name])
                self.place(crate, item, tuple(path), name)
        while self.queue:
            self.emit(*self.queue.pop(0))
        out = []
        for module, (use, items) in self.files.items():
            # a module of a checked example is a directory
            name = "/".join(module[1:] + ("mod",)) if module[1:] else "lib"
            out.append(f"// file: {module[0]}/{name}.prvb")
            out += sorted(use) + items
        return "\n".join(out) + "\n"

    def place(self, crate, item, module, name):
        key = (crate.name, item["id"])
        if key not in self.placed:
            self.placed[key] = (module, name)
            self.queue.append((crate, item, module, name))
        return self.placed[key]

    def type_name(self, crate, path, here):
        """A nominal type, placed beside its user if it is new."""
        key = str(path["id"])
        full = crate.paths.get(key, {}).get("path") or [crate.name, path["path"]]
        if full[0] in ("core", "alloc", "std"):
            if full[-1] in ("Option", "Result"):
                return full[-1]
            if full[-1] in RUST_STD:
                self.file(here)[0].add(f"use rust_std::{RUST_STD[full[-1]]}::{full[-1]};")
                return full[-1]
            raise NoForm(f"`{'::'.join(full)}`")
        # a type of a Proverb module is the real one, not a copy
        if full[0] == self.own and "::".join(full[1:-1]) in self.proverb:
            self.file(here)[0].add(f"use {'::'.join(full)};")
            return full[-1]
        home = self.crates.get(full[0])
        if home is None:
            raise NoForm(f"a type of `{full[0]}`, whose signatures were not read")
        item = home.index[key] if home is crate else home.find(full[1:])
        module, name = self.place(home, item, tuple(full[:-1]), full[-1])
        if module != here:
            self.file(here)[0].add(f"use {'::'.join(module)}::{name};")
        return name

    def ty(self, crate, t, here, mode=False):
        (kind, v), = t.items()
        if kind == "primitive" and v in SAME:
            return v
        if kind == "tuple":
            return "(" + ", ".join(self.ty(crate, p, here) for p in v) + ")"
        if kind == "slice":
            return f"[{self.ty(crate, v, here)}]"
        if kind == "generic":
            return v
        if kind == "resolved_path":
            args = (v["args"] or {}).get("angle_bracketed", {}).get("args", [])
            # lifetimes are left to rustc, which checks the generated code
            args = [self.ty(crate, a["type"], here) for a in args if "type" in a]
            return self.type_name(crate, v, here) + (f"<{', '.join(args)}>" if args else "")
        if kind == "borrowed_ref" and mode:
            return ("&mut " if v["is_mutable"] else "&") + self.ty(crate, v["type"], here)
        if kind == "borrowed_ref":
            raise NoForm("a reference inside a type or a result")
        raise NoForm(f"a type of the kind `{kind}`")

    def signature(self, crate, f, here, owner=None):
        fn, name = f["inner"]["function"], f["name"]
        if fn["header"]["is_unsafe"] or fn["header"]["is_async"]:
            raise NoForm("`unsafe` or `async`")
        generics = self.generics(fn["generics"])
        params = []
        for p, t in fn["sig"]["inputs"]:
            text = (self.closure(crate, t["impl_trait"], here) if "impl_trait" in t
                    else self.ty(crate, t, here, mode=True))
            params.append(text.replace("Self", "self") if p == "self" else f"{p}: {text}")
        ret = fn["sig"]["output"]
        if ret is None:
            ret = ""
        elif "impl_trait" in ret:
            ret = " -> " + self.iterator(crate, ret["impl_trait"], here, f"{owner}_{name}")
        else:
            ret = " -> " + self.ty(crate, ret, here)
        return f"pub fn {name}{generics}({', '.join(params)}){ret} {{ loop {{}} }}"

    def generics(self, g):
        """Type parameters. A bound says what a type must have, so leaving
        one out would let Proverb pass a type that Rust refuses."""
        names = []
        for p in g["params"]:
            if "lifetime" in p["kind"]:
                continue
            # `impl FnMut(..)`, which `closure` reads where it is written
            if p["kind"].get("type", {}).get("is_synthetic") and re.match(r"impl Fn(Mut|Once)\(", p["name"]):
                continue
            if "type" not in p["kind"] or p["kind"]["type"]["bounds"] or p["kind"]["type"]["is_synthetic"]:
                raise NoForm("a type parameter with a bound, or an `impl Trait` parameter")
            names.append(p["name"])
        if g["where_predicates"]:
            raise NoForm("a `where` clause")
        return f"<{', '.join(names)}>" if names else ""

    def closure(self, crate, bounds, here):
        """`impl FnMut(&A) -> B` is Proverb's closure type `|&A| -> B`. Not
        `impl Fn`: a Proverb closure may change what it captures."""
        trait = bounds[0].get("trait_bound", {}).get("trait", {})
        if len(bounds) != 1 or trait.get("path") not in ("FnMut", "FnOnce"):
            raise NoForm("an `impl Trait` parameter that isn't `FnMut` or `FnOnce`")
        f = trait["args"]["parenthesized"]
        inputs = ", ".join(self.ty(crate, t, here, mode=True) for t in f["inputs"])
        return f"|{inputs}|" + (f" -> {self.ty(crate, f['output'], here)}" if f["output"] else "")

    def variant(self, crate, x, here):
        kind = x["inner"]["variant"]["kind"]
        if kind == "plain":
            return x["name"]
        if "struct" in kind:
            raise NoForm(f"the variant `{x['name']}`, whose fields have names")
        fields = [crate.index[str(i)]["inner"]["struct_field"] for i in kind["tuple"]]
        return f"{x['name']}({', '.join(self.ty(crate, t, here) for t in fields)})"

    def iterator(self, crate, bounds, here, name):
        """`impl Iterator<Item = T>` is an iterator of a type of its own."""
        trait = bounds[0].get("trait_bound", {}).get("trait", {})
        if trait.get("path") != "Iterator":
            raise NoForm("`impl Trait` for a trait other than `Iterator`")
        bound = trait["args"]["angle_bracketed"]["constraints"][0]
        item = self.ty(crate, bound["binding"]["equality"]["type"], here)
        use, items = self.file(here)
        use |= {"use std::iter::Iterator;", "use std::logical::ModelOf;"}
        items.append(ITERATOR.replace("NAME", name).replace("ITEM", item))
        return name

    def emit(self, crate, item, module, name):
        (kind, v), = item["inner"].items()
        use, items = self.file(module)
        if kind == "function":
            items.append(self.signature(crate, item, module))
            return
        if kind not in ("struct", "enum"):
            raise NoForm(f"`{name}`, a {kind}")
        generics = self.generics(v["generics"])
        impls = [crate.index[str(i)]["inner"]["impl"] for i in v["impls"]]
        has = {i["trait"]["path"] for i in impls if i["trait"] and i["blanket_impl"] is None}
        derive = ["Copy"] if "Copy" in has else []
        if kind == "enum":
            variants = [crate.index[str(i)] for i in v["variants"]]
            # `==` is left out: deriving it takes over two minutes to check for the
            # 259 variants of `proverb_syntax::Kind`. `matches!` needs no trait.
            body = f"enum {name}{generics} {{ {', '.join(self.variant(crate, x, module) for x in variants)} }}"
        else:
            # nothing is known of its fields, so no two are proved equal
            body = f"struct {name}{generics} {{ opaque: u64 }}"
        items.append((f"#[derive({', '.join(derive)})]\n" if derive else "") + f"pub {body}")
        methods = []
        # a derived trait's method, as a method of the type
        for trait, text in (("Clone", "clone(&self) -> Self"), ("PartialEq", "eq(&self, other: &Self) -> bool")):
            if trait in has and f".{text.split('(')[0]}(" in self.text:
                methods.append(f"    pub fn {text} {{ loop {{}} }}")
        for i in impls:
            for m in i["items"] if i["trait"] is None else []:
                m = crate.index[str(m)]
                if "function" not in m["inner"] or not re.search(rf"[.:]{m['name']}\(", self.text):
                    continue
                try:
                    methods.append("    " + self.signature(crate, m, module, name))
                except NoForm as e:
                    print(f"left out {name}::{m['name']}: {e}", file=sys.stderr)
        if methods:
            items.append(f"impl{generics} {name}{generics} {{\n" + "\n".join(methods) + "\n}")


ITERATOR = """pub struct NAME { opaque: u64 }
impl Iterator for NAME {
    type Item = ITEM;
    type Needs = ();
    type NeedsMut = ();
    logic fn step(b: ModelOf<Self>, i: ModelOf<Option<ITEM>>, a: ModelOf<Self>) -> Prop { true }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { true }
    logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, i: ModelOf<Option<ITEM>>, a: ModelOf<Self>,
        w: @(unfold!(Self::within(o, b))), s: @(unfold!(Self::step(b, i, a)))) -> @(unfold!(Self::within(o, a))) { _ }
    fn next(&mut self) -> (i: Option<ITEM>) needs(&(), &mut ())
        gives(@(unfold!(Self::step(self, i, final!(self))))) { loop {} }
}"""


def uses(text):
    for path, group, one in re.findall(r"^use ([\w:]+?)::(?:\{([^}]*)\}|(\w+));", text, re.M):
        yield path.split("::"), [n.strip() for n in (group or one).split(",") if n.strip()]


def main():
    cut = sys.argv.index("--")
    module, own, *proverb = sys.argv[1:cut]
    crates = {c.name: c for c in map(Crate, sys.argv[cut + 1:])}
    try:
        text = open(module).read()
        facade = Facade(text, own, set(proverb), crates).run()
        sys.stdout.write(facade)
        if "rust_std::" in text + facade:
            sys.stdout.write((Path(__file__).parent / "rust_std.prvb").read_text())
    except NoForm as e:
        sys.exit(f"{module}: no Proverb form for {e}")


main()
