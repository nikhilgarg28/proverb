#!/usr/bin/env python3
"""Turn rustdoc JSON into Lean terms of the bridge model, so the model itself
classifies every public function of real crates.

    survey.py out.lean crate1.json crate2.json ...

The survey reports facts, as rustdoc states them; every bridge rule is in
`Bridge.lean`. Lifetimes keep their names (`'a`, `'static`; `_eN` where an
input elides one, `_out` where the result does) and `resolveSig` resolves
them; a signature carries whether its first parameter is `&self` and its
outlives bounds. Methods of traits carry their own type parameters
(`tparams`) for the model's erasure; std's traits are `Bridge.Std`'s.

Estimation choices (not bridge rules):
* impl-level type parameters (`impl<K, V> IndexMap<K, V>`) are instantiated at
  `u32`, standing for "some bridged type the program uses";
* external types are opaque; they carry lifetimes if a use passes one;
* `Pin<Box<T>>` is written `Box<T>`: the handle owns the heap cell and never
  moves it (A20);
* a lifetime inside a trait's arguments (`impl Iterator<Item = &'a T>`) is not
  tied to the signature's, and is left unresolved (`.call`), so a borrow there
  is refused.
"""
import json, re, sys

FN_TRAITS = {"Fn", "FnMut", "FnOnce"}
MARKERS = {"Send", "Sync", "Copy", "Sized", "Unpin", "UnwindSafe", "RefUnwindSafe"}
CONVERT = {"AsRef", "Into", "Borrow", "ToString", "Display", "IntoIterator", "Iterator",
           "RangeBounds", "SliceIndex", "Pattern", "Replacer", "Hash", "Eq", "PartialEq", "Ord",
           "PartialOrd", "Clone", "Copy", "Debug", "Default", "Send", "Sync", "Sized",
           "Serialize", "Deserialize", "DeserializeOwned", "Equivalent", "BuildHasher", "Write",
           "Read", "Error", "FromStr", "TimeZone", "Offset"}

# std's traits, as `Bridge.Std` names them
STD = {f"core::fmt::{k}": f"Std.{v}" for k, v in [("Debug", "debug"), ("Display", "display"), ("Write", "fmtWrite")]}
STD.update({
    "core::hash::Hasher": "Std.hasher", "core::hash::Hash": "Std.hash",
    "std::io::Read": "Std.read", "std::io::Write": "Std.write", "std::io::BufRead": "Std.bufRead", "std::io::Seek": "Std.seek",
    "core::any::Any": "Std.any", "core::future::future::Future": "Std.future",
    "core::iter::traits::collect::IntoIterator": "Std.intoIterator", "core::ops::range::RangeBounds": "Std.rangeBounds",
    "core::convert::AsRef": "Std.asRef", "core::convert::AsMut": "Std.asMut", "core::convert::Into": "Std.into",
    "core::convert::From": "Std.from_", "core::convert::TryFrom": "Std.tryFrom", "core::str::traits::FromStr": "Std.fromStr",
    "serde_core::ser::Serialize": "Std.serialize", "serde_core::de::Deserialize": "Std.deserialize",
    "core::clone::Clone": "Std.clone", "core::default::Default": "Std.default",
    "core::cmp::PartialEq": "Std.partialEq", "core::cmp::Eq": "Std.eq", "core::cmp::PartialOrd": "Std.partialOrd",
    "core::cmp::Ord": "Std.ord", "core::iter::traits::iterator::Iterator": "Std.iterator",
    "core::iter::traits::double_ended::DoubleEndedIterator": "Std.doubleEnded",
    "core::iter::traits::exact_size::ExactSizeIterator": "Std.exactSize",
    "core::ops::deref::Deref": "Std.deref", "core::ops::deref::DerefMut": "Std.derefMut",
    "core::borrow::Borrow": "Std.borrow", "core::borrow::BorrowMut": "Std.borrowMut", "alloc::borrow::ToOwned": "Std.toOwned",
    "core::ops::index::Index": "Std.index", "core::ops::index::IndexMut": "Std.indexMut", "core::error::Error": "Std.error",
})
for i, op in enumerate(["Add", "Sub", "Mul", "Div", "Rem", "BitAnd", "BitOr", "BitXor", "Shl", "Shr"]):
    mod = "arith" if i < 5 else "bit"
    STD[f"core::ops::{mod}::{op}"] = str(100140 + i)
    STD[f"core::ops::{mod}::{op}Assign"] = str(100150 + i)
STD["core::ops::arith::Neg"], STD["core::ops::bit::Not"] = "100160", "100161"

def sig_info(self_ref, outlives):
    pairs = ", ".join(f'("{a}", "{b}")' for a, b in outlives)
    return f"{{ selfRef := {str(bool(self_ref)).lower()}, outlives := [{pairs}] }}"

class Crate:
    def __init__(self, path, env):
        self.d = json.load(open(path))
        self.name = path.split("/")[-1][:-5]
        self.idx, self.paths, self.env = self.d["index"], self.d["paths"], env
        self.ltmode, self.fresh_n, self.elided = "call", 0, "_e"

    def lt(self, name):
        """A lifetime token: resolved in `sig` mode, `.call`/`.static` otherwise."""
        if self.ltmode == "call": return ".caller" if name == "'static" else ".call"
        if name in (None, "'_"):
            if self.elided == "_out": return '(.named "_out")'
            self.fresh_n += 1
            name = f"{self.elided}{self.fresh_n}"
        return f'(.named "{name}")'

    def item(self, i): return self.idx.get(str(i))

    def path_of(self, i):
        p = self.paths.get(str(i))
        return p["path"] if p else None

    # ---- types -----------------------------------------------------------
    def ty(self, t, g):
        """g: dict generic name -> Lean term (already instantiated) or None."""
        if t is None: return ".unit"
        k, v = next(iter(t.items()))
        if k == "primitive":
            return "(" + {"u8": ".int .u8", "u16": ".int .u16", "u32": ".int .u32", "u64": ".int .u64",
                    "u128": ".int .u128", "usize": ".int .usize", "i8": ".int .i8", "i16": ".int .i16",
                    "i32": ".int .i32", "i64": ".int .i64", "i128": ".int .i128", "isize": ".int .isize",
                    "f16": ".float 16", "f32": ".float 32", "f64": ".float 64", "f128": ".float 128", "bool": ".bool", "char": ".char",
                    "str": ".str", "never": ".never"}.get(v, f'.other "{v}"') + ")"
            # parenthesize multi-token terms
        if k == "tuple": return ".unit" if not v else f"(.tuple [{', '.join(self.ty(x, g) for x in v)}])"
        if k == "slice": return f"(.slice {self.ty(v, g)})"
        if k == "array": return f"(.array {self.ty(v['type'], g)} 0)"
        if k == "borrowed_ref":
            return f"(.ref {'.excl' if v['is_mutable'] else '.shr'} {self.lt(v.get('lifetime'))} {self.ty(v['type'], g)})"
        if k == "raw_pointer":
            return f"(.rawPtr {'.excl' if v['is_mutable'] else '.shr'} {self.ty(v['type'], g)})"
        if k == "generic":
            if v in g: return g[v] if g[v] else f"(.param {list(g).index(v)} [{', '.join(self.bounds.get(v, []))}])"
            return '(.other "unknown generic")'
        if k == "resolved_path": return self.path(v, g)
        if k == "dyn_trait":
            auto = {"Send", "Sync", "Unpin", "UnwindSafe", "RefUnwindSafe"}
            names = [t["trait"]["path"].split("::")[-1] for t in v["traits"]]
            principal = next((t["trait"] for t in v["traits"]
                              if t["trait"]["path"].split("::")[-1] not in auto), None)
            if principal is None: return '(.other "dyn auto traits only")'
            send = "true" if "Send" in names else "false"
            lt = v.get("lifetime")
            bound = "" if lt in (None, "'static") else f" {self.lt(lt)}"
            return f"(.dyn {self.trait_id(principal, g)} {send}{bound})"
        if k == "impl_trait":
            for b in v:
                if "trait_bound" in b:
                    return f"(.implTrait {self.trait_id(b['trait_bound']['trait'], g)})"
            return '(.other "impl lifetime")'
        if k == "function_pointer":
            sig = v["sig"]
            ps, out = self.raw_sig([x[1] for x in sig["inputs"]], sig["output"], g)   # resolved when mapped
            return f"(.fnPtr [{', '.join(ps)}] {out})"
        if k == "qualified_path": return '(.assoc "projection")'
        return f'(.other "{k}")'

    def args(self, v):
        a = v.get("args") or {}
        ab = a.get("angle_bracketed") if isinstance(a, dict) else None
        return ab["args"] if ab else []

    def path(self, v, g):
        name = v["path"].split("::")[-1]
        tys = [self.ty(x["type"], g) for x in self.args(v) if "type" in x]
        lts = [self.lt(x["lifetime"]) for x in self.args(v) if "lifetime" in x]
        full = self.path_of(v["id"]) or []
        std = full[:1] in (["std"], ["core"], ["alloc"])
        if name == "String": return ".string"
        if name == "Vec" and tys: return f"(.vec {tys[0]})"
        if name == "Box" and tys: return f"(.boxed {tys[0]})"
        if name == "Option" and tys: return f"(.option {tys[0]})"
        if name == "Result":
            ok = tys[0] if tys else ".unit"
            err = tys[1] if len(tys) > 1 else f'(.adt {self.env.adt(f"{name}Error", None, False, False, "external")} [] [])'
            return f"(.result {ok} {err})"
        if std and tys:
            if name == "Cow": return f"(.cow {tys[0]})"
            if name == "Pin":
                if tys[0].startswith("(.ref "): return "(.pin " + tys[0][len("(.ref "):]
                return tys[0]                              # `Pin<Box<T>>`: see the module doc
            if name == "Poll": return f"(.poll {tys[0]})"
            if name in ("Arc", "Rc"): return f"(.rc {tys[0]})"
        if std and not tys:
            if name == "Path": return "(.path)"
            if name == "OsStr": return "(.osStr)"
            if name == "CStr": return "(.cStr)"
        local = self.item(v["id"])
        if local is not None and local.get("crate_id") == 0:
            inner = local.get("inner", {})
            kind = next(iter(inner), "struct")
            gen = inner.get(kind, {}).get("generics", {}).get("params", [])
            has_lt = any("lifetime" in p["kind"] for p in gen)
            copy = self.is_copy(v["id"])
            # `#[repr(C)]` / `#[repr(transparent)]` (not packed): Rust's layout is C's, so the
            # value can be held inline as Rust's own bytes, as a `Copy` type is
            reprc = any(isinstance(a, dict) and a.get("repr", {}).get("kind") in ("c", "transparent")
                        and not a["repr"].get("packed") for a in local.get("attrs") or [])
            if has_lt and not lts:          # elided in a path: one per lifetime parameter
                lts = [self.lt(None) for p in gen if "lifetime" in p["kind"]]
            aid = self.env.adt(f"{self.name}::{name}", kind, has_lt, copy, "local", reprc)
        else:
            aid = self.env.adt(f"ext::{'::'.join(self.path_of(v['id']) or [name])}", "struct", bool(lts), False, "external")
        return f"(.adt {aid} [{', '.join(lts)}] [{', '.join(tys)}])"

    def is_copy(self, i):
        it = self.item(i)
        if not it: return False
        k = next(iter(it.get("inner", {})), None)
        for imp in it["inner"].get(k, {}).get("impls", []) if k in ("struct", "enum", "union") else []:
            im = self.item(imp)
            if im and im["inner"]["impl"].get("trait") and im["inner"]["impl"]["trait"]["path"].split("::")[-1] == "Copy":
                return True
        return False

    def trait_id(self, tr, g=None):
        mode, self.ltmode = self.ltmode, "call"
        try: return self.trait_id_(tr, g)
        finally: self.ltmode = mode

    def trait_id_(self, tr, g=None):
        name = tr["path"].split("::")[-1]
        g = g or {}
        a = tr.get("args") or {}
        if name in FN_TRAITS and isinstance(a, dict) and "parenthesized" in a:
            par = a["parenthesized"]
            n0, self.fresh_n = self.fresh_n, 0          # names local to the closure's signature
            ps, out = self.raw_sig(par["inputs"], par.get("output"), g)
            self.fresh_n = n0
            recv = {"Fn": ".ref .shr", "FnMut": ".ref .excl", "FnOnce": ".value"}[name]
            key = f"{name}({', '.join(ps)}) -> {out}"
            return self.env.std_trait(key, [f'{{ name := "call", recv := {recv}, selfElides := false, '
                                            f'params := [{", ".join(ps)}], ret := {out} }}'], True)
        ab = a.get("angle_bracketed") if isinstance(a, dict) else None
        if name in ("Iterator", "DoubleEndedIterator", "ExactSizeIterator") and ab:
            for c in ab.get("constraints", []):
                if c.get("name") == "Item" and "equality" in (c.get("binding") or {}):
                    item = self.ty(c["binding"]["equality"]["type"], g)
                    return self.env.std_trait(f"Iterator<Item = {item}>",
                        [f'{{ name := "next", recv := .ref .excl, params := [], ret := (.option {item}) }}'], False)
        return self.env.trait(self, tr, name)

    def bound(self, b, g):
        if "trait_bound" not in b: return ".marker"            # lifetime bound
        tr = b["trait_bound"]["trait"]
        name = tr["path"].split("::")[-1]
        a = tr.get("args") or {}
        ab = a.get("angle_bracketed") if isinstance(a, dict) else None
        targs = [x["type"] for x in (ab["args"] if ab else []) if "type" in x]
        if name in FN_TRAITS: return f".tr {self.trait_id(tr, g)}"
        if name == "AsRef" and targs:
            t0 = targs[0]
            if t0.get("primitive") == "str" or "Path" in str(t0) or "OsStr" in str(t0): return ".asStr"
            if "slice" in t0: return ".asBytes"
        if name == "Into" and targs and "String" in str(targs[0]): return ".intoString"
        if name in ("Send", "Sync", "Copy", "Clone", "Debug", "Hash", "Eq", "PartialEq", "Ord",
                    "PartialOrd", "Default", "Sized", "Unpin"): return ".marker"
        return f".tr {self.trait_id(tr, g)}"

    # ---- functions ---------------------------------------------------------
    def generics(self, gen, outer):
        g = dict(outer)
        self.bounds = getattr(self, "bounds", {})
        for p in gen.get("params", []):
            if "type" in p["kind"]:
                if p["kind"]["type"].get("is_synthetic"): continue
                g[p["name"]] = None      # fn-level parameter: stays generic
        for p in gen.get("params", []):
            if "type" in p["kind"] and not p["kind"]["type"].get("is_synthetic"):
                self.bounds[p["name"]] = [self.bound(b, g) for b in p["kind"]["type"].get("bounds", [])]
        for w in gen.get("where_predicates", []):
            bp = w.get("bound_predicate")
            if bp and "generic" in bp["type"] and bp["type"]["generic"] in g:
                self.bounds.setdefault(bp["type"]["generic"], []).extend(self.bound(b, g) for b in bp["bounds"])
        return g

    def functions(self):
        """(kind, name, fn, outer): free functions, inherent methods, and the
        methods of trait impls for this crate's types (Proverb calls all three)."""
        out = []
        for i, it in self.idx.items():
            if it.get("crate_id") != 0 or "impl" not in it.get("inner", {}): continue
            im = it["inner"]["impl"]
            if im.get("blanket_impl") or im.get("is_synthetic"): continue
            kind = "inherent" if im.get("trait") is None else "trait impl"
            outer = {}
            for p in im["generics"].get("params", []):
                if "type" in p["kind"]: outer[p["name"]] = "(.int .u32)"   # representative instance
            self.ltmode, self.elided = "sig", "_i"
            self_ty = self.ty(im["for"], dict(outer))
            self.ltmode = "call"
            for m in im["items"]:
                mi = self.item(m)
                visible = mi and (mi.get("visibility") == "public" or kind == "trait impl")
                if visible and "function" in mi["inner"] \
                   and not any("hidden" in str(a) for a in mi.get("attrs", [])):
                    out.append((kind, mi["name"], mi["inner"]["function"], {**outer, "Self": self_ty, "__generics": im["generics"]}))
        for i, it in self.idx.items():
            if it.get("crate_id") == 0 and "function" in it.get("inner", {}) and str(i) in self.paths \
               and it.get("visibility") == "public":
                out.append(("fn", it["name"], it["inner"]["function"], {}))
        return out

    def sealed(self, it):
        """A supertrait nobody outside the crate can name."""
        return any("trait_bound" in b and (b["trait_bound"]["trait"]["path"].split("::")[-1].endswith(("Sealed", "Priv"))
                   or str(b["trait_bound"]["trait"]["id"]) not in self.paths)
                   for b in it["inner"]["trait"].get("bounds", []))

    def local_traits(self):
        """Public traits this crate defines: candidates for Proverb to implement.
        A sealed trait (a supertrait nobody outside the crate can name) is flagged:
        no other crate can implement it, Proverb included."""
        for i, it in self.idx.items():
            if it.get("crate_id") == 0 and "trait" in it.get("inner", {}) and it.get("visibility") == "public" \
               and str(i) in self.paths:
                sealed = self.sealed(it)
                yield it["name"], self.trait_id({"path": it["name"], "id": int(i)}), sealed

    def macros(self):
        n = 0
        for i, it in self.idx.items():
            inner = it.get("inner", {})
            if it.get("crate_id") == 0 and ("macro" in inner or "proc_macro" in inner) and str(i) in self.paths:
                n += 1
        return n

    @staticmethod
    def outlives(gen):
        for p in gen.get("params", []):
            for o in (p["kind"].get("lifetime") or {}).get("outlives", []): yield p["name"], o
        for w in gen.get("where_predicates", []):
            lp = w.get("lifetime_predicate")
            if lp:
                for o in lp.get("outlives", []): yield lp["lifetime"], o

    def raw_sig(self, ins, out, g):
        """Types of a signature with lifetime placeholders, built in `sig` mode."""
        mode, elided = self.ltmode, self.elided
        self.ltmode, self.elided = "sig", "_e"
        ps = [self.ty(t, g) for t in ins]
        self.elided = "_out"
        r = self.ty(out, g) if out is not None else ".unit"
        self.ltmode, self.elided = mode, elided
        return ps, r

    def sig(self, f, outer):
        outer = dict(outer)
        impl_gen = outer.pop("__generics", {})
        g = self.generics(f["generics"], outer)
        ins = f["sig"]["inputs"]
        ps, r = self.raw_sig([t for _, t in ins], f["sig"]["output"], g)
        is_method = bool(ins) and ins[0][0] == "self"
        return f"[{', '.join(ps)}]", r, sig_info(is_method and ps[0].startswith(("(.ref ", "(.pin ")),
                list(self.outlives(f["generics"])) + list(self.outlives(impl_gen)))

class Env:
    def __init__(self):
        self.adts, self.traits, self.trait_names = {}, {}, {}
        self.alias = {"std::error::Error": "core::error::Error", "std::fmt::Debug": "core::fmt::Debug",
                      "std::fmt::Display": "core::fmt::Display", "std::fmt::Write": "core::fmt::Write",
                      "std::hash::Hash": "core::hash::Hash", "std::hash::Hasher": "core::hash::Hasher",
                      "std::any::Any": "core::any::Any", "std::future::Future": "core::future::future::Future",
                      "serde::Serialize": "serde_core::ser::Serialize", "serde::Deserialize": "serde_core::de::Deserialize",
                      "serde::ser::Serialize": "serde_core::ser::Serialize", "serde::de::Deserialize": "serde_core::de::Deserialize"}

    def adt(self, key, kind, lts, copy, origin, reprc=False):
        k = (key, lts)
        if k not in self.adts:
            self.adts[k] = (len(self.adts), key, kind or "struct", lts, copy, reprc)
        return self.adts[k][0]
    def std_trait(self, key, methods, is_fn):
        """A trait the survey makes up: a closure signature, or `Iterator<Item = X>`."""
        if key in self.trait_names: return self.trait_names[key]
        tid = len(self.trait_names)
        self.trait_names[key] = tid
        self.traits[tid] = (key, methods, True, is_fn, [])
        return tid
    def trait(self, crate, tr, name):
        local = crate.item(tr["id"])
        is_local = local is not None and local.get("crate_id") == 0 and "trait" in local.get("inner", {})
        key = "::".join(crate.path_of(tr["id"]) or [crate.name, name])   # canonical path, local or not
        key = self.alias.get(key, key)
        if key in STD: return STD[key]                 # `Bridge.Std`
        if key in self.trait_names:
            tid = self.trait_names[key]
            if not (is_local and not self.traits[tid][2]): return tid
        else:
            tid = len(self.trait_names)
            self.trait_names[key] = tid
            self.traits[tid] = (key, None, False, False)
        methods = []
        if is_local:
            self.traits[tid] = (key, [], True, False, [])   # in progress: a method may name this trait
            tgen = local["inner"]["trait"].get("generics", {})
            outer = {"Self": "(.param 99 [])"}
            for gp in tgen.get("params", []):
                if "type" in gp["kind"]: outer[gp["name"]] = None     # trait type parameters: per instance
            supers = [crate.trait_id(b["trait_bound"]["trait"]) for b in local["inner"]["trait"].get("bounds", [])
                      if "trait_bound" in b and b["trait_bound"]["trait"]["path"].split("::")[-1] not in MARKERS]
            for m in local["inner"]["trait"]["items"]:
                mi = crate.item(m)
                if mi and "function" in mi["inner"]:
                    f = mi["inner"]["function"]
                    ins = f["sig"]["inputs"]
                    recv, self_ref = ".none", False
                    if ins and ins[0][0] == "self":
                        t0 = ins[0][1]
                        self_ref = "borrowed_ref" in t0
                        recv = (".ref .excl" if t0.get("borrowed_ref", {}).get("is_mutable") else ".ref .shr") \
                            if self_ref else ".value"
                    sized = any("Sized" in json.dumps(w.get("bound_predicate", {}).get("bounds", []))
                                and w.get("bound_predicate", {}).get("type") == {"generic": "Self"}
                                for w in f["generics"].get("where_predicates", []))
                    g = crate.generics(f["generics"], dict(outer))
                    own = [p for p in f["generics"].get("params", []) if "type" in p["kind"]]
                    synthetic = any(p["kind"]["type"].get("is_synthetic") for p in own)
                    # the method's own type parameters, for the model's erasure (none if one is `impl Tr`)
                    tparams = [] if synthetic else [list(g).index(p["name"]) for p in own]
                    raw_ps, raw_r = crate.raw_sig([t for _, t in ins], f["sig"]["output"], g)
                    recv_lt = ".call"
                    if recv != ".none":
                        if raw_ps[0].startswith(("(.ref ", "(.pin ")):    # `self: Pin<&mut Self>` too
                            recv = ".ref .excl" if raw_ps[0].split()[1] == ".excl" else ".ref .shr"
                            recv_lt = re.match(r"\(\.\w+ \.\w+ (\(\.named \"[^\"]*\"\)|\.\w+)", raw_ps[0]).group(1)
                        raw_ps = raw_ps[1:]
                    methods.append(f'{{ name := "{mi["name"]}", recv := {recv}, recvLt := {recv_lt}, '
                                   f'params := [{", ".join(raw_ps)}], ret := {raw_r}, generic := {str(bool(own)).lower()}, '
                                   f'tparams := {tparams}, provided := {str(bool(f.get("has_body"))).lower()}, '
                                   f'sizedOnly := {str(sized).lower()} }}')
            self.traits[tid] = (key, methods, True, False, supers, crate.sealed(local))
        return tid

def lean_str(x):
    return x.replace("\\", "\\\\").replace('"', "'")

def main():
    out, files = sys.argv[1], sys.argv[2:]
    env = Env()
    rows, trows, macros = [], [], []
    for f in files:
        c = Crate(f, env)
        for kind, name, fn, outer in c.functions():
            ps, r, info = c.sig(fn, outer)
            if fn.get("header", {}).get("is_unsafe"): kind += " unsafe"
            rows.append(f'⟨"{c.name}", "{lean_str(name)}", {info}, {ps}, {r}, "{kind}"⟩')
        for name, tid, sealed in c.local_traits():
            trows.append(f'("{c.name}", "{lean_str(name)}", {tid}, {str(sealed).lower()})')
        macros.append(f'("{c.name}", {c.macros()})')
    adts = ",\n    ".join(
        f'({i}, {{ name := "{lean_str(key)}", kind := {".enum_" if kind == "enum" else ".union_" if kind == "union" else ".struct_"}, '
        f'variants := [], lifetimes := {str(lts).lower()}, copy := {str(copy).lower()}, '
        f'needsDrop := {str(not copy).lower()}, reprC := {str(reprc).lower()}, size := 8, align := 8 }})'
        for (key, lts), (i, key, kind, lts, copy, reprc) in ((k, v) for k, v in env.adts.items()))
    traits = ",\n    ".join(
        f'({tid}, {{ name := "{lean_str(name)}", isFn := {str(isfn).lower()}, methods := [{", ".join(ms)}], '
        f'supers := [{", ".join(str(x) for x in sup)}], sealed := {str(sealed).lower()} }})'
        for tid, (name, ms, known, isfn, *rest) in env.traits.items() if known
        for sup, sealed in [(rest[0] if rest else [], rest[1] if len(rest) > 1 else False)])
    chunk = 150
    parts = [rows[i:i + chunk] for i in range(0, len(rows), chunk)]
    defs = "\n".join(
        f"def rows{k} : List Row := [\n  " + ",\n  ".join(p) + "]\n"
        for k, p in enumerate(parts))
    with open(out, "w") as fh:
        fh.write(f"""import Bridge
open Bridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Survey

/-- A public function as rustdoc reports it: lifetimes by name, resolved by `mapFn`. -/
structure Row where
  crate_ : String
  name : String
  info : SigInfo
  ps : List RTy
  ret : RTy
  kind : String           -- "fn", "inherent", "trait impl"; " unsafe" appended for an `unsafe fn`

def E : Env where
  adts := [
    {adts}]
  traits := [
    {traits}]
  -- the notes choose nothing: `Env.strat` makes `Copy` and `#[repr(C)]` types inline

{defs}
def rows : List Row :=
  {" ++ ".join(f"rows{k}" for k in range(len(parts))) or "[]"}

/-- Public traits each crate defines: (crate, trait, id in `E`). -/
def traitRows : List (String × String × Nat × Bool) := [
  {(','+chr(10)+'  ').join(trows)}]

/-- Exported macros (`macro_rules!` and procedural) per crate. -/
def macroRows : List (String × Nat) := [
  {(','+chr(10)+'  ').join(macros)}]

end Survey
""")
    print(f"{len(rows)} functions, {len(trows)} traits defined, {sum(int(m.split(', ')[1][:-1]) for m in macros)} macros, "
          f"{len(env.adts)} types, {len(env.traits)} traits", file=sys.stderr)

if __name__ == "__main__":
    main()
