#!/usr/bin/env python3
"""Turn rustdoc JSON into Lean terms of the bridge model, so the model itself
classifies every public function of real crates.

    survey.py out.lean crate1.json crate2.json ...

Estimation choices (not bridge rules):
* impl-level type parameters (`impl<K, V> IndexMap<K, V>`) are instantiated at
  `u32`, standing for "some bridged type the program uses";
* a local type that implements `Copy` is inline, everything else boxed;
* external types are opaque; they carry lifetimes if a use passes one.

Lifetimes follow Rust's elision rules: an elided result lifetime is `self`'s,
or the one input lifetime. Then a lifetime used once, as the outer reference of
a parameter, is `.call` (a mode); `'static`, and a lifetime only the result
mentions, is `.caller` (the caller picks it); every other lifetime
is a signature key `.key i`. Lifetimes related by an outlives bound
(`'a: 'b`, from the fn or its impl) share one key: the library has no
outlives relation, and one key is the stricter choice. Inside closures, fn pointers and trait methods
lifetimes are resolved the same way, per signature: they are higher-ranked,
so a key there is fresh for each call.
"""
import json, re, sys

FN_TRAITS = {"Fn", "FnMut", "FnOnce"}
MARKERS = {"Send", "Sync", "Copy", "Sized", "Unpin", "UnwindSafe", "RefUnwindSafe"}
CONVERT = {"AsRef", "Into", "Borrow", "ToString", "Display", "IntoIterator", "Iterator",
           "RangeBounds", "SliceIndex", "Pattern", "Replacer", "Hash", "Eq", "PartialEq", "Ord",
           "PartialOrd", "Clone", "Copy", "Debug", "Default", "Send", "Sync", "Sized",
           "Serialize", "Deserialize", "DeserializeOwned", "Equivalent", "BuildHasher", "Write",
           "Read", "Error", "FromStr", "TimeZone", "Offset"}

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
            if self.elided == "_out": return "⟪_out⟫"
            self.fresh_n += 1
            name = f"{self.elided}{self.fresh_n}"
        return f"⟪{name}⟫"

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
            ps, out = self.resolve(*self.raw_sig([x[1] for x in sig["inputs"]], sig["output"], g), False)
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
        if name == "String": return ".string"
        if name == "Vec" and tys: return f"(.vec {tys[0]})"
        if name == "Box" and tys: return f"(.boxed {tys[0]})"
        if name == "Option" and tys: return f"(.option {tys[0]})"
        if name == "Result":
            ok = tys[0] if tys else ".unit"
            err = tys[1] if len(tys) > 1 else f'(.adt {self.env.adt(f"{name}Error", None, False, False, "external")} [] [])'
            return f"(.result {ok} {err})"
        # Cow crosses by `into_owned()`: a copy when it borrows, so its lifetime never crosses
        if name == "Cow":
            if tys == ["(.str)"]: return ".cowStr"
            if tys and tys[0].startswith("(.slice "): return f"(.vec {tys[0][len('(.slice '):-1]})"
            return f'(.adt {self.env.adt("ext::Cow::Owned", "struct", False, False, "external")} [] [])'
        # P: `Pin<&mut T>` is `&mut T` on a handle the shim keeps pinned; `Pin<Box<T>>` is `Box<T>`
        if name == "Pin" and tys:
            return tys[0]
        # `Poll<T>` is shaped like `Option<T>`: `Pending` or `Ready(T)`
        if name == "Poll" and tys: return f"(.option {tys[0]})"
        # `Arc<dyn Tr>` / `Rc<dyn Tr>` cross like `Box<dyn Tr>`: the shim wraps the proxy
        if name in ("Arc", "Rc") and tys and tys[0].startswith("(.dyn "): return f"(.boxed {tys[0]})"
        # std's own unsized types: `Path`/`OsStr` as `str` (Unix, UTF-8 assumed), `CStr` as bytes
        full = self.path_of(v["id"]) or []
        if full[:1] in (["std"], ["core"], ["alloc"]):
            if name in ("Path", "OsStr") and not tys: return "(.str)"
            if name == "CStr" and not tys: return "(.slice (.int .u8))"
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
            ps, out = self.resolve(*self.raw_sig(par["inputs"], par.get("output"), g), False)
            recv = {"Fn": ".ref .shr", "FnMut": ".ref .excl", "FnOnce": ".value"}[name]
            key = f"{name}({', '.join(ps)}) -> {out}"
            return self.env.std_trait(key, [f'{{ name := "call", recv := {recv}, params := [{", ".join(ps)}], ret := {out} }}'], True)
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

    def erasable(self, f):
        """E2: generic parameters of a method that appear only as `&T` / `&mut T` in
        its inputs, never in its result, with one non-marker trait bound: the shim
        passes them as `&dyn Bound`. Returns name -> `(.dyn tid false)`."""
        out = {}
        params = [p for p in f["generics"].get("params", []) if "type" in p["kind"]
                  and not p["kind"]["type"].get("is_synthetic")]
        def uses(t, name, under_ref=False):
            if isinstance(t, dict):
                if t.get("generic") == name: return ["ref" if under_ref else "bare"]
                if "borrowed_ref" in t:
                    return uses(t["borrowed_ref"]["type"], name, True)
                return [u for x in t.values() for u in uses(x, name)]
            if isinstance(t, list): return [u for x in t for u in uses(x, name)]
            return []
        for p in params:
            n = p["name"]
            u_in = uses([t for _, t in f["sig"]["inputs"]], n)
            u_out = uses(f["sig"]["output"], n)
            bounds = [b for b in p["kind"]["type"].get("bounds", []) if "trait_bound" in b
                      and b["trait_bound"]["trait"]["path"].split("::")[-1] not in MARKERS]
            if u_in and all(x == "ref" for x in u_in) and not u_out and len(bounds) == 1 \
               and not (b0 := bounds[0]["trait_bound"]["trait"]["path"].split("::")[-1]) in FN_TRAITS:
                out[n] = f"(.dyn {self.trait_id(bounds[0]['trait_bound']['trait'])} false)"
        return out

    def local_traits(self):
        """Public traits this crate defines: candidates for Proverb to implement.
        A sealed trait (a supertrait nobody outside the crate can name) is flagged:
        no other crate can implement it, Proverb included."""
        for i, it in self.idx.items():
            if it.get("crate_id") == 0 and "trait" in it.get("inner", {}) and it.get("visibility") == "public" \
               and str(i) in self.paths:
                sealed = any("trait_bound" in b and (b["trait_bound"]["trait"]["path"].split("::")[-1].endswith(("Sealed", "Priv"))
                             or str(b["trait_bound"]["trait"]["id"]) not in self.paths)
                             for b in it["inner"]["trait"].get("bounds", []))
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

    def resolve(self, ps, r, self_ref, outlives=()):
        """Elision, outlives merging, then call / key / caller (see the module doc).
        `self_ref`: ps[0] is a `&self` whose lifetime the result's elided one takes."""
        tok = re.compile(r"⟪([^⟫]*)⟫")
        inputs = list(dict.fromkeys(tok.findall(" ".join(ps))))
        out = None
        if self_ref:
            m = re.match(r"\(\.ref \.\w+ ⟪([^⟫]*)⟫", ps[0]); out = m and m.group(1)
        elif len(inputs) == 1:
            out = inputs[0]
        r = r.replace("⟪_out⟫", f"⟪{out}⟫" if out else ".call")
        parent = {}
        def find(x):
            while parent.get(x, x) != x: x = parent[x]
            return x
        for a, b in outlives:
            if "'static" not in (a, b): parent[find(a)] = find(b)
        merge = lambda t: tok.sub(lambda m: f"⟪{find(m.group(1))}⟫", t)
        ps, r = [merge(p) for p in ps], merge(r)
        inputs_merged = set(tok.findall(" ".join(ps)))
        count = {}
        for n in tok.findall(" ".join(ps) + " " + r): count[n] = count.get(n, 0) + 1
        top = {m.group(1) for p in ps if (m := re.match(r"\(\.ref \.\w+ ⟪([^⟫]*)⟫", p))}
        keys = {}
        def res(m):
            n = m.group(1)
            if n == "'static" or n not in inputs_merged: return ".caller"   # the caller's choice
            if count[n] == 1 and n in top: return ".call"
            keys.setdefault(n, len(keys))
            return f"(.key {keys[n]})"
        return [tok.sub(res, p) for p in ps], tok.sub(res, r)

    def sig(self, f, outer):
        outer = dict(outer)
        impl_gen = outer.pop("__generics", {})
        g = self.generics(f["generics"], outer)
        ins = f["sig"]["inputs"]
        ps, r = self.raw_sig([t for _, t in ins], f["sig"]["output"], g)
        is_method = bool(ins) and ins[0][0] == "self"
        ps, r = self.resolve(ps, r, is_method and ps[0].startswith("(.ref "),
                             list(self.outlives(f["generics"])) + list(self.outlives(impl_gen)))
        return f"[{', '.join(ps)}]", r, is_method

class Env:
    def __init__(self):
        self.adts, self.traits, self.trait_names = {}, {}, {}
        self.alias = {"std::error::Error": "core::error::Error", "std::fmt::Debug": "core::fmt::Debug",
                      "std::fmt::Display": "core::fmt::Display", "std::fmt::Write": "core::fmt::Write",
                      "std::hash::Hash": "core::hash::Hash", "std::hash::Hasher": "core::hash::Hasher",
                      "std::any::Any": "core::any::Any", "std::future::Future": "core::future::future::Future",
                      "serde::Serialize": "serde_core::ser::Serialize", "serde::Deserialize": "serde_core::de::Deserialize",
                      "serde::ser::Serialize": "serde_core::ser::Serialize", "serde::de::Deserialize": "serde_core::de::Deserialize"}
        self.std_table()

    def std_table(self):
        """The std (and serde) traits bridged signatures use most, as rustdoc would report them.
        `Self` is the instance, `.param 99`; required methods only, plus non-generic defaults."""
        a = lambda path: self.adt("ext::" + path, "struct", False, False, "external")
        fmt_res = f"(.result .unit (.adt {a('core::fmt::Error')} [] []))"
        io_res = lambda t: f"(.result {t} (.adt {a('std::io::error::Error')} [] []))"
        formatter = f"(.ref .excl .call (.adt {a('core::fmt::Formatter')} [] []))"
        m = lambda name, recv, ps, ret, **kw: ("{ name := \"%s\", recv := %s, params := [%s], ret := %s%s }"
            % (name, recv, ", ".join(ps), ret, "".join(f", {k} := {v}" for k, v in kw.items())))
        table = {
            "core::fmt::Debug": [m("fmt", ".ref .shr", [formatter], fmt_res)],
            "core::fmt::Display": [m("fmt", ".ref .shr", [formatter], fmt_res)],
            "core::fmt::Write": [m("write_str", ".ref .excl", ["(.ref .shr .call .str)"], fmt_res)],
            "core::hash::Hasher": [m("finish", ".ref .shr", [], "(.int .u64)"),
                                   m("write", ".ref .excl", ["(.ref .shr .call (.slice (.int .u8)))"], ".unit")],
            "std::io::Read": [m("read", ".ref .excl", ["(.ref .excl .call (.slice (.int .u8)))"], io_res("(.int .usize)"))],
            "std::io::Write": [m("write", ".ref .excl", ["(.ref .shr .call (.slice (.int .u8)))"], io_res("(.int .usize)")),
                               m("flush", ".ref .excl", [], io_res(".unit"))],
            "core::any::Any": [m("type_id", ".ref .shr", [], f"(.adt {a('core::any::TypeId')} [] [])")],
            "core::future::future::Future": [m("poll", ".ref .excl", [f"(.ref .excl .call (.adt {a('core::task::Context')} [] []))"],
                                                "(.option (.param 98 []))")],
            "core::iter::traits::collect::IntoIterator": [m("into_iter", ".value", [], "(.param 98 [])")],
            "core::ops::range::RangeBounds": [m("start_bound", ".ref .shr", [], "(.option (.ref .shr (.key 0) (.param 97 [])))", recvLt="(.key 0)"),
                                              m("end_bound", ".ref .shr", [], "(.option (.ref .shr (.key 0) (.param 97 [])))", recvLt="(.key 0)")],
            "core::convert::AsRef": [m("as_ref", ".ref .shr", [], "(.ref .shr (.key 0) (.param 97 []))", recvLt="(.key 0)")],
            "core::convert::Into": [m("into", ".value", [], "(.param 97 [])")],
            "core::clone::Clone": [m("clone", ".ref .shr", [], "(.param 99 [])")],
            "core::default::Default": [m("default", ".none", [], "(.param 99 [])")],
            "core::cmp::PartialEq": [m("eq", ".ref .shr", ["(.ref .shr .call (.param 99 []))"], ".bool")],
            "core::cmp::Eq": [],
            "core::cmp::PartialOrd": [m("partial_cmp", ".ref .shr", ["(.ref .shr .call (.param 99 []))"],
                                         f"(.option (.adt {a('core::cmp::Ordering')} [] []))")],
            "core::cmp::Ord": [m("cmp", ".ref .shr", ["(.ref .shr .call (.param 99 []))"], f"(.adt {a('core::cmp::Ordering')} [] [])")],
            "core::iter::traits::iterator::Iterator": [m("next", ".ref .excl", [], "(.option (.param 98 []))")],
            "core::iter::traits::double_ended::DoubleEndedIterator": [m("next_back", ".ref .excl", [], "(.option (.param 98 []))")],
            "core::iter::traits::exact_size::ExactSizeIterator": [],
            "core::ops::deref::Deref": [m("deref", ".ref .shr", [], "(.ref .shr (.key 0) (.param 98 []))", recvLt="(.key 0)")],
            "core::ops::deref::DerefMut": [m("deref_mut", ".ref .excl", [], "(.ref .excl (.key 0) (.param 98 []))", recvLt="(.key 0)")],
            "core::convert::AsMut": [m("as_mut", ".ref .excl", [], "(.ref .excl (.key 0) (.param 97 []))", recvLt="(.key 0)")],
            "core::borrow::Borrow": [m("borrow", ".ref .shr", [], "(.ref .shr (.key 0) (.param 97 []))", recvLt="(.key 0)")],
            "core::convert::From": [m("from", ".none", ["(.param 97 [])"], "(.param 99 [])")],
            "core::str::traits::FromStr": [m("from_str", ".none", ["(.ref .shr .call .str)"], "(.result (.param 99 []) (.param 98 []))")],
            "std::io::BufRead": [m("fill_buf", ".ref .excl", [], io_res("(.ref .shr (.key 0) (.slice (.int .u8)))"), recvLt="(.key 0)"),
                                 m("consume", ".ref .excl", ["(.int .usize)"], ".unit")],
            "std::io::Seek": [m("seek", ".ref .excl", [f"(.adt {a('std::io::SeekFrom')} [] [])"], io_res("(.int .u64)"))],
            "alloc::borrow::ToOwned": [m("to_owned", ".ref .shr", [], "(.param 98 [])")],
            "core::borrow::BorrowMut": [m("borrow_mut", ".ref .excl", [], "(.ref .excl (.key 0) (.param 97 []))", recvLt="(.key 0)")],
            "core::convert::TryFrom": [m("try_from", ".none", ["(.param 97 [])"], "(.result (.param 99 []) (.param 98 []))")],
            "core::ops::index::Index": [m("index", ".ref .shr", ["(.param 97 [])"], "(.ref .shr (.key 0) (.param 98 []))", recvLt="(.key 0)")],
            "core::ops::index::IndexMut": [m("index_mut", ".ref .excl", ["(.param 97 [])"], "(.ref .excl (.key 0) (.param 98 []))", recvLt="(.key 0)")],
            # serde's core traits: generic methods taking the serializer by value (the wall)
            "serde_core::ser::Serialize": [m("serialize", ".ref .shr", ["(.param 96 [])"], "(.param 95 [])", generic="true")],
            "serde_core::de::Deserialize": [m("deserialize", ".none", ["(.param 96 [])"], "(.param 99 [])", generic="true")],
        }
        # operators: `a + b` is `Add::add(a, b)`, by value; `Rhs` and `Output` per instance
        for mod, ops in {"arith": ["Add", "Sub", "Mul", "Div", "Rem"], "bit": ["BitAnd", "BitOr", "BitXor", "Shl", "Shr"]}.items():
            for op in ops:
                fn = {"BitAnd": "bitand", "BitOr": "bitor", "BitXor": "bitxor"}.get(op, op.lower())
                table[f"core::ops::{mod}::{op}"] = [m(fn, ".value", ["(.param 97 [])"], "(.param 98 [])")]
                table[f"core::ops::{mod}::{op}Assign"] = [m(fn + "_assign", ".ref .excl", ["(.param 97 [])"], ".unit")]
        table["core::ops::arith::Neg"] = [m("neg", ".value", [], "(.param 98 [])")]
        table["core::ops::bit::Not"] = [m("not", ".value", [], "(.param 98 [])")]
        supers = {"core::error::Error": ["core::fmt::Debug", "core::fmt::Display"]}
        for key, ms in table.items():
            self.std_trait(key, ms, False)
        for key, sup in supers.items():
            tid = len(self.trait_names); self.trait_names[key] = tid
            self.traits[tid] = (key, [], True, False, [self.trait_names[x] for x in sup])
        # E2 erasure for Hash::hash<H: Hasher>(&self, state: &mut H)
        hasher = self.trait_names["core::hash::Hasher"]
        self.std_trait("core::hash::Hash", [m("hash", ".ref .shr", [f"(.ref .excl .call (.dyn {hasher} false))"], ".unit")], False)
    def adt(self, key, kind, lts, copy, origin, reprc=False):
        k = (key, lts)
        if k not in self.adts:
            self.adts[k] = (len(self.adts), key, kind or "struct", lts, copy, reprc)
        return self.adts[k][0]
    def std_trait(self, key, methods, is_fn):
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
                    if sized and f.get("has_body"): continue        # not in Rust's vtable; keeps its default
                    g = crate.generics(f["generics"], dict(outer))
                    for gname, dyn in crate.erasable(f).items(): g[gname] = dyn   # E2: `&mut H` -> `&mut dyn Hasher`
                    gen = any("type" in p["kind"] and p["name"] not in crate.erasable(f)
                              for p in f["generics"].get("params", []))
                    raw_ps, raw_r = crate.raw_sig([t for _, t in ins], f["sig"]["output"], g)
                    if recv != ".none" and raw_ps[0].startswith("(.ref "):       # `self: Pin<&mut Self>` too
                        self_ref = True
                        recv = ".ref .excl" if raw_ps[0].startswith("(.ref .excl") else ".ref .shr"
                    all_ps, r = crate.resolve(raw_ps, raw_r, self_ref, list(crate.outlives(f["generics"])))
                    recv_lt = ".call"
                    if recv != ".none":
                        m0 = re.match(r"\(\.ref \.\w+ (\.call|\.caller|\(\.key \d+\))", all_ps[0])
                        recv_lt = m0.group(1) if m0 else ".call"
                        all_ps = all_ps[1:]
                    methods.append(f'{{ name := "{mi["name"]}", recv := {recv}, recvLt := {recv_lt}, '
                                   f'params := [{", ".join(all_ps)}], ret := {r}, generic := {str(gen).lower()}, '
                                   f'provided := {str(bool(f.get("has_body"))).lower()} }}')
            self.traits[tid] = (key, methods, True, False, supers)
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
            ps, r, _ = c.sig(fn, outer)
            if fn.get("header", {}).get("is_unsafe"): kind += " unsafe"
            rows.append(f'("{c.name}", "{lean_str(name)}", {ps}, {r}, "{kind}")')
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
        f'supers := [{", ".join(str(x) for x in sup)}] }})'
        for tid, (name, ms, known, isfn, *rest) in env.traits.items() if known
        for sup in [rest[0] if rest else []])
    copy_ids = [str(i) for (i, key, kind, lts, copy, reprc) in env.adts.values() if copy or reprc]
    chunk = 150
    parts = [rows[i:i + chunk] for i in range(0, len(rows), chunk)]
    defs = "\n".join(
        f"def rows{k} : List (String × String × List RTy × RTy × String) := [\n  " + ",\n  ".join(p) + "]\n"
        for k, p in enumerate(parts))
    with open(out, "w") as fh:
        fh.write(f"""import Bridge
open Bridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Survey

def E : Env where
  adts := [
    {adts}]
  traits := [
    {traits}]
  strategy := fun id => if id ∈ ([{', '.join(copy_ids)}] : List Nat) then .inline else .boxed

{defs}
def rows : List (String × String × List RTy × RTy × String) :=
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
