#!/usr/bin/env python3
"""Spike: generate a Rust shim crate and a Proverb bridge module from bridge.toml.

    bridgegen.py <bridge.toml>            generate + build the shim, print link inputs

The spec lists Rust crates, the Rust types Proverb will hold (boxed or inline),
Rust functions with their Rust signatures, Proverb callbacks Rust may call, and
optional hand-written Rust adapters. Signatures name declared bridge types by
their Proverb names; everything else is a Rust type the mapping rules know.

Nothing here runs during a Proverb build: the generated `bridge.prvb` is source
the Proverb compiler type-checks like any other module, and the shim is an
ordinary cargo build whose output is linked in.
"""
import hashlib, json, os, re, subprocess, sys, tomllib
from dataclasses import dataclass, field

# --------------------------------------------------------------------------
# Signature parsing: a small Rust type grammar.

@dataclass(frozen=True)
class T:
    kind: str            # prim | str | slice | ref | named | option | result | string | fn | unit | cow
    args: tuple = ()
    mut: bool = False
    name: str = ""

def parse_type(s, i=0):
    def ws(i):
        while i < len(s) and s[i] == " ": i += 1
        return i
    i = ws(i)
    if s.startswith("&", i):
        i = ws(i + 1)
        mut = s.startswith("mut ", i)
        if mut: i = ws(i + 4)
        if s.startswith("[", i):
            inner, i = parse_type(s, i + 1); i = ws(i); assert s[i] == "]", s; i += 1
            return T("slice", (inner,), mut), i
        if s.startswith("str", i) and not s[i + 3:i + 4].isalnum():
            return T("str", (), False), i + 3
        inner, i = parse_type(s, i)
        return T("ref", (inner,), mut), i
    if s.startswith("()", i): return T("unit"), i + 2
    m = re.compile(r"[A-Za-z_][A-Za-z0-9_]*").match(s, i)
    assert m, f"cannot parse type at {s[i:]!r}"
    name, i = m.group(0), m.end()
    args = []
    if s.startswith("<", i):
        i += 1
        while True:
            a, i = parse_type(s, i); args.append(a); i = ws(i)
            if s[i] == ",": i += 1; continue
            assert s[i] == ">", s; i += 1; break
    if name in PRIMS: return T("prim", name=name), i
    if name == "Option": return T("option", tuple(args)), i
    if name == "Result": return T("result", tuple(args)), i
    if name == "String": return T("string"), i
    if name == "Cow": return T("cow"), i        # Cow<str>: converted to an owned String
    return T("named", tuple(args), name=name), i

def parse_sig(sig):
    m = re.fullmatch(r"\s*fn\s*\((.*)\)\s*(?:->\s*(.+?))?\s*", sig)
    assert m, f"bad signature {sig!r}"
    params, depth, cur = [], 0, ""
    for ch in m.group(1):
        if ch == "<" or ch == "[": depth += 1
        if ch == ">" or ch == "]": depth -= 1
        if ch == "," and depth == 0: params.append(cur); cur = ""
        else: cur += ch
    if cur.strip(): params.append(cur)
    ps = [parse_type(p)[0] for p in params]
    ret = parse_type(m.group(2))[0] if m.group(2) else T("unit")
    return ps, ret

PRIMS = {"u8": "u8", "u16": "u16", "u32": "u32", "u64": "u64", "i32": "i32", "i64": "i64",
         "bool": "bool", "usize": "u32"}   # usize crosses as u32, checked: Proverb slices use u32 lengths

# --------------------------------------------------------------------------

class BridgeError(Exception): pass

@dataclass
class TypeDecl:
    name: str
    rust: str
    repr: str = "boxed"          # boxed | inline
    copy: bool = False
    size: int = 0
    align: int = 0
    needs_drop: bool = True
    line: int = 0

class Gen:
    def __init__(self, spec_path):
        self.spec_path = os.path.abspath(spec_path)
        self.root = os.path.dirname(self.spec_path)
        raw = open(spec_path, "rb").read()
        self.spec = tomllib.loads(raw.decode())
        self.lines = raw.decode().splitlines()
        out = self.spec.get("output", {})
        self.shim_dir = os.path.join(self.root, out.get("shim", "shim"))
        self.prvb_path = os.path.join(self.root, out.get("proverb", "bridge.prvb"))
        self.types = {}
        for name, t in self.spec.get("types", {}).items():
            self.types[name] = TypeDecl(name, t["rust"], t.get("repr", "boxed"), t.get("copy", False),
                                        line=self.line_of(f"{name} ="))
        self.enums = {}       # proverb enum name -> (variants [(name, T|None)])
        self.rust_items = []  # (kind, text, spec line)
        self.prvb_imports, self.prvb_impls, self.prvb_free = [], {}, []
        self.uses_rstring = self.uses_fn = False

    def line_of(self, needle):
        for i, l in enumerate(self.lines):
            if l.strip().startswith(needle): return i + 1
        return 0

    # ---------------- Proverb-side and Rust-side names for a type
    def pv(self, t):
        k = t.kind
        if k == "prim": return PRIMS[t.name]
        if k == "unit": return "()"
        if k == "named":
            if t.name == "FnU32": self.uses_fn = True; return "FnU32"
            if t.name not in self.types: raise BridgeError(f"unknown bridge type {t.name}")
            return t.name
        if k in ("string", "cow"): self.uses_rstring = True; return "RString"
        if k == "option":
            inner = t.args[0]
            if inner.kind == "ref":     # Option<&T> for a Copy scalar: copied out
                if inner.args[0].kind != "prim": raise BridgeError("Option<&T> needs an adapter unless T is a scalar")
                inner = inner.args[0]
            name = f"Opt_{self.pv(inner)}"
            self.enums[name] = [("None", None), ("Some", inner)]
            return name
        if k == "result":
            a, b = t.args
            name = f"Res_{self.pv(a)}_{self.pv(b)}".replace("()", "Unit")
            self.enums[name] = [("Ok", a), ("Err", b)]
            return name
        raise BridgeError(f"type {t} has no Proverb mapping; write an adapter")

    def rs(self, t):
        """The Rust type of a value in the Rust world."""
        k = t.kind
        if k == "prim": return t.name
        if k == "unit": return "()"
        if k == "named":
            if t.name == "FnU32": return "Box<dyn Fn(u32) -> u32>"
            return self.types[t.name].rust
        if k == "string": return "String"
        if k == "cow": return "std::borrow::Cow<'_, str>"
        if k == "str": return "&str"
        if k == "slice": return f"&{'mut ' if t.mut else ''}[{self.rs(t.args[0])}]"
        if k == "ref": return f"&{'mut ' if t.mut else ''}{self.rs(t.args[0])}"
        if k == "option": return f"Option<{self.rs(t.args[0])}>"
        if k == "result": return f"Result<{self.rs(t.args[0])}, {self.rs(t.args[1])}>"
        raise BridgeError(str(t))

    def mirror(self, t):
        """The C-ABI mirror type the shim uses for a by-value Proverb value."""
        k = t.kind
        if k == "prim": return PRIMS[t.name]
        if k == "named": return f"Pv_{self.pv(t)}"
        if k in ("string", "cow"): return "Pv_RString"
        if k in ("option", "result"): return f"Pv_{self.pv(t)}"
        raise BridgeError(str(t))

    def linear(self, t):
        if t.kind == "named":
            if t.name == "FnU32": return True
            d = self.types[t.name]
            return d.repr == "boxed" or d.needs_drop
        if t.kind in ("string", "cow"): return True
        if t.kind in ("option", "result"):
            return any(self.linear(a if a.kind != "ref" else a.args[0]) for a in t.args)
        return False

    # ---------------- conversions (Rust expressions)
    def to_rust(self, t, expr):
        """C-ABI parameter `expr` -> Rust argument value."""
        k = t.kind
        if k == "prim": return expr if t.name != "usize" else f"({expr} as usize)"
        if k == "str": return f"rt::as_str({expr})"
        if k == "slice": return f"rt::as_{'mut_' if t.mut else ''}slice({expr})"
        if k == "ref":
            inner = t.args[0]
            if inner.kind == "prim": return f"&{'mut ' if t.mut else ''}*{expr}"
            if inner.kind == "named":
                d = self.decl(inner)
                if d is None: return f"&{'mut ' if t.mut else ''}*(*{expr}).0"   # FnU32
                if d.repr == "boxed": return f"&{'mut ' if t.mut else ''}*(*{expr}).0"
                return f"&{'mut ' if t.mut else ''}*({expr} as *{'mut' if t.mut else 'const'} {self.mirror(inner)} as *{'mut' if t.mut else 'const'} {d.rust})"
            raise BridgeError(f"reference to {inner} needs an adapter")
        if k == "named":
            d = self.decl(t)
            if d is None or d.repr == "boxed": return f"*Box::from_raw({expr}.0)"
            return f"core::ptr::read(&{expr} as *const {self.mirror(t)} as *const {d.rust})"
        raise BridgeError(f"cannot pass {t} into Rust; write an adapter")

    def from_rust(self, t, expr):
        """Rust value `expr` (of type rs(t)) -> C-ABI mirror value."""
        k = t.kind
        if k == "prim":
            if t.name == "usize": return f"rt::len_u32({expr})"
            return expr
        if k == "unit": return expr
        if k == "named":
            d = self.decl(t)
            if d is None or d.repr == "boxed": return f"{self.mirror(t)}(Box::into_raw(Box::new({expr})))"
            return f"rt::to_inline::<_, {self.mirror(t)}>({expr})"
        if k == "string": return f"Pv_RString(Box::into_raw(Box::new({expr})))"
        if k == "cow": return f"Pv_RString(Box::into_raw(Box::new(({expr}).into_owned())))"
        if k == "option":
            inner = t.args[0]
            copied = ""
            if inner.kind == "ref": inner, copied = inner.args[0], ".copied()"
            m = self.mirror(t)
            return (f"match ({expr}){copied} {{ None => {m} {{ tag: 0, payload: {m}_U {{ none: () }} }}, "
                    f"Some(v) => {m} {{ tag: 1, payload: {m}_U {{ some: {self.from_rust(inner, 'v')} }} }} }}")
        if k == "result":
            a, b = t.args; m = self.mirror(t)
            return (f"match {expr} {{ Ok(v) => {m} {{ tag: 0, payload: {m}_U {{ ok: {self.from_rust(a, 'v')} }} }}, "
                    f"Err(e) => {m} {{ tag: 1, payload: {m}_U {{ err: {self.from_rust(b, 'e')} }} }} }}")
        raise BridgeError(f"cannot return {t} to Proverb; write an adapter")

    def decl(self, t):
        return None if t.name == "FnU32" else self.types[t.name]

    def cparam(self, t):
        """Rust parameter type of the extern "C" shim function."""
        k = t.kind
        if k == "prim": return PRIMS[t.name] if t.name != "usize" else "u32"
        if k == "str": return "*const rt::PvSlice<u8>"
        if k == "slice": return f"*{'mut' if t.mut else 'const'} rt::PvSlice<{self.rs(t.args[0])}>"
        if k == "ref":
            inner = t.args[0]
            base = PRIMS.get(inner.name, None) if inner.kind == "prim" else self.mirror(inner)
            return f"*{'mut' if t.mut else 'const'} {base}"
        return self.mirror(t)

    def pvparam(self, t):
        k = t.kind
        if k == "str": return "&str"
        if k == "slice": return f"&{'mut ' if t.mut else ''}[{PRIMS[t.args[0].name]}]"
        if k == "ref": return f"&{'mut ' if t.mut else ''}{self.pv(t.args[0])}"
        return self.pv(t)

    # ---------------- items
    def gen_fn(self, f, line):
        name, rust = f["name"], f["rust"]
        params, ret = parse_sig(f["sig"])
        copy_string = f.get("string") == "copy"
        sym = "pvb_" + name.replace("::", "__")
        cps = [f"a{i}: {self.cparam(p)}" for i, p in enumerate(params)]
        args = [self.to_rust(p, f"a{i}") for i, p in enumerate(params)]
        out_param = copy_string and ret.kind in ("string", "cow")
        rret = self.rs(ret)
        body = [f"    let r: {rret} = {rust}({', '.join(args)});"]
        if out_param:
            cps.append("out: *mut rt::PvSlice<u8>")
            cret = "u32"
            body.append("    rt::copy_out(&r, out)")
        elif ret.kind == "unit":
            cret = None; body.append("    let _ = r;")
        else:
            cret = self.mirror(ret); body.append(f"    {self.from_rust(ret, 'r')}")
        sig = f"pub unsafe extern \"C\" fn {sym}({', '.join(cps)})" + (f" -> {cret}" if cret else "")
        self.rust_items.append(("fn", f"// bridge: {name} = {rust} ({os.path.basename(self.spec_path)}:{line})\n"
                                      f"#[no_mangle]\n{sig} {{\n" + "\n".join(body) + "\n}\n", line))
        # Proverb side
        pps = [f"p{i}: {self.pvparam(p)}" for i, p in enumerate(params)]
        if out_param: pps.append("out: &mut [u8]")
        pret = "u32" if out_param else self.pv(ret)
        self.prvb_imports.append(f'    trusted "rust: {rust} ({os.path.basename(self.spec_path)}:{line})"\n'
                                 f"    fn {sym}({', '.join(pps)})" + ("" if pret == "()" else f" -> {pret}") + ";")
        self.wrapper(name, params, pret, sym, out_param)

    def call_arg(self, t, v):
        if t.kind in ("str", "slice", "ref"):
            return f"&{'mut ' if getattr(t, 'mut', False) and t.kind != 'str' else ''}{v}"
        return v

    def wrapper(self, name, params, pret, sym, out_param):
        owner, _, method = name.rpartition("::")
        rs = "" if pret == "()" else f" -> {pret}"
        if owner and params and self.is_self(owner, params[0]):
            p0 = params[0]
            recv = "self" if p0.kind == "named" else ("&mut self" if p0.mut else "&self")
            call0 = "self" if p0.kind == "named" else ("&mut self" if p0.mut else "&self")
            rest = [f"p{i}: {self.pvparam(p)}" for i, p in enumerate(params) if i > 0]
            args = [call0] + [self.call_arg(p, f"p{i}") for i, p in enumerate(params) if i > 0]
            if out_param: rest.append("out: &mut [u8]"); args.append("&mut out")
            self.prvb_impls.setdefault(owner, []).append(
                f"    pub fn {method}({', '.join([recv] + rest)}){rs} {{ {sym}({', '.join(args)}) }}")
        else:
            ps = [f"p{i}: {self.pvparam(p)}" for i, p in enumerate(params)]
            args = [self.call_arg(p, f"p{i}") for i, p in enumerate(params)]
            if out_param: ps.append("out: &mut [u8]"); args.append("&mut out")
            fn = f"pub fn {method}({', '.join(ps)}){rs} {{ {sym}({', '.join(args)}) }}"
            if owner: self.prvb_impls.setdefault(owner, []).append("    " + fn)
            else: self.prvb_free.append(fn)

    def is_self(self, owner, p):
        if p.kind == "named": return p.name == owner
        return p.kind == "ref" and p.args[0].kind == "named" and p.args[0].name == owner

    # ---------------- layout pass (inline types)
    def layout_pass(self):
        inline = {n: d for n, d in self.types.items() if d.repr == "inline"}
        lock = os.path.join(self.root, "layout.lock")
        key = hashlib.sha256(json.dumps([self.spec.get("crates"), {n: d.rust for n, d in inline.items()},
                                         self.rustc_version()]).encode()).hexdigest()[:16]
        if os.path.exists(lock):
            data = json.load(open(lock))
            if data.get("key") == key:
                return self.apply_layout(data["types"])
        probe = os.path.join(self.shim_dir, "layout-probe")
        os.makedirs(os.path.join(probe, "src"), exist_ok=True)
        with open(os.path.join(probe, "Cargo.toml"), "w") as fh:
            fh.write('[package]\nname = "layout-probe"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n[dependencies]\n'
                     + self.deps_toml())
        lines = ["fn main() {", '    print!("{{");']
        for i, (n, d) in enumerate(inline.items()):
            sep = "," if i else ""
            lines.append(f'    print!("{sep}\\"{n}\\":[{{}},{{}},{{}}]", core::mem::size_of::<{d.rust}>(), '
                         f"core::mem::align_of::<{d.rust}>(), core::mem::needs_drop::<{d.rust}>());")
        lines += ['    println!("}}");', "}"]
        with open(os.path.join(probe, "src", "main.rs"), "w") as fh: fh.write("\n".join(lines) + "\n")
        out = subprocess.run(["cargo", "run", "-q", "--release"], cwd=probe, capture_output=True, text=True)
        if out.returncode: raise BridgeError("layout probe failed:\n" + out.stderr)
        types = json.loads(out.stdout)
        json.dump({"key": key, "types": types}, open(lock, "w"), indent=1)
        self.apply_layout(types)

    def apply_layout(self, types):
        for n, (size, align, needs_drop) in types.items():
            d = self.types[n]
            if align > 8: raise BridgeError(f"{n}: alignment {align} > 8 cannot be inline; use repr = \"boxed\"")
            d.size, d.align, d.needs_drop = size, max(align, 4 if size % 8 else 8) if size else 1, needs_drop
            if size % 8 == 0 and size: d.align = 8
            elif size % 4 == 0 and size: d.align = 4
            else: raise BridgeError(f"{n}: size {size} is not a multiple of 4; use repr = \"boxed\"")
            if align > d.align: raise BridgeError(f"{n}: alignment {align} exceeds storage alignment")
            if d.copy and needs_drop: raise BridgeError(f"{n}: declared copy but the Rust type has drop glue")

    def rustc_version(self):
        return subprocess.run(["rustc", "--version"], capture_output=True, text=True).stdout.strip()

    def deps_toml(self):
        out = []
        for c, v in self.spec.get("crates", {}).items():
            if isinstance(v, str): out.append(f'{c} = "{v}"')
            else: out.append(f"{c} = {{ " + ", ".join(f'{k} = {json.dumps(x)}' for k, x in v.items()) + " }")
        return "\n".join(out) + "\n"

    # ---------------- emit
    def generate(self):
        self.layout_pass()
        for f in self.spec.get("fn", []):
            self.gen_fn(f, self.line_of(f'name = "{f["name"]}"'))
        callbacks = self.spec.get("callback", [])
        rust = [HEADER_RS]
        if os.path.exists(os.path.join(self.root, "adapters.rs")):
            rust.append("#[path = \"" + os.path.join(self.root, "adapters.rs") + "\"]\npub mod adapters;\n")
        if callbacks:
            rust.append("/// Proverb functions Rust may call. Each is a `pub extern fn` in the Proverb program.\npub mod callbacks {")
            rust.append("    mod ffi { extern \"C\" {")
            for cb in callbacks:
                ps, r = parse_sig(cb["sig"])
                rust.append(f"        pub fn {cb['name']}({', '.join(f'a{i}: {self.cparam(p)}' for i, p in enumerate(ps))}) -> {self.cparam(r)};")
            rust.append("    } }")
            for cb in callbacks:
                ps, r = parse_sig(cb["sig"])
                rust.append(f"    #[inline] pub fn {cb['name']}({', '.join(f'a{i}: {self.cparam(p)}' for i, p in enumerate(ps))}) -> {self.cparam(r)} "
                            f"{{ unsafe {{ ffi::{cb['name']}({', '.join(f'a{i}' for i in range(len(ps)))}) }} }}")
            rust.append("}\n")
        # handle types
        for n, d in self.types.items():
            if d.repr == "boxed":
                rust.append(f"#[repr(transparent)] #[derive(Clone, Copy)] pub struct Pv_{n}(pub *mut {d.rust});")
            else:
                elem, count = ("u64", d.size // 8) if d.align == 8 else ("u32", d.size // 4)
                rust.append(f"#[repr(C)] #[derive(Clone, Copy)] pub struct Pv_{n}([core::mem::MaybeUninit<{elem}>; {count}]);")
                rust.append(f"const _: () = assert!(core::mem::size_of::<{d.rust}>() == {d.size} "
                            f"&& core::mem::align_of::<{d.rust}>() <= {d.align}, \"layout.lock is stale for {n}\");")
                if d.copy: rust.append(f"const _: fn() = || {{ fn c<T: Copy>() {{}} c::<{d.rust}>(); }};")
            if self.linear(T("named", name=n)):
                rust.append(f"#[no_mangle] pub unsafe extern \"C\" fn pvb_{n}__drop(v: Pv_{n}) {{ "
                            f"let _ = {self.to_rust(T('named', name=n), 'v')}; }}")
                self.prvb_impls.setdefault(n, []).append(f"    pub fn free(self) {{ pvb_{n}__drop(self) }}")
                self.prvb_imports.append(f'    trusted "rust: drop {d.rust}"\n    fn pvb_{n}__drop(v: {n});')
        if self.uses_rstring:
            rust.append(RSTRING_RS)
            self.prvb_imports.append(RSTRING_IMPORTS)
        if self.uses_fn:
            rust.append(FN_RS)
            self.prvb_imports.append(FN_IMPORTS)
        # enums (after types are known)
        for en, variants in self.enums.items():
            rust.append(f"#[repr(C)] #[derive(Clone, Copy)] pub union Pv_{en}_U {{ "
                        + " ".join(f"{v.lower()}: {self.mirror(t) if t else '()'}," for v, t in variants) + " }")
            rust.append(f"#[repr(C)] #[derive(Clone, Copy)] pub struct Pv_{en} {{ tag: u32, payload: Pv_{en}_U }}")
        rust += [item for _, item, _ in self.rust_items]
        self.write_shim("\n".join(rust))
        self.write_prvb(callbacks)

    def write_shim(self, lib):
        os.makedirs(os.path.join(self.shim_dir, "src"), exist_ok=True)
        with open(os.path.join(self.shim_dir, "Cargo.toml"), "w") as fh:
            fh.write('[package]\nname = "pvshim"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n'
                     '[lib]\ncrate-type = ["staticlib"]\n[dependencies]\n' + self.deps_toml() +
                     '[profile.release]\npanic = "abort"\ndebug = 1\n' +
                     self.spec.get("profile", {}).get("extra", ""))
        with open(os.path.join(self.shim_dir, "src", "lib.rs"), "w") as fh: fh.write(lib)

    def write_prvb(self, callbacks):
        out = [f"// GENERATED by bridgegen from {os.path.basename(self.spec_path)}. Do not edit.", ""]
        for n, d in self.types.items():
            lin = self.linear(T("named", name=n))
            if d.repr == "boxed":
                out.append(f"/// Rust `{d.rust}`, owned through a box on the Rust heap.")
                out.append("#[derive(!Discard)]\n" f"pub struct {n} {{ h: u64 }}")
            else:
                elem, count = ("u64", d.size // 8) if d.align == 8 else ("u32", d.size // 4)
                out.append(f"/// Rust `{d.rust}`, stored inline ({d.size} bytes, align {d.align}).")
                out.append(("#[derive(!Discard)]\n" if lin else "#[derive(Copy)]\n" if d.copy else "")
                           + f"pub struct {n} {{ b: [{elem}; {count}] }}")
        if self.uses_rstring: out.append("/// Rust `String`, owned on the Rust heap.\n#[derive(!Discard)]\npub struct RString { h: u64 }")
        if self.uses_fn: out.append("/// Rust `Box<dyn Fn(u32) -> u32>`.\n#[derive(!Discard)]\npub struct FnU32 { h: u64 }")
        for en, variants in self.enums.items():
            lin = any(t is not None and self.linear(t) for _, t in variants)
            vs = ", ".join(v if t is None else f"{v}({self.pv(t)})" for v, t in variants)
            out.append(("#[derive(!Discard)]\n" if lin else "") + f"pub enum {en} {{ {vs} }}")
        out.append('\nuse "pvshim.h" {\n' + "\n".join(self.prvb_imports) + "\n}\n")
        for owner, fns in self.prvb_impls.items():
            out.append(f"impl {owner} {{\n" + "\n".join(fns) + "\n}\n")
        out += self.prvb_free
        if callbacks:
            out.append("// Callbacks Rust calls: define each as `pub extern fn` in the program.")
            out += [f"//   {cb['name']}: {cb['sig']}" for cb in callbacks]
        with open(self.prvb_path, "w") as fh: fh.write("\n".join(out) + "\n")
        open(os.path.join(os.path.dirname(self.prvb_path), "pvshim.h"), "w").write("/* generated: see shim/src/lib.rs */\n")

    # ---------------- build + error mapping
    def build(self):
        out = subprocess.run(["cargo", "build", "--release", "--message-format=json"],
                             cwd=self.shim_dir, capture_output=True, text=True)
        if out.returncode:
            lib = open(os.path.join(self.shim_dir, "src", "lib.rs")).read().splitlines()
            owners = []
            cur = None
            for l in lib:
                m = re.match(r"// bridge: (.+) \((.+)\)$", l)
                if m: cur = (m.group(1), m.group(2))
                owners.append(cur)
            msgs = []
            for l in out.stdout.splitlines():
                try: j = json.loads(l)
                except ValueError: continue
                if j.get("reason") != "compiler-message": continue
                m = j["message"]
                if m["level"] != "error": continue
                spans = [s for s in m["spans"] if s["is_primary"] and s["file_name"].endswith("lib.rs")]
                if spans:
                    who = owners[spans[0]["line_start"] - 1]
                    where = f"{who[1]}: bridge item `{who[0]}`" if who else "shim"
                    label = spans[0].get("label") or ""
                    msgs.append(f"{where}: Rust rejects the declared signature: {m['message']}"
                                + (f" ({label})" if label else ""))
            raise BridgeError("\n".join(msgs) or out.stderr[-4000:])
        return os.path.join(self.shim_dir, "target", "release", "libpvshim.a")

HEADER_RS = r'''// GENERATED by bridgegen. Do not edit.
#![allow(non_camel_case_types, non_snake_case, unused_unsafe, unused_parens, dead_code, clippy::all)]
pub mod rt {
    /// Proverb's `&str` / `&[T]`: a pointer to { data, u32 len }.
    #[repr(C)] pub struct PvSlice<T> { pub data: *mut T, pub len: u32 }
    #[inline] pub unsafe fn as_str<'a>(s: *const PvSlice<u8>) -> &'a str {
        // Proverb `str` is always UTF-8, so no re-validation.
        core::str::from_utf8_unchecked(as_slice(s))
    }
    #[inline] pub unsafe fn as_slice<'a, T>(s: *const PvSlice<T>) -> &'a [T] {
        let s = &*s;
        if s.len == 0 { &[] } else { core::slice::from_raw_parts(s.data, s.len as usize) }
    }
    #[inline] pub unsafe fn as_mut_slice<'a, T>(s: *mut PvSlice<T>) -> &'a mut [T] {
        let s = &mut *s;
        if s.len == 0 { &mut [] } else { core::slice::from_raw_parts_mut(s.data, s.len as usize) }
    }
    #[cold] pub fn abort(msg: &str) -> ! {
        eprintln!("proverb bridge: {msg}");
        std::process::abort()
    }
    #[inline] pub fn len_u32(n: usize) -> u32 {
        u32::try_from(n).unwrap_or_else(|_| abort("a Rust length exceeds u32, Proverb's slice length type"))
    }
    #[inline] pub unsafe fn to_inline<T, M: Copy>(v: T) -> M {
        let mut m = core::mem::MaybeUninit::<M>::uninit();
        core::ptr::write(m.as_mut_ptr() as *mut T, v);
        m.assume_init()
    }
    /// Copy a string into a caller buffer: returns the needed length; writes only if it fits.
    #[inline] pub unsafe fn copy_out(s: &str, out: *mut PvSlice<u8>) -> u32 {
        let n = len_u32(s.len());
        let buf = as_mut_slice(out);
        if buf.len() >= s.len() { buf[..s.len()].copy_from_slice(s.as_bytes()); }
        n
    }
}
'''

RSTRING_RS = r'''#[repr(transparent)] #[derive(Clone, Copy)] pub struct Pv_RString(pub *mut String);
#[no_mangle] pub unsafe extern "C" fn pvb_RString__len(s: *const Pv_RString) -> u32 { rt::len_u32((&*(*s).0).len()) }
#[no_mangle] pub unsafe extern "C" fn pvb_RString__read(s: *const Pv_RString, out: *mut rt::PvSlice<u8>) -> u32 { rt::copy_out(&*(*s).0, out) }
#[no_mangle] pub unsafe extern "C" fn pvb_RString__drop(s: Pv_RString) { drop(Box::from_raw(s.0)) }
'''
RSTRING_IMPORTS = '''    trusted "rust: String::len"
    fn pvb_RString__len(s: &RString) -> u32;
    trusted "rust: copies the String's bytes into out when they fit; returns the length"
    fn pvb_RString__read(s: &RString, out: &mut [u8]) -> u32;
    trusted "rust: drop String"
    fn pvb_RString__drop(s: RString);
}

impl RString {
    pub fn len(&self) -> u32 { pvb_RString__len(&self) }
    pub fn read(&self, out: &mut [u8]) -> u32 { pvb_RString__read(&self, &mut out) }
    pub fn free(self) { pvb_RString__drop(self) }
}

use "pvshim.h" {'''

FN_RS = r'''#[repr(transparent)] #[derive(Clone, Copy)] pub struct Pv_FnU32(pub *mut Box<dyn Fn(u32) -> u32>);
#[no_mangle] pub unsafe extern "C" fn pvb_FnU32__call(f: *const Pv_FnU32, x: u32) -> u32 { (*(*f).0)(x) }
#[no_mangle] pub unsafe extern "C" fn pvb_FnU32__drop(f: Pv_FnU32) { drop(Box::from_raw(f.0)) }
'''
FN_IMPORTS = '''    trusted "rust: calls the boxed closure"
    fn pvb_FnU32__call(f: &FnU32, x: u32) -> u32;
    trusted "rust: drop the boxed closure"
    fn pvb_FnU32__drop(f: FnU32);
}

impl FnU32 {
    pub fn call(&self, x: u32) -> u32 { pvb_FnU32__call(&self, x) }
    pub fn free(self) { pvb_FnU32__drop(self) }
}

use "pvshim.h" {'''

def main():
    g = Gen(sys.argv[1])
    try:
        g.generate()
        lib = g.build()
    except BridgeError as e:
        print(f"error: {e}", file=sys.stderr); sys.exit(1)
    print(lib)

if __name__ == "__main__":
    main()
