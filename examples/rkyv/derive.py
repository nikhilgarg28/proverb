"""Derive Proverb archive codecs for a module of plain public record declarations."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

from packed import Layout
import shapes

HERE = Path(__file__).resolve().parent
MODEL = HERE / "tests/schema/model.prvb"
SCALARS = {"bool": 1, **{f"{sign}{bits}": bits // 8
                         for sign in "iu" for bits in (8, 16, 32, 64)}}


@dataclass(frozen=True)
class Field:
    name: str
    kind: str
    element: str


@dataclass(frozen=True)
class Record:
    name: str
    fields: tuple
    shape: str = "record"
    param: str = ""

    @property
    def fixed(self):
        return self.shape == "record" and all(f.kind == "value" for f in self.fields)

    @property
    def linear(self):
        return any(f.kind in ("vector", "boxed", "string") for f in self.fields)


class Parser:
    """Small, closed input grammar. Reject unknown tokens rather than skipping fields."""

    def __init__(self, text):
        clean = re.sub(r"//[^\n]*", "", text)
        self.tokens = iter(re.findall(r"[a-zA-Z_]\w*|\S", clean))
        self.advance()
        self.types = set(SCALARS)

    def advance(self):
        self.token = next(self.tokens, None)

    def eat(self, token):
        if self.token != token:
            return False
        self.advance()
        return True

    def take(self, token):
        if not self.eat(token):
            raise ValueError(f"expected {token!r}, found {self.token!r}")

    def ident(self):
        token = self.token
        if not token or not re.fullmatch(r"[A-Za-z]\w*", token):
            raise ValueError(f"expected a name, found {token!r}")
        self.advance()
        return token

    def field(self, owner, param):
        self.take("pub")
        name = self.ident()
        self.take(":")
        ty = self.ident()
        if ty == "Text":
            return Field(name, "string", "u8")
        if ty in self.types:
            return Field(name, "value", ty)
        containers = {"Option": "optional", "Vec": "vector", "Box": "boxed"}
        if ty not in containers:
            raise ValueError(f"{name} has unsupported or forward type {ty}")
        self.take("<")
        item = self.ident()
        if ty == "Option" and item == "Box":
            for token in ("<", owner, ",", "Malloc", ">", ">"):
                self.take(token)
            return Field(name, "next", owner)
        if item not in SCALARS and not (param and ty == "Vec" and item == param):
            raise ValueError(f"{name} needs a scalar element, found {item}")
        if ty != "Option":
            self.take(",")
            self.take("Malloc")
        self.take(">")
        return Field(name, containers[ty], item)

    def variant(self):
        name = self.ident()
        payload = ""
        if self.eat("("):
            payload = self.ident()
            if payload not in SCALARS:
                raise ValueError(f"unsupported payload {payload} in {name}")
            self.take(")")
        return Field(name, "variant", payload)

    def records(self):
        if self.eat("use"):
            for token in ("rkyv", ":", ":", "records", ":", ":", "Text", ";"):
                self.take(token)
        records = {}
        while self.token is not None:
            for token in ("#", "[", "derive", "("):
                self.take(token)
            linear = self.eat("!")
            self.take("Discard" if linear else "Copy")
            for token in (")", "]", "pub"):
                self.take(token)
            enum = self.eat("enum")
            if not enum:
                self.take("struct")
            name = self.ident()
            param = ""
            if not enum and self.eat("<"):
                param = self.ident()
                if param in self.types or param in ("k", name):
                    raise ValueError(f"reserved parameter {param}")
                for token in (":", "Copy", ">"):
                    self.take(token)
            if name in self.types or name in records or name in ("Text", "Vec", "Box", "Option"):
                raise ValueError(f"duplicate or reserved name {name}")
            self.take("{")
            fields = {}
            while self.token != "}":
                field = self.variant() if enum else self.field(name, param)
                if field.name in fields:
                    raise ValueError(f"duplicate field {name}.{field.name}")
                fields[field.name] = field
                if not self.eat(","):
                    break
            self.take("}")
            if not 1 <= len(fields) <= 10921:
                raise ValueError(f"unsupported field count for {name}")
            args = tuple(fields.values())
            if enum:
                if linear or len(args) > 256:
                    raise ValueError(f"{name} needs Copy and at most 256 variants")
                records[name] = Record(name, args, "enum")
                continue
            if param:
                if not linear or len(args) != 1 or args[0].kind != "vector" or args[0].element != param:
                    raise ValueError(f"{name} requires a single vector of {param}")
                records[name] = Record(name, args, "collection", param)
                continue
            if any(f.kind == "next" for f in args):
                if (not linear or len(args) != 2 or {f.kind for f in args} != {"next", "value"}
                        or any(f.kind == "value" and f.element not in SCALARS for f in args)):
                    raise ValueError(f"{name} requires a single scalar and one optional boxed link")
                records[name] = Record(name, args, "chain")
                continue
            rec = Record(name, args)
            if rec.linear != linear:
                raise ValueError(f"wrong ownership annotation for {name}")
            if rec.fixed:
                self.types.add(name)
            elif any(f.element not in SCALARS for f in rec.fields):
                raise ValueError(f"nested named fields require a fixed record in {name}")
            records[name] = rec
        if not records:
            raise ValueError("expected at least one record")
        return records


def fixed_record(rec, records, layout, padding):
    # Make all internal and trailing padding explicit initialized data.
    # RFC 0111 independently rejects any padding left on the compile target.
    fields, zeros = [], []
    size, alignment = 0, 1

    def pad(width):
        nonlocal size
        n = (-size) % width
        if n:
            field = f"_reserved{len(zeros)}"
            fields.append(f"{field}: [u8; {n}],")
            zeros.append(f"{field}: [0u8; {n}],")
            size += n

    for f in rec.fields:
        width, align = layout[f.element]
        pad(align)
        alignment = max(alignment, align)
        size += width
        ty = f.element if f.element in SCALARS else "Archived" + f.element
        fields.append(f"pub {f.name}: {ty},")
    pad(alignment)
    layout[rec.name] = size, alignment

    def construct(ty, path, storing):
        if ty in SCALARS:
            return path
        # Expand products structurally so the checker sees each field
        # projection without opening another implementation's logic body.
        items = [f"{f.name}: {construct(f.element, path+'.'+f.name, storing)},"
                 for f in records[ty].fields]
        if storing:
            items += padding[ty]
        return ("Archived" if storing else "") + ty + " { " + " ".join(items) + " }"

    name = rec.name
    wire = "Archived" + name
    padding[name] = zeros
    restore = construct(name, "wire", False)
    archive = construct(name, "self", True)
    return f"""
#[repr(C)]
#[derive(Copy, IntoBytes, TryFromBytes)]
pub struct {wire} {{
    {' '.join(fields)}
}}
impl Archive<{wire}> for {name} {{
    logic fn restore(wire: Snap<{wire}>) -> Snap<Self> {{
        {restore}
    }}
}}
impl Serialize<{wire}> for {name} {{
    fn archive(self) -> (wire:{wire}) gives(@(Self::restore(snap!(wire)) === snap!(self))) {{
        let wire={archive};
        let exact: @(Self::restore(snap!(wire)) === snap!(self)) =
            prove!(_) by |g: Goal| g.open(names!(Self::restore)).check();
        wire # (exact)
    }}
}}
impl Deserialize<{wire}> for {name} {{
    fn deserialize(wire:{wire}) -> (value:Self) gives(@(snap!(value) === Self::restore(snap!(wire)))) {{
        let value={restore};
        let exact: @(snap!(value) === Self::restore(snap!(wire))) =
            prove!(_) by |g: Goal| g.open(names!(Self::restore)).check();
        value # (exact)
    }}
}}
"""

def round_trips(rec, layout):
    """Give the fused and independently audited paths identical field contracts."""
    checks, proofs = [], []
    model, storage = [], []
    for i, field in enumerate(rec.fields):
        f, kind, ty = field.name, field.kind, field.element
        source, view = f"self.{f}", f"view.{f}"
        if kind in ("value", "optional"):
            claim = f"r.{f} === {source}"
            model.append(claim)
            if kind == "optional":
                checks.append(f"""
                    let _option{i}=rkyv::records::copy_option({view});
                    let _read{i}: @(_option{i} === {view})=_;
                    let _ok{i}=rkyv::compare::same_option({source}, _option{i});
                    if !_ok{i} {{return None;}}
                    let _same{i}: @({source} === _option{i})=_;
                    let _equal{i}: @({source} === {view})=std::logical::trans(_same{i},_read{i});
                """)
                proofs.append(f"""
                    let _out{i}: @(r.{f} === {view})=_;
                    let _proved{i}: @({claim})=std::logical::trans(_out{i},std::logical::sym(_equal{i}));
                """)
            else:
                checks.append(f"if {source} != {view}.get() {{return None;}}")
                proofs.append(f"prove!({claim});")
            continue
        if kind == "boxed":
            op = f"contents<{ty}>"
            test = f"rkyv::records::unbox(&{source}) == {view}.get()"
        elif kind == "vector":
            op = f"elements<{ty}>"
            test = f"rkyv::compare::vector(&{source},{view})"
        else:
            op = "letters"
            view += ".bytes"
            test = f"rkyv::compare::text(&{source},{view})"
        original = f"rkyv::records::{op}(snap!(self).{f})"
        checks.append(f"""
            let _ok{i}={test};
            if !_ok{i} {{return None;}}
            let _equal{i}: @({original} === {view})=_;
        """)
        storage.append(f"rkyv::records::{op}(r.{f}) === {original}")
        proofs.append(f"prove!(rkyv::records::{op}(snap!(r).{f}) === {original});")
    contracts = []
    for subject, claims in [("result", model), ("snap!(result)", storage)]:
        if claims:
            contracts.append(f"@(match {subject} {{Some(r)=>{' && '.join(claims)},None=>0===0}})")
    needs = "needs(&Heap,&Abort)" if rec.linear else ""
    return f"""
    {layout.verified(contracts)}
    pub fn audited_round_trip<const CAP:usize>(&self,dest:&mut [u8])->(result:Option<Self>)
    {needs}
    gives({', '.join(contracts)})
    {{
        let Some(size)=self.save<CAP>(&mut dest) else {{return None;}};
        if size>dest.len() {{return None;}}
        let bytes=&dest[..size];
        using bytes.lend() as raw {{
            let Some(view)=Archived{rec.name}::load(raw) else {{return None;}};
            {' '.join(checks)}
            let r=view.deserialize();
            {' '.join(proofs)}
            return Some(r);
        }}
    }}
    """


def dynamic_record(rec):
    """Generate a borrowing reader, preflighted writer and owned decoder."""
    layout = Layout(rec, SCALARS)
    name, count = rec.name, len(rec.fields)
    wire = "Archived" + name
    fields, reads, restore, release, bindings = [], [], [], [], []
    guarantees = []
    for i, field in enumerate(rec.fields):
        f, kind, ty = field.name, field.kind, field.element
        slot = f"Link {{ index: {i} }}"
        read = f"frame.{kind}<{ty}>({slot})?"
        ref = f"Ref<k,{ty}>"
        if kind == "string":
            ref = "Utf8<k>"
            read = f"frame.string({slot})?"
            value = f"self.{f}.to_owned()"
            release.append(f"{f}.deinit();")
        elif kind == "vector":
            ref = f"Ref<k,[{ty}]>"
            value = f"copy_vec(&self.{f}.deref())"
            release.append(f"let mut _xs{i}={f}; _xs{i}.clear(); _xs{i}.deinit();")
        elif kind == "boxed":
            value = f"copy_box(self.{f}.get())"
            release.append(f"let _={f}.into_inner();")
        elif kind == "optional":
            ref = f"Option<{ref}>"
            value = f"rkyv::records::copy_option(self.{f})"
        else:
            value = f"self.{f}.get()"
        if kind == "string":
            observed = f"rkyv::records::letters(snap!(out).{f})"
            source = f"self.{f}.bytes"
        elif kind == "vector":
            observed = f"rkyv::records::elements<{ty}>(snap!(out).{f})"
            source = f"self.{f}"
        elif kind == "boxed":
            observed = f"rkyv::records::contents<{ty}>(snap!(out).{f})"
            source = f"self.{f}"
        else:
            observed, source = f"out.{f}", f"self.{f}"
        guarantees.append(f"@({observed} === {source})")
        fields.append(f"pub {f}: {ref},")
        reads.append(f"let _field{i}={read};")
        restore.append(f"let _field{i}={value};")
        bindings.append(f"{f}: _field{i}")
    parts = ", ".join(bindings)
    cleanup = ""
    if release:
        names = ", ".join(f.name if f.kind in ("string", "vector", "boxed")
                          else f"{f.name}: _skip{i}" for i, f in enumerate(rec.fields))
        cleanup = f"pub fn release(self) {{ let {name}{{{names}}}=self; {' '.join(release)} }}"
    permissions = "&Alive<k>, &Heap, &Abort" if rec.linear else "&Alive<k>"
    return f"""
{layout.declaration()}
#[derive(Copy)]
pub struct {wire}<k:Lifetime> {{
    {' '.join(fields)}
}}
impl {name} {{
    pub fn save<const CAP:usize>(&self, out:&mut [u8]) -> (result:Option<usize>)
        gives(@(match result {{None=>snap!(final!(out)) === snap!(out),Some(n)=> n <= final!(out).len()}})) {{
        {layout.preflight()}
        {layout.write()}
        Some(size)
    }}
    {cleanup}
    {round_trips(rec, layout)}
}}
impl<k:Lifetime> {wire}<k> {{
    pub fn load(bytes:Ref<k,[u8]>)->Option<Self> needs(&Alive<k>) {{
        {layout.read()}
        Some({wire}{{{parts}}})
    }}
    pub fn load_v1(bytes:Ref<k,[u8]>)->Option<Self> needs(&Alive<k>) {{
        let frame=open(bytes)?;
        if count(frame.entries)!={count} {{return None;}}
        {' '.join(reads)}
        Some({wire}{{{parts}}})
    }}
    pub fn deserialize(self)->(out:{name}) needs({permissions}) gives({", ".join(guarantees)}) {{
        {' '.join(restore)}
        let out={name}{{{parts}}};
        {" ".join(f"let _checked{i}: {goal} = _;" for i,goal in enumerate(guarantees))}
        out
    }}
}}
"""


def generate(text, module):
    records = Parser(text).records()
    layout = {name: (width, width) for name, width in SCALARS.items()}
    padding = {}
    output = ["// Generated by derive.py. Edit the model and regenerate.",
              f"use super::{module}::{{{', '.join(records)}}};"]
    output.append("use foundation::mem::{IntoBytes, TryFromBytes};")
    if any(r.fixed or r.shape == "enum" for r in records.values()):
        output += ["use rkyv::codec::{Archive, Serialize, Deserialize};",
                   "use std::proof::Goal;"]
    kinds = {f.kind for rec in records.values() if rec.shape == "record" and not rec.fixed
             for f in rec.fields}
    owning = any(r.linear or r.shape == "chain" for r in records.values())
    if kinds or owning:
        output.append("use std::lifetime::{Ref,Lifetime,Alive};")
    if owning:
        output.append("use std::perm::{Heap,Abort};")
    if kinds:
        helpers = ["Link"]
        relative = "RelPtr,RelSlice" if {"string","vector"} & kinds else "RelPtr"
        output.append(f"use rkyv::relative::{{{relative}}};")
        for kind, helper in [("string", "Utf8"), ("vector", "copy_vec"), ("boxed", "copy_box")]:
            if kind in kinds:
                helpers.append(helper)
        output += ["use rkyv::api::{open,count};",
                   f"use rkyv::records::{{{', '.join(helpers)}}};"]
    for rec in records.values():
        if rec.shape == "enum":
            output.append(shapes.enumeration(rec, SCALARS))
        elif rec.shape == "collection":
            output.append(shapes.collection(rec))
        elif rec.shape == "chain":
            output.append(shapes.chain(rec, SCALARS))
        elif rec.fixed:
            output.append(fixed_record(rec, records, layout, padding))
        else:
            output.append(dynamic_record(rec))
    return "\n".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", nargs="?", type=Path, default=MODEL)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dst = args.output or args.model.with_name("archived.prvb")
    if dst.resolve() == args.model.resolve() or not re.fullmatch(r"[A-Za-z]\w*", args.model.stem):
        parser.error("expected a named source module and a separate output file")
    try:
        raw = generate(args.model.read_text(), args.model.stem)
        formatted = subprocess.run([args.proverb, "fmt", "-"], input=raw, text=True,
                                   stdout=subprocess.PIPE, check=True).stdout
        if args.check:
            if not dst.exists() or dst.read_text() != formatted:
                sys.exit(f"{dst} is stale. Run derive.py again without --check.")
        else:
            if dst.exists() and not dst.read_text().startswith("// Generated by derive.py."):
                parser.error(f"refusing to overwrite {dst} because it is not generated")
            dst.write_text(formatted)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
