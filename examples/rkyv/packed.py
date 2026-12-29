"""Layout of generated variable records, independent of the RV directory."""
from dataclasses import dataclass
import zlib


@dataclass(frozen=True)
class Member:
    name: str
    ty: str
    width: int
    alignment: int
    expr: str


class Layout:
    """Fixed root followed by tails in descending element alignment order."""

    def __init__(self, rec, sizes):
        self.rec = rec
        self.root = rec.name + "Root"
        schema = "RV2:" + rec.name + "".join(
            f":{f.name}:{f.kind}:{f.element}" for f in rec.fields)
        self.tag = zlib.crc32(schema.encode())
        members = [Member("_schema", "u32", 4, 4, str(self.tag))]
        self.tails = []
        for i, field in enumerate(rec.fields):
            f, kind, ty = field.name, field.kind, field.element
            width = sizes[ty]
            if kind in ("string", "vector"):
                self.tails.append((i, field))
                members.append(Member(f, f"RelSlice<{ty}>", 8, 4,
                                      f"RelSlice {{start: _lo{i} as u32,end:_hi{i} as u32}}"))
                continue
            expr = f"self.{f}"
            if kind == "boxed":
                expr = f"rkyv::records::unbox(&self.{f})"
            elif kind == "optional":
                members.append(Member(f"_has{i}", "bool", 1, 1, f"self.{f}.is_some()"))
                default = "false" if ty == "bool" else "0"
                expr = f"match self.{f} {{Some(x)=>x,None=>{default}}}"
            members.append(Member(f, ty, width, width, expr))
        self.tails.sort(key=lambda pair: -sizes[pair[1].element])
        self.members = sorted(members, key=lambda m: -m.alignment)
        self.offsets = {}
        size = 0
        for member in self.members:
            self.offsets[member.name] = size
            size += member.width
        # Align even an empty first vector. All subsequent tails start at
        # a multiple of their alignment by construction.
        pad = (-size) % 8
        if pad:
            self.members.append(Member("_pad", f"[u8; {pad}]", pad, 1, f"[0u8; {pad}]"))
        self.size = size + pad

    def declaration(self):
        fields = " ".join(f"{m.name}: {m.ty}," for m in self.members)
        return f"""
        #[repr(C)]
        #[derive(Copy, IntoBytes, TryFromBytes)]
        struct {self.root} {{ {fields} }}
        """

    def preflight(self):
        steps = [f"let _end = {self.size}usize;"]
        end = "_end"
        for i, field in self.tails:
            source = (f"self.{field.name}.bytes()" if field.kind == "string"
                      else f"rkyv::records::values(&self.{field.name})")
            steps.append(f"""
                let _src{i} = &{source};
                let _bytes{i} = &_src{i}.view<[u8]>();
                let _lo{i} = {end};
                if _bytes{i}.len() > 4294967295usize - _lo{i} {{ return None; }}
                let _hi{i} = _lo{i} + _bytes{i}.len();
            """)
            end = f"_hi{i}"
        fields = " ".join(f"{m.name}: {m.expr}," for m in self.members)
        steps.append(f"""
            let size = {end};
            if size > CAP || size > out.len() {{ return None; }}
            let header = {self.root} {{ {fields} }};
        """)
        return "\n".join(steps)

    def write(self):
        steps = [f"out[0..{self.size}].copy_from_slice(&header.view<[u8]>());"]
        for i, _ in self.tails:
            steps.append(f"out[_lo{i}.._hi{i}].copy_from_slice(&_bytes{i});")
        return "\n".join(steps)

    def read(self):
        steps = [f"""
            let ptr: RelPtr<{self.root}> = RelPtr {{ offset:0 }};
            let header = ptr.resolve(bytes)?.get();
            if header._schema != {self.tag} {{return None;}}
        """]
        end = str(self.size)
        for i, field in self.tails:
            f = field.name
            steps.append(f"if header.{f}.start != {end} {{return None;}}")
            end = f"header.{f}.end"
            if field.kind == "string":
                steps.append(f"let _field{i}=Utf8::load(header.{f}.bytes(bytes)?)?;")
            else:
                steps.append(f"let _field{i}=header.{f}.resolve(bytes)?;")
        steps.append(f"if count(bytes) != {end} as usize {{return None;}}")
        for i, field in enumerate(self.rec.fields):
            f, ty = field.name, field.element
            if field.kind in ("string", "vector"):
                continue
            steps.append(f"let _ptr{i}:RelPtr<{ty}> = RelPtr{{offset:{self.offsets[f]}}};")
            expr = f"_ptr{i}.resolve(bytes)?"
            if field.kind == "optional":
                expr = f"if header._has{i} {{Some({expr})}} else {{None}}"
            steps.append(f"let _field{i}={expr};")
        return "\n".join(steps)
