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
                members.append(Member(f"_has{i}", "bool", 1, 1, f"_present{i}"))
                expr = f"_word{i}"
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
        for i, field in enumerate(self.rec.fields):
            if field.kind == "optional":
                zero = "false" if field.element == "bool" else "0"
                steps.append(f"let (_present{i},_word{i})=rkyv::transfer::split_option<{field.element}>(self.{field.name},{zero});")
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
        # Reject impossible lengths before scanning any attacker-supplied payload.
        steps.append(f"if count(bytes) != {end} as usize {{return None;}}")
        for i, field in self.tails:
            f = field.name
            if field.kind == "string":
                steps.append(f"let _field{i}=Utf8::load(header.{f}.bytes(bytes)?)?;")
            else:
                steps.append(f"let _field{i}=header.{f}.resolve(bytes)?;")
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

    def verified(self, contracts):
        """Decode each newly written part while retaining its byte equality."""
        needs = "needs(&Heap,&Abort)" if self.rec.linear else ""
        steps = [self.preflight(), f"""
            let Some(decoded) = rkyv::transfer::put_and_read(&mut out[0..{self.size}],header) else {{
                return None;
            }};
        """]
        for i, field in self.tails:
            name = field.name
            steps.append(f"""
                if decoded.{name}.start as usize != _lo{i} || decoded.{name}.end as usize != _hi{i} {{
                    return None;
                }}
            """)
        cleanup = []
        for i, field in self.tails:
            read = ("round_trip_text" if field.kind == "string" else
                    f"round_trip_vec<{field.element}>")
            steps.append(f"""
                let Some(_out{i})=rkyv::transfer::{read}(&_src{i},&mut out[_lo{i}.._hi{i}]) else {{
                    {' '.join(cleanup)}
                    return None;
                }};
            """)
            if field.kind == "string":
                cleanup.append(f"_out{i}.deinit();")
            else:
                cleanup.append(f"let mut _drop{i}=_out{i};_drop{i}.clear();_drop{i}.deinit();")
        fields = []
        for i, field in enumerate(self.rec.fields):
            f, kind = field.name, field.kind
            expr = f"decoded.{f}"
            if kind in ("string", "vector"):
                fields.append(f"{f}:_out{i},")
                continue
            elif kind == "optional":
                expr = f"rkyv::transfer::join_option(decoded._has{i},decoded.{f})"
            elif kind == "boxed":
                expr = f"copy_box(decoded.{f})"
            steps.append(f"let _out{i}={expr};")
            if kind == "optional":
                steps.append(f"""
                    let _tag{i}:@(decoded._has{i}===_present{i})=_;
                    let _value{i}:@(decoded.{f}===_word{i})=_;
                    let _original{i}:@(self.{f}===rkyv::transfer::choice<{field.element}>(_present{i},_word{i}))=_;
                    let _received{i}:@(_out{i}===rkyv::transfer::choice<{field.element}>(decoded._has{i},decoded.{f}))=_;
                    let _opt{i}:@(_out{i}===self.{f})=prove!(_) by |g:std::proof::Goal| g.substitute().check();
                """)
            fields.append(f"{f}:_out{i},")
        steps.append(f"let r={self.rec.name}{{{' '.join(fields)}}};")
        for i, field in enumerate(self.rec.fields):
            f, ty = field.name, field.element
            op = {"vector": f"elements<{ty}>", "boxed": f"contents<{ty}>",
                  "string": "letters"}.get(field.kind)
            if op:
                steps.append(f"""prove!(rkyv::records::{op}(snap!(r).{f}) ===
                            rkyv::records::{op}(snap!(self).{f}));""")
            elif field.kind == "optional":
                steps.append(f"""
                    let _projection{i}:@(r.{f}===_out{i})=_;
                    let _result{i}:@(r.{f}===self.{f})=std::logical::trans(_projection{i},_opt{i});
                """)
            else:
                steps.append(f"prove!(r.{f}===self.{f});")
        steps.append("return Some(r);")
        return f"""
        pub fn checked_round_trip<const CAP:usize>(&self,out:&mut [u8])->(result:Option<Self>)
            {needs} gives({', '.join(contracts)})
        {{
            {' '.join(steps)}
        }}
        """
