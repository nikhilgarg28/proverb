"""Reads only a mapped .pir, emits C for the trusted microbenchmarks.
This prototype is limited to internal functions taking and returning u32.
"""

import mmap
import struct
import sys

ops = [
    "Add",
    "Sub",
    "Mul",
    "Div",
    "Mod",
    "Shl",
    "Shr",
    "BitAnd",
    "BitOr",
    "BitXor",
    "Eq",
    "Lt",
    "Ne",
    "Le",
    "Gt",
    "Ge",
]
modes = ["Checked", "Proved", "Wrapping"]
tags = ["If", "Loop", "Break", "Continue", "End", "Return", "Assert", "Use", "Call"]
TYPES = ["U32", "Bool", "Unit"] + [
    {"Integer": {"bits": n, "signed": s}}
    for n in (8, 16, 32, 64)
    for s in (False, True)
    if n != 32 or s
]


class View:
    def __init__(self, m):
        self.m = m
        magic, self.n, nt, self.nb = struct.unpack_from("<4sIII", m)
        assert magic == b"PIR1"
        self.types = 16 + 4 * (self.n + 1)
        self.base = self.types + nt
        assert self.base + self.nb == len(m)

    def offset(self, i):
        return self.base + struct.unpack_from("<I", self.m, 16 + 4 * i)[0]

    def fn(self, i):
        return Function(self, i)


class Function:
    def __init__(self, p, i):
        self.m = p.m
        a = p.offset(i)
        self.params, self.locals, self.result, self.entry, self.n, self.width = (
            struct.unpack_from("6B", self.m, a)
        )
        self.types = a + 6
        self.table = self.types + self.locals
        self.start = self.table + (self.n + 1) * self.width
        assert self.addr(self.n) == p.offset(i + 1)

    def addr(self, i):
        return (
            self.start
            + struct.unpack_from(
                {1: "B", 2: "<H", 4: "<I"}[self.width],
                self.m,
                self.table + self.width * i,
            )[0]
        )

    def stmt(self, i):
        assert 0 <= i < self.n
        a = self.addr(i)
        end = self.addr(i + 1)

        def byte():
            nonlocal a
            v = self.m[a]
            a += 1
            return v

        def var():
            n = 0
            s = 0
            while True:
                b = byte()
                n |= (b & 127) << s
                if b < 128:
                    return n
                s += 7

        def arg():
            b = byte()
            if b < 128:
                return f"v{b}"
            if b < 252:
                return f"{b - 128}u"
            if b < 254:
                return str(b - 252)
            assert b == 254
            return f"{var()}u"

        tag = byte()
        if tag < 32:
            s = ("Block", range(a, end))
            assert end - a == tag
            a = end
        elif tag >= 64:
            s = ("Prim", byte(), ops[tag % 16], modes[(tag - 64) // 16], arg(), arg())
        else:
            t = tags[tag - 32]
            if t == "If":
                s = (t, arg(), byte(), byte())
            elif t == "Loop":
                s = (t, byte(), byte())
            elif t in ("Break", "Continue", "End"):
                s = (t, byte())
            elif t == "Use":
                s = (t, byte(), arg())
            elif t == "Call":
                s = (t, byte(), var(), ",".join(arg() for _ in range(byte())))
            else:
                s = (t, arg())
        assert a == end
        return s


def emit(f, i):
    t, *x = f.stmt(i)
    if t == "Block":
        for j in x[0]:
            emit(f, f.m[j])
    elif t == "If":
        print("if (" + x[0] + "){")
        emit(f, x[1])
        print("}else{")
        emit(f, x[2])
        print("}")
    elif t == "Loop":
        print(f"L{x[0]}: for(;;){{")
        emit(f, x[1])
        print(f"}} E{x[0]}: ;")
    elif t == "Break":
        print(f"goto E{x[0]};")
    elif t == "Continue":
        print(f"goto L{x[0]};")
    elif t == "End":
        pass
    elif t == "Use":
        print(f"v{x[0]}={x[1]};")
    elif t == "Call":
        print(f"v{x[0]}=f{x[1]}({x[2]});")
    elif t == "Return":
        print(f"return {x[0]};")
    elif t == "Assert":
        print(f"if(!({x[0]})) abort();")
    elif t == "Prim":
        dest, op, mode, a, b = x
        if mode == "Checked" and op in ("Add", "Sub", "Mul"):
            print(f"if(__builtin_{op.lower()}_overflow({a},{b},&v{dest}))abort();")
        else:
            symbol = [
                "+",
                "-",
                "*",
                "/",
                "%",
                "<<",
                ">>",
                "&",
                "|",
                "^",
                "==",
                "<",
                "!=",
                "<=",
                ">",
                ">=",
            ][ops.index(op)]
            if op in ("Mod", "Div"):
                print(f"if(!{b})abort();")
            if op in ("Shl", "Shr"):
                if mode == "Checked":
                    print(f"if({b}>=32)abort();")
                b = f"({b}&31)"
            print(f"v{dest}={a}{symbol}{b};")
    else:
        raise ValueError(t)


def generate(v):
    print("#include <stdlib.h>\n#include <stdint.h>\ntypedef uint32_t U;")

    def sig(i, f):
        assert TYPES[v.m[v.types + f.result]] == "U32"
        return (
            f"U f{i}(" + (",".join(f"U v{j}" for j in range(f.params)) or "void") + ")"
        )

    for i in range(v.n):
        print(sig(i, v.fn(i)) + ";")
    for i in range(v.n):
        f = v.fn(i)
        print(sig(i, f) + "{")
        for j in range(f.params, f.locals):
            type_id = v.m[f.types + j]
            print(
                {"Bool": "_Bool", "U32": "U"}[TYPES[v.m[v.types + type_id]]], f"v{j};"
            )
        emit(f, f.entry)
        print("}")


if __name__ == "__main__":
    with (
        open(sys.argv[1], "rb") as fd,
        mmap.mmap(fd.fileno(), 0, access=mmap.ACCESS_READ) as m,
    ):
        generate(View(m))
