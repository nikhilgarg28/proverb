"""What a provider for Node, Python, Zig and Rust would write for a package's
exported functions. Reads `pub extern fn` lines whose types are plain numbers,
bools and slices of numbers; `usize` results are `size_t`."""
import re, glob, sys

text = "\n".join(open(f).read() for f in sorted(glob.glob(sys.argv[1] + "/*.prvb")))
out = sys.argv[2]
fns = []
for m in re.finditer(r"pub extern fn (\w+)\((.*?)\)\s*(?:-> (?:\(\w+: (\w+)\)|(\w+)))?\s*[{\n]", text, re.S):
    ps = [tuple(x.strip() for x in p.split(":")) for p in m[2].split(",") if p.strip()]
    fns.append((m[1], ps, m[3] or m[4]))
C = {"usize": "size_t", "u64": "uint64_t", "u32": "uint32_t", "u16": "uint16_t", "u8": "uint8_t", "bool": "bool", None: "void"}
SIZE = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
def sl(t):
    m = re.fullmatch(r"&(mut )?\[(\w+)\]", t)
    return m and (bool(m[1]), m[2])
def c_params(ps):
    return ", ".join(f"{'' if sl(t)[0] else 'const '}{C[sl(t)[1]]} *{p}, size_t {p}_len" if sl(t) else f"{C[t]} {p}" for p, t in ps)
HEADER = "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n" + "".join(f"{C[r]} {n}({c_params(ps)});\n" for n, ps, r in fns)
def pairs(ps):
    """What `&mut` promises: it overlaps nothing else that is lent."""
    s = [(p, sl(t)) for p, t in ps if sl(t)]
    return [(a, b) for i, (a, x) in enumerate(s) for b, y in s[i + 1:] if x[0] or y[0]]
OVER = "static bool overlap(const void *a, size_t n, const void *b, size_t m) {\n  uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;\n  return n && m && x < y + m && y < x + n;\n}\n"

def node():
    o = "#define NAPI_VERSION 8\n#include <node_api.h>\n" + HEADER + OVER + r'''
#define FAIL(kind, text) do { napi_throw_##kind(env, NULL, text); return NULL; } while (0)
/* Takes only a typed array over memory that no other thread can reach. */
static bool lent(napi_env env, napi_value v, size_t size, void **data, size_t *len) {
  bool is; napi_typedarray_type type; napi_value buffer; size_t at;
  if (napi_is_typedarray(env, v, &is) != napi_ok || !is) return false;
  if (napi_get_typedarray_info(env, v, &type, len, data, &buffer, &at) != napi_ok) return false;
  if (napi_is_arraybuffer(env, buffer, &is) != napi_ok || !is) return false;
  static const size_t sizes[] = {1, 1, 1, 2, 2, 4, 4, 4, 8, 8, 8};
  return type < 11 && sizes[type] == size;
}
'''
    for n, ps, r in fns:
        o += f"static napi_value js_{n}(napi_env env, napi_callback_info info) {{\n  size_t argc = {len(ps)}; napi_value a[{len(ps)}], r = NULL;\n  if (napi_get_cb_info(env, info, &argc, a, NULL, NULL) != napi_ok || argc < {len(ps)}) FAIL(type_error, \"{n} takes {len(ps)} arguments\");\n"
        for i, (p, t) in enumerate(ps):
            if sl(t): o += f"  void *{p}; size_t {p}_len;\n  if (!lent(env, a[{i}], {SIZE[sl(t)[1]]}, &{p}, &{p}_len)) FAIL(type_error, \"{p}: expected an unshared array of {sl(t)[1]}\");\n"
            elif t == "usize": o += f"  int64_t {p};\n  if (napi_get_value_int64(env, a[{i}], &{p}) != napi_ok || {p} < 0) FAIL(type_error, \"{p}: expected a size\");\n"
            else: o += f"  uint32_t {p};\n  if (napi_get_value_uint32(env, a[{i}], &{p}) != napi_ok) FAIL(type_error, \"{p}: expected a number\");\n"
        size = {p: SIZE[sl(t)[1]] for p, t in ps if sl(t)}
        for a, b in pairs(ps): o += f"  if (overlap({a}, {a}_len * {size[a]}, {b}, {b}_len * {size[b]})) FAIL(range_error, \"{a} and {b} overlap\");\n"
        call = f"{n}({', '.join(f'{p}, {p}_len' if sl(t) else p for p, t in ps)})"
        make = {"bool": "napi_get_boolean(env, {}, &r)", "u32": "napi_create_uint32(env, {}, &r)", "usize": "napi_create_double(env, (double){}, &r)"}
        o += f"  {make[r].format(call) if r else call};\n  return r;\n}}\n"
    o += "static napi_value start(napi_env env, napi_value exports) {\n  napi_value f;\n" + "".join(f"  napi_create_function(env, \"{n}\", NAPI_AUTO_LENGTH, js_{n}, NULL, &f);\n  napi_set_named_property(env, exports, \"{n}\", f);\n" for n, _, _ in fns) + "  return exports;\n}\nNAPI_MODULE(hosted, start)\n"
    return o

def python():
    o = "#define PY_SSIZE_T_CLEAN\n#include <Python.h>\n" + HEADER + OVER
    for n, ps, r in fns:
        s = [p for p, t in ps if sl(t)]
        o += f"static PyObject *py_{n}(PyObject *m, PyObject *const *a, Py_ssize_t n) {{\n  PyObject *r = NULL;\n"
        o += "".join(f"  Py_buffer {p} = {{0}};\n" for p in s)
        o += f"  if (n != {len(ps)}) {{ PyErr_SetString(PyExc_TypeError, \"{n} takes {len(ps)} arguments\"); return NULL; }}\n"
        for i, (p, t) in enumerate(ps):
            if sl(t):
                o += f"  if (PyObject_GetBuffer(a[{i}], &{p}, {'PyBUF_CONTIG' if sl(t)[0] else 'PyBUF_CONTIG_RO'}) < 0) goto end;\n"
                if SIZE[sl(t)[1]] > 1: o += f"  if ({p}.itemsize != {SIZE[sl(t)[1]]}) {{ PyErr_SetString(PyExc_TypeError, \"{p}: expected items of {sl(t)[1]}\"); goto end; }}\n"
            elif t == "usize": o += f"  size_t {p} = PyLong_AsSize_t(a[{i}]);\n  if (PyErr_Occurred()) goto end;\n"
            else: o += f"  unsigned long {p} = PyLong_AsUnsignedLong(a[{i}]);\n  if (PyErr_Occurred()) goto end;\n  if ({p} > UINT32_MAX) {{ PyErr_SetString(PyExc_OverflowError, \"{p} does not fit\"); goto end; }}\n"
        for a, b in pairs(ps): o += f"  if (overlap({a}.buf, {a}.len, {b}.buf, {b}.len)) {{ PyErr_SetString(PyExc_ValueError, \"{a} and {b} overlap\"); goto end; }}\n"
        call = f"{n}({', '.join(f'{p}.buf, (size_t){p}.len / {SIZE[sl(t)[1]]}' if sl(t) else p if t == 'usize' else f'(uint32_t){p}' for p, t in ps)})"
        make = {"bool": "PyBool_FromLong({})", "u32": "PyLong_FromUnsignedLong({})", "usize": "PyLong_FromSize_t({})"}
        o += f"  {'r = ' + make[r].format(call) if r else call + '; r = Py_NewRef(Py_None)'};\nend:\n" + "".join(f"  PyBuffer_Release(&{p});\n" for p in s) + "  return r;\n}\n"
    o += "static PyMethodDef methods[] = {\n" + "".join(f"  {{\"{n}\", (PyCFunction)(void (*)(void))py_{n}, METH_FASTCALL, NULL}},\n" for n, _, _ in fns) + "  {NULL, NULL, 0, NULL}};\nstatic struct PyModuleDef def = {PyModuleDef_HEAD_INIT, \"hosted\", NULL, 0, methods, NULL, NULL, NULL, NULL};\nPyMODINIT_FUNC PyInit_hosted(void) { return PyModuleDef_Init(&def); }\n"
    return o

def zig():
    Z = {None: "void"}
    z = lambda t: Z.get(t, t)
    raw = safe = ""
    for n, ps, r in fns:
        raw += f"    extern fn {n}(" + ", ".join(f"{p}: [*]{'' if sl(t)[0] else 'const '}{sl(t)[1]}, {p}_len: usize" if sl(t) else f"{p}: {t}" for p, t in ps) + f") {z(r)};\n"
        safe += f"pub fn {n}(" + ", ".join(f"{p}: []{'' if sl(t)[0] else 'const '}{sl(t)[1]}" if sl(t) else f"{p}: {t}" for p, t in ps) + f") {z(r)} {{\n" + "".join(f"    apart(std.mem.sliceAsBytes({a}), std.mem.sliceAsBytes({b}));\n" for a, b in pairs(ps)) + f"    return c.{n}({', '.join(f'{p}.ptr, {p}.len' if sl(t) else p for p, t in ps)});\n}}\n"
    return "const std = @import(\"std\");\nconst c = struct {\n" + raw + "};\n\n/// What `&mut` promises. Checked in Debug and ReleaseSafe builds.\nfn apart(a: []const u8, b: []const u8) void {\n    const x = @intFromPtr(a.ptr);\n    const y = @intFromPtr(b.ptr);\n    std.debug.assert(x + a.len <= y or y + b.len <= x);\n}\n\n" + safe

def rust():
    raw = safe = ""
    for n, ps, r in fns:
        ret = f" -> {r}" if r else ""
        raw += f"        pub fn {n}(" + ", ".join(f"{p}: *{'mut' if sl(t)[0] else 'const'} {sl(t)[1]}, {p}_len: usize" if sl(t) else f"{p}: {t}" for p, t in ps) + f"){ret};\n"
        safe += f"pub fn {n}({', '.join(f'{p}: {t}' for p, t in ps)}){ret} {{\n    unsafe {{ c::{n}({', '.join(f'{p}.as_{chr(109)}ut_ptr(), {p}.len()' if sl(t) and sl(t)[0] else f'{p}.as_ptr(), {p}.len()' if sl(t) else p for p, t in ps)}) }}\n}}\n"
    return "#![no_std]\nmod c {\n    unsafe extern \"C\" {\n" + raw + "    }\n}\n\n" + safe

for name, body in (("node.c", node()), ("python.c", python()), ("hosted.zig", zig()), ("lib.rs", rust()), ("hosted.h", "#pragma once\n" + HEADER)):
    open(f"{out}/{name}", "w").write(body)
    print(name, body.count("\n"))
