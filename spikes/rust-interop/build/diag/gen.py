"""Generate a shim with one function per instance the Proverb program uses, each
preceded by the Proverb span that asked for it; build it; map rustc's errors back."""
import json, subprocess, sys, re, time
USES = [  # (Proverb span, key type, value type): `IndexMap<K, V>::insert` instances
    ("app/src/main.prvb:12:5", "u64", "u32"),
    ("app/src/index.prvb:40:9", "f64", "u32"),      # f64: !Hash + !Eq — the program's error, not the bridge's
]
if len(sys.argv) > 1: USES = USES[:int(sys.argv[1])]
src = ["use indexmap::IndexMap;"]
for i, (span, k, v) in enumerate(USES):
    src += [f"// @pv {span}",
            f"#[no_mangle] pub extern \"C\" fn pv_insert_{i}(m: &mut IndexMap<{k}, {v}>, key: {k}, val: {v}) -> bool {{",
            f"    m.insert(key, val).is_some()", "}"]
open("src/lib.rs", "w").write("\n".join(src) + "\n")
t = time.time()
out = subprocess.run(["cargo", "build", "--release", "--message-format=json"], capture_output=True, text=True).stdout
print(f"shim build: {time.time()-t:.2f}s")
lines = open("src/lib.rs").read().splitlines()
for m in map(json.loads, out.splitlines()):
    msg = m.get("message")
    if m.get("reason") != "compiler-message" or msg["level"] != "error" or not msg["spans"]: continue
    sp = next(s for s in msg["spans"] if s["is_primary"])
    if sp["file_name"] != "src/lib.rs":
        print("bridge bug (error outside the shim):", msg["message"]); continue
    pv = next((re.match(r"// @pv (.*)", lines[j]).group(1) for j in range(sp["line_start"] - 1, -1, -1)
               if lines[j].startswith("// @pv ")), None)
    print(f"{pv}: error: {msg['message']}")
