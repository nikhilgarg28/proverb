"""Risk R2: are a crate's APIs additive in its features?

Proverb would type-check a library package against the features it asks for,
and link it into a program whose unified features may be larger. That is sound
only if a larger feature set never removes an item or changes a signature.

    python3 features.py WORKDIR

For each (crate, smaller features, larger features) below, generate rustdoc
JSON for both and report every public item that is missing or different in
the larger set. Items are keyed by path (free items) or by impl header + name
(methods), and compared after erasing rustdoc ids, spans, docs and attributes.
"""
import json, os, subprocess, sys

CASES = [
    # crate, version, smaller (default-features, features), larger
    ("tokio", "1", (True, []), (True, ["full"])),
    ("regex", "1", (False, ["std"]), (True, [])),
    ("serde_json", "1", (True, []), (True, ["preserve_order", "arbitrary_precision", "raw_value", "float_roundtrip"])),
    ("indexmap", "2", (True, []), (True, ["serde", "rayon"])),
    ("uuid", "1", (True, ["v4"]), (True, ["v4", "v7", "serde", "fast-rng"])),
    ("chrono", "0.4", (False, ["alloc"]), (True, ["serde"])),
    ("bytes", "1", (False, []), (True, ["serde"])),
    ("hashbrown", "0.15", (False, []), (True, ["serde", "rayon", "raw-entry"])),
    ("itertools", "0.14", (False, ["use_alloc"]), (True, [])),
    ("log", "0.4", (True, []), (True, ["std", "kv", "kv_std"])),
    ("url", "2", (True, []), (True, ["serde"])),
    ("rand", "0.9", (False, ["alloc"]), (True, [])),
    ("smallvec", "1", (True, []), (True, ["union", "const_generics", "write", "serde"])),
    ("time", "0.3", (False, []), (True, ["formatting", "parsing", "macros", "serde"])),
]

DROP = {"id", "span", "docs", "links", "attrs", "crate_id", "deprecation", "visibility"}

MEMBERS = {"impls", "implementations", "items"}   # compared one by one, not as id lists

def norm(x, index, paths):
    """Erase ids: a resolved path is named by the path rustdoc prints; a field or
    variant id is replaced by the field or variant itself."""
    if isinstance(x, dict):
        if "path" in x and "id" in x and str(x["id"]) in paths:      # a resolved path: its canonical name
            x = dict(x, path="::".join(paths[str(x["id"])]["path"]))
        return {k: norm(v, index, paths) for k, v in sorted(x.items()) if k not in DROP | MEMBERS}
    if isinstance(x, list):
        return [norm_ref(v, index, paths) if isinstance(v, int) else norm(v, index, paths) for v in x]
    return x

def norm_ref(i, index, paths):
    it = index.get(str(i))
    if it is None: return "?"
    return {"name": it.get("name"), "inner": norm(it.get("inner"), index, paths)}

def items(doc):
    idx, paths = doc["index"], doc["paths"]
    out = {}
    for i, it in idx.items():
        if it.get("crate_id") != 0: continue
        inner = it.get("inner", {})
        if "impl" in inner:
            imp = inner["impl"]
            if imp.get("is_synthetic") or imp.get("blanket_impl"): continue
            head = json.dumps(norm({"for": imp["for"], "trait": imp.get("trait"),
                                    "generics": imp["generics"]}, idx, paths), sort_keys=True)
            for m in imp["items"]:
                mi = idx.get(str(m))
                if mi and mi.get("name"):
                    out[("impl", head, mi["name"])] = json.dumps(norm(mi.get("inner"), idx, paths), sort_keys=True)
        elif i in paths and it.get("name"):
            key = ("item", "::".join(paths[i]["path"]), it["name"])
            ne = any("non_exhaustive" in json.dumps(a) for a in it.get("attrs", []))
            out[key] = json.dumps(dict(norm(inner, idx, paths), non_exhaustive=ne), sort_keys=True)
    return out

def rustdoc(work, crate, version, default, feats, tag):
    d = os.path.join(work, f"{crate}-{tag}")
    os.makedirs(os.path.join(d, "src"), exist_ok=True)
    open(os.path.join(d, "src", "lib.rs"), "w").write("")
    fl = ", ".join(f'"{f}"' for f in feats)
    open(os.path.join(d, "Cargo.toml"), "w").write(
        f'[package]\nname = "probe-{tag}"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n'
        f'[dependencies]\n{crate} = {{ version = "{version}", default-features = {str(default).lower()}, features = [{fl}] }}\n')
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", CARGO_TARGET_DIR=os.path.join(work, "target"))
    subprocess.run(["cargo", "rustdoc", "-q", "-p", crate, "--", "-Zunstable-options", "--output-format", "json"],
                   cwd=d, env=env, check=True, capture_output=True)
    return json.load(open(os.path.join(work, "target", "doc", crate.replace("-", "_") + ".json")))

def main():
    work = sys.argv[1]
    total_bad = 0
    for crate, version, small, large in CASES:
        try:
            a = items(rustdoc(work, crate, version, *small, "small"))
            b = items(rustdoc(work, crate, version, *large, "large"))
        except subprocess.CalledProcessError as e:
            print(f"{crate}: rustdoc failed: {e.stderr.decode()[-300:]}"); continue
        missing = [k for k in a if k not in b]
        changed = [k for k in a if k in b and a[k] != b[k]]
        total_bad += len(missing) + len(changed)
        print(f"{crate}: {len(a)} items -> {len(b)}; missing {len(missing)}, changed {len(changed)}")
        for k in (missing + changed)[:6]:
            tag = "missing" if k in missing else "changed"
            print(f"    {tag}: {k[0]} {k[1][:110]} :: {k[2]}")
            if tag == "changed":
                x, y = a[k], b[k]
                p = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]), 0)
                print(f"        small: …{x[max(0, p-120):p+100]}\n        large: …{y[max(0, p-120):p+100]}")
    print(f"non-additive items: {total_bad}")

main()
