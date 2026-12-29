"""Compare the five examples' proof templates and optionally rerun the diary mutations."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

# Pin the intended holes. Losing an entire template must fail the comparison.
SCENARIOS = {
    "hashmap": {"overwrite": 2, "erase_other": 1},
    "lz4": {"encode_then_decode": 1, "long_roundtrip": 0},
    "json": {"locate_then_emit": 1},
    "bplus": {"round_trip": 1, "partition": 1},
    "allocators": {"two_sizes": 1, "reclaim": 2, "first_fit": 1},
}
TEMPLATE = re.compile(rb"(?m)^#\[cfg\(false\)\]\nfn (\w+)\b")
HOLE = re.compile(rb"(?m)^( +)by \{\n\1    (todo)\n\1\};")


def closing_brace(code, start):
    """Find the matching brace in these fixtures, including nested proof closures."""
    depth = 0
    for token in re.compile(rb"""[{}'"]|//|/\*""").finditer(code, start):
        if token[0] == b"{":
            depth += 1
        elif token[0] == b"}":
            depth -= 1
            if depth == 0:
                return token.start()
        else:
            # The fixtures have no strings or comments in scenario bodies.
            # Refuse to guess whether a brace in either is a delimiter.
            raise ValueError("scenario contains a literal or comment that needs a parser")
    raise ValueError("unclosed scenario or proof block")


def function(code, name):
    hits = list(re.finditer(rb"(?m)^fn " + name.encode() + rb"\b", code))
    if len(hits) != 1:
        raise ValueError(f"expected one definition of {name}, found {len(hits)}")
    start = hits[0].start()
    end = closing_brace(code, code.index(b"{", start))
    return code[start:end + 1]


def compare(package, spec, impl):
    """Check the protected bytes and return each proof's extent in impl."""
    expected = SCENARIOS[package]
    names = [m[1].decode() for m in TEMPLATE.finditer(spec)]
    if sorted(names) != sorted(expected):
        raise ValueError(f"{package} expected templates {list(expected)}, found {names}")
    proofs = []
    for name, count in expected.items():
        template = function(spec, name)
        actual = function(impl, name)
        holes = list(HOLE.finditer(template))
        if len(holes) != count or template.count(b"todo") != count:
            raise ValueError(f"{package}/{name} expected {count} proof templates")
        before = after = 0
        for hole in holes:
            prefix = template[before:hole.start(2)]
            if not actual.startswith(prefix, after):
                raise ValueError(f"{package}/{name} differs before a proof")
            start = after + len(prefix)
            opening = actual.rindex(b"{", after, start)
            closing = closing_brace(actual, opening)
            if not actual[start:closing].strip():
                raise ValueError(f"{package}/{name} empty proof")
            # Resume the byte comparison at the newline before the closing brace.
            after = closing - len(hole[1]) - 1
            before = hole.end(2)
            by = actual.rindex(b"by", 0, opening)
            offset = impl.index(actual)
            proofs.append((offset + by, offset + closing + 1))
        if template[before:] != actual[after:] or re.search(rb"\btodo\b", actual):
            raise ValueError(f"{package}/{name} changed outside a proof or has an unfilled todo")
    return proofs


# Each change used to verify and fail a separate client. Require a failure
# at the precise proof obligation once a stronger contract catches it.
MUTATIONS = {
    "hashmap": ("lib", "let marker: Slot<K, V> = Slot::Deleted;",
                "if i == 0 { return Some(v); }\n            let marker: Slot<K, V> = Slot::Deleted;",
                "collision_across_zero"),
    "lz4": ("lib", "if input.len() - pos < 2 {", "if input.len() - pos > 0 { return None; }\n"
            "        if input.len() - pos < 2 {", "overlapping_match_and_exact_fit"),
    "json": ("impl", "let s = locate(&input, &key)?;", "if key.len() > 0 { return None; }\n"
             "    let s = locate(&input, &key)?;", "last_equal_key_wins"),
    # A full leaf can still split when the root has space.
    "bplus": ("index", "if len > 8 {\n        return None;",
              "if len >= 8 {\n        return None;", "first_across_pages"),
    # If this slot fits, prefer any later fit. A recursive hit has its own Grid proof.
    "allocators": ("impl", "if vacant(&tags, start, w) {", """if vacant(&tags, start, w) {
        if let Some(p) = find(&tags, start + w, w) {
            let _next: @Grid(start, w, p) = Grid::Next @ _;
            return Some(p);
        }""", "buddy_bitmap"),
}


def check_client(driver, root, client, mutated):
    manifest = root / "Proverb.toml"
    subprocess.run([driver, "check", "--manifest-path", manifest, "--bin", root.name],
                   check=True)
    test = subprocess.run(
        [driver, "test", "--manifest-path", manifest, "--", "--require-match", "--format", "json"],
        stdout=subprocess.PIPE, text=True,
    )
    events = [json.loads(line) for line in test.stdout.splitlines()]
    matches = [e for e in events if e["event"] == "finished" and e["name"] == client]
    wanted = "failed" if mutated else "ok"
    if (len(matches) != 1 or matches[0]["status"] != wanted
            or (test.returncode != 0) != mutated):
        raise RuntimeError(f"{root.name}/{client} expected {wanted}, got\n{test.stdout}")


def omit_proofs(driver, root, proofs):
    path = root / "src" / "impl.prvb"
    source = path.read_bytes()
    for start, end in proofs:
        # Only the current block is omitted. Require the failure at this goal.
        goal = source.rindex(b"prove!", 0, start)
        path.write_bytes(source[:start].rstrip() + source[end:])
        result = subprocess.run(
            [driver, "check", "--manifest-path", root / "Proverb.toml", "--bin", root.name, "--json"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        errors = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        if result.returncode != 1 or not any(
            e.get("code") == "P0312" and Path(e["file"]) == path and e["primary"]["start"] == goal
            for e in errors
        ):
            raise RuntimeError(f"{root.name} expected P0312 at byte {goal}, got\n{result.stdout}")
    path.write_bytes(source)
    print(f"{root.name} all {len(proofs)} proof omissions rejected at their goals", flush=True)


def reject_empty_slot(driver, root):
    """Change both the marker and its description. The probe must still be able to pass."""
    path = root / "src" / "lib.prvb"
    source = path.read_bytes()
    start = source.index(b"let marker:", source.index(b"pub fn remove<"))
    end = source.index(b"Some(v)", start)
    if source[start:end].count(b"Slot::Deleted") != 2:
        raise ValueError("expected the marker and the proof describing it")
    edited = source[:start] + source[start:end].replace(b"Slot::Deleted", b"Slot::Empty") + source[end:]
    goal = edited.index(b"prove!(_) by |g: Goal| g.open(names!(passes))", start)
    require_rejection(driver, root, path, edited, goal)
    print("hashmap deletion to Empty rejected at the probe proof", flush=True)


def reject_always_none(driver, root):
    """The counter guarantee must rule out a reader that always rejects."""
    path = root / "src" / "impl.prvb"
    source = path.read_bytes()
    start = source.index(b"\n{\n", source.index(b"fn project(")) + 3
    end = closing_brace(source, start - 2)
    edited = source[:start] + b"    None\n" + source[end:]
    require_rejection(driver, root, path, edited, start + 4)
    print("json always returning None rejected at the return", flush=True)


def reject_cut_extension(driver, root):
    """Stop after the first 255 even though another byte is required."""
    path = root / "src" / "lib.prvb"
    source = path.read_bytes()
    guard = b"if pos >= input.len() {"
    start = source.index(guard, source.index(b"fn read_length("))
    edited = source[:start] + source[start:].replace(guard, b"if pos >= input.len() || n > 15 {", 1)
    goal = edited.index(b"_no:", start)
    require_rejection(driver, root, path, edited, goal)
    print("lz4 premature rejection of extended lengths caught at the refusal", flush=True)


def reject_length_only(driver, root):
    """Weaken just the public byte guarantee and its matching implementation signature."""
    spec = root / "src" / "spec.prvb"
    path = root / "src" / "impl.prvb"
    public = spec.read_bytes()
    source = path.read_bytes()
    post = b"        @(forall |i: Nat| i < length(data) ==> final!(out)[i] === u8::model(read_at(data, i, _))),\n"
    result = b"return n # (_, _, _);"
    if public.count(post) != 1 or source.count(post) != 1 or source.count(result) != 1:
        raise ValueError("expected the byte guarantee and its proof slot")
    edited = source.replace(post, b"").replace(result, b"return n # (_, _);")
    goal = edited.index(b"prove!(forall", edited.index(b"fn long_roundtrip("))
    spec.write_bytes(public.replace(post, b""))
    require_rejection(driver, root, path, edited, goal)
    spec.write_bytes(public)
    print("lz4 length alone failed at the byte equality in long_roundtrip", flush=True)


def reject_late_fit(driver, root, path, edited):
    """Check both the private search and the public contract used by a caller."""
    later = edited.index(b"return Some(p);", edited.index(b"let _next:"))
    require_rejection(driver, root, path, edited, later)
    print("allocators skipping a fitting block rejected at the later return", flush=True)

    spec = root / "src" / "spec.prvb"
    public = spec.read_bytes()
    source = path.read_bytes()
    post = b"""
                    && forall |q: Nat|
                        Grid(0, width, q) ==> Free(snapshots(snap!(tags)), q, width) ==> p <= q"""
    if public.count(post) != 1 or source.count(post) != 1:
        raise ValueError("expected the first-fit guarantee of take")
    weaker = source.replace(post, b"")
    goal = weaker.index(b"first: @(", weaker.index(b"fn first_fit("))
    spec.write_bytes(public.replace(post, b""))
    require_rejection(driver, root, path, weaker, goal)
    spec.write_bytes(public)
    print("allocators missing first-fit guarantee caught in first_fit", flush=True)


def reject_bad_scans(driver, root):
    """Require a stored value, the inclusive lower bound and both client proofs."""
    path = root / "src" / "impl.prvb"
    source = path.read_bytes()
    start = source.index(b"let stored: @(key ===")
    # Shadow the actual read. The replacement satisfies the lower bound
    # but must still be justified by the same used slot.
    edited = source[:start] + b"let key = low;\n            " + source[start:]
    require_rejection(driver, root, path, edited, edited.index(b"prove!(_)", start))
    print("bplus invented in-range value rejected at the leaf read", flush=True)

    guard = b"if low <= key {"
    if source.count(guard) != 1:
        raise ValueError("expected the inclusive lower bound")
    edited = source.replace(guard, b"if low < key {")
    goal = edited.index(b"prove!(_)", edited.index(b"let _below: @(key < low)"))
    require_rejection(driver, root, path, edited, goal)
    print("bplus skipping the lower endpoint rejected at the skip proof", flush=True)

    # Preserve arity and all other promises. The library must still check
    # before we look for the missing fact in the independent caller.
    spec = root / "src" / "spec.prvb"
    public = spec.read_bytes()
    manifest = root / "Proverb.toml"
    client = root / "tests" / "index.prvb"
    index = client.read_bytes()
    for post, claim, label in [
        (b"==> Member(model!(tree), final!(out)[j])", b"Some(out[0])", "membership"),
        (b"==> Prefix(model!(tree), low, high, snapshots(snap!(final!(out))), written)",
         b"_absent: @(", "prefix"),
    ]:
        if source.count(post) != 1 or public.count(post) != 1:
            raise ValueError(f"expected the {label} guarantee of scan")
        for file, content in [(spec, public), (path, source)]:
            file.write_bytes(content.replace(post, b"==> true"))
        subprocess.run([driver, "check", "--lib", "--manifest-path", manifest], check=True)
        goal = index.index(claim, index.index(b"fn first_in_range("))
        result = subprocess.run(
            [driver, "test", "--manifest-path", manifest, "--test", "index", "--json"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        expect_rejection_at(result, client, goal)
        spec.write_bytes(public)
        path.write_bytes(source)
        print(f"bplus missing {label} guarantee caught in first_in_range", flush=True)


def expect_rejection_at(result, path, goal):
    errors = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
    if result.returncode != 1 or not any(
        e.get("code") == "P0312" and Path(e["file"]) == path and e["primary"]["start"] == goal
        for e in errors
    ):
        raise RuntimeError(f"expected P0312 in {path} at {goal}, got\n{result.stdout}")


def require_rejection(driver, root, path, edited, goal):
    source = path.read_bytes()
    path.write_bytes(edited)
    result = subprocess.run(
        [driver, "check", "--lib", "--manifest-path", root / "Proverb.toml", "--json"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    expect_rejection_at(result, path, goal)
    path.write_bytes(source)


def exercise(driver, package, proofs):
    stem, original, replacement, client = MUTATIONS[package]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve() / package
        shutil.copytree(HERE / package, root, ignore=shutil.ignore_patterns("target"))
        path = root / "src" / f"{stem}.prvb"
        source = path.read_text()
        if source.count(original) != 1:
            raise ValueError(f"{path} expected one mutation site")
        check_client(driver, root, client, False)
        omit_proofs(driver, root, proofs)
        if package == "hashmap":
            reject_empty_slot(driver, root)
        if package == "lz4":
            reject_cut_extension(driver, root)
            reject_length_only(driver, root)
        if package == "bplus":
            reject_bad_scans(driver, root)
        if package == "json":
            reject_always_none(driver, root)
        edited = source.replace(original, replacement)
        if package == "allocators":
            reject_late_fit(driver, root, path, edited.encode())
            return
        path.write_text(edited)
        check_client(driver, root, client, True)
        print(f"{package} mutation verified and {client} caught it", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", choices=SCENARIOS, help="limit the check to one package")
    parser.add_argument("--mutations", action="store_true", help="also check and test temporary copies")
    parser.add_argument("--driver", default="proverb", help="compiler for --mutations")
    args = parser.parse_args()
    for package in [args.package] if args.package else SCENARIOS:
        src = HERE / package / "src"
        proofs = compare(package, (src / "spec.prvb").read_bytes(), (src / "impl.prvb").read_bytes())
        print(f"{package} checked {len(proofs)} proof replacements", flush=True)
        if args.mutations:
            exercise(args.driver, package, proofs)


if __name__ == "__main__":
    main()
