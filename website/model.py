"""Read Proverb's source formats. No network or compiler required."""

import json
import re
from collections import Counter, defaultdict
from pathlib import Path
from string import ascii_lowercase

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
MARKER = re.compile(r"^r\[([a-z0-9._-]+)\][ \t]*$", re.MULTILINE)
TITLE = json.loads((SITE / "content/titles.json").read_text())


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def files(pattern):
    return sorted(p.relative_to(ROOT).as_posix() for p in ROOT.glob(pattern))


def document(path):
    title, body = read(path).split("\n", 1)
    meta = dict(re.findall(r"^- \*\*(\w+):\*\*\s*(.+)$", body, re.MULTILINE))
    return {
        "path": path,
        "title": title.removeprefix("# ").strip(),
        "text": body.strip(),
        "kind": meta.get("Kind"),
        "status": meta.get("Status"),
        "slug": Path(path).stem,
    }


def examples():
    """Use only explicit citations. An expected outcome isn't a compiler result."""
    cases = defaultdict(list)
    for path in files("litmus/**/*.prvb"):
        src = read(path)
        ids = re.findall(r"^//~ spec:\s*(.+)$", src, re.MULTILINE)
        code = re.sub(r"^(?://~[^\n]*\n)+", "", src).strip()
        for rule in set(re.findall(r"[\w.-]+", ",".join(ids))):
            cases[rule].append((path, code))
    for path in files("litmus-packages/**/*.json"):
        case = json.loads(read(path))
        parts = case.get("files", {})
        code = "\n\n".join(
            f"// {name}\n{value.strip()}"
            for name, value in parts.items()
            if name.endswith(".prvb")
        )
        for rule in case.get("spec", []):
            cases[rule].append((path, code))
    for path in files("litmus-core/*.json"):
        case = json.loads(read(path))
        if case.get("rule"):
            cases[case["rule"]].append((path, ""))
    return cases


def sections(text):
    """Recognize headings and markers only outside Markdown fences."""
    heading = None
    rule = None
    start = 0
    fence = ""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if fence:
            if line.strip().rstrip(fence[0]) == "" and line.strip().startswith(fence):
                fence = ""
            continue
        if m := re.match(r"^ {0,3}(`{3,}|~{3,})", line):
            fence = m[1]
            continue
        m = MARKER.fullmatch(line)
        if line.startswith("r[") and not m:
            raise ValueError(f"Malformed rule marker on line {i + 1}: {line}")
        if line.startswith("## ") or m:
            yield heading, rule, start + 1, "\n".join(lines[start:i]).strip()
            if not m:
                heading = line[3:].strip()
            rule = m[1] if m else None
            start = i if rule else i + 1
    yield heading, rule, start + 1, "\n".join(lines[start:]).strip()


def chapters(rfcs, issues, cases):
    related = defaultdict(list)
    for doc in rfcs:
        table = re.search(
            r"^## Rules\s*\n(.*?)(?=^## |\Z)", doc["text"], re.DOTALL | re.MULTILINE
        )
        if table:
            for rule in set(
                re.findall(r"^\|\s*`([^`]+)`\s*\|", table[1], re.MULTILINE)
            ):
                related[rule].append(doc)
    for doc in issues:
        if doc["status"] != "closed":
            for line in doc["text"].splitlines():
                if line.startswith("- **Rules:**"):
                    for rule in re.findall(r"`([^`]+)`", line):
                        related[rule].append(doc)
    paths = files("spec/[0-9]*.md")
    numbers = [int(Path(p).name.split("-")[0]) for p in paths]
    counts = Counter(numbers)
    seen = Counter()
    chapters, rules = [], {}
    for path, n in zip(paths, numbers):
        num = str(n) + (ascii_lowercase[seen[n]] if counts[n] > 1 else "")
        seen[n] += 1
        text = read(path)
        title = re.sub(r"^# \d+\.\s*", "", text.splitlines()[0])
        ch = {
            "title": title,
            "num": num,
            "path": path,
            "url": f"spec/{Path(path).stem}/",
            "sections": [],
        }
        chapters.append(ch)
        for heading, key, line, body in sections(text):
            if not key and not heading:
                ch["intro"] = body.partition("\n")[2].strip()
                continue
            if not key or not ch["sections"]:
                section = {
                    "title": heading or title,
                    "num": f"{num}.{len(ch['sections']) + 1}",
                    "intro": "" if key else body,
                    "rules": [],
                }
                ch["sections"].append(section)
            if not key:
                continue
            if key in rules:
                raise ValueError(f"Duplicate rule {key} in {path}:{line}")
            body = body.partition("\n")[2].strip()
            if not body:
                raise ValueError(f"Empty rule {key}")
            label = key.partition(".")[2] or key
            label = label.replace(".", " ").replace("-", " ")
            examples_for_rule = cases.get(key, [])
            options = [(p, c) for p, c in examples_for_rule if c and ".open." not in p]
            example = min(
                options, key=lambda t: (".reject." in t[0], len(t[1])), default=None
            )
            r = {
                "id": key,
                "title": TITLE.get(key, label[0].upper() + label[1:]),
                "num": f"{section['num']}.{len(section['rules']) + 1}",
                "line": line,
                "url": ch["url"] + "#" + key,
                "section": section["title"],
                "body": body,
                "cases": [p for p, _ in examples_for_rule],
                "related": related[key],
                "example": None if "```" in body else example,
            }
            rules[key] = r
            section["rules"].append(r)
        if not ch["sections"]:
            raise ValueError(f"No sections in {path}")
    return chapters, rules


def history(path):
    return [json.loads(line) for line in read(path).splitlines() if line.strip()]


def measurements(runtime_path):
    runtime = []
    for entry in history(runtime_path):
        if not entry["correctness"] or not all(
            t["passed"] for t in entry["correctness"]
        ):
            raise ValueError("Invalid benchmark run " + entry["run_id"])
        rows = defaultdict(dict)
        for r in entry["results"]:
            rows[r["algorithm"] + " · " + r["variant"]][r["config"]] = (
                r["median_ns"] / 1e6
            )
        runtime.append(
            {
                "date": entry["timestamp_utc"],
                "cpu": entry["cpuinfo"],
                "commit": entry["proverb_revision"],
                "rounds": entry["rounds"],
                "rows": dict(rows),
            }
        )
    compile_runs = []
    for entry in history("perf/log.jsonl"):
        rows = [
            (
                r.get("stage", "core-check"),
                r.get("program", "—"),
                r.get("threads", "—"),
                r["check_ms"],
            )
            for r in entry["results"]
            if isinstance(r.get("check_ms"), (int, float))
        ]
        if rows:
            compile_runs.append(
                {
                    "date": entry["date"],
                    "commit": entry["commit"],
                    "cpu": entry["machine"].get("cpu", ""),
                    "rows": rows,
                }
            )
    return runtime[::-1], compile_runs[::-1]
