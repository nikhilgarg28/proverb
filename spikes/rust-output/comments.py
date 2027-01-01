"""Compare each original file with its formatted counterpart, with multiplicity."""
from collections import Counter
from trials import WORK, Q, run, write

FIELD = "/// Entries since the last restart point."

def pairs(name, out):
    base = WORK/"inputs"/name
    if name == "packages":
        for pkg, target in [("app","src"), ("shapes","src/shapes")]:
            root = base/pkg/"src"
            for f in sorted(root.rglob("*.prvb")):
                yield f, out/target/f.relative_to(root).with_suffix(".rs")
    else:
        for f in sorted(base.rglob("*.prvb")):
            if "target" not in f.relative_to(base).parts:
                yield f, out/f.relative_to(base).with_suffix(".rs")

def audit(name, out, damage=None):
    files = list(pairs(name,out))
    args = [path for pair in files for path in pair]
    rows = run(Q, "run","--offline","--locked","-q","--","--comments",*args)
    comments = [[] for _ in args]
    for row in rows.stdout.splitlines():
        if row.startswith("COMMENT\t"):
            _, i, line, comment = row.split("\t",3)
            comments[int(i)].append((line,comment))
    total = 0
    moved = []
    for index,(path,_) in enumerate(files):
        available = Counter(t for _,t in comments[index*2+1])
        for line,comment in comments[index*2]:
            total += 1
            if available[comment]:
                available[comment] -= 1
            else:
                rel = path.relative_to(WORK/"inputs"/name)
                moved.append(f"{rel}:{line}\t{comment}\n")
    if damage is not None:
        extra = list((Counter(moved) - Counter(damage)).elements())
        assert len(moved)==len(damage)+1 and len(extra)==1 and FIELD in extra[0], moved
        return
    if name == "leveldb":
        assert total >= 122, "missing source comment tokens"
    report = out/"comments.txt"
    write(report,"".join(moved))
    assert report.read_text().splitlines()==[l.rstrip("\n") for l in moved]
    print(name,"files",len(files),"comments",total,"in Rust",total-len(moved),
          "in report",len(moved),flush=True)
    if name == "leveldb":
        file = out/"table/block_builder.rs"
        text = file.read_text()
        assert FIELD+"\n    counter: usize" in text
        try:
            write(file,text.replace(FIELD,"",1))
            audit(name,out,damage=moved)
        finally:
            write(file,text)
