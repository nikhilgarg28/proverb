"""Usage: python3 invalidation.py /absolute/path/to/proverb > changes.jsonl"""

from measure import measure, TemporaryDirectory, Path

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "Proverb.toml").write_text('[package]\nname = "bench"\n')
    src = root / "src"
    src.mkdir()
    lib = "".join(f"pub mod m{i};\n" for i in range(10))
    lib += "".join(
        f"#[test] fn probe{i}() {{ assert(m{i % 10}::leaf{i // 10}() > 0u32); }}\n"
        for i in range(100)
    )
    (src / "lib.prvb").write_text(lib)
    for m in range(10):
        (src / f"m{m}.prvb").write_text(
            "".join(f"pub fn leaf{j}() -> u32 {{ {j + 1}u32 }}\n" for j in range(100))
        )
    srcfile = src / "m9.prvb"
    start = srcfile.read_text()
    args = ["test", "probe0", "--", "--exact"]
    for i, (case, content) in enumerate(
        [
            ("cold", start),
            ("warm", start),
            ("unrelated body", start.replace("100u32", "101u32")),
            (
                "unrelated signature",
                start.replace("leaf99()", "leaf99(x: u32)").replace("100u32", "x"),
            ),
            ("new unrelated function", start + "pub fn spare() -> u32 { 101u32 }\n"),
            ("new unrelated type", start + "pub struct Extra { pub value: u32 }\n"),
            ("unchanged after restore", start),
        ]
    ):
        if i > 2:
            srcfile.write_text(start)
            measure(root, 1000, "restore before " + case, args, i)
        srcfile.write_text(content)
        measure(root, 1000, case, args, i)
