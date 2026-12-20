"""Test-only switches around checked entry lowering, never installed in Proverb."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scan_study import prepare
from run import compile_probe


def edit(path, old, new):
    code = path.read_text()
    assert code.count(old) == 1, old
    path.write_text(code.replace(old, new))


def adapter(root):
    src = prepare(root)
    # The harness supplies initialized disjoint buffers and calls only process.
    edit(src, "native.optimize && ids[i] == kernel(p).0,", "native.optimize,")
    lower = src.parent / "lower.rs"
    edit(lower, 'std::env::args().nth(5).as_deref() == Some("new") && ', '')
    abi = src.parent / "abi.rs"
    edit(abi, "if leaf\n                && a.mode", """if (leaf || std::env::var_os("EXTENTS").is_some())
                && a.mode""")
    edit(lower, "if [left, right].iter().any", """if std::env::var_os("LOCAL").is_none()
                    && [left, right].iter().any""")
    return src


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    root.mkdir(parents=True, exist_ok=True)
    compile_probe(adapter(root), root / "probe")
