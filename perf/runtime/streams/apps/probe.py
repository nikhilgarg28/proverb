"""Test-only switches around checked entry lowering, never installed in Proverb."""
from pathlib import Path
import sys
import shutil

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bench import HERE
from run import BACKEND, ROOT, compile_probe


def edit(path, old, new):
    code = path.read_text()
    assert code.count(old) == 1, old
    path.write_text(code.replace(old, new))


def adapter(root):
    dest = root/"adapter"
    shutil.copytree(ROOT/BACKEND, dest, dirs_exist_ok=True)
    src = dest/"lib.rs"
    s = src.read_text()
    replacements = {
        "native.optimize && entry.is_some(),": "native.optimize,",
        ".chain(entry)": ".chain(entry).chain([kernel(p).0])",
        "let out = llvm::compile(&ir,": "expose(&mut ir,p);let out = llvm::compile(&ir,",
    }
    for old, new in replacements.items():
        assert s.count(old) == 1
        s = s.replace(old, new)
    harness = (HERE/"adapter.rs").read_text()
    begin, end = harness.index("fn expose("), harness.index("fn main()")
    src.write_text(s+"\n"+harness[:begin]+"""
fn expose(ir: &mut String, p: &Program) {
    let (id, _) = kernel(p);
    let header = format!("define internal i32 @pv_f{id}(");
    assert_eq!(ir.matches(&header).count(), 1);
    *ir = ir.replace(&header, "define i32 @bench(");
}
""" + harness[end:])
    lower = src.parent / "lower.rs"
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
