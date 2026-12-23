"""Temporary 32-bit and shift-before-truncate controls for the generated-window benchmarks."""
import json
import shutil
import sys

from compare import SUITE

sys.path.insert(0, str(SUITE))
from external.run import BACKEND, ROOT, command, compile_probe, integers


def width_adapter(root):
    # Change just the lane choice, leaving fusion and the LLVM pipeline alone.
    dest = root / "words"
    shutil.copytree(ROOT / BACKEND, dest)
    tuning = dest / "tuning.rs"
    src = tuning.read_text()
    if src.count("let narrow = bytes") != 1:
        raise ValueError("expected one window lane selection")
    tuning.write_text(src.replace("let narrow = bytes",
                                  'let narrow = std::env::args().nth(3).unwrap() == "truncate" && bytes'))
    window = dest / "lower/window.rs"
    src = window.read_text()
    anchor = "if narrow && (24..32).contains(&k)"
    if src.count(anchor) != 1:
        raise ValueError("expected one halfword gather")
    window.write_text(src.replace(anchor, "if false"))
    lib = dest / "lib.rs"
    lib.write_text(lib.read_text() + """
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let p = serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    let image = proverb_codegen::VerifiedProgram::new(p, 1).unwrap();
    let roots = image.exported_functions().map(|(i, _)| i).collect::<Vec<_>>();
    let opts = Options::model_memory();
    let prepared = Prepared::for_roots(image.interface(), &opts, &roots).unwrap();
    let native = NativeOptions { optimize: true, retain_ir: true };
    let out = emit_for_cpu(&prepared, &native, None, TargetCpu::Native).unwrap();
    let ir = out.ir.unwrap();
    assert!(ir.contains("call i32 @llvm.vector.reduce.add.v64i32"));
    assert_eq!(ir.contains("shufflevector <64 x i16>"), args[3] == "truncate");
    std::fs::write(&args[2], out.object).unwrap();
}
""")
    return compile_probe(lib, dest / "compile")


def build_controls(probe, driver, src, root, bins):
    exe = root / "control"
    core = exe.with_suffix(".core.json")
    core.write_text(command(driver, "elab", src, "--core"))
    ir = exe.with_suffix(".json")
    ir.write_text(json.dumps(json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=integers)))
    for name in ("words", "truncate"):
        bins[name] = root / name
        obj = bins[name].with_suffix(".o")
        command(probe, ir, obj, name)
        command("cc", "-O3", SUITE / "harness.c", obj, "-o", bins[name])
