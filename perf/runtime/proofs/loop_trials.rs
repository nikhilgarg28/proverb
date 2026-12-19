// Standalone experiment. Keep the compiler's IR entry points private.
#[allow(dead_code)]
#[path = "../../../compiler/crates/backend_llvm/src/llvm.rs"]
mod llvm;
use proverb_backend_llvm::TargetCpu;

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let ir = std::fs::read_to_string(&args[1]).unwrap();
    let cpu = args[2].parse().unwrap();
    let compiled = llvm::compile(&ir, true, false, cpu).unwrap();
    std::fs::write(&args[3], compiled.object).unwrap();
}
