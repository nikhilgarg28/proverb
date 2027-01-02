set -e
cd lean
lake build Proverb.CoreSpec.KernelLitmus Proverb.CoreSpec.Export Proverb.CoreSpec.Instances 2>&1 | tail -3
lake env lean --run ScratchReview.lean 2>&1 | cut -c1-600 || true
cd ../compiler
cargo test -p proverb-core --test scratch_review -- --nocapture 2>&1 | grep -v "^ *Compiling" | cut -c1-900 | tail -60
