set -eu
export CARGO_TERM_COLOR=never RUST_TEST_THREADS=2
llvm=$(find "$(rustc --print sysroot)/lib" -name 'libLLVM.so.*' -print -quit)
if [ -z "${PROVERB_LLVM_LIBRARY:-}" ] && [ -n "$llvm" ]; then export PROVERB_LLVM_LIBRARY="$llvm"; fi
cd compiler
corpus="the_checker_agrees_with_the_model_on_every_program"
cargo test --locked -p proverb-core --lib -- $corpus parallel_checking_preserves_the_models_verdicts_messages_and_fills the_printer_agrees_with_the_model_on_every_program the_exported_corpus_reads_and_writes_back_unchanged
cargo test --locked -p proverb-elab --test std_library --test std_coverage
cargo fmt --all --check
cargo clippy --locked -p proverb-core -p proverb-elab -p proverb-testkit --all-targets -- -D warnings
(cd .. && python3 lean/rule_inventory.py --base origin/main)
cargo xtask pr-check --base origin/claude/signature-scope
# Without the new check, the corpus must disagree.
cp crates/core/src/chapter13/check.rs /tmp/check.rs.keep
sed -i 's/if super::opened::closed_type_named(body, &all, &mut vec!\[\]) {/if false \&\& super::opened::closed_type_named(body, \&all, \&mut vec![]) {/' crates/core/src/chapter13/check.rs
grep -q 'if false && super::opened' crates/core/src/chapter13/check.rs
rc=0
cargo test --locked -p proverb-core --lib -- $corpus > /tmp/mutation.log 2>&1 || rc=$?
cp /tmp/check.rs.keep crates/core/src/chapter13/check.rs
[ $rc != 0 ]
grep -o 'declaration.scope[^:]*sibling.arm[^:]*' /tmp/mutation.log | head -5 || tail -20 /tmp/mutation.log | cut -c1-300
echo "Removing the new check makes the corpus comparison fail"
