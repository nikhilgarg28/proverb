#!/usr/bin/env bash
set -eu
export CARGO_TERM_COLOR=never
export RUST_TEST_THREADS=2
if [ -z "${PROVERB_LLVM_LIBRARY:-}" ]; then
    llvm=$(find "$(rustc --print sysroot)/lib" -name 'libLLVM.so.*' -print -quit)
    if [ -n "$llvm" ]; then export PROVERB_LLVM_LIBRARY="$llvm"; fi
fi

(
    cd lean
    lake build export test-core-spec-kernel Reference.FinishAgreement
    lake exe test-core-spec-kernel 'declaration scope,'
    lake exe test-core-spec-kernel 'signature scope,'
    lake exe test-core-spec-kernel 'joins, repeated shape'
    lake exe export chapter13 ../.core-open-scope-export 'declaration scope,' 'signature scope,' 'trait values,' "trait members, an opened type" 'trait members, two types that a body opens' 'joins, repeated shape'
)

python3 - <<'PY'
from pathlib import Path
from shutil import copyfile

out = Path(".core-open-scope-export")
corpus = Path("litmus-chapter13")
new = []
differences = []
for fixture in sorted(out.glob("*")):
    target = corpus / fixture.name
    if target.exists():
        if fixture.read_bytes() != target.read_bytes():
            differences.append(fixture.name)
        continue
    name, verdict, suffix = fixture.name.rsplit(".", 2)
    existing = list(corpus.glob(f"{name}.*.{suffix}"))
    if existing or not name.startswith(("declaration-scope-", "joins-repeated-shape-")):
        differences.append(f"{fixture.name} (existing: {', '.join(p.name for p in existing)})")
        continue
    new.append((fixture, target))
if differences:
    raise SystemExit("Existing exports differ:\n" + "\n".join(differences))
for fixture, target in new:
    copyfile(fixture, target)
print(f"{len(new) // 2} new Lean fixtures copied into the corpus")
PY
rm -r .core-open-scope-export

cd compiler
cargo test --locked -p proverb-core --lib -- name_scope_agrees_with_the_model structural_class_depth growing_supertrait_cycles_are_rejected_by_name --test-threads=2
cargo test --locked -p proverb-core --test edited_declarations --test program_admission -- an_any_is_followed_when_the_traits_that_it_names_trade_places signature_reads_through_scoped_search_invalidate_unchanged_bodies parallel_body_checks_keep_the_live_store_depth_on_success_and_failure --test-threads=2
cargo test --locked -p proverb-testkit --test source_execution -- associated_type_families_can_take_snapshots trait_value_patterns_preserve_the_opened_evidence trait_values_in_opened_aggregates --test-threads=2
cargo test --locked -p proverb-core --lib -- the_checker_agrees_with_the_model_on_every_program parallel_checking_preserves_the_models_verdicts_messages_and_fills the_printer_agrees_with_the_model_on_every_program the_exported_corpus_reads_and_writes_back_unchanged --test-threads=2
cargo fmt --all --check

# Remove the entry-scope and fresh-name guards in a disposable job snapshot.
kernel=crates/core/src/chapter13/kernel.rs
context=crates/core/src/chapter13/context.rs
scratch=$(mktemp -d)
cp "$kernel" "$scratch/kernel.rs"
cp "$context" "$scratch/context.rs"
restore() {
    cp "$scratch/kernel.rs" "$kernel"
    cp "$scratch/context.rs" "$context"
    rm -rf "$scratch"
}
trap restore EXIT
python3 - <<'PY'
from pathlib import Path

kernel = Path("crates/core/src/chapter13/kernel.rs")
source = kernel.read_text()
old = "self.find_scope_context(st, &self.scope[..self.entry_params])"
assert source.count(old) == 1
kernel.write_text(source.replace(old, "self.find_scope_context(st, &self.scope)"))
context = Path("crates/core/src/chapter13/context.rs")
source = context.read_text()
old = "            || self.type_names.iter().any(|n| n.as_str() == x)\n"
assert source.count(old) == 1
context.write_text(source.replace(old, ""))
PY
if cargo test --locked -p proverb-core --lib -- name_scope_agrees_with_the_model > "$scratch/mutation.log" 2>&1; then
    echo "The weakened checker passed the scope regressions"
    exit 1
fi
grep -F 'an opened dictionary is used in a sibling arm' "$scratch/mutation.log"
grep -F "a fresh final value has a const parameter's name" "$scratch/mutation.log"
grep -F "a payload name belongs to a const parameter" "$scratch/mutation.log"
grep -F "repeated shape skips the name of a const parameter" "$scratch/mutation.log"
echo "All four scope regressions detected their weakened rules"
