#!/bin/bash
# Export both crates to Lean, have Lean check them, and run the exported
# resolver. Needs a release build of the compiler and Lean on PATH.
# (`lake build` also works on these files, but takes minutes on Scopes.lean:
# the index it writes for editors is slow on large terms.)
set -eu
cd "$(dirname "$0")"
root=../../..
proverb=$root/compiler/target/release/proverb
mkdir -p build/Proverb
export LEAN_PATH=$PWD/build
python3 prelude.py $root/litmus-chapter13/prelude.json > Proverb/Prelude.lean
lean -o build/Proverb/Prelude.olean Proverb/Prelude.lean
lean -o build/Proverb/Run.olean Proverb/Run.lean
for crate in scopes small; do
  $proverb elab --core ../stage/$crate.prvb > build/$crate.json 2> build/$crate.log
  python3 export.py build/$crate.json ../stage/$crate.prvb > ${crate^}.lean
done
time lean -o build/Small.olean Small.lean
time lean -o build/Scopes.olean Scopes.lean
echo 'import Scopes
#print axioms Proverb.scopes.resolve_ok' | lean --stdin
time lean ByHand.lean
lean --run Eval.lean
