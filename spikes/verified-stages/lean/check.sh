#!/bin/bash
# Export both crates to Lean, have Lean check them, and run the exported
# resolver. Needs a release build of the compiler and Lean on PATH.
# (`lake build` also works on these files, but takes minutes on Scopes.lean:
# the index it writes for editors is slow on large terms.)
set -eu
cd "$(dirname "$0")"
root=../../..
proverb=${PROVERB:-$root/compiler/target/release/proverb}
mkdir -p build/Proverb
export LEAN_PATH=$PWD/build
python3 prelude.py $root/litmus-chapter13/prelude.json > Proverb/Prelude.lean
lean -o build/Proverb/Prelude.olean Proverb/Prelude.lean
lean -o build/Proverb/Run.olean Proverb/Run.lean
cp $root/lean/Proverb/LinearCertificate.lean Proverb/
lean -o build/Proverb/LinearCertificate.olean Proverb/LinearCertificate.lean
for crate in scopes scopes_short small; do
  $proverb elab --core ../stage/$crate.prvb > build/$crate.json 2> build/$crate.log
  python3 export.py build/$crate.json ../stage/$crate.prvb > ${crate^}.lean
done
time lean -o build/Small.olean Small.lean
time lean -o build/Scopes.olean Scopes.lean
time lean -o build/Scopes_short.olean Scopes_short.lean
echo 'import Scopes
#print axioms Proverb.scopes.resolve_ok' | lean --stdin
echo 'import Scopes_short
#print axioms Proverb.scopes_short.resolve_ok' | lean --stdin
time lean ByHand.lean
lean --run Eval.lean
