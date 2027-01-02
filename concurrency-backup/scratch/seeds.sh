# seeds.sh <worktree> <tag> ranges...
. /tmp/runs3/env.sh; W=$1; G=$2; shift 2; cd $W/compiler/crates/core
X=${BIN:-$W/compiler/target/debug/build/proverb-core/e6dd68f2e675d394/out/edited_declarations-e6dd68f2e675d394}
for r in "$@"; do (PROVERB_SEEDS=$r timeout 560 $X every_decl --nocapture > /tmp/w10/ed-$G-$r.txt 2>&1; echo "$G $r rc=$? seeds=$(grep -c '^seed' /tmp/w10/ed-$G-$r.txt) $(grep -E 'followed|^  *(left|right):' /tmp/w10/ed-$G-$r.txt | cut -c1-190 | tr '\n' ' ')") & done; wait
