#!/bin/sh
export PROVERB_RUST=$(rustc --print sysroot) PROVERB_DAEMON_IDLE=0
cd compiler && cargo build -q -p proverb-driver 2>&1 | grep -E '^error' ; cd ..
P=$(ls -t ${CARGO_TARGET_DIR:-compiler/target}/debug/proverb | head -1); cd scratch-review
for p in comments lastdoc ints wide order names kw; do echo "######## $p"; $P build $p --offline --emit rust -o $p-out 2>&1 | head -40; for f in $(find $p-out -name '*.rs' 2>/dev/null); do echo "--- $f"; cat $f; done; rm -rf $p-out/target; done
echo DONE
