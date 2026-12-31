cd compiler && cargo build -q -p proverb-driver 2>&1 | grep -A9 ^error; cd ..
for i in 1 2 3 4 7 8 9; do echo "== r$i"; ( time timeout 60 compiler/target/debug/proverb check trial/r$i.prvb ) 2>&1 | grep -v '^$\|user\|sys' | head -14; done
for i in 5 6; do for p in dev release; do echo "== r$i $p"; timeout 60 compiler/target/debug/proverb run --backend c --profile $p trial/r$i.prvb 2>&1 | head -8; echo "exit ${PIPESTATUS[0]}"; done; done
