cd compiler
cargo build -p proverb-driver --bin proverb 2>&1 | tail -5
cd ..
T=${CARGO_TARGET_DIR:-compiler/target}
for f in scratch/*.prvb; do
  s=$(date +%s%N)
  if timeout 60 "$T/debug/proverb" elab --core "$f" > core.txt 2> out.txt; then r="ACCEPTED $(wc -c < core.txt) bytes"; else r="refused $(grep -v '^ *$' out.txt | head -4 | cut -c1-200 | tr '\n' '|')"; fi
  c=-; timeout 60 "$T/debug/proverb" check "$f" > /dev/null 2> out.txt && c=ok || c="no: $(grep -m1 error out.txt | cut -c1-160)"
  echo "== $(basename $f) elab: $r; check: $c; $(( ($(date +%s%N)-s)/1000000 )) ms"
done
rm -f out.txt core.txt
