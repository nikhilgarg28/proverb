#!/bin/bash
# rustdoc JSON for every dependency listed in Cargo.toml
cd /home/claude/top100
mkdir -p json logs
grep -oP 'package = "\K[^"]+", version = "=\K[^"]+' Cargo.toml > /dev/null
python3 -c "
import re
for l in open('Cargo.toml'):
    m=re.search(r'package = \"([^\"]+)\", version = \"=([^\"]+)\"',l)
    if m: print(m.group(1), m.group(2))
" | while read n v; do
  f=json/$(echo $n | tr - _).json
  [ -f "$f" ] && continue
  if RUSTC_BOOTSTRAP=1 cargo rustdoc -q -p "$n@$v" -- -Zunstable-options --output-format json > logs/$n.log 2>&1; then
    cp target/doc/$(echo $n | tr - _).json "$f" 2>/dev/null && echo "ok $n" || echo "nojson $n"
  else
    echo "fail $n"
  fi
done
echo DONE
