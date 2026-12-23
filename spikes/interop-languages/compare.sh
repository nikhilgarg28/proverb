#!/bin/bash
# Compares the ports with the originals: the same answers, and the time per call.
# Also runs ws on a WebAssembly build of the mask, and counts how often calls
# overlap when several threads use objects.
#
#   PROVERB=<compiler> ./compare.sh [work directory]
#
# Run ./run.sh for zlib, bufferutil, ws, websockets and markupsafe first.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath -m "${1:-/tmp/interop-languages}")
: "${PROVERB:?set PROVERB to the trial compiler}"
out=$work/compare
rm -rf "$out"
mkdir -p "$out/original/upstream" "$out/wasm" "$out/objects"

ln -s "$work/venv" "$out/original/venv"
for name in zlib bufferutil websockets markupsafe; do
  ln -sfn "$work/upstream/$name" "$out/original/upstream/$name"
  ORIGINAL=1 "$here/run.sh" "$name" "$out/original" >"$out/$name.log" 2>&1 || { tail "$out/$name.log"; exit 1; }
done

echo "== C"
cc -O3 -I"$work/gen" "$here/compare/adler.c" "$out/original/zlib/adler32.c" -I"$out/original/zlib" "$work/gen/hosted.c" -o "$out/adler"
"$out/adler"

echo "== Python"
"$work/venv/bin/python" "$here/compare/escape.py" "$out/original" "$work"

echo "== JavaScript"
# The WebAssembly build has only the mask: escape.prvb is written for 64 bits.
mkdir "$out/wasm/src"
cp "$here"/hosted/Proverb.* "$here/hosted/mask.prvb" "$out/wasm/src/"
echo "pub mod mask;" >"$out/wasm/src/hosted.prvb"
"$PROVERB" build --lib --profile release --backend c --target wasm32-unknown-unknown --emit c -o "$out/wasm/hosted.c" "$out/wasm/src"
clang --target=wasm32 -O3 -nostdlib -I"$here/wasm/inc" "$out/wasm/hosted.c" "$here/wasm/rt.c" \
  -Wl,--no-entry,--strip-all,--export=mask_in_place -o "$out/wasm/hosted.wasm"
cp "$here/wasm/index.js" "$out/wasm/"
node "$here/compare/mask.js" "$out/original/bufferutil/build/Release/bufferutil.node" \
  "$work/bufferutil/build/Release/bufferutil.node" "$out/wasm/index.js"

echo "== ws on WebAssembly"
cp -r "$work/ws" "$out/ws"
rm "$out/ws/node_modules/bufferutil"
ln -s "$out/wasm" "$out/ws/node_modules/bufferutil"
(cd "$out/ws" && "$work/node_modules/.bin/mocha" --exit --throw-deprecation 'test/*.test.js' || true) >"$out/ws.log" 2>&1
grep -E '^ +[0-9]+ (passing|failing)' "$out/ws.log"

echo "== Objects in several threads"
include=$(dirname "$(dirname "$(readlink -f "$(command -v node)")")")/include/node
cc -O2 -fPIC -shared -I"$include" "$here/objects/node.c" -o "$out/objects/p.node"
node "$here/objects/w.js" "$out/objects/p.node"
# PYTHONS may name more interpreters, such as python3.13t, which has no global lock.
for python in "$work/venv/bin/python" ${PYTHONS:-}; do
  dir=$out/objects/$(basename "$python")
  mkdir -p "$dir"
  cc -O2 -fPIC -shared $("$python" -c 'import sysconfig; print("-I" + sysconfig.get_path("include"))') "$here/objects/python.c" -o "$dir/p.so"
  "$python" "$here/objects/t.py" "$dir"
done
