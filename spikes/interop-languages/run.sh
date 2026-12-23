#!/bin/bash
# Moves part of one real package to Proverb and runs that package's own tests.
#
#   PROVERB=<compiler> ./run.sh <package> [work directory]
#   PROVERB=<compiler> ./run.sh list
#
# The compiler needs the slices of pull request 472, on a main that has 540, and
# ../leveldb-migration/compiler.patch. ORIGINAL=1 tests the package as it is.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
name=${1:?name a package, or list}
work=$(realpath -m "${2:-/tmp/interop-languages}")

declare -A at=(
  [zlib]="madler/zlib 51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf"
  [adler2]="oyvindln/adler2 89a031a0f42eeff31c70dc598b398cbf31f1680f"
  [bufferutil]="websockets/bufferutil 9047e45073bf93e495ed100361d270d4062867d8"
  [ws]="websockets/ws 976c53c4065c49ede73bfba824caf5a6e0f290cb"
  [websockets]="python-websockets/websockets 0403823185b272ae389da1c9182773932b4df950"
  [markupsafe]="pallets/markupsafe 28ace20b140d15c083e1cbc163ee6b7778ba098c"
  [websocket.zig]="karlseguin/websocket.zig b37e0e5e8cb04006494fecc22726f40eb9c23120"
  [lean-zip]="kim-em/lean-zip 0ec87527f685364142e677fd0f1793ee2d92cbfc"
)
[ "$name" != list ] || { printf '%s\n' "${!at[@]}" | sort; exit; }

fetch() { # <package>: a fresh copy of it at its commit, in $work/<package>
  read -r repo commit <<<"${at[$1]}"
  if [ ! -d "$work/upstream/$1" ]; then
    git init -q "$work/upstream/$1"
    git -C "$work/upstream/$1" fetch -q --depth 1 "https://github.com/$repo" "$commit"
    git -C "$work/upstream/$1" checkout -q FETCH_HEAD
  fi
  rm -rf "${work:?}/$1"
  cp -r "$work/upstream/$1" "$work/$1"
}

mkdir -p "$work/upstream" "$work/gen"
fetch "$name"
src=$work/$name
if [ -z "${ORIGINAL:-}" ]; then
  : "${PROVERB:?set PROVERB to the trial compiler}"
  if [ -z "$(find "$work/gen/hosted.c" -newer "$here/hosted" 2>/dev/null)" ]; then
    "$PROVERB" build --lib --profile release --backend c --emit c -o "$work/gen/hosted.c" "$here/hosted"
  fi
  python3 -I "$here/hosts.py" "$here/hosted" "$work/gen"
  [ ! -f "$here/patches/$name.patch" ] || patch -d "$src" -p1 -s <"$here/patches/$name.patch"
fi
into() { [ -n "${ORIGINAL:-}" ] || cp "$work/gen/hosted.c" "$work/gen/hosted.h" "$1/"; }
venv() { [ -d "$work/venv" ] || { python3 -m venv "$work/venv" && "$work/venv/bin/pip" install -q setuptools pytest; }; }
addon() { # bufferutil, built without node-gyp
  include=$(dirname "$(dirname "$(readlink -f "$(command -v node)")")")/include/node
  mkdir -p build/Release
  cc -std=gnu99 -O3 -fPIC -shared -I"$include" src/*.c -o build/Release/bufferutil.node
  (cd "$work" && [ -d node_modules/mocha ] || npm install --silent --ignore-scripts --no-audit --no-fund --prefix "$work" mocha@10 node-gyp-build@4)
}

cd "$src"
case $name in
  zlib)
    into .
    ./configure --static >/dev/null
    make -s test ;;
  adler2)
    if [ -z "${ORIGINAL:-}" ]; then
      mkdir -p hosted/src && cp "$here"/rust-crate/* hosted/ && cp "$work/gen/lib.rs" hosted/src/ && into hosted/src
    fi
    cargo test ;;
  bufferutil)
    into src
    addon
    "$work/node_modules/.bin/mocha" ;;
  ws)
    # Needs `run.sh bufferutil` first. Two of ws's tests need IPv6 or an older Node.
    mkdir -p node_modules && ln -s "$work/bufferutil" node_modules/bufferutil
    "$work/node_modules/.bin/mocha" --exit --throw-deprecation 'test/*.test.js' ;;
  websockets | markupsafe)
    into "src/$name"
    venv
    CFLAGS=-O3 BUILD_EXTENSION=yes "$work/venv/bin/python" setup.py -q build_ext --inplace
    export PYTHONPATH=src
    if [ "$name" = markupsafe ]; then "$work/venv/bin/python" -m pytest -q tests; else
      "$work/venv/bin/python" -m unittest tests.test_utils tests.test_frames tests.test_protocol \
        tests.test_client tests.test_server tests.sync.test_connection tests.asyncio.test_connection
    fi ;;
  websocket.zig)
    into src
    [ -n "${ORIGINAL:-}" ] || cp "$work/gen/hosted.zig" src/
    zig build test ;;
  lean-zip)
    if [ -z "${ORIGINAL:-}" ]; then
      { cat "$here/lean/before.h"; grep -vE '^#include <(stdlib|stdio|string|stdbool|stdint)\.h>' "$work/gen/hosted.c"; } >c/hosted.inc
    fi
    lake build test && .lake/build/bin/test ;;
esac
