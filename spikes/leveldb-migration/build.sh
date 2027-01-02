#!/bin/bash
# Fetches LevelDB, lays the files in leveldb/ over it, compiles the Proverb
# ones to an object file and a C header, and builds and runs LevelDB's own tests.
#
#   PROVERB=<compiler> ./build.sh [work directory]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-/tmp/leveldb-migration}
commit=29465588d3dfdc80fba5e198037582b8fdb5dd60

if [ ! -d "$work/src" ]; then
  git clone -q https://github.com/google/leveldb "$work/src"
  git -C "$work/src" checkout -q "$commit"
  git -C "$work/src" submodule update -q --init third_party/googletest
fi
git -C "$work/src" checkout -q -- util db table CMakeLists.txt
cp -r "$here/leveldb/." "$work/src/"
git -C "$work/src" apply "$here/version_set.patch"

if [ -f "$here/leveldb/Proverb.toml" ]; then
  : "${PROVERB:?set PROVERB to the compiler}"
  "$PROVERB" check "$here/leveldb"
  "$PROVERB" build --lib --emit header -o "$work/src/leveldb_prvb.h" "$here/leveldb"
  "$PROVERB" build --lib --profile release --emit obj \
    -o "$work/leveldb_prvb.o" "$here/leveldb"
  # The ported files call it, so it goes where they go: into the library.
  printf '\ntarget_sources(leveldb PRIVATE "%s" db/version_picker.cc)\n' "$work/leveldb_prvb.o" \
    >>"$work/src/CMakeLists.txt"
fi

cmake -S "$work/src" -B "$work/build" -DCMAKE_BUILD_TYPE=Release \
  -DLEVELDB_BUILD_BENCHMARKS=OFF >"$work/cmake.log"
make -C "$work/build" -j"$(nproc)" leveldb_tests >"$work/make.log" 2>&1 ||
  { tail -40 "$work/make.log"; exit 1; }

pids=()
for i in 0 1 2 3; do
  dir="$work/tests/$i"
  rm -rf "$dir" && mkdir -p "$dir"
  (cd "$dir" && TEST_TMPDIR=$dir GTEST_TOTAL_SHARDS=4 GTEST_SHARD_INDEX=$i \
    "$work/build/leveldb_tests" >log 2>&1) &
  pids+=($!)
done
failed=0
for p in "${pids[@]}"; do wait "$p" || failed=1; done
grep -hE "^\[  (PASSED|FAILED|SKIPPED) " "$work"/tests/*/log | sort | uniq -c
exit $failed
