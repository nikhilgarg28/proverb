#!/bin/bash
# Compares the ported LevelDB with the original one, after build.sh.
#
#   compare/compare.sh [work directory] [extra compiler flags]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-/tmp/leveldb-migration}
# The flags of a Release build.
flags="-std=c++17 -O3 -DNDEBUG -DLEVELDB_PLATFORM_POSIX=1 ${2:-}"
out=$work/compare$(echo "${2:-}" | tr -dc a-z)
mkdir -p "$out/before" "$out/after"
[ -d "$work/original" ] || git -C "$work/src" worktree add -q "$work/original"

side() { # side <name> <source tree> <flags>
  local inc="-I$2 -I$2/include -I$work/build/include -I$here"
  local files="util/hash util/crc32c util/coding util/logging util/comparator
    util/bloom util/filter_policy util/status util/options util/env
    util/env_posix util/arena db/dbformat db/filename db/log_reader
    util/cache db/version_edit db/log_writer db/memtable db/write_batch
    table/block table/block_builder
    table/filter_block table/format table/iterator"
  if [ "$1" = after ]; then
    files="$files db/version_picker"
  fi
  for f in $files; do
    echo "g++ $flags $3 $inc -c $2/$f.cc -o $out/$1/$(basename $f).o"
  done
  echo "g++ $flags $3 $inc -DSIDE=$1 -c $here/side.cc -o $out/$1/side.o"
}
{ side before "$work/original" -Dleveldb=original; side after "$work/src" ""
  echo "g++ $flags -I$here -c $here/main.cc -o $out/main.o"
} | xargs -P "$(nproc)" -I{} sh -c '{}'
g++ $flags -pthread "$out"/before/*.o "$out"/after/*.o "$work/leveldb_prvb.o" \
  "$out/main.o" -o "$out/main"
echo "$out/main"
