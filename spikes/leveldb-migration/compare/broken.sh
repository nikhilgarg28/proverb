#!/bin/bash
# Opens damaged input with the original LevelDB and with the ported one, both
# under the address sanitizer. Run it after build.sh.
#
#   compare/broken.sh [work directory]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-/tmp/leveldb-migration}
out=$work/broken
[ -d "$work/original" ] || git -C "$work/src" worktree add -q "$work/original"

for tree in original src; do
  mkdir -p "$out/$tree"
  flags="-std=c++17 -O1 -DNDEBUG -DLEVELDB_PLATFORM_POSIX=1
    -fsanitize=address,undefined -I$work/$tree -I$work/$tree/include
    -I$work/build/include"
  for f in util/{hash,crc32c,coding,logging,comparator,bloom,filter_policy} \
      util/{status,options,env,env_posix,cache,arena} \
      db/{dbformat,log_writer,memtable,write_batch} \
      table/{block,block_builder,filter_block,format,iterator,table} \
      table/two_level_iterator; do
    echo g++ $flags -c "$work/$tree/$f.cc" -o "$out/$tree/$(basename $f).o"
  done
  echo g++ $flags -c "$here/broken.cc" -o "$out/$tree/broken.o"
done | xargs -P "$(nproc)" -I{} sh -c '{}'

for case in short-key huge-block huge-shift; do
  for tree in original src; do
    [ -x "$out/$tree/main" ] && [ "$out/$tree/main" -nt "$out/$tree/broken.o" ] ||
      g++ -fsanitize=address,undefined -pthread "$out/$tree"/*.o \
        $([ $tree = original ] || echo "$work/leveldb_prvb.o") -o "$out/$tree/main"
    [ $tree = original ] && name=C++ || name=Proverb
    printf '%-10s  %-7s  ' $case $name
    { "$out/$tree/main" $case 2>&1 || true; } |
      grep -oE "heap-buffer-overflow|^READ of size.*at|runtime error: .*|^status.*|^may match.*" |
      sort -u | paste -sd' '
  done
done
