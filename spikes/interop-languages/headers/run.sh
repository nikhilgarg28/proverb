#!/bin/bash
# How many public functions of ten C libraries fit the forms of RFC 0115.
#
#   headers/run.sh [work directory]
#
# Reads the system's headers, and those of curl and libuv at a fixed commit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath -m "${1:-/tmp/interop-languages}")/headers
mkdir -p "$work"
cd "$work"
rm -f ./*.json
for r in "curl/curl b1ef0e1a01c0bb6ee5367bd9c186a603bde3615a" "libuv/libuv e1095c7a4373ce00cd8874d8e820de5afb25776e"; do
  read -r repo commit <<<"$r"
  name=${repo#*/}
  [ -d "$name" ] || { git init -q "$name" && git -C "$name" fetch -q --depth 1 "https://github.com/$repo" "$commit" && git -C "$name" checkout -q FETCH_HEAD; }
done
s() { python3 -I "$here/survey.py" "$@"; }
s curl curl/curl.h 'curl_' -Icurl/include &
s expat expat.h 'XML_' &
s libc stdio.h,string.h,stdlib.h,time.h,unistd.h,fcntl.h,sys/socket.h '[a-z]' &
s libuv uv.h 'uv_' -Ilibuv/include &
s lzma lzma.h 'lzma_' &
s openssl openssl/evp.h,openssl/ssl.h '(EVP|SSL|BIO)_' &
s pcre2 pcre2.h 'pcre2_' -DPCRE2_CODE_UNIT_WIDTH=8 &
s png png.h 'png_' &
s sqlite sqlite3.h 'sqlite3_' &
s zlib zlib.h '(compress|uncompress|deflate|inflate|gz|crc32|adler32|z)' &
wait
python3 -I "$here/total.py" ./*.json
