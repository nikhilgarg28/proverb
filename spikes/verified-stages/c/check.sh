#!/bin/bash
# Compile the resolver to C, call it from Rust and compare it with the
# generated Rust. Needs a release build of the compiler.
set -eu
cd "$(dirname "$0")"
mkdir -p build
${PROVERB:-../../../compiler/target/release/proverb} build --emit c -o build/scopes.c ../stage/scopes.prvb 2> build/scopes.log
python3 scopes-names.py build/scopes.c build/scopes_names.h
cc -O2 -Ibuild -c shim.c -o build/shim.o
ar rcs build/libshim.a build/shim.o
rustc --edition 2024 -O call.rs -o build/call -L build -l static=shim
build/call
