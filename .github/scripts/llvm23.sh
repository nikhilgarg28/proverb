#!/usr/bin/env bash
# Print an environment assignment for GitHub Actions. Rust ships a tiny
# libLLVM-23-*.so linker script too. dlopen needs the actual shared object.
set -euo pipefail
shopt -s nullglob
root=$(rustc --print sysroot)
libs=("$root"/lib/libLLVM.so.23.*-rust-*)
if (( ${#libs[@]} == 0 )); then
    # Keep testing LLVM 23 when rust-toolchain.toml moves to another LLVM major.
    rustup toolchain install 1.100.1 --profile minimal --no-self-update >&2
    root=$(rustup run 1.100.1 rustc --print sysroot)
    libs=("$root"/lib/libLLVM.so.23.*-rust-*)
fi
if (( ${#libs[@]} != 1 )); then
    echo "Expected one LLVM 23 shared library under $root/lib" >&2
    exit 1
fi
printf 'PROVERB_LLVM_LIBRARY=%s\n' "${libs[0]}"
