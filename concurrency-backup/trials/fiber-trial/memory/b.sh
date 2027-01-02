L=/tmp/leantc/lean-4.36.0-linux; R=/usr/lib/llvm-18/lib/clang/18/include
$L/bin/clang -O2 -fno-omit-frame-pointer $EXTRA -isystem $R -isystem /usr/include/x86_64-linux-gnu -isystem /usr/include -c $1.c -o $1.o 2>&1 | grep -E "error|warning" -A3 | head -30
gcc $1.o -o $1 -no-pie
