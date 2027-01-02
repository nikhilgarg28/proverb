cd /tmp/arc2; export PROVERB_LLVM_LIBRARY=/root/.rustup/toolchains/1.101.0-x86_64-unknown-linux-gnu/lib/libLLVM.so.23.1-rust-1.101.0-stable
P=/home/user/m4/compiler/target/debug/proverb
one() { b=$1; pr=release; [ $b = cranelift ] && pr=dev; timeout 250 $P build --profile $pr --backend $b --std std demo2/a.prvb -o out/a-$b > out/a$b.log 2>&1; grep -A12 "^error" out/a$b.log | head -20; out/a-$b; echo "$b exit $?"; }
for b in ${1:-cranelift llvm c}; do one $b & done; wait
