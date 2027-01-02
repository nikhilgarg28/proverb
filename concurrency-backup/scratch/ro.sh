. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0 TRIAL_READONLY=1; cd /tmp/w10; mkdir -p s_ro; cp blk2/field.prvb s_ro/; cp -r /home/user/sk/std s_ro/std
mkdir -p binro; cp bin16/proverb binro/
PROVERB_CACHE_DIR=/tmp/w10/c_ro timeout 250 binro/proverb build --std s_ro/std --backend llvm --profile release --emit llvm-ir -o o/fieldro.ll s_ro/field.prvb 2>&1 | tail -1
PROVERB_CACHE_DIR=/tmp/w10/c_ro timeout 250 binro/proverb build --std s_ro/std --backend llvm --profile release -o o/llvm_fieldro s_ro/field.prvb 2>&1 | tail -1
o/llvm_fieldro | tr '\n' ' '; o/llvm_fieldro >/dev/null; echo "exit $?"; grep -c "readonly" o/fieldro.ll
