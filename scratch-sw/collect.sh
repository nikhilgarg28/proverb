cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
if [ -n "$1" ]; then cargo run -q -p xtask -- move-references --write examples 2>&1 | tail -20 | cut -c1-250; fi
cp crates/types/src/readings.rs /tmp/readings.keep; python3 ../scratch-sw/hack.py
export PROVERB_FIXLOG=$PWD/../scratch-sw/fixes.tsv; rm -f $PROVERB_FIXLOG; touch $PROVERB_FIXLOG
rm -f ../scratch-sw/fails.txt
. ../scratch-sw/failing.sh
sort -u $PROVERB_FIXLOG -o $PROVERB_FIXLOG; wc -l $PROVERB_FIXLOG
cp /tmp/readings.keep crates/types/src/readings.rs
