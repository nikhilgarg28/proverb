cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo run -q -p xtask -- move-references --write compiler 2>&1 | tail -60 | cut -c1-250
cp crates/types/src/readings.rs /tmp/readings.keep; python3 ../scratch-sw/hack.py
export PROVERB_FIXLOG=$PWD/../scratch-sw/fixes.tsv; rm -f $PROVERB_FIXLOG; touch $PROVERB_FIXLOG
. ../scratch-sw/failing.sh
sort -u $PROVERB_FIXLOG -o $PROVERB_FIXLOG; wc -l $PROVERB_FIXLOG
cp /tmp/readings.keep crates/types/src/readings.rs
