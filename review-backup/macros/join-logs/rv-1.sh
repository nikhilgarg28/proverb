cd compiler
cargo test -j 4 --no-fail-fast -p proverb-eval -p proverb-syntax -p proverb-resolve -p proverb-fmt 2>&1 | grep -vE "\.\.\. ok$|Compiling|^$"
cargo test -j 4 --no-fail-fast -p proverb-driver --test macro_members --test blanket --test coerce 2>&1 | grep -vE "\.\.\. ok$|Compiling|^$"
