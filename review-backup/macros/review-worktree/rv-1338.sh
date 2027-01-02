cd compiler
cargo test --no-fail-fast -p proverb-core chapter13 2>&1 | tail -40
cargo test --no-fail-fast -p proverb-types 2>&1 | grep -vE "\.\.\. ok$" | tail -80
cargo test --no-fail-fast -p proverb-driver --test text_bytes --test byte_classes 2>&1 | grep -vE "\.\.\. ok$" | tail -40
cargo xtask check 2>&1 | tail -15
cargo fmt --all --check 2>&1 | head -5
