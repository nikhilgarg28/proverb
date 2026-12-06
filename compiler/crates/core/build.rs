#[path = "../../stage_revision.rs"]
mod stage_revision;

fn main() {
    stage_revision::emit(
        "Proverb local core-check receipts v1",
        "PROVERB_CHECK_REVISION",
        &["src"],
        &["../target_config/src", "../target_config/Cargo.toml"],
    );
}
