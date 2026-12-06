#[path = "../../stage_revision.rs"]
mod stage_revision;

fn main() {
    stage_revision::emit(
        "Proverb clean syntax tree v2",
        "PROVERB_SYNTAX_REVISION",
        &["src"],
        &[],
    );
}
