//! Programs that start system threads, on every backend.
#[path = "common/source.rs"]
mod source;

fn assert_source_returns_42(text: &str) {
    source::compare(text, "returns 42", false);
}

#[test]
fn two_threads_give_their_results_back() {
    assert_source_returns_42(include_str!("source-runs/thread-two.prvb"));
}

#[test]
fn four_threads_with_generic_jobs_add_to_one_number() {
    assert_source_returns_42(include_str!("source-runs/thread-many.prvb"));
}

#[test]
fn a_job_owns_rights_that_were_duplicated_for_it() {
    assert_source_returns_42(include_str!("source-runs/thread-duplicate.prvb"));
}

#[test]
fn two_threads_take_a_static_in_turns() {
    assert_source_returns_42(include_str!("source-runs/thread-static.prvb"));
}
