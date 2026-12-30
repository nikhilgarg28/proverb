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

#[test]
fn two_threads_sleep_until_it_is_their_turn() {
    assert_source_returns_42(include_str!("source-runs/thread-turns.prvb"));
}

#[test]
fn all_that_wait_are_woken() {
    assert_source_returns_42(include_str!("source-runs/thread-wake-all.prvb"));
}

#[test]
fn nobody_sleeps_at_another_value() {
    assert_source_returns_42(include_str!("source-runs/thread-no-sleep.prvb"));
}

#[test]
fn a_mutex_gives_its_value_back() {
    assert_source_returns_42(include_str!("source-runs/mutex-replace.prvb"));
}

#[test]
fn a_mutex_guards_a_value_of_no_size() {
    assert_source_returns_42(include_str!("source-runs/mutex-of-nothing.prvb"));
}

#[test]
fn four_threads_add_under_one_mutex() {
    assert_source_returns_42(include_str!("source-runs/mutex-many-threads.prvb"));
}
