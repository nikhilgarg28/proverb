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
fn a_lock_guards_the_value_beside_its_word() {
    assert_source_returns_42(include_str!("source-runs/cell-lock.prvb"));
}

#[test]
fn nobody_sleeps_at_another_value() {
    assert_source_returns_42(include_str!("source-runs/thread-no-sleep.prvb"));
}

#[test]
fn a_lock_is_free_after_every_way_out_of_its_block() {
    assert_source_returns_42(include_str!("source-runs/mutex-lock.prvb"));
}

#[test]
fn try_lock_gives_the_value_or_nothing() {
    assert_source_returns_42(include_str!("source-runs/mutex-try-lock.prvb"));
}

#[test]
fn four_threads_add_under_one_mutex() {
    assert_source_returns_42(include_str!("source-runs/mutex-many-threads.prvb"));
}

#[test]
fn a_failed_try_does_not_hide_a_sleeper() {
    assert_source_returns_42(include_str!("source-runs/mutex-try-lock-many-threads.prvb"));
}

#[test]
fn a_mutex_of_ones_own_is_opened_without_its_lock() {
    assert_source_returns_42(include_str!("source-runs/mutex-get-mut.prvb"));
}
