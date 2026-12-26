//! A session that follows edits of any declaration gives what a check of the
//! whole program gives.
mod random_edits;

use proverb_core::chapter13 as c;
use random_edits::{Edits, Intro, seeds};

#[test]
fn every_declaration_comes_goes_and_changes_beside_kept_results() {
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let (mut sparse, mut accepted, mut rejected) = (0, 0, 0);
    for seed in seeds(1..7) {
        println!("seed {seed}");
        let mut edits = Edits::new(seed);
        let mut live = c::check::FillingSession::new(Intro, Some(&library));
        for _ in 0..40 {
            edits.next(&mut st);
            let (mut fresh, mut filled) = (edits.all.clone(), edits.all.clone());
            let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
            let result = live.check_and_fill(&mut st, &mut filled, 1);
            assert_eq!(result.map(drop), whole);
            assert!(c::exactly(|| filled == fresh));
            edits.judged(whole.is_ok());
            if whole.is_ok() {
                accepted += 1;
                sparse += usize::from(live.sparse());
            } else {
                rejected += 1;
            }
        }
    }
    println!("{sparse} of {accepted} followed, {rejected} rejected");
    // The first check of a session is a whole one, and so is one after a
    // program with no functions.
    assert!(sparse * 10 > accepted * 8, "{sparse} of {accepted}");
    assert!(rejected > 50, "{rejected}");
}
