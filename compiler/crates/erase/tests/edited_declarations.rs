//! A session that follows edits of any declaration erases to what the whole
//! program erases to.
#[path = "../../core/tests/random_edits/mod.rs"]
mod random_edits;

use proverb_codegen::VerifiedProgram;
use proverb_core::chapter13 as c;
use proverb_core::generics::instances;
use proverb_erase::chapter13::{
    Checked13, Entries, LiveSession, Policy, Specialization, erase_with,
};
use random_edits::{Edits, Intro, seeds};

#[test]
fn every_declaration_comes_goes_and_changes_beside_kept_code() {
    let target = proverb_target::Target::LITTLE_64;
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let (mut patched, mut erased) = (0, 0);
    for seed in seeds(1..7) {
        println!("seed {seed}");
        let specialization = match seed % 3 {
            0 => Specialization::AlwaysSpecialize,
            1 => Specialization::AlwaysShare,
            _ => Specialization::Threshold(2),
        };
        let entries = if seed % 2 == 0 {
            Entries::All
        } else {
            Entries::Called
        };
        let policy = Policy {
            test_assertions: false,
            specialization,
            entries,
        };
        let mut edits = Edits::new(seed);
        let mut live = LiveSession::<c::check::Session>::with_search(Intro, Some(&library));
        let mut verified: Option<VerifiedProgram> = None;
        for step in 0..40 {
            edits.next(&mut st);
            let (mut fresh, mut filled) = (edits.all.clone(), edits.all.clone());
            let checked = Checked13::filling_after(&mut st, &mut fresh, &Intro, Some(&library));
            // The driver stops here too: to erase such a program never ends.
            if checked
                .as_ref()
                .is_ok_and(|p| instances::check(p.program()).is_some())
            {
                edits.judged(false);
                continue;
            }
            let whole = checked.map(|checked| erase_with(&checked, target, policy, 1));
            edits.judged(whole.is_ok());
            let revision = live.update_and_fill(&mut st, &mut filled, target, policy, 1);
            let (whole, revision) = match (whole, revision) {
                (Ok(Ok(whole)), Ok(revision)) => (whole, revision),
                (Ok(Err(whole)), Err(revision)) => {
                    assert_eq!(whole.to_string(), revision.to_string());
                    continue;
                }
                (Err(_), Err(_)) => continue,
                (whole, revision) => {
                    let whole = whole.map(Result::err);
                    panic!("{step}: {whole:?} but {:?}", revision.err())
                }
            };
            revision
                .ir()
                .matches(&whole)
                .unwrap_or_else(|e| panic!("{step}: {e}"));
            verified =
                Some(VerifiedProgram::for_revision(&revision, verified.as_ref(), 1).unwrap());
            erased += 1;
            patched += usize::from(revision.linked_instances < revision.ir().functions.len());
        }
    }
    println!("{patched} of {erased} patched");
}
