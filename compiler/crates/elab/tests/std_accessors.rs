//! `a[i]` on an array or a slice compiles to a plain element access, so it
//! may do so only when the accessor it names is that access and nothing
//! more. An accessor in std that does work first must be refused: its work
//! would otherwise be dropped without a word.
use proverb_core::chapter13 as c;
use proverb_elab::from_source::chapter13_program;
use proverb_resolve::{PackageSource, resolve, with_std};
use proverb_target::Target;

/// Each accessor's receiver and a use of it, in the order std has them.
const PROBES: [(&str, &str); 4] = [
    ("&[u32]", "let _x = a[0];"),
    ("&mut [u32]", "a[0] = 42;"),
    ("&[u32; 1]", "let _x = a[0];"),
    ("&mut [u32; 1]", "a[0] = 42;"),
];

/// How the bodies of the four accessors lend their element.
const LENDS: [&str; 2] = [
    "let slot = &self.project_element(i);",
    "let slot = &mut self.project_element(i);",
];

/// Elaborates a program with the std it comes with, or says why it is
/// refused.
fn elaborate(sources: Vec<PackageSource>) -> Result<(), String> {
    let resolved = resolve(sources);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_for_target(&resolved, 1, true, Target::host());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    chapter13_program(&mut c::new_store(), &resolved, &checked)
        .map(drop)
        .map_err(|stop| stop.why)
}

/// A program that uses the accessors of some receivers, and std.
fn program(probes: &[(&str, &str)]) -> Vec<PackageSource> {
    let mut text = String::from("fn main() {}\n");
    for (n, (receiver, body)) in probes.iter().enumerate() {
        text += &format!("fn probe{n}(a: {receiver}) needs(@(0 < a.len())) {{ {body} }}\n");
    }
    with_std(PackageSource::from_example(&text))
}

/// The file of std that holds the accessors' bodies.
fn bodies(sources: &mut [PackageSource]) -> &mut proverb_syntax::SourceText {
    let mut files = sources
        .iter_mut()
        .filter(|package| package.standard)
        .flat_map(|package| &mut package.files)
        .map(|(_, text)| text)
        .filter(|text| LENDS.iter().any(|lend| text.contains(lend)));
    let file = files.next().expect("std has the accessors");
    assert!(files.next().is_none(), "one file has all of the accessors");
    file
}

/// Changes one accessor at a time, which also shows that brackets read the
/// accessor for their own receiver.
#[test]
fn brackets_refuse_an_accessor_that_does_more_than_lend_the_element() {
    std::thread::scope(|scope| {
        for (nth, probe) in PROBES.into_iter().enumerate() {
            scope.spawn(move || {
                let receiver = probe.0;
                let mut sources = program(&[probe]);
                let text = bodies(&mut sources);
                let mut lends: Vec<usize> = LENDS
                    .iter()
                    .flat_map(|lend| text.match_indices(lend).map(|(at, _)| at))
                    .collect();
                lends.sort_unstable();
                assert_eq!(lends.len(), PROBES.len(), "an accessor for each receiver");
                let mut changed = text.to_string();
                changed.insert_str(lends[nth], "let _work = self.len();\n        ");
                *text = changed.into();
                let refused = elaborate(sources).expect_err(receiver);
                assert!(
                    refused.contains("without an exact element projection"),
                    "{receiver}: {refused}"
                );
            });
        }
    });
}

#[test]
fn brackets_take_the_accessors_that_std_has() {
    elaborate(program(&PROBES)).unwrap();
}
