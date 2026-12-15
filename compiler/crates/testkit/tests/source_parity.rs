//! Frozen legacy outcomes survive removal of the old compiler. Compare by
//! input identity so a new failure cannot cancel out a recovered program.
use proverb_target::Target;
use proverb_testkit::checked;

#[test]
fn source_parity() {
    let inputs = include_str!("parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(inputs.len(), 1459);
    assert!(inputs.windows(2).all(|pair| pair[0].0 < pair[1].0));
    assert_eq!(inputs.iter().filter(|x| x.1 == "ok").count(), 616);
    let expected = include_str!("parity/differences.txt");
    let results = proverb_resolve::in_parallel(inputs.len(), 4, |i| {
        let (id, stage, cases, source) = &inputs[i];
        let result = checked::with_program(source, Target::host(), |_, _| ());
        let difference = match (stage == "ok", &result) {
            (true, Err(_)) => Some(format!("{id} legacy_only")),
            (false, Ok(())) => Some(format!("{id} chapter13_only")),
            _ => None,
        };
        if let Some(line) = &difference
            && !expected.lines().any(|entry| entry == line)
        {
            eprintln!("{line} {cases} {result:?}");
        }
        difference
    });
    let observed = results.into_iter().flatten().collect::<Vec<_>>();
    let mut changed = false;
    for line in expected.lines() {
        if !observed.iter().any(|entry| entry == line) {
            eprintln!("No longer differs: {line}");
            changed = true;
        }
    }
    assert!(
        !changed && observed.join("\n") == expected.trim_end(),
        "review source parity differences"
    );
}
