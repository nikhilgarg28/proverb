use proverb_core::chapter13 as c;
#[test]
fn scratch_review() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../scratch-core");
    let mut paths: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    paths.sort();
    for path in paths {
        let text = std::fs::read_to_string(&path).unwrap();
        let mut st = c::new_store();
        let json: serde_json::Value = c::terms::from_json(&text).unwrap();
        let fixture: c::Fixture = c::terms::with_store(&mut st, || serde_json::from_value(json)).unwrap();
        let whole = fixture.program.complete_after(&mut st, c::prelude());
        let r = c::check::check_program(&mut st, &whole);
        let n = path.file_stem().unwrap().to_string_lossy().into_owned();
        match &r {
            Ok(()) => println!("RUST {n} ACCEPTED {}", fixture.name),
            Err(e) => println!("RUST {n} refused  {}: {e:?}", fixture.name),
        }
        if r.as_ref().err() != fixture.error.as_ref() { println!("  DIFFERS {n}"); }
    }
}
