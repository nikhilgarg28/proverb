use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;
#[test]
fn probe() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    let want = std::env::var("ZZ").unwrap_or_default();
    for (file, path, r) in proverb_types::typed_out::emit_std_named(&resolved, &checked) {
        if !want.split(',').any(|w| path.contains(w)) {
            continue;
        }
        match r {
            Ok(_) => eprintln!("OK {path}"),
            Err(e) => {
                let f = resolved.world.file(proverb_resolve::FileId(file));
                let text = f.parsed.tree.node(e.node).text(&f.text);
                eprintln!(
                    "STOP {path}: {} at `{}`",
                    e.what,
                    text.chars().take(200).collect::<String>()
                );
            }
        }
    }
}
#[test]
fn rangeprobe() {
    for src in [
        "use std::ops::Range; fn f() -> Range<u8> { 0..5 } fn main() {}",
        "use std::ops::Range; fn f() -> Range<u8> { let r = 0..300; r } fn main() {}",
        "fn f(a: u8, b: u16) { let r = a..b; } fn main() {}",
        "fn f() -> u64 { let r = 0..5; r.end } fn main() {}",
        "fn f(a: u8) -> bool { let r = a..; true } fn main() {}",
    ] {
        let resolved = resolve(PackageSource::from_example(src));
        let checked = check_with_locals(&resolved, 1);
        eprintln!("== {src}\n{}", checked.render(&resolved));
    }
}
#[test]
fn stops() {
    let Ok(path) = std::env::var("ZF") else {
        return;
    };
    let src = std::fs::read_to_string(&path).unwrap();
    let resolved = resolve(PackageSource::from_example(&src));
    let checked = check_with_locals(&resolved, 1);
    eprintln!("{}", checked.render(&resolved));
    for (file, r) in proverb_types::typed_out::emit_all(&resolved, &checked) {
        if let Err(e) = r {
            let f = resolved.world.file(proverb_resolve::FileId(file));

            let text = f.parsed.tree.node(e.node).text(&f.text);
            eprintln!(
                "STOP {}: {} at `{}`",
                f.path,
                e.what,
                text.chars().take(160).collect::<String>()
            );
        }
    }
}

#[test]
fn dump() {
    let Ok(path) = std::env::var("ZD") else {
        return;
    };
    let src = std::fs::read_to_string(&path).unwrap();
    let resolved = resolve(PackageSource::from_example(&src));
    let checked = check_with_locals(&resolved, 1);
    for (_, r) in proverb_types::typed_out::emit_all(&resolved, &checked) {
        if let Ok(d) = r {
            eprintln!("{d:#?}");
        }
    }
}
#[test]
fn dumpsrc() {
    let Ok(path) = std::env::var("ZS") else {
        return;
    };
    let src = std::fs::read_to_string(&path).unwrap();
    let resolved = resolve(PackageSource::from_example(&src));
    let checked = check_with_locals(&resolved, 0);
    eprintln!("{}", checked.render(&resolved));
    let d = checked.dump(&resolved);
    for l in d
        .lines()
        .filter(|l| !l.starts_with("  ") || true)
        .take(4000)
    {
        if std::env::var("ZG").map_or(true, |g| l.contains(&g)) {
            eprintln!("{l}");
        }
    }
}
