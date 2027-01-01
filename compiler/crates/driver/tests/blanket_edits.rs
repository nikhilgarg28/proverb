//! Compare each live change with an independent check, including diagnostics.
#[path = "common/workspace.rs"]
mod workspace;
use std::{process::Output, time::Instant};
// Keep one daemon alive across edits. Filesystem watching would let
// it perform some of the measured work ahead of the command.
struct Workspace(workspace::Workspace);

impl Workspace {
    fn new() -> Self {
        let w = workspace::Workspace::new();
        std::fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"app\"\n");
        Self(w)
    }

    fn run(&self, args: &[&str]) -> Output {
        self.0
            .command(args)
            .env("PROVERB_DAEMON_WATCH", "0")
            .env("PROVERB_DAEMON_IDLE", "600")
            .output()
            .unwrap()
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        self.run(&["daemon", "stop"]);
    }
}

fn report(w: &Workspace, o: &Output) -> (bool, Vec<u8>, String) {
    let s = String::from_utf8_lossy(&o.stderr).replace(w.0.0.to_str().unwrap(), "<root>");
    (
        o.status.success(),
        o.stdout.clone(),
        s.split("compiler timings (")
            .next()
            .unwrap()
            .lines()
            .filter(|l| !l.starts_with("Checked ") && !l.starts_with("Waiting for another command"))
            .collect::<Vec<_>>()
            .join("\n"),
    )
}
fn check(w: &Workspace, label: &str, src: &str, expected: &str) -> Option<usize> {
    w.0.write("src/lib.prvb", src);
    let start = Instant::now();
    let live = w.run(&["check", "--timings"]);
    let elapsed = start.elapsed();
    let cold = Workspace::new();
    cold.0.write("src/lib.prvb", src);
    let start = Instant::now();
    let fresh = cold.run(&["check"]);
    let full = start.elapsed();
    let counts = String::from_utf8_lossy(&live.stderr)
        .lines()
        .find_map(
            |line| match line.split_whitespace().collect::<Vec<_>>()[..] {
                ["typed-body", r, "reused,", c, "recomputed"] => {
                    Some((r.parse::<usize>().ok()?, c.parse::<usize>().ok()?))
                }
                _ => None,
            },
        );
    eprintln!("{label} live {elapsed:?} fresh {full:?} reused/computed {counts:?}");
    let result = report(w, &live);
    assert_eq!(result, report(&cold, &fresh), "{label}");
    assert!(
        result.0 == expected.is_empty() && result.2.contains(expected),
        "{label}: {result:?}"
    );
    counts.map(|c| c.1)
}

#[test]
fn cycles_across_unchanged_impls() {
    for (base, good, bad, why) in [
        (
            "trait A {} trait B {} impl<T:A> B for T {}",
            "impl A for u8 {}",
            "impl<T:B> A for T {}",
            "cycle",
        ),
        (
            "struct W<T> { x:T } trait A where W<Self>: X {} trait X: Y {} trait Y {} impl A for u8 {} impl X for W<u8> {}",
            "impl Y for W<u8> {}",
            "impl<T:A> Y for W<T> {}",
            "supplies its own requirement",
        ),
    ] {
        let w = Workspace::new();
        for (edit, expect) in [(good, ""), (bad, why), (good, "")] {
            check(&w, "cycle", &format!("{base}\n{edit}\n"), expect);
        }
    }
}

#[test]
fn blanket_edit_budget() {
    let w = Workspace::new();
    let size = std::env::var("BLANKET_SIZE")
        .ok()
        .map(|v| v.parse().unwrap())
        .unwrap_or(64usize);
    let mut s = (0..size)
        .map(|k| format!("fn unrelated{k}(x:u32)->u32 {{ x.wrapping_add({k}u32) }}\n"))
        .collect::<String>();
    check(&w, "ordinary", &s, "");
    s.push_str("trait A {} trait Other {} impl A for u8 {} trait B {fn b(&self)->u32;}\n");
    let baseline = std::env::var_os("BLANKET_MAIN").is_some();
    if baseline {
        s.push_str("struct W<T> {v:T} impl<T> B for W<T> { fn b(&self)->u32 { 4u32 } } fn use_b(x:&W<u8>)->u32 {x.b()}\n");
    } else {
        s.push_str("impl<T> B for T { fn b(&self)->u32 { 4u32 } } fn use_b(x:&u8)->u32 {x.b()}\n");
    }
    check(&w, "seed", &s, "");
    let mut work = vec![];
    for (label, old, new) in [
        ("add function", "", "fn more()->u32 { 8u32 }\n"),
        ("body", " 8u32 ", " 9u32 "),
        ("other impl", "", "impl Other for bool {}\n"),
        ("header", "impl<T> B", "impl<T:A> B"),
        ("method", " 4u32 ", " 5u32 "),
    ] {
        if old.is_empty() {
            s.push_str(new)
        } else {
            assert!(s.contains(old));
            s = s.replace(old, new)
        }
        work.push(check(&w, label, &s, ""));
    }
    let recv = if baseline { "W<u8>" } else { "u8" };
    check(
        &w,
        "overlap",
        &format!("{s}impl B for {recv} {{fn b(&self)->u32 {{7u32}}}}\n"),
        "P0235",
    );
    check(&w, "recover", &s, "");
    if !baseline {
        assert!(
            matches!(work[..], [Some(1), Some(1), Some(0), Some(1..=2), Some(1)]),
            "{work:?}"
        );
    }
}

#[test]
#[ignore = "full standard library timing"]
fn std_check_cost() {
    let w = workspace::Workspace::new();
    let std = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../std");
    for _ in 0..3 {
        let t = Instant::now();
        let out = w.run(&["typecheck", "--std", std]);
        eprintln!("std typecheck {:?}", t.elapsed());
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn new_blanket_invalidates_a_previously_unique_call() {
    let w = Workspace::new();
    let s = "trait Ready {} trait A { fn count(&self)->u32; } trait B { fn count(&self)->u32; }
impl<T> A for T { fn count(&self)->u32 {1u32} }
fn f(x:&u8)->u32 {x.count()}
fn unrelated(x:u32)->u32 {x.wrapping_add(1u32)}
";
    check(&w, "unique", s, "");
    let extra = format!("{s}impl<T: Ready> B for T {{fn count(&self)->u32 {{2u32}}}}\n");
    // A new candidate changes the lookup even when its premise fails.
    // Count work on the successful edit. On failure the daemon may
    // discard the counters along with the result.
    assert_eq!(check(&w, "new candidate", &extra, ""), Some(2));
    let hit = format!("{extra}impl Ready for u8 {{}}\n");
    check(&w, "ambiguous", &hit, "P0219");
    check(&w, "unique again", &extra, "");
}

/// Keep the standard library resident on both revisions. Each check has
/// 3,000 entirely new ordinary bodies, not a replay of a previous check.
#[test]
#[ignore = "paired full-check timings"]
fn full_check_cost() {
    let w = Workspace::new();
    w.0.write("src/lib.prvb", "fn warmup() {}");
    assert!(w.run(&["check"]).status.success());
    for trial in 0..5 {
        let src = (0..3000)
            .map(|i| format!("fn f{trial}_{i}(x:u32)->u32 {{ x.wrapping_add({i}u32) }}\n"))
            .collect::<String>();
        w.0.write("src/lib.prvb", src);
        let start = Instant::now();
        let output = w.run(&["check", "--timings"]);
        let elapsed = start.elapsed();
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{text}");
        assert!(
            text.lines().any(|line| line.split_whitespace().eq([
                "typed-body",
                "0",
                "reused,",
                "3000",
                "recomputed"
            ])),
            "{text}"
        );
        eprintln!("full {elapsed:?}");
    }
}
