#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn every_returned_proof_is_checked() {
    let source = r#"
#[attr(Erase)]
fn laws() -> (a: @(true), b: @(true), c: @(true)) {
    let t: @(true) = _;
    (t, t, t)
}
fn main() {}
"#;
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for name in ["a", "b", "c"] {
        let bad = source.replace(&format!("{name}: @(true)"), &format!("{name}: @(false)"));
        runs::refused(&bad, "P0312", "(t, t, t)");
    }
}

const THROUGH: &str = r#"
use std::partial::{Partible, finish, open, finish_mut, finish_ref, open_ref};

#[derive(Partible)]
struct Pair<T> { x: T, y: u32 }

#[derive(Partible)]
struct Record { pair: Pair<u32> }

fn through<T: Partible>(x: T) -> T {
    let p = open(x);
    finish(p)
}

fn read<T: Partible>(x: &T) -> &T {
    let p = &open_ref(&x);
    finish_ref<T>(&p)
}

fn change(r: &mut Record) { r.pair.y = 25; }

fn main() -> u32 {
    let mut p = Record::uninit();
    p.pair.x.write(17);
    p.pair.y.write(2);
    change(finish_mut<Record>(&mut p));
    prove!(Record::full(snap!(p)));
    let r: Record = finish(p);
    let v = through(r);
    read<Record>(&v).pair.x.wrapping_add(v.pair.y)
}
"#;

#[test]
fn loan_leaves_the_nested_record_full() {
    runs::runs(THROUGH);
    let empty = THROUGH.replace("p.pair.y.write(2);", "");
    runs::refused(&empty, "P0312", "change(finish_mut<Record>");
}

#[test]
fn a_taken_slot_prevents_finishing() {
    runs::refused(
        r#"
use std::partial::{Partible, finish};
#[derive(Partible)]
struct Pair { x: u32, y: u32 }
fn f() -> Pair {
    let mut p = Pair::uninit();
    p.x.write(1);
    p.y.write(2);
    let _ = p.y.take();
    finish(p)
}
"#,
        "P0312",
        "finish(p)",
    );
}

#[test]
fn finish_exposes_the_written_field() {
    let source = include_str!("../../../../litmus/partial/finish.accept.prvb");
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    runs::refused(
        &source.replace("p.x.write(4)", "p.x.write(5)"),
        "P0312",
        "finish(p)",
    );
}

#[test]
fn finish_with_a_destructor() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        include_str!("../../../../litmus/partial/drop.accept.prvb"),
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
