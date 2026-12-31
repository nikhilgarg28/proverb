#[path = "common/workspace.rs"]
mod workspace;

fn check(source: &str) -> String {
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    if out.status.success() {
        String::new()
    } else {
        let errors = String::from_utf8(out.stderr).unwrap();
        assert!(errors.contains("error["), "{errors}");
        errors
    }
}

const HEADER: &str = "
#[derive(!Discard)]
struct L { n: u32 }
#[derive(!Discard)]
struct Pair { a: u32, b: L }
#[derive(!Discard)]
enum E { A(L) }
";

#[test]
fn ignored_linear_parts() {
    for source in [
        "fn f(e: E) -> E { match e { E::A(_) => {}, } e }",
        "fn f(p: Pair) -> Pair { let Pair { a, .. } = p; p }",
        "fn f(p: Pair) -> Pair { let Pair { a, b: _ } = p; p }",
    ] {
        let errors = check(&format!("{HEADER}{source}"));
        assert!(
            errors.contains("P0245") && !errors.contains("P0907"),
            "{source}: {errors}"
        );
    }
}

#[test]
fn borrowed_parts_and_whole_place_fallbacks_are_allowed() {
    let errors = check(&format!(
        "{HEADER}
fn keep(e: E) -> E {{ match e {{ _ => e, }} }}
fn f(e: &E) {{ match e {{ E::A(_) => {{}}, }} }}
fn g(p: &mut Pair) {{ let Pair {{ a, .. }} = p; }}
"
    ));
    assert!(errors.is_empty(), "{errors}");
}
