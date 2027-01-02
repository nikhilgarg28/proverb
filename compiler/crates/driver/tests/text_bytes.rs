#[path = "common/workspace.rs"]
mod workspace;

fn program_runner() -> impl Fn(&str, i32, Option<(&str, &str)>) {
    let project = workspace::Workspace::new();
    move |source: &str, expected, error: Option<(&str, &str)>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(error.is_some()),
            "{err}"
        );
        if let Some((message, site)) = error {
            assert!(err.contains(message) && err.contains(site), "{err}");
        }
    }
}

#[test]
fn text_bytes_are_a_shared_view() {
    let run = program_runner();
    let src = r#"fn inspect(s: &str) -> u32 {
    let b = &s.bytes();
    if b.len() == 3usize && b[0usize] == 231u8 && b[2usize] == 171u8 {
        43u32
    } else { 0u32 }
}
fn main() -> u32 { inspect("猫") }"#;
    run(src, 43, None);
    run(
        "fn overwrite(s: &str) { let b = &s.bytes(); b[0usize] = 0u8; }\nfn main() {}",
        1,
        Some(("error[P0210]: `b` is held by `&`", "main.prvb:1:45")),
    );
    run(src, 43, None);
}
