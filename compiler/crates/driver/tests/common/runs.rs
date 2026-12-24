//! A program run on every backend, or refused.

use super::workspace::Workspace;

fn backends() -> Vec<&'static str> {
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        vec!["c", "cranelift", "llvm"]
    } else {
        vec!["c"]
    }
}

/// `source` exits with 42 on every backend, in dev and release builds.
pub fn runs(source: &str) {
    let w = Workspace::new();
    w.write("main.prvb", source);
    let mut failures = vec![];
    for backend in backends() {
        for profile in ["dev", "release"] {
            let args = ["run", "--profile", profile, "--backend", backend];
            let out = w.run(&[&args[..], &["main.prvb"]].concat());
            if out.status.code() != Some(42) {
                failures.push(format!(
                    "{backend} {profile}: {:?}\n{}",
                    out.status.code(),
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// `program` is refused with `code`, and the message says `text`.
#[allow(dead_code)]
pub fn refused(program: &str, code: &str, text: &str) {
    let w = Workspace::new();
    w.write("main.prvb", program);
    let out = w.run(&["check", "main.prvb"]);
    let found = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{program}\n{found}");
    assert!(
        found.contains(&format!("error[{code}]")),
        "{program}\n{found}"
    );
    assert!(found.contains(text), "{program}\n{found}");
}
