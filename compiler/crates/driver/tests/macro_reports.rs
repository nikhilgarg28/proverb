//! Reports about code a macro placed (RFC 0016, `macro.use.expansion`).
//!
//! A template is type checked once, where its macro is declared. What a
//! use needs proved is found later, at the use, and the report shows both
//! the use and the template whose code it is.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn sysroot() -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("macro-reports-sysroot")
}

fn proverb(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .env("PROVERB_SYSROOT", sysroot())
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn a_proof_a_use_lacks_is_reported_at_the_use_with_the_template() {
    let scratch = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("macro-reports");
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).unwrap();
    let built = proverb(Path::new(env!("CARGO_MANIFEST_DIR")), &["std", "build"]);
    assert!(
        built.status.success(),
        "proverb std build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    std::fs::write(
        scratch.join("next.prvb"),
        "use std::macros::Expr;\n\
         \n\
         macro fn next(a: Expr<u32>) -> Expr<u32> {\n    `$a + 1u32`\n}\n\
         \n\
         fn f(n: u32) -> u32 { next!(n) }\n\
         \n\
         fn main() -> u32 { f(1u32) }\n",
    )
    .unwrap();
    let out = proverb(&scratch, &["check", "--chapter13", "next.prvb"]);
    assert!(!out.status.success());
    // the file is named by its whole path
    let stderr = String::from_utf8_lossy(&out.stderr)
        .replace(&format!("{}/", scratch.display()), "")
        .replace(
            &format!("{}/", scratch.canonicalize().unwrap().display()),
            "",
        );
    let expected = "\
error[P0312]: no fact in scope proves what this needs
 --> next.prvb:7:23
  |
7 | fn f(n: u32) -> u32 { next!(n) }
  |                       ^^^^^^^^ here
 ::: next.prvb:4:6
  |
4 |     `$a + 1u32`
  |      --------- the code is this template's, placed by the use
  |
  = a template is type checked once, where its macro is declared; what a use needs proved is found at the use
help: Establish the fact before this point with `needs` or an `assert`, or pass its proof.
";
    assert!(stderr.contains(expected), "{stderr}");
}
