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

/// A scratch directory holding `main.prvb`, with the standard library
/// built for these tests.
fn scratch(name: &str, source: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let built = proverb(Path::new(env!("CARGO_MANIFEST_DIR")), &["std", "build"]);
    assert!(
        built.status.success(),
        "proverb std build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    std::fs::write(dir.join("main.prvb"), source).unwrap();
    dir
}

fn report(dir: &Path) -> String {
    let out = proverb(dir, &["check", "--chapter13", "main.prvb"]);
    assert!(!out.status.success());
    String::from_utf8_lossy(&out.stderr)
        .replace(&format!("{}/", dir.display()), "")
        .replace(&format!("{}/", dir.canonicalize().unwrap().display()), "")
}

/// A macro's own code is checked as any other (`macro.fn.code`): a proof
/// it lacks is reported in the macro, once, whether or not it is used.
#[test]
fn a_proof_the_code_of_a_macro_lacks_is_reported_in_the_macro() {
    let dir = scratch(
        "macro-code-unproved",
        "use std::macros::Expr;\n\
         \n\
         macro fn bump(a: Expr<u32>, n: u32) -> Expr<u32> {\n    let k = n + 1u32;\n    `$a + $(k)`\n}\n\
         \n\
         fn main() -> u32 { 3u32 }\n",
    );
    let stderr = report(&dir);
    let expected = "\
error[P0312]: no fact in scope proves what this needs
 --> main.prvb:4:9
  |
4 |     let k = n + 1u32;
  |         ^ here
help: Establish the fact with an `if` around it, or write its proof: a macro's own code is checked as any other.
";
    assert!(stderr.contains(expected), "{stderr}");
}

/// A run that passes a bound gives nothing to place: the use is the
/// error (`macro.fn.code`).
#[test]
fn a_macro_whose_code_does_not_end_is_reported_at_the_use() {
    let dir = scratch(
        "macro-code-stopped",
        "use std::macros::Expr;\n\
         \n\
         macro fn spin(a: Expr<u32>, n: u32) -> Expr<u32> {\n    let mut i = n;\n    while i < 5u32 { i = n; }\n    `$a + $(i)`\n}\n\
         \n\
         fn main() -> u32 { spin!(1u32, 2u32) }\n",
    );
    let stderr = report(&dir);
    let expected = "\
error[P0908]: the macro `spin` gives no code here: its code takes more than ten million steps
 --> main.prvb:9:20
  |
9 | fn main() -> u32 { spin!(1u32, 2u32) }
  |                    ^^^^^^^^^^^^^^^^^ this use
  |
  = a macro's code runs when the macro is used, within fixed bounds, and must end with the code to place
";
    assert!(stderr.contains(expected), "{stderr}");
}

/// A macro's code may abort if it says so with `needs(&Abort)`; each use
/// whose run aborts is reported, in one build, and a use passes no
/// permission.
#[test]
fn every_use_whose_macro_aborts_is_reported() {
    let dir = scratch(
        "macro-code-aborts",
        "use std::macros::Expr;\n\
         use std::ops::abort;\n\
         \n\
         macro fn bits(a: Expr<u32>, n: u32) -> Expr<u32> needs(&Abort) {\n    if n > 32u32 { abort(); }\n    `$a + $(n)`\n}\n\
         \n\
         fn main() -> u32 { bits!(1u32, 2u32) + bits!(1u32, 40u32) + bits!(2u32, 50u32) }\n",
    );
    let stderr = report(&dir);
    assert_eq!(
        stderr
            .matches("error[P0908]: the macro `bits` gives no code here: its code aborts")
            .count(),
        2,
        "{stderr}"
    );
    assert!(stderr.contains(" --> main.prvb:9:40"), "{stderr}");
    assert!(stderr.contains(" --> main.prvb:9:61"), "{stderr}");
}
