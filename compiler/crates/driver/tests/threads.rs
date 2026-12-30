//! What a program with threads does when the system or a job stops it. The
//! runs that end well are in testkit's `threads.rs`.
#![cfg(target_os = "linux")]

#[path = "common/workspace.rs"]
mod workspace;
use std::process::{Command, Output};
use workspace::Workspace;

const HEAD: &str = "
use std::ops::abort;
use std::thread::{Current, Job, ThreadId, spawn};
";

/// Builds `text` with each backend and runs it under a shell's `limits`.
fn runs(text: &str, limits: &str) -> Vec<(&'static str, Output)> {
    let w = Workspace::new();
    w.write("main.prvb", format!("{HEAD}{text}"));
    ["c", "llvm", "cranelift"]
        .into_iter()
        .map(|backend| {
            let built = w.run(&["build", "main.prvb", "--backend", backend, "-o", "main"]);
            let errors = String::from_utf8_lossy(&built.stderr);
            assert!(built.status.success(), "{backend}: {errors}");
            let ran = Command::new("sh")
                .args(["-c", &format!("{limits} exec ./main")])
                .current_dir(&w.0)
                .output()
                .unwrap();
            (backend, ran)
        })
        .collect()
}

/// A new thread's stack is as large as the limit on the first one, and here
/// that is more than the process may have.
#[test]
fn a_job_comes_back_when_there_is_no_thread_for_it() {
    let text = "
#[derive(!Discard)]
struct Ticket { id: u32 }

impl Job for Ticket {
    type Output = u32;
    fn run<t: ThreadId>(self) -> u32 needs(&Current<t>, &mut Suspend) {
        let Ticket { id } = self;
        id
    }
}

fn main<t: ThreadId>() -> u32 needs(Spawn, &mut Suspend, &Current<t>) {
    match spawn(Ticket { id: 42 }) {
        Ok(handle) => {
            let _ = handle.join();
            1
        }
        Err(job) => job.run<t>(),
    }
}
";
    for (backend, ran) in runs(text, "ulimit -s 100000000 && ulimit -v 4000000 &&") {
        let errors = String::from_utf8_lossy(&ran.stderr);
        assert_eq!(ran.status.code(), Some(42), "{backend}: {errors}");
    }
}

#[test]
fn an_abort_in_a_thread_ends_the_program() {
    let text = "
struct Stop { root: Abort }

impl Job for Stop {
    type Output = u32;
    fn run<t: ThreadId>(self) -> u32 needs(&Current<t>, &mut Suspend) {
        let root = self.root;
        abort() # (&root)
    }
}

fn main() -> u32 needs(a: Abort, Spawn, &mut Suspend) {
    match spawn(Stop { root: a }) {
        Ok(handle) => handle.join(),
        Err(_) => 1,
    }
}
";
    for (backend, ran) in runs(text, "") {
        assert_eq!(ran.status.code(), None, "{backend}");
        assert_eq!(
            String::from_utf8_lossy(&ran.stderr),
            "proverb: explicit abort\n",
            "{backend}"
        );
    }
}
