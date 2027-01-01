//! Which processes a command leaves for init to reap. This process takes the
//! place of init, so the file has only one test.
#![cfg(target_os = "linux")]
use rustix::process::{WaitOptions, getpid, set_child_subreaper, wait};

#[path = "common/workspace.rs"]
mod workspace;

/// Reap every process that was left to this one, and count them.
fn orphans() -> usize {
    std::iter::from_fn(|| wait(WaitOptions::empty()).ok()).count()
}

#[test]
fn a_command_leaves_no_process_but_a_daemon_that_stays() {
    set_child_subreaper(Some(getpid())).unwrap();
    let w = workspace::Workspace::new();
    std::fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"app\"\n");
    w.write("src/main.prvb", "#[test] fn passes() {}\nfn main() {}");
    let run = |args: &[&str], idle: &str| {
        let mut command = w.command(args);
        let out = command.env("PROVERB_DAEMON_IDLE", idle).output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{args:?}: {said}");
    };
    // The last two run compiled code in a worker of the daemon, or go on as
    // the program.
    for command in ["check", "test", "run"] {
        run(&[command], "0");
        assert_eq!(orphans(), 0, "after `{command}`");
    }
    // Its worker is not left behind either.
    run(&["test"], "600");
    run(&["daemon", "stop"], "600");
    assert_eq!(orphans(), 1);
}
