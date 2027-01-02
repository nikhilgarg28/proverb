//! The process that all commands of a workspace compile in.
#![cfg(unix)]
use std::{
    fs,
    process::{Child, Command, Output, Stdio},
    thread,
    time::{Duration, Instant},
};

#[path = "common/workspace.rs"]
mod workspace;

/// A package whose daemon stays until the test ends.
struct Workspace(workspace::Workspace);

impl Workspace {
    fn new(main: &str) -> Self {
        let w = workspace::Workspace::new();
        fs::create_dir_all(w.0.join("src/inner")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"app\"\n");
        w.write("src/main.prvb", main);
        Self(w)
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = self.0.command(args);
        command.env("PROVERB_DAEMON_IDLE", "600");
        // It would do some of what these tests count.
        command.env("PROVERB_DAEMON_WATCH", "0");
        command
    }

    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }

    fn start(&self, args: &[&str]) -> Child {
        let mut command = self.command(args);
        let command = command.stdout(Stdio::piped()).stderr(Stdio::piped());
        command.spawn().unwrap()
    }

    fn status(&self) -> String {
        String::from_utf8(self.run(&["daemon", "status"]).stdout).unwrap()
    }

    /// The process that serves this workspace.
    fn daemon(&self) -> Option<rustix::process::Pid> {
        let status = self.status();
        let id = status.strip_prefix("daemon ")?.split(' ').next()?;
        rustix::process::Pid::from_raw(id.parse().unwrap())
    }

    /// The process that serves this workspace once it is busy with a command.
    fn busy(&self, but: Option<rustix::process::Pid>) -> rustix::process::Pid {
        eventually(|| {
            let daemon = self.daemon().filter(|daemon| Some(*daemon) != but)?;
            self.status().contains("busy with").then_some(daemon)
        })
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        self.run(&["daemon", "stop"]);
    }
}

fn eventually<T>(mut found: impl FnMut() -> Option<T>) -> T {
    let start = Instant::now();
    loop {
        if let Some(found) = found() {
            return found;
        }
        assert!(start.elapsed() < Duration::from_secs(60), "it never comes");
        thread::sleep(Duration::from_millis(20));
    }
}

fn success(out: &Output) {
    assert!(out.status.success(), "{}", said(out));
}

fn said(out: &Output) -> String {
    let [out, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    format!("{out}{err}")
}

const HANGS: &str = "#[test] fn hangs() { while true {} }\nfn main() {}";

#[test]
fn one_daemon_serves_a_workspace_until_it_is_stopped() {
    let w = Workspace::new("fn main() {}");
    assert!(w.status().starts_with("no daemon runs for "));
    success(&w.run(&["check"]));
    let daemon = w.daemon().expect("a daemon that stays");
    let mut inner = w.command(&["check"]);
    success(&inner.current_dir(w.0.0.join("src/inner")).output().unwrap());
    let mut outside = w.command(&["check", "--manifest-path"]);
    let outside = outside.arg(w.0.0.join("Proverb.toml")).current_dir("/");
    success(&outside.output().unwrap());
    assert_eq!(w.daemon(), Some(daemon));
    assert!(w.status().contains(" 3 commands"), "{}", w.status());

    success(&w.run(&["daemon", "stop"]));
    // It has written everything.
    std::fs::remove_dir_all(w.0.0.join("target")).unwrap();
    assert!(w.status().starts_with("no daemon runs for "));
    success(&w.run(&["daemon", "stop"]));
    assert_eq!(w.run(&["daemon", "restart"]).status.code(), Some(2));
}

#[test]
fn a_daemon_that_holds_too_much_leaves_after_its_command() {
    let w = Workspace::new("fn main() {}");
    let limited = |mb: &str| {
        let mut command = w.command(&["check"]);
        success(&command.env("PROVERB_DAEMON_MEMORY", mb).output().unwrap());
    };
    limited("100000");
    let first = w.daemon().expect("one within its limit stays");
    limited("100000");
    assert_eq!(w.daemon(), Some(first));
    for _ in 0..2 {
        limited("1");
        eventually(|| w.status().starts_with("no daemon runs for ").then_some(()));
    }
}

#[test]
fn a_command_that_compiles_nothing_starts_the_daemon_for_the_next() {
    let w = Workspace::new("fn main() {}\n");
    success(&w.run(&["fmt", "--check"]));
    assert!(w.status().contains(" 0 commands"), "{}", w.status());
    let none = workspace::Workspace::new();
    success(&none.run(&["explain", "P0903"]));
    let status = said(&none.run(&["daemon", "status"]));
    assert!(status.starts_with("no daemon runs for "), "{status}");
}

#[test]
fn commands_that_start_together_share_a_daemon() {
    let w = Workspace::new("fn main() {}");
    let commands: Vec<_> = (0..6).map(|_| w.start(&["check"])).collect();
    for command in commands {
        success(&command.wait_with_output().unwrap());
    }
    assert!(w.status().contains(" 6 commands"), "{}", w.status());
}

#[test]
fn other_settings_or_another_compiler_replace_the_daemon() {
    let w = Workspace::new("fn main() {}");
    success(&w.run(&["check"]));
    let first = w.daemon().unwrap();
    // Not one of ours, so the daemon only passes it on.
    success(&w.command(&["check"]).env("OTHER", "1").output().unwrap());
    assert_eq!(w.daemon(), Some(first));
    let settings =
        |command: &mut Command| success(&command.env("PROVERB_X", "1").output().unwrap());
    settings(&mut w.command(&["check"]));
    let second = w.daemon().unwrap();
    assert_ne!(second, first);
    settings(&mut w.command(&["check"]));
    assert_eq!(w.daemon(), Some(second));

    let upgraded = w.0.0.join("proverb");
    // In a process of its own: one that another test starts meanwhile would
    // inherit the file open for writing, and then it cannot run.
    let mut copy = Command::new("cp");
    copy.arg(env!("CARGO_BIN_EXE_proverb")).arg(&upgraded);
    assert!(copy.status().unwrap().success());
    let mut command = Command::new(&upgraded);
    let command = command.arg("check").current_dir(&w.0.0);
    let command = command.env("PROVERB_CACHE_DIR", w.0.cache());
    settings(command.env("PROVERB_DAEMON_IDLE", "600"));
    let third = w.daemon().unwrap();
    assert_ne!(third, second);
}

#[test]
fn a_command_has_its_own_environment_streams_and_exit_code() {
    let w = Workspace::new("fn main() {}");
    success(&w.run(&["check"]));
    let daemon = w.daemon();
    let build = |cc: &str| {
        let mut command = w.command(&["build", "--backend", "c"]);
        command.env("CC", cc).output().unwrap()
    };
    let missing = build("no-such-compiler");
    assert!(!missing.status.success());
    assert!(
        said(&missing).contains("no-such-compiler"),
        "{}",
        said(&missing)
    );
    success(&build("cc"));
    w.0.write("src/main.prvb", "fn main() { missing(); }");
    let broken = w.run(&["check"]);
    assert_eq!(broken.status.code(), Some(1));
    assert!(said(&broken).contains("missing"), "{}", said(&broken));
    assert_eq!(w.daemon(), daemon);
}

/// What a command started for those after it does not hold its streams, so
/// that whoever reads them to their end does not wait for the daemon.
#[cfg(jit)]
#[test]
fn a_command_ends_its_streams_and_leaves_its_test_worker() {
    let w = Workspace::new("#[test] fn passes() {}");
    let test = || {
        let start = Instant::now();
        success(&w.run(&["test", "--jit"]));
        assert!(start.elapsed() < Duration::from_secs(60), "it never ends");
        let id = w.daemon().unwrap().as_raw_pid();
        if cfg!(target_os = "linux") {
            return fs::read_to_string(format!("/proc/{id}/task/{id}/children")).unwrap();
        }
        let id = id.to_string();
        let found = Command::new("pgrep").args(["-P", &id]).output().unwrap();
        String::from_utf8(found.stdout).unwrap()
    };
    let workers = test();
    assert_eq!(workers.split_whitespace().count(), 1, "{workers}");
    assert_eq!(test(), workers);
}

#[test]
fn a_program_runs_as_the_command_and_not_in_the_daemon() {
    let w = Workspace::new("fn main() { while true {} }");
    // From memory, and as an executable.
    let executable = w.0.0.join("target/dev");
    for (code, mapped) in [
        ("--jit", "/memfd:jitter-"),
        ("--aot", executable.to_str().unwrap()),
    ] {
        // Only there does a program run from memory.
        if code == "--jit" && !cfg!(jit) {
            continue;
        }
        let mut command = w.start(&["run", code]);
        let id = command.id().to_string();
        eventually(|| {
            let runs = if cfg!(target_os = "linux") {
                let maps = fs::read_to_string(format!("/proc/{id}/maps")).ok()?;
                maps.contains(mapped)
            } else {
                // Waiting for the daemon takes less than a tenth of a second.
                let used = Command::new("ps").args(["-o", "time=", "-p", &id]).output();
                let used = used.unwrap().stdout;
                !used.trim_ascii().starts_with(b"0:00.0")
            };
            runs.then_some(())
        });
        // The daemon is free meanwhile.
        success(&w.run(&["check"]));
        assert!(!w.status().contains("busy"), "{}", w.status());
        command.kill().unwrap();
        command.wait().unwrap();
    }
}

#[test]
fn ctrl_c_ends_the_tests_and_keeps_the_daemon() {
    let w = Workspace::new(HANGS);
    let mut command = w.start(&["test"]);
    let daemon = w.busy(None);
    // Not the same moment each time, so not always before the test runs.
    thread::sleep(Duration::from_millis(u64::from(std::process::id() % 700)));
    let id = rustix::process::Pid::from_child(&command);
    rustix::process::kill_process(id, rustix::process::Signal::INT).unwrap();
    command.wait().unwrap();
    let start = Instant::now();
    success(&w.run(&["check"]));
    assert!(
        start.elapsed() < Duration::from_secs(30),
        "the test went on"
    );
    assert_eq!(w.daemon(), Some(daemon));
}

#[test]
fn a_crash_is_tried_once_more_and_stop_ends_a_command() {
    let w = Workspace::new(HANGS);
    let command = w.start(&["test"]);
    let first = w.busy(None);
    let kill = |daemon| {
        rustix::process::kill_process(daemon, rustix::process::Signal::KILL).unwrap();
    };
    kill(first);
    let second = w.busy(Some(first));
    success(&w.run(&["daemon", "stop"]));
    let out = command.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = said(&out);
    assert!(text.contains("daemon crashed; starting it again"), "{text}");
    assert!(
        text.contains("`proverb daemon stop` ended this command"),
        "{text}"
    );

    let command = w.start(&["test"]);
    let third = w.busy(Some(second));
    kill(third);
    kill(w.busy(Some(third)));
    let out = command.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(said(&out).contains("it crashed twice"), "{}", said(&out));
}

#[test]
fn a_command_waits_its_turn() {
    let w = Workspace::new(HANGS);
    let hanging = w.start(&["test", "--", "--timeout", "3s"]);
    w.busy(None);
    let out = w.run(&["check"]);
    success(&out);
    assert!(
        said(&out).contains("Waiting for another command"),
        "{}",
        said(&out)
    );
    let hanging = hanging.wait_with_output().unwrap();
    assert!(said(&hanging).contains("timeout"), "{}", said(&hanging));
}

#[test]
fn an_idle_daemon_leaves() {
    let w = Workspace::new("fn main() {}");
    let idle = |seconds: &str| {
        let mut command = w.command(&["check"]);
        command.env("PROVERB_DAEMON_IDLE", seconds);
        success(&command.output().unwrap());
    };
    idle("0");
    eventually(|| w.daemon().is_none().then_some(()));
    idle("1");
    eventually(|| w.daemon().is_none().then_some(()));
}

/// How much work a command did in a stage: what it took from before, and
/// what it did again.
fn work(w: &Workspace, args: &[&str], stages: &[&str]) -> (Output, Vec<[u64; 2]>) {
    work_of(w, w.command(args), stages)
}

fn work_of(w: &Workspace, mut command: Command, stages: &[&str]) -> (Output, Vec<[u64; 2]>) {
    let out = command.args(["--timings-json", "times"]).output().unwrap();
    let times = fs::read(w.0.0.join("times")).unwrap();
    let times: serde_json::Value = serde_json::from_slice(&times).unwrap();
    let work = |stage: &&str| {
        let mut rows = times["stages"].as_array().unwrap().iter();
        let row = rows.find(|row| row["stage"] == *stage);
        let row = row.unwrap_or_else(|| panic!("no {stage} in {times}"));
        ["reused", "recomputed"].map(|kind| row[kind].as_u64().unwrap())
    };
    (out, stages.iter().map(work).collect())
}

#[test]
fn a_command_goes_on_from_what_the_others_did() {
    const STAGES: &[&str] = &["typed-body", "checked-body", "erased-instance"];
    let program = |one: &str| {
        format!(
            "use std::perm::Abort;\n\
             fn one() -> u32 {{ {one} }}\n\
             fn two() -> u32 {{ one().wrapping_add(1u32) }}\n\
             fn main() -> u32 {{ two() }}\n\
             #[test] fn counts() needs(Abort) {{ assert!(two() == 2u32); }}\n\
             #[test(ignore)] fn waits() needs(Abort) {{ assert!(one() == 1u32); }}\n"
        )
    };
    let nothing = |work: &[[u64; 2]]| {
        let again = work.iter().map(|[_, again]| again);
        assert_eq!(again.sum::<u64>(), 0, "{work:?}");
    };
    let w = Workspace::new(&program("1u32"));
    success(&w.run(&["check"]));
    let (out, again) = work(&w, &["run"], STAGES);
    assert_eq!(out.status.code(), Some(2), "{}", said(&out));
    nothing(&again);
    success(&w.run(&["test"]));

    w.0.write("src/main.prvb", program("3u32"));
    let (out, again) = work(&w, &["check"], STAGES);
    success(&out);
    let once: Vec<_> = again.iter().map(|[_, again]| *again).collect();
    assert_eq!(once, [1, 1, 1], "{again:?}");
    let failed = w.run(&["test"]);
    assert_eq!(failed.status.code(), Some(1), "{}", said(&failed));
    let (out, again) = work(&w, &["run"], STAGES);
    assert_eq!(out.status.code(), Some(4), "{}", said(&out));
    nothing(&again);

    // An error keeps what was known before it.
    w.0.write("src/main.prvb", program("true"));
    for command in ["check", "run", "test"] {
        let out = w.run(&[command]);
        assert_eq!(out.status.code(), Some(1));
        assert!(said(&out).contains("P02"), "{}", said(&out));
    }
    w.0.write("src/main.prvb", program("3u32"));
    let (out, again) = work(&w, &["check"], STAGES);
    success(&out);
    nothing(&again);
}

/// An edit that puts an implementation back leaves the daemon with it last.
/// The error it reports is still that of the function written first.
#[test]
fn an_edit_that_breaks_a_proof_is_reported() {
    let program = |result: &str| {
        format!(
            "struct Pair {{ x: u32, y: u32 }}\n\
             logic fn same(a: Nat, b: Nat) -> Prop {{ a === b }}\n\
             logic fn witness(a: Nat, b: Nat, h: @(a <= b)) -> @({result}) {{ h }}\n\
             fn main() {{}}\n"
        )
    };
    let w = Workspace::new(&program("a <= b"));
    success(&w.run(&["check"]));
    w.0.write("src/main.prvb", program("b <= a"));
    let daemon = w.daemon();
    let out = w.run(&["check"]);
    assert!(
        !out.status.success() && said(&out).contains("P0312"),
        "{}",
        said(&out)
    );
    // a daemon that crashed is replaced, and the next one reports the same
    assert_eq!(w.daemon(), daemon, "{}", said(&out));
}

#[test]
fn the_first_error_in_the_source_is_reported_after_an_edit() {
    // one body that the search cannot prove in each of the two
    const IMPL: &str = "impl Get for Cell { fn get(&self) -> u32 { self.n + 9u32 } }\n";
    let program = |implementation: &str| {
        format!(
            "struct Cell {{ n: u32 }}\n\
             trait Get {{ fn get(&self) -> u32; }}\n\
             {implementation}\
             fn three() -> u32 {{ 3u32 }}\n\
             fn sum() -> u32 {{ 15u32 + three() }}\n\
             fn main() {{}}\n"
        )
    };
    let w = Workspace::new(&program(IMPL));
    let first = said(&w.run(&["check"]));
    assert!(first.contains("main.prvb:3:44"), "{first}");
    w.0.write("src/main.prvb", program(""));
    let without = said(&w.run(&["check"]));
    assert!(without.contains("main.prvb:4:19"), "{without}");
    w.0.write("src/main.prvb", program(IMPL));
    // the fresh check that it is compared with names the same one
    let compared = said(&w.run(&["check", "--verify-incremental"]));
    assert!(compared.contains("main.prvb:3:44"), "{compared}");
    let again = said(&w.run(&["check"]));
    assert!(again.contains("main.prvb:3:44"), "{again}");
}

/// A command finds everything done that a save made necessary, and nobody saw
/// any of it before.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_saved_source_is_checked_before_the_next_command() {
    let program = |one: &str| {
        format!(
            "use std::perm::Abort;\n\
             mod part;\n\
             fn one() -> u32 {{ {one} }}\n\
             fn main() -> u32 {{ one().wrapping_add(part::two()) }}\n\
             #[test] fn hangs() needs(Abort) {{ while one() == 5u32 {{}} }}\n"
        )
    };
    let part = |two: &str| format!("pub fn two() -> u32 {{ {two} }}\n");
    for (args, code, stages) in [
        (&["check"][..], 0, &["typed-body", "checked-body"][..]),
        (&["build"], 0, &["typed-body", "checked-body"]),
        (&["run", "--aot"], 5, &["typed-body", "checked-body"]),
        #[cfg(jit)]
        (
            &["run"],
            5,
            &["typed-body", "erased-instance", "jitter-link"],
        ),
        #[cfg(jit)]
        (&["test", "--jit"], 0, &["typed-body", "erased-instance"]),
    ] {
        let w = Workspace::new(&program("1u32"));
        w.0.write("src/part.prvb", part("2u32"));
        let watched = |args: &[&str]| {
            let mut command = w.command(args);
            command.env("PROVERB_DAEMON_WATCH", "1");
            command
        };
        // How often it checked ahead, once it is done with that.
        let checks = || {
            eventually(|| {
                let status = w.status();
                let (_, times) = (status.trim_end().rsplit_once("checked ahead ")).unwrap_or((
                    "",
                    if status.contains("busy") {
                        ""
                    } else {
                        "0 times"
                    },
                ));
                times.strip_suffix(" times")?.parse::<u32>().ok()
            })
        };
        // A busy Mac can tell twice of one save, and another check follows.
        let prepared = |save: &dyn Fn()| {
            let before = checks();
            save();
            let mut now = eventually(|| Some(checks()).filter(|now| *now > before));
            while cfg!(target_os = "macos") {
                thread::sleep(Duration::from_millis(100));
                let last = std::mem::replace(&mut now, checks());
                assert!(now <= before + 2, "{before} checks, then {now}");
                if now == last {
                    return;
                }
            }
            assert_eq!(now, before + 1);
        };
        let first = watched(args).output().unwrap();
        assert!(!said(&first).contains("error"), "{}", said(&first));
        let executable = w.0.0.join("target/dev").join(w.0.0.file_name().unwrap());
        let artifact = || fs::metadata(&executable).and_then(|m| m.modified());
        let built = artifact().ok();
        assert_eq!(
            built.is_some(),
            args.contains(&"--aot") || args == ["build"]
        );

        // A test that hangs would show that it ran.
        prepared(&|| w.0.write("src/main.prvb", program("5u32")));
        prepared(&|| w.0.write("src/main.prvb", program("3u32")));
        // Editors often move a new file there.
        prepared(&|| {
            w.0.write("src/new", part("2u32.wrapping_add(0u32)"));
            fs::rename(w.0.0.join("src/new"), w.0.0.join("src/part.prvb")).unwrap();
        });
        assert_eq!(artifact().ok(), built);
        let (out, again) = if args[0] == "test" {
            (watched(args).output().unwrap(), vec![])
        } else {
            work_of(&w, watched(args), stages)
        };
        assert_eq!(out.status.code(), Some(code), "{}", said(&out));
        let undone = again.iter().map(|[_, again]| again).sum::<u64>();
        assert_eq!(undone, 0, "{args:?} {again:?}");

        prepared(&|| w.0.write("src/main.prvb", program("true")));
        let wrong = watched(args).output().unwrap();
        assert_eq!(wrong.status.code(), Some(1));
        assert!(said(&wrong).contains("P02"), "{}", said(&wrong));
        assert!(w.status().contains(" 3 commands"), "{}", w.status());
    }
}

/// A run after an edit links what changed again, and what an earlier program
/// had is still there.
#[cfg(jit)]
#[test]
fn a_program_in_memory_goes_on_from_the_last_one() {
    const FIRST: [&str; 5] = ["2u32", "30u32", "5u32", "7u32", "(x: u32)"];
    let program = |[step, more, aside, tag, one]: [&str; 5]| {
        format!(
            "trait Tag {{ fn tag(self) -> u32; }}\n\
             impl Tag for usize {{ fn tag(self) -> u32 {{ 10u32 }} }}\n\
             impl Tag for u64 {{ fn tag(self) -> u32 {{ {tag} }} }}\n\
             fn via<T: Tag>(x: T) -> u32 {{ x.tag() }}\n\
             fn aside() -> u32 {{ {aside} }}\n\
             fn one{one} -> u32 {{ 1u32 }}\n\
             static STEP: u32 = {step};\n\
             fn more() -> u32 {{ {more} }}\n\
             fn main() -> u32 {{\n\
                 let tags = via(0usize).wrapping_add(via(0u64));\n\
                 let step = &STEP;\n\
                 step.wrapping_add(more()).wrapping_add(tags)\n\
             }}\n"
        )
    };
    let w = Workspace::new(&program(FIRST));
    // the code it ends with, the bodies that it had, and those it linked
    let run = |edited: [&str; 5], code: i32, expected: Option<[u64; 2]>| {
        w.0.write("src/main.prvb", program(edited));
        let (out, work) = work(&w, &["run"], &["jitter-link"]);
        assert!(said(&out).contains(" in memory "), "{}", said(&out));
        assert_eq!(out.status.code(), Some(code), "{}", said(&out));
        assert!(
            expected.is_none_or(|expected| work == [expected]),
            "{edited:?} {work:?}"
        );
        work[0]
    };
    let [step, _, aside, tag, one] = FIRST;
    let [_, all] = run(FIRST, 49, None);
    run(FIRST, 49, Some([0, 0]));
    run([step, "31u32", aside, tag, one], 50, Some([0, 1]));
    run([step, "31u32", "6u32", tag, one], 50, Some([0, 0]));
    // `main` has the address of the data in it
    run(["3u32", "31u32", "6u32", tag, one], 51, Some([0, 1]));
    run(["3u32", "31u32", "6u32", "8u32", one], 52, Some([0, 1]));
    // two edits, and a command between them that links nothing
    w.0.write(
        "src/main.prvb",
        program([step, "31u32", aside, "8u32", one]),
    );
    success(&w.run(&["check"]));
    run([step, "one(4u32)", aside, "8u32", one], 21, Some([1, 2]));
    // another signature, for its caller too
    run([step, "one()", aside, "8u32", "()"], 21, Some([0, 2]));
    let broken = [step, "nothing()", aside, "8u32", "()"];
    w.0.write("src/main.prvb", program(broken));
    assert_eq!(w.run(&["run"]).status.code(), Some(1));
    // Units cannot be what C calls, but executables can.
    let called = "same().wrapping_add(aside()).wrapping_add(4294967295u32)";
    let same = "() -> u32 { 1u32 }\npub extern fn same() -> u32 { 1u32 }\nfn last()";
    for aside in ["5u32", "6u32"] {
        w.0.write("src/main.prvb", program([step, called, aside, tag, same]));
        let out = w.run(&["run"]);
        assert!(!said(&out).contains(" in memory "), "{}", said(&out));
        assert_eq!(
            out.status.code(),
            Some(if aside == "5u32" { 24 } else { 25 })
        );
    }
    run(FIRST, 49, Some([all, 0]));
}

#[test]
fn an_import_is_checked_again_when_its_header_is_another_one() {
    let main = |code: u32| {
        format!(
            "import c \"local.h\" {{ trusted \"C standard\" fn abs(n: i32) -> i32; }}\n\
             fn main() -> u32 {{ if abs(-5i32) == 5i32 {{ {code}u32 }} else {{ 1u32 }} }}\n"
        )
    };
    let w = Workspace::new(&main(42));
    let header = |text: &str| {
        w.0.write("src/local.h", text);
        // It has to be older than the check that is kept.
        std::thread::sleep(std::time::Duration::from_millis(100));
    };
    let run = |code: i32| {
        let out = w.run(&["run"]);
        assert_eq!(out.status.code(), Some(code), "{}", said(&out));
        said(&out)
    };
    header("int abs(int);");
    run(42);
    w.0.write("src/main.prvb", main(43));
    run(43);
    header("long abs(long);");
    assert!(run(1).contains("error[P0909]"));
    header("int abs(int n);");
    run(43);
    w.0.write(
        "src/main.prvb",
        main(44)
            .replace("-> i32;", "-> u32;")
            .replace("== 5i32", "== 5u32"),
    );
    assert!(run(1).contains("error[P0909]"));
}

#[test]
fn a_command_has_its_own_options() {
    let w = Workspace::new(
        "use std::perm::Abort;\n\
         #[cfg(loud)] fn value() -> u32 { 7u32 }\n\
         #[cfg(not(loud))] fn value() -> u32 { 5u32 }\n\
         fn main() -> u32 { value() }\n\
         #[test] fn first() needs(Abort) { assert!(value() == 5u32); }\n\
         #[test] fn second() needs(Abort) { assert!(value() == 7u32); }\n\
         #[test(ignore)] fn third() {}\n",
    );
    let flags = "[package]\nname = \"app\"\n[cfg]\nflags = [\"loud\"]\n";
    w.0.write("Proverb.toml", flags);
    let code = |args: &[&str]| w.run(args).status.code();
    let ran = |args: &[&str]| {
        let out = String::from_utf8(w.run(args).stdout).unwrap();
        let lines = out.lines().filter_map(|line| line.strip_prefix("test "));
        let mut ran: Vec<_> = lines.map(str::to_owned).collect();
        ran.sort();
        ran
    };
    for _ in 0..2 {
        assert_eq!(code(&["run"]), Some(5));
        assert_eq!(code(&["run", "--cfg", "loud"]), Some(7));
        assert_eq!(code(&["run", "--profile", "release"]), Some(5));
        assert_eq!(ran(&["test", "first"]), ["first ... ok"]);
        assert_eq!(ran(&["test", "second", "--cfg", "loud"]), ["second ... ok"]);
        assert_eq!(
            ran(&["test", "--", "--skip", "second"]),
            ["first ... ok", "third ... ignored"]
        );
        assert_eq!(ran(&["test", "--", "--ignored"]), ["third ... ok"]);
        assert_eq!(ran(&["test", "none"]), Vec::<String>::new());
    }
}

#[test]
fn a_command_sees_a_changed_manifest() {
    let w = Workspace::new("fn main() -> u32 { helper::value() }\n");
    fs::create_dir_all(w.0.0.join("helper/src")).unwrap();
    w.0.write("helper/Proverb.toml", "[package]\nname = \"helper\"\n");
    let helper = |value: u32| {
        let text = format!("pub fn value() -> u32 {{ {value}u32 }}\n");
        w.0.write("helper/src/lib.prvb", text);
    };
    helper(3);
    let without = w.run(&["run"]);
    assert_eq!(without.status.code(), Some(1), "{}", said(&without));
    let manifest = "[package]\nname = \"app\"\n";
    let with = format!("{manifest}[dependencies]\nhelper = {{ path = \"helper\" }}\n");
    w.0.write("Proverb.toml", with);
    assert_eq!(w.run(&["run"]).status.code(), Some(3));
    helper(4);
    assert_eq!(w.run(&["run"]).status.code(), Some(4));
    w.0.write("Proverb.toml", manifest);
    assert_eq!(w.run(&["run"]).status.code(), Some(1));
}

#[cfg(jit)]
#[test]
fn checking_without_the_entry_drops_the_previous_linked_image() {
    let w = Workspace::new("fn main() -> u32 { 43 }");
    let run = |code| {
        let out = w.run(&["run"]);
        assert_eq!(out.status.code(), Some(code), "{}", said(&out));
    };
    run(43);
    let daemon = w.daemon().expect("the live compiler");
    w.0.write("src/main.prvb", "fn value() -> u32 { 41 }");
    success(&w.run(&["check"]));
    w.0.write("src/main.prvb", "fn main() -> u32 { 43 }");
    run(43);
    w.0.write("src/main.prvb", "fn main() -> u32 { 17 }");
    run(17);
    assert_eq!(w.daemon(), Some(daemon));
}

#[test]
fn replay_keeps_the_producer_of_a_generated_method_across_helper_edits() {
    let src = include_str!("../../testkit/tests/source-runs/macro-shared-record.prvb");
    let changed = src.replace("count: None", "count: Some(31u32)");
    let w = Workspace::new(src);
    let run = |source: &str, code| {
        w.0.write("src/main.prvb", source);
        let out = w.run(&["run", "--threads", "1"]);
        assert_eq!(out.status.code(), Some(code), "{}", said(&out));
    };
    run(src, 43);
    let daemon = w.daemon().expect("the live compiler");
    // The first edit can decode the generated method's unchanged signature.
    // Restoring the helper must still regenerate the method's body.
    run(&changed, 47);
    run(src, 43);
    run(&changed, 47);
    run(&src.replace("43u32", "39u32"), 39);
    assert_eq!(w.daemon(), Some(daemon));
}

#[test]
fn edits_track_the_set_of_open_logic_definitions() {
    let main = "fn main() -> u32 { 43 }\n";
    let w = Workspace::new(main);
    for helper in [
        "",
        "logic fn reflect(v: bool) -> bool { v }",
        "open logic fn reflect(v: bool) -> bool { v }",
        "open logic fn reflect(v: bool) -> bool { false }",
        "open logic fn renamed(v: bool) -> bool { v }",
        "logic fn renamed(v: bool) -> bool { v }",
        "open logic fn renamed(v: bool) -> bool { v }",
        "",
    ] {
        w.0.write("src/main.prvb", format!("{main}{helper}\n"));
        let out = w.run(&["run", "--threads", "1"]);
        assert_eq!(out.status.code(), Some(43), "{helper}: {}", said(&out));
    }
}
