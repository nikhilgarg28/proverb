//! The daemon: one command after another, each as if in its own process.
use super::watch::Watch;
use super::wire::{self, Environment, Identity, Reply, Request};
use crate::exit::{ExitCode, Outcome};
use crate::session::Session;
use rustix::{
    event::{PollFd, PollFlags, poll},
    io::Errno,
    process::{Pid, Signal, WaitOptions, kill_process, waitpid},
};
use std::{
    fmt,
    fs::File,
    io::{self, Write},
    os::{
        fd::{AsFd, OwnedFd},
        unix::net::{UnixListener, UnixStream},
    },
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    process::Command,
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc::{self, Receiver, Sender},
    },
    thread,
    time::{Duration, Instant},
};

/// Whether the command that the daemon works for went away.
static ABANDONED: AtomicBool = AtomicBool::new(false);

/// Whether nobody waits for the current command any more, so that its tests
/// need not go on.
pub fn abandoned() -> bool {
    ABANDONED.load(Ordering::Relaxed)
}

/// How long a daemon stays without a command, in seconds from
/// `PROVERB_DAEMON_IDLE`. With 0 it ends after the command that started it,
/// which waits until it is gone.
pub(super) fn idle_limit() -> Duration {
    let given = std::env::var("PROVERB_DAEMON_IDLE").ok();
    let seconds = given.and_then(|s| s.parse().ok()).unwrap_or(3 * 60 * 60);
    Duration::from_secs(seconds)
}

/// How long no other source may be saved before the daemon checks ahead. A
/// command that follows a save at once does not find the daemon busy.
const QUIET: Duration = Duration::from_millis(20);

/// How much memory a daemon may hold after a command, in bytes: the MB that
/// `PROVERB_DAEMON_MEMORY` says, or half of what there is.
fn memory_limit() -> usize {
    let given = std::env::var("PROVERB_DAEMON_MEMORY").ok();
    let given = given.and_then(|mb| mb.parse::<usize>().ok());
    given.map_or_else(
        || machine_memory().map_or(usize::MAX, |all| all / 2),
        |mb| mb.saturating_mul(1 << 20),
    )
}

/// Start a daemon that is no child of the command: the command may go on as
/// the user's program, which would have it to wait for.
pub fn detach(socket: &str) -> ExitCode {
    // Ctrl-C and a closing terminal are for the command.
    let _ = rustix::process::setsid();
    let started = std::env::current_exe().and_then(|compiler| {
        let mut daemon = Command::new(compiler);
        daemon.args([super::STAY, socket]).spawn()
    });
    match started {
        Ok(_) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: cannot start the daemon: {e}");
            ExitCode::FAILURE
        }
    }
}

pub fn serve(socket: &str) -> ExitCode {
    // As in `detach`, for a daemon that its command started itself.
    let _ = rustix::process::setsid();
    let run = || {
        let (daemon, listener) = Daemon::new(socket.into())?;
        let (door, (jobs, queue)) = (Arc::new(daemon), mpsc::channel());
        let daemon = door.clone();
        let watches = std::env::var_os("PROVERB_DAEMON_WATCH").is_none_or(|v| v != "0");
        let watch = (watches && !daemon.idle.is_zero()).then(|| {
            let jobs = jobs.clone();
            Watch::new(move || jobs.send(Job::Saved).is_ok()).ok()
        });
        thread::Builder::new().spawn(move || door.open(&listener, &jobs))?;
        daemon.run(&queue, watch.flatten())
    };
    run().map_or_else(
        |e: io::Error| {
            eprintln!("error: the daemon cannot go on: {e}");
            ExitCode::FAILURE
        },
        |()| ExitCode::SUCCESS,
    )
}

struct Daemon {
    place: super::Place,
    identity: Identity,
    idle: Duration,
    memory: usize,
    /// Its own streams, between commands.
    own: [OwnedFd; 3],
    nowhere: [OwnedFd; 3],
    since: Instant,
    served: AtomicUsize,
    /// How often it checked ahead.
    ahead: AtomicUsize,
    current: Mutex<Option<Current>>,
}

/// The command that it works for.
struct Current {
    name: String,
    since: Instant,
    /// Nobody waits for it if there is none.
    command: Option<UnixStream>,
}

enum Job {
    /// Somebody saved a source.
    Saved,
    Work(UnixStream, Request, [OwnedFd; 3]),
    Stop(UnixStream),
}

impl Daemon {
    fn new(socket: PathBuf) -> io::Result<(Self, UnixListener)> {
        let listener = above(io::stdin())?.into();
        let null = File::options().read(true).write(true).open("/dev/null")?;
        rustix::stdio::dup2_stdin(&null)?;
        let environment: Environment = std::env::vars_os().collect();
        let daemon = Self {
            place: super::Place { socket },
            identity: Identity::of(&environment)?,
            idle: idle_limit(),
            memory: memory_limit(),
            nowhere: [above(&null)?, above(&null)?, above(&null)?],
            own: [null.into(), above(io::stdout())?, above(io::stderr())?],
            since: Instant::now(),
            served: AtomicUsize::new(0),
            ahead: AtomicUsize::new(0),
            current: Mutex::new(None),
        };
        Ok((daemon, listener))
    }

    /// Take commands in, also while it works for one.
    fn open(&self, listener: &UnixListener, queue: &Sender<Job>) {
        loop {
            let received = listener.accept().and_then(|(command, _)| {
                wire::wait_at_most(&command, Some(Duration::from_secs(10)))?;
                Ok((Request::receive(&command)?, command))
            });
            let ((request, streams), command) = match received {
                Ok(received) => received,
                Err(e) => {
                    // To start a daemon, a command connects and says nothing.
                    if !wire::gone(&e) {
                        eprintln!("warning: a command did not get through: {e}");
                        thread::sleep(Duration::from_millis(10));
                    }
                    continue;
                }
            };
            let job = match request.arguments.as_slice() {
                [daemon, verb] if daemon == "daemon" && verb == "stop" => {
                    self.stop_working(&command);
                    Job::Stop(command)
                }
                [daemon, _] if daemon == "daemon" => {
                    let [_, output, _] = streams;
                    let _ = writeln!(File::from(output), "{self}");
                    let _ = Reply::Ended(ExitCode::SUCCESS.into()).send(&command);
                    continue;
                }
                _ => Job::Work(command, request, streams),
            };
            if queue.send(job).is_err() {
                return;
            }
        }
    }

    /// End at once if a command runs.
    fn stop_working(&self, stopper: &UnixStream) {
        let current = self.current();
        let Some(current) = &*current else {
            return;
        };
        ABANDONED.store(true, Ordering::Relaxed);
        if current.command.is_some() {
            eprintln!("error: `proverb daemon stop` ended this command");
        }
        let _ = self.leave();
        for child in kill_children() {
            let _ = waitpid(Some(child), WaitOptions::empty());
        }
        if let Some(command) = &current.command {
            let _ = Reply::Ended(ExitCode::FAILURE.into()).send(command);
        }
        let _ = Reply::Ended(ExitCode::SUCCESS.into()).send(stopper);
        std::process::exit(0);
    }

    fn current(&self) -> MutexGuard<'_, Option<Current>> {
        self.current.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn run(&self, queue: &Receiver<Job>, watch: Option<Watch>) -> io::Result<()> {
        let session = Session::forever();
        let last = self.work_off(queue, watch, session);
        let left = self.leave();
        session.save();
        crate::kv::shutdown();
        // Whoever gets the last answer may go on to delete the folders.
        if let Some((command, reply)) = last? {
            let _ = reply.send(&command);
        }
        left
    }

    /// Do commands until it is time to leave, and tell what is left to say
    /// then.
    fn work_off(
        &self,
        queue: &Receiver<Job>,
        mut watch: Option<Watch>,
        session: &mut Session,
    ) -> io::Result<Option<(UnixStream, Reply)>> {
        // The command that started it is on its way.
        let mut leaves = Instant::now() + self.idle.max(Duration::from_secs(10));
        let mut builds: Option<Request> = None;
        let mut saved = false;
        // What to get ready next after the last command.
        let mut unready: Option<usize> = None;
        loop {
            let left = leaves.saturating_duration_since(Instant::now());
            let wait = match unready {
                Some(1..) if !saved => Duration::ZERO,
                _ if saved || unready.is_some() => QUIET,
                _ => left,
            };
            let job = match (queue.recv_timeout(wait), unready) {
                (Ok(job), _) => job,
                (Err(_), Some(part)) if !saved => {
                    unready = session.prepare(part).then_some(part + 1);
                    continue;
                }
                (Err(_), None) if !saved => return Ok(None),
                (Err(_), _) => {
                    saved = false;
                    if let Some(request) = &builds
                        && !self.check_ahead(request, session)?
                    {
                        return Ok(None);
                    }
                    if let Some(watch) = &mut watch {
                        watch.follow(session.folders());
                    }
                    continue;
                }
            };
            let last = match job {
                Job::Saved => {
                    saved = true;
                    continue;
                }
                Job::Stop(command) => (command, Reply::Ended(ExitCode::SUCCESS.into())),
                Job::Work(command, request, _) if request.identity != self.identity => {
                    (command, Reply::Replaced)
                }
                Job::Work(command, request, streams) => {
                    // Its user may have given up waiting.
                    if Reply::Begun.send(&command).is_err() {
                        continue;
                    }
                    self.served.fetch_add(1, Ordering::Relaxed);
                    saved = false;
                    let outcome = self.work(&command, &request, &streams, session)?;
                    leaves = Instant::now() + self.idle;
                    match outcome {
                        Some(outcome) if self.idle.is_zero() => (command, Reply::Ended(outcome)),
                        Some(outcome) => {
                            let _ = Reply::Ended(outcome).send(&command);
                            crate::kv::save();
                            // The next command starts one that holds only
                            // what the program has now.
                            if self.holds_too_much() {
                                return Ok(None);
                            }
                            if let Some(watch) = &mut watch
                                && repeats(&request.arguments)
                            {
                                watch.follow(session.folders());
                                builds = Some(request);
                            }
                            unready = Some(0);
                            continue;
                        }
                        // As a process ends that panics. Its message went
                        // to the command's terminal.
                        None => (command, Reply::Ended(ExitCode::from(101).into())),
                    }
                }
            };
            return Ok(Some(last));
        }
    }

    fn holds_too_much(&self) -> bool {
        memory().is_some_and(|held| held > self.memory)
    }

    /// Do what this command did up to the point where others would see it,
    /// so that it finds everything ready when it comes again. What is wrong
    /// with the program is for that command to say. The daemon has to leave
    /// if this is `false`.
    fn check_ahead(&self, request: &Request, session: &mut Session) -> io::Result<bool> {
        self.ahead.fetch_add(1, Ordering::Relaxed);
        session.ahead = true;
        let done = self.perform(None, request, &self.nowhere, session)?;
        session.ahead = false;
        crate::kv::save();
        Ok(done.is_some() && !self.holds_too_much())
    }

    /// No command finds the daemon after this. One that did but got no
    /// answer sees its connection end and starts another daemon.
    fn leave(&self) -> io::Result<()> {
        self.place.clear()
    }

    /// `None` if what the daemon has in memory is suspect: the compiler
    /// panicked, or could not say all it had to.
    fn work(
        &self,
        command: &UnixStream,
        request: &Request,
        streams: &[OwnedFd; 3],
        session: &mut Session,
    ) -> io::Result<Option<Outcome>> {
        self.perform(Some(command), request, streams, session)
    }

    fn perform(
        &self,
        command: Option<&UnixStream>,
        request: &Request,
        streams: &[OwnedFd; 3],
        session: &mut Session,
    ) -> io::Result<Option<Outcome>> {
        ABANDONED.store(false, Ordering::Relaxed);
        install(streams)?;
        // SAFETY: the threads that take commands in, notice saves and write
        // to the store do not look at the environment, and no other runs.
        unsafe { set_environment(&request.environment) };
        *self.current() = Some(Current {
            name: request.arguments.first().cloned().unwrap_or_default(),
            since: Instant::now(),
            command: command.map(UnixStream::try_clone).transpose()?,
        });
        let (over, end) = io::pipe()?;
        let outcome = thread::scope(|scope| {
            if let Some(command) = command {
                scope.spawn(|| self.watch(command, over));
            }
            let outcome = catch_unwind(AssertUnwindSafe(|| {
                match std::env::set_current_dir(&request.directory) {
                    Ok(()) => crate::dispatch(&request.arguments, request.started_ns, session),
                    Err(e) => {
                        eprintln!("error: cannot enter {}: {e}", request.directory.display());
                        ExitCode::FAILURE.into()
                    }
                }
            }));
            drop(end);
            outcome
        });
        let said = io::stdout().flush();
        *self.current() = None;
        install(&self.own)?;
        std::env::set_current_dir("/")?;
        Ok(outcome.ok().filter(|_| said.is_ok()))
    }

    /// Stop what a command started when it goes away, by Ctrl-C for example.
    /// What is compiled until then helps the next one, so that goes on.
    fn watch(&self, command: &UnixStream, over: io::PipeReader) {
        #[cfg(target_os = "linux")]
        const GONE: PollFlags = PollFlags::RDHUP;
        #[cfg(not(target_os = "linux"))]
        const GONE: PollFlags = PollFlags::HUP;
        let mut ends = [
            PollFd::new(command, GONE),
            PollFd::new(&over, PollFlags::IN),
        ];
        let _ = rustix::io::retry_on_intr(|| poll(&mut ends, None));
        if !ends[1].revents().is_empty() {
            return;
        }
        ABANDONED.store(true, Ordering::Relaxed);
        // Its terminal is somebody else's now.
        let _ = install(&self.own);
        let pause = Duration::from_millis(50).try_into().unwrap();
        let mut end = [PollFd::new(&over, PollFlags::IN)];
        // It may be starting one just now.
        while let Ok(0) | Err(Errno::INTR) = poll(&mut end, Some(&pause)) {
            kill_children();
        }
    }
}

impl fmt::Display for Daemon {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (id, served) = (std::process::id(), self.served.load(Ordering::Relaxed));
        let minutes = self.since.elapsed().as_secs() / 60;
        write!(
            f,
            "daemon {id} has run for {minutes} min and {served} commands"
        )?;
        if let Some(bytes) = memory() {
            write!(f, ", and holds {} MB", bytes >> 20)?;
        }
        let ahead = self.ahead.load(Ordering::Relaxed);
        if ahead > 0 {
            write!(f, "; it checked ahead {ahead} times")?;
        }
        if let Some(Current {
            name,
            since,
            command,
        }) = &*self.current()
        {
            let what = if command.is_some() {
                "with"
            } else {
                "ahead of"
            };
            let seconds = since.elapsed().as_secs();
            write!(f, "; busy {what} `proverb {name}` for {seconds} s")?;
        }
        Ok(())
    }
}

/// Whether this command can be prepared before it comes again.
fn repeats(arguments: &[String]) -> bool {
    let builds = matches!(
        arguments.first().map(String::as_str),
        Some("check" | "c" | "build" | "b" | "run" | "r" | "test")
    );
    builds && !arguments.iter().any(|a| a == "--session")
}

/// A copy that a program we start does not inherit, and out of the way of
/// the standard streams.
fn above(stream: impl AsFd) -> io::Result<OwnedFd> {
    Ok(rustix::io::fcntl_dupfd_cloexec(stream, 3)?)
}

fn install([input, output, errors]: &[OwnedFd; 3]) -> io::Result<()> {
    rustix::stdio::dup2_stdin(input)?;
    rustix::stdio::dup2_stdout(output)?;
    Ok(rustix::stdio::dup2_stderr(errors)?)
}

/// # Safety
///
/// No other thread may read or write the environment.
unsafe fn set_environment(wanted: &Environment) {
    for (name, value) in std::env::vars_os() {
        if wanted.get(&name) != Some(&value) {
            // SAFETY: as the caller says.
            unsafe { std::env::remove_var(name) };
        }
    }
    for (name, value) in wanted {
        if std::env::var_os(name).is_none() {
            // SAFETY: as the caller says.
            unsafe { std::env::set_var(name, value) };
        }
    }
}

fn kill_children() -> Vec<Pid> {
    let children = children();
    for &child in &children {
        let _ = kill_process(child, Signal::KILL);
    }
    children
}

/// The processes that this one started and that still run. Elsewhere they
/// end by themselves: a test has a time limit.
#[cfg(target_os = "linux")]
fn children() -> Vec<Pid> {
    let tasks = std::fs::read_dir("/proc/self/task").into_iter().flatten();
    let lists =
        tasks.filter_map(|task| std::fs::read_to_string(task.ok()?.path().join("children")).ok());
    let ids = lists.flat_map(|list| {
        let ids = list.split_whitespace().filter_map(|id| id.parse().ok());
        ids.filter_map(Pid::from_raw).collect::<Vec<_>>()
    });
    ids.collect()
}

#[cfg(target_os = "macos")]
fn children() -> Vec<Pid> {
    let mut ids = vec![0; 1024];
    let size = std::mem::size_of_val(&ids[..]) as i32;
    let this = std::process::id().cast_signed();
    // SAFETY: The system writes at most that many bytes there, and returns how
    // many numbers it wrote.
    let count = unsafe { libc::proc_listchildpids(this, ids.as_mut_ptr().cast(), size) };
    ids.truncate(count.try_into().unwrap_or(0));
    ids.into_iter().filter_map(Pid::from_raw).collect()
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn children() -> Vec<Pid> {
    vec![]
}

#[cfg(target_os = "linux")]
fn memory() -> Option<usize> {
    let pages = std::fs::read_to_string("/proc/self/statm").ok()?;
    let resident: usize = pages.split_whitespace().nth(1)?.parse().ok()?;
    Some(resident * rustix::param::page_size())
}

/// What the machine has, or the container if it may use less.
#[cfg(target_os = "linux")]
fn machine_memory() -> Option<usize> {
    let machine = std::fs::read_to_string("/proc/meminfo").ok()?;
    let total = machine.strip_prefix("MemTotal:")?;
    let total: usize = total.split_whitespace().next()?.parse().ok()?;
    let container = std::fs::read_to_string("/sys/fs/cgroup/memory.max").ok();
    let container = container.and_then(|limit| limit.trim().parse().ok());
    Some((total << 10).min(container.unwrap_or(usize::MAX)))
}

#[cfg(target_os = "macos")]
fn memory() -> Option<usize> {
    let mut task = std::mem::MaybeUninit::<libc::proc_taskinfo>::uninit();
    let size = size_of::<libc::proc_taskinfo>() as i32;
    let this = std::process::id().cast_signed();
    // SAFETY: The system writes a value of this type, whole if it says so.
    let task = unsafe {
        let to = task.as_mut_ptr().cast();
        let got = libc::proc_pidinfo(this, libc::PROC_PIDTASKINFO, 0, to, size);
        (got == size).then(|| task.assume_init())?
    };
    task.pti_resident_size.try_into().ok()
}

#[cfg(target_os = "macos")]
fn machine_memory() -> Option<usize> {
    let mut bytes = 0u64;
    let mut size = size_of::<u64>();
    // SAFETY: This number has 64 bits, and the name ends with a zero.
    let done = unsafe {
        let to = (&raw mut bytes).cast();
        libc::sysctlbyname(
            c"hw.memsize".as_ptr(),
            to,
            &mut size,
            std::ptr::null_mut(),
            0,
        )
    };
    (done == 0).then_some(bytes.try_into().ok())?
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn memory() -> Option<usize> {
    None
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn machine_memory() -> Option<usize> {
    None
}
