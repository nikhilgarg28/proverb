//! The template runs alone on one thread. It never calls guest code.
//! Only fork here, after exec and outside Tokio and LLVM callbacks.
use super::wire::{self, Call, Event, Header, Init};
use crate::{
    Bytes, Function, Program, Timings,
    orc::{Resolver, Session},
    timing::Trace,
};
use anyhow::{Context, Result, bail, ensure};
use rustix::process::{self, Resource, Rlimit, Signal};
use std::{
    cell::OnceCell,
    io::{self, Read},
    os::{
        fd::{AsFd, AsRawFd},
        unix::net::UnixStream,
    },
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
};

struct Remote {
    socket: Mutex<UnixStream>,
    log: Option<Timings>,
    notify: AtomicBool,
}
impl Resolver for Remote {
    fn observe_links(&self) -> bool {
        self.notify.load(Ordering::Relaxed)
    }
    fn linked(&self) {
        // Single-threaded guest, only one outstanding Need. No reply is
        // required: the application can resume while the template links.
        let mut io = self.socket.lock().unwrap_or_else(|e| e.into_inner());
        let _ = wire::send(&mut *io, &Event::Ready);
    }
    fn timings(&self) -> Option<&Timings> {
        self.log.as_ref()
    }
    fn fetch(&self, f: &Function, trace: Trace) -> Result<Bytes> {
        let mut socket = self.socket.lock().unwrap();
        wire::send(&mut *socket, &Event::Need(f.name().into()))?;
        let header: Header = wire::recv(&mut *socket)?;
        if let (Some(t), Some(row)) = (trace, header.stage) {
            t.import(row);
        }
        if let Some(error) = header.error {
            bail!("{error}")
        }
        ensure!(header.size <= wire::MAX, "oversized object");
        let mut bytes = vec![0; header.size];
        socket.read_exact(&mut bytes)?;
        Ok(bytes.into())
    }
}
impl Remote {
    fn done(&self, result: Result<u64>, loaded: Vec<String>) -> Result<()> {
        let events = self.log.as_ref().map(Timings::take).unwrap_or_default();
        wire::send(
            &mut *self.socket.lock().unwrap(),
            &Event::Done {
                value: result.map_err(|e| format!("{e:#}")),
                loaded,
                events,
            },
        )?;
        Ok(())
    }
}

// A failed lazy call must never return a fabricated value to guest code.
// Keep the session accessible until _exit, including from the error stub.
thread_local! {
    static GUEST:OnceCell<(Session,Arc<Remote>)>=const{OnceCell::new()};
}
extern "C" fn fatal(_: u64) -> u64 {
    GUEST.with(|slot| {
        if let Some((session, remote)) = slot.get() {
            let error = session
                .check_error()
                .err()
                .unwrap_or_else(|| anyhow::anyhow!("lazy resolution failed"));
            let _ = remote.done(Err(error), session.take_names());
        }
    });
    unsafe { libc::_exit(1) }
}

fn guest(
    parent: process::Pid,
    socket: UnixStream,
    session: Session,
    remote: Arc<Remote>,
    program: &Program,
) -> Result<()> {
    process::set_parent_process_death_signal(Some(Signal::KILL))?;
    ensure!(process::getppid() == Some(parent), "template stopped");
    let pid = process::pidfd_open(process::getpid(), process::PidfdFlags::empty())?;
    wire::pass(&socket, &pid, wire::PID)?;
    drop(pid);
    // Discard the inherited template control stream before admitting a call.
    *remote.socket.lock().unwrap() = socket;
    let call: Call = wire::recv(&mut *remote.socket.lock().unwrap())?;
    remote.notify.store(call.promote, Ordering::Relaxed);
    let entry = program.get(&call.entry)?;
    GUEST.with(|slot| {
        let (session, remote) = slot.get_or_init(|| (session, remote));
        match session.run(&entry, vec![call.arg]) {
            Ok(execution) => remote.done(Ok(execution.results[0]), execution.materialized),
            Err(err) => remote.done(Err(err), session.take_names()),
        }
    })
}

fn limit(resource: Resource, requested: u64) -> Result<()> {
    let n = process::getrlimit(resource)
        .current
        .unwrap_or(u64::MAX)
        .min(requested);
    process::setrlimit(
        resource,
        Rlimit {
            current: Some(n),
            maximum: Some(n),
        },
    )?;
    Ok(())
}

/// Internal entry point for the matching Jitter executable.
///
/// # Safety
/// Must run immediately after exec, single-threaded, with the trusted host
/// connected to stdin. Never invoke from an async runtime.
pub unsafe fn worker_main() -> Result<()> {
    let mut socket = UnixStream::from(io::stdin().as_fd().try_clone_to_owned()?);
    let null = std::fs::File::open("/dev/null")?;
    if unsafe { libc::dup2(null.as_raw_fd(), libc::STDIN_FILENO) } < 0 {
        return Err(io::Error::last_os_error().into());
    }
    drop(null);
    let init: Init = wire::recv(&mut socket)?;
    limit(Resource::Core, 0)?;
    limit(Resource::As, init.memory_bytes)?;
    // Only symbol names travel to the template. Source and cache identities
    // stay in the host, which resolves every request against its pinned map.
    let program = Program::new(
        init.names
            .into_iter()
            .map(|n| (n, Bytes::default()))
            .collect(),
        [0; 32],
    )?;
    let remote = Arc::new(Remote {
        socket: Mutex::new(socket),
        log: init.timed.then(Timings::default),
        notify: AtomicBool::new(false),
    });
    let session = Session::new(&program, remote.clone(), fatal)?;
    for symbol in init.roots {
        if let Err(e) = session.prelink(&program.get(&symbol)?) {
            return remote.done(Err(e), session.take_names());
        }
    }
    // No zombies. The host monitors each child directly through its pidfd.
    if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_IGN) } == libc::SIG_ERR {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(
        std::fs::read_dir("/proc/self/task")?.count() == 1,
        "template must be single threaded"
    );
    remote.done(Ok(0), session.take_names())?;
    let parent = process::getpid();
    loop {
        let result = wire::receive(&*remote.socket.lock().unwrap());
        let (tag, fd) = match result {
            Ok(fd) => fd,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e).context("receive test socket"),
        };
        if tag == wire::PROMOTE {
            // Service a private promotion stream to completion before another
            // fork. Never read object payloads from the descriptor channel.
            let mut stream = UnixStream::from(fd);
            let name: String = wire::recv(&mut stream)?;
            let f = program.get(&name)?;
            std::mem::swap(&mut *remote.socket.lock().unwrap(), &mut stream);
            let result = session.prelink(&f);
            let reply = remote.done(result.map(|_| 0), session.take_names());
            std::mem::swap(&mut *remote.socket.lock().unwrap(), &mut stream);
            reply?;
            continue;
        }
        ensure!(tag == wire::FORK, "unknown image command");
        // No runtime, locks or background LLVM work in this process. All
        // child branches terminate with _exit, never unwinding into the loop.
        match unsafe { libc::fork() } {
            -1 => continue, // Dropping the test socket returns EOF to this caller.
            0 => {
                let result = guest(parent, fd.into(), session, remote, &program);
                unsafe { libc::_exit(i32::from(result.is_err())) }
            }
            _ => drop(fd),
        }
    }
}
