//! The template runs alone on one thread. It never calls guest code.
//! Only fork here, after exec and outside Tokio and LLVM callbacks.
use super::wire::{self, Call, Event, Header, Init, Outcome};
use crate::{
    Bytes, Timings,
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
    gates: std::sync::OnceLock<crate::orc::Gates>,
    log: Option<Timings>,
    notify: AtomicBool,
    promotion: Mutex<Option<(String, Bytes)>>,
}
impl Resolver for Remote {
    fn data(&self, name: &str) -> Result<Option<crate::orc::Allocation>> {
        let mut socket = self.socket.lock().unwrap();
        wire::send(&mut *socket, &Event::Data(name.into()))?;
        let (size, align, functions): (usize, usize, Vec<(u32, String)>) =
            wire::recv(&mut *socket)?;
        let mut allocation = crate::orc::Allocation::new(size, align)?;
        socket.read_exact(allocation.contents())?;
        if align > crate::revision::MAX_SECTION_ALIGN {
            allocation.relocate(
                &functions,
                self.gates.get().context("image gates unavailable")?,
            )?;
        } else {
            allocation.functions = functions;
        }
        Ok(Some(allocation))
    }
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
    fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        // The host checks roots, entries, data relocations and object imports against
        // the pinned revision before sending them. Need is checked again.
        Ok(vec![true; names.len()])
    }
    fn fetch(&self, name: &str, trace: Trace) -> Result<Bytes> {
        if let Some((expected, bytes)) = self.promotion.lock().unwrap().take() {
            ensure!(name == expected, "unexpected promotion dependency");
            return Ok(bytes);
        }
        let mut socket = self.socket.lock().unwrap();
        wire::send(&mut *socket, &Event::Need(name.into()))?;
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
    fn done(&self, result: Result<Outcome>, loaded: Vec<String>) -> Result<()> {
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

// An explicit language-level abort carries the embedding compiler's
// diagnostic payload. Report only from the disposable child, and never
// turn a pending resolution error into an ordinary guest failure.
extern "C" fn abort_guest(payload: u64) -> ! {
    GUEST.with(|slot| {
        if let Some((session, remote)) = slot.get() {
            let result = session.check_error().map(|_| Outcome::Abort(payload));
            let _ = remote.done(result, session.take_names());
        }
    });
    std::process::abort()
}

fn identify(parent: process::Pid, socket: &UnixStream) -> Result<()> {
    process::set_parent_process_death_signal(Some(Signal::KILL))?;
    ensure!(process::getppid() == Some(parent), "template stopped");
    let pid = process::pidfd_open(process::getpid(), process::PidfdFlags::empty())?;
    wire::pass(socket, &pid, wire::PID)?;
    drop(pid);
    Ok(())
}

fn guest(
    parent: process::Pid,
    socket: UnixStream,
    session: Session,
    remote: Arc<Remote>,
) -> Result<()> {
    identify(parent, &socket)?;
    // Discard the inherited template control stream before admitting a call.
    *remote.socket.lock().unwrap() = socket;
    let call: Call = wire::recv(&mut *remote.socket.lock().unwrap())?;
    remote.notify.store(call.promote, Ordering::Relaxed);
    GUEST.with(|slot| {
        let (session, remote) = slot.get_or_init(|| (session, remote));
        match session.run(&call.entry, vec![call.arg]) {
            Ok(execution) => remote.done(
                Ok(Outcome::Return(execution.results[0])),
                execution.materialized,
            ),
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

/// Address space mapped before the worker does any work. The host's allocator
/// can reserve a large arena before `main` and commit little of it, so the
/// limit bounds what the image maps on top.
fn mapped() -> Result<u64> {
    let statm = std::fs::read_to_string("/proc/self/statm")?;
    let pages = statm.split(' ').next().context("reading mapped size")?;
    Ok(pages.parse::<u64>()? * rustix::param::page_size() as u64)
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
    limit(Resource::As, init.memory_bytes.saturating_add(mapped()?))?;
    let remote = Arc::new(Remote {
        socket: Mutex::new(socket),
        gates: Default::default(),
        log: init.timed.then(Timings::default),
        notify: AtomicBool::new(false),
        promotion: Mutex::new(None),
    });
    let start = std::time::Instant::now();
    let session = Session::with_runtime(remote.clone(), fatal, Some(abort_guest))?;
    let ready = wire::Ready {
        orc: start.elapsed(),
    };
    // No zombies. The host monitors each child directly through its pidfd.
    if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_IGN) } == libc::SIG_ERR {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(
        std::fs::read_dir("/proc/self/task")?.count() == 1,
        "template must be single threaded"
    );
    if !init.factory {
        return image(session, remote, init.roots);
    }

    // A blank factory never loads guest objects. Descendants mutate only
    // their own copy of ORC state. Exec, LLVM setup and limits are shared.
    ensure!(init.roots.is_empty(), "factory cannot prelink");
    wire::send(&mut *remote.socket.lock().unwrap(), &ready)?;
    let parent = process::getpid();
    loop {
        let Some((tag, fd)) = receive(&remote)? else {
            return Ok(());
        };
        ensure!(tag == wire::IMAGE, "unknown factory command");
        match unsafe { libc::fork() } {
            -1 => continue,
            0 => {
                let result = (|| -> Result<()> {
                    let mut socket = UnixStream::from(fd);
                    identify(parent, &socket)?;
                    wire::send(&mut socket, &process::getpid().as_raw_nonzero().get())?;
                    let roots = wire::recv(&mut socket)?;
                    *remote.socket.lock().unwrap() = socket;
                    image(session, remote, roots)
                })();
                unsafe { libc::_exit(i32::from(result.is_err())) }
            }
            _ => drop(fd),
        }
    }
}

fn receive(remote: &Remote) -> Result<Option<(u8, std::os::fd::OwnedFd)>> {
    loop {
        match wire::receive(&*remote.socket.lock().unwrap()) {
            Ok(pair) => return Ok(Some(pair)),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
            Err(e) => return Err(e).context("receive worker socket"),
        }
    }
}

fn image(mut session: Session, remote: Arc<Remote>, roots: Vec<String>) -> Result<()> {
    let (zeroed, names): (Vec<crate::Zeroed>, Vec<String>) =
        wire::recv(&mut *remote.socket.lock().unwrap())?;
    // Never reenter ORC from the data generator to look up a gate.
    match session.prepare_data(&zeroed, names) {
        Ok(gates) => ensure!(remote.gates.set(gates).is_ok(), "duplicate image setup"),
        Err(error) => return remote.done(Err(error), session.take_names()),
    }
    for symbol in roots {
        if let Err(e) = session.prelink(&symbol) {
            return remote.done(Err(e), session.take_names());
        }
    }
    remote.done(Ok(Outcome::Return(0)), session.take_names())?;
    let parent = process::getpid();
    loop {
        let Some((tag, fd)) = receive(&remote)? else {
            return Ok(());
        };
        if tag == wire::PROMOTE {
            // Service a private promotion stream to completion before another
            // fork. Never read object payloads from the descriptor channel.
            let mut stream = UnixStream::from(fd);
            let (name, size): (String, usize) = wire::recv(&mut stream)?;
            ensure!(size <= wire::MAX, "oversized promotion");
            let mut bytes = vec![0; size];
            stream.read_exact(&mut bytes)?;
            // The host admits this exact object before the private link.
            // Consume it once, only during this synchronous prelink.
            *remote.promotion.lock().unwrap() = Some((name.clone(), bytes.into()));
            std::mem::swap(&mut *remote.socket.lock().unwrap(), &mut stream);
            let result = session.prelink(&name);
            remote.promotion.lock().unwrap().take();
            let reply = remote.done(result.map(|_| Outcome::Return(0)), session.take_names());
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
                let result = guest(parent, fd.into(), session, remote);
                unsafe { libc::_exit(i32::from(result.is_err())) }
            }
            _ => drop(fd),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn promotion_is_single_use_and_bound_to_its_symbol() {
        let (socket, peer) = UnixStream::pair().unwrap();
        drop(peer);
        let remote = Remote {
            socket: Mutex::new(socket),
            gates: Default::default(),
            log: None,
            notify: AtomicBool::new(false),
            promotion: Mutex::new(None),
        };
        for requested in ["different", "entry"] {
            *remote.promotion.lock().unwrap() = Some(("entry".into(), Bytes::from(&b"object"[..])));
            let result = remote.fetch(requested, None);
            if requested == "entry" {
                assert_eq!(result.unwrap().as_ref(), b"object");
            } else {
                assert!(
                    result
                        .unwrap_err()
                        .to_string()
                        .contains("unexpected promotion")
                );
            }
            assert!(remote.promotion.lock().unwrap().is_none());
        }
    }
}
