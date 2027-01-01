//! All compiling happens in a daemon, one for each workspace, because what
//! makes the next build fast lives in memory. A command hands its arguments,
//! folder, environment and standard streams to the daemon of its workspace,
//! which it starts if there is none, and ends as the daemon says.
mod server;
mod watch;
mod wire;

pub use server::{abandoned, detach, serve};

use crate::exit::{ExitCode, Outcome};
use std::{
    fs::{DirBuilder, File},
    io::{self, ErrorKind},
    os::{
        fd::{AsFd, OwnedFd},
        unix::{
            fs::{DirBuilderExt, MetadataExt},
            net::{UnixListener, UnixStream},
        },
    },
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::Duration,
};
use wire::{Environment, Identity, Reply, Request};

/// The arguments of a process that starts a daemon and of the daemon itself.
/// The path of its socket follows, and the socket is its standard input.
pub const DETACH: &str = "--start-daemon";
pub const STAY: &str = "--daemon";

/// Run a command in its workspace's daemon.
pub fn request(arguments: Vec<String>, started_ns: Option<u64>) -> Outcome {
    let run = || {
        let directory = std::env::current_dir()?;
        let place = Place::of(&workspace(&directory, &arguments))?;
        let environment: Environment = std::env::vars_os().collect();
        let request = Request {
            identity: Identity::of(&environment)?,
            started_ns,
            directory,
            arguments,
            environment,
        };
        let mut children = vec![];
        let outcome = place.ask(&request, &mut children)?;
        // This process may go on as the user's program, which knows nothing
        // of them.
        for mut daemon in children {
            let _ = daemon.wait();
        }
        Ok(outcome)
    };
    run().unwrap_or_else(|e: io::Error| {
        eprintln!("error: cannot reach the compiler's daemon: {e}");
        ExitCode::FAILURE.into()
    })
}

/// Start the daemon of this command's workspace, if it is about a package,
/// so that it is ready for the next one.
pub fn prepare(arguments: &[String]) {
    if server::idle_limit().is_zero() {
        return;
    }
    let start = || {
        let directory = std::env::current_dir()?;
        let workspace = workspace(&directory, arguments);
        if workspace.join("Proverb.toml").is_file() {
            // It stays, so it is no child.
            Place::of(&workspace)?.connect(&mut vec![])?;
        }
        io::Result::Ok(())
    };
    // Only the next command would notice, and it says what is wrong.
    let _ = start();
}

/// `proverb daemon status` and `proverb daemon stop`.
pub fn command(arguments: &[String]) -> ExitCode {
    let [verb] = arguments else {
        return usage();
    };
    if !matches!(verb.as_str(), "status" | "stop") {
        return usage();
    }
    let run = || {
        let directory = std::env::current_dir()?;
        let workspace = workspace(&directory, &[]);
        let place = Place::of(&workspace)?;
        let Some(daemon) = place.find()? else {
            println!("no daemon runs for {}", workspace.display());
            return Ok(ExitCode::SUCCESS);
        };
        let environment: Environment = std::env::vars_os().collect();
        let request = Request {
            identity: Identity::of(&environment)?,
            started_ns: None,
            directory,
            arguments: vec!["daemon".into(), verb.clone()],
            environment,
        };
        Ok(match place.exchange(&daemon, &request)? {
            Exchange::Ended(Outcome::Exit(code)) => code,
            // It was on its way out.
            _ => ExitCode::SUCCESS,
        })
    };
    run().unwrap_or_else(|e: io::Error| {
        eprintln!("error: cannot reach the compiler's daemon: {e}");
        ExitCode::FAILURE
    })
}

fn usage() -> ExitCode {
    eprintln!("usage: proverb daemon status|stop");
    ExitCode::from(2)
}

/// The folder or file whose daemon serves a command: the outermost package
/// around what the command names. All members of a workspace share it.
fn workspace(directory: &Path, arguments: &[String]) -> PathBuf {
    let mut words = arguments.iter().skip(1);
    let manifest = words
        .clone()
        .skip_while(|word| *word != "--manifest-path")
        .nth(1);
    let named = manifest
        .or_else(|| words.find(|word| !word.starts_with('-') && directory.join(word).exists()));
    let start = named.map_or(directory.to_owned(), |name| directory.join(name));
    let start = start.canonicalize().unwrap_or(start);
    let packages = start.ancestors();
    packages
        .filter(|folder| folder.join("Proverb.toml").is_file())
        .last()
        .map_or(start.clone(), Path::to_owned)
}

/// Where the daemon of a workspace listens.
struct Place {
    socket: PathBuf,
}

enum Exchange {
    Ended(Outcome),
    /// The daemon left before it began.
    Missed,
    Crashed,
}

impl Place {
    fn of(workspace: &Path) -> io::Result<Self> {
        let folder = runtime_folder()?;
        let name = blake3::hash(workspace.as_os_str().as_encoded_bytes());
        // The path of a socket has to be short.
        let name = &name.to_hex()[..16];
        Ok(Self {
            socket: folder.join(name).with_extension("sock"),
        })
    }

    fn log(&self) -> PathBuf {
        self.socket.with_extension("log")
    }

    /// Whoever starts or ends a daemon holds this.
    fn lock(&self) -> io::Result<File> {
        loop {
            let file = File::options()
                .create(true)
                .truncate(false)
                .write(true)
                .open(self.lock_file())?;
            file.lock()?;
            // The daemon that held it may have taken it away.
            if file.metadata()?.nlink() > 0 {
                return Ok(file);
            }
        }
    }

    fn lock_file(&self) -> PathBuf {
        self.socket.with_extension("lock")
    }

    /// Leave no file behind, unless the daemon had something to say.
    fn clear(&self) -> io::Result<()> {
        let _lock = self.lock()?;
        std::fs::remove_file(&self.socket)?;
        let log = self.log();
        if std::fs::metadata(&log).is_ok_and(|log| log.len() == 0) {
            std::fs::remove_file(log)?;
        }
        std::fs::remove_file(self.lock_file())
    }

    fn find(&self) -> io::Result<Option<UnixStream>> {
        match UnixStream::connect(&self.socket) {
            Ok(daemon) => Ok(Some(daemon)),
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::ConnectionRefused) => {
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// The new daemon inherits a socket that already listens, so there is
    /// nothing to wait for. One that ends with its command becomes a child of
    /// this process, which has to wait for it in the end: not every container
    /// has an init that does so for orphans.
    fn connect(&self, children: &mut Vec<Child>) -> io::Result<UnixStream> {
        if let Some(daemon) = self.find()? {
            return Ok(daemon);
        }
        let _lock = self.lock()?;
        if let Some(daemon) = self.find()? {
            return Ok(daemon);
        }
        match std::fs::remove_file(&self.socket) {
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
            _ => {}
        }
        let listener = UnixListener::bind(&self.socket)?;
        let log = File::create(self.log())?;
        let stays = !server::idle_limit().is_zero();
        let mut command = Command::new(std::env::current_exe()?);
        command
            .arg(if stays { DETACH } else { STAY })
            .arg(&self.socket)
            .current_dir("/")
            .stdin(Stdio::from(OwnedFd::from(listener)))
            .stdout(log.try_clone()?)
            .stderr(log);
        if stays {
            let started = command.status()?;
            if !started.success() {
                let log = self.log();
                return Err(io::Error::other(format!(
                    "{started}; see {}",
                    log.display()
                )));
            }
        } else {
            children.push(command.spawn()?);
        }
        UnixStream::connect(&self.socket)
    }

    fn ask(&self, request: &Request, children: &mut Vec<Child>) -> io::Result<Outcome> {
        let mut crashed = false;
        // One daemon can miss a command as it leaves, and so can the next.
        for _ in 0..20 {
            match self.exchange(&self.connect(children)?, request)? {
                Exchange::Ended(outcome) => return Ok(outcome),
                Exchange::Missed => {}
                Exchange::Crashed if crashed => {
                    let log = self.log();
                    return Err(io::Error::other(format!(
                        "it crashed twice; its last words are in {}",
                        log.display()
                    )));
                }
                Exchange::Crashed => {
                    crashed = true;
                    eprintln!("warning: the compiler's daemon crashed; starting it again");
                }
            }
        }
        let log = self.log();
        Err(io::Error::other(format!(
            "it does not stay up; its last words are in {}",
            log.display()
        )))
    }

    fn exchange(&self, daemon: &UnixStream, request: &Request) -> io::Result<Exchange> {
        let streams = (io::stdin(), io::stdout(), io::stderr());
        let streams = [streams.0.as_fd(), streams.1.as_fd(), streams.2.as_fd()];
        match request.send(daemon, &streams) {
            Err(e) if wire::gone(&e) => return Ok(Exchange::Missed),
            sent => sent?,
        }
        wire::wait_at_most(daemon, Some(Duration::from_secs(1)))?;
        let first = match Reply::receive(daemon) {
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {
                eprintln!("Waiting for another command in this workspace");
                wire::wait_at_most(daemon, None)?;
                Reply::receive(daemon)?
            }
            first => first?,
        };
        match first {
            Some(Reply::Begun) => {}
            Some(Reply::Ended(outcome)) => return Ok(Exchange::Ended(outcome)),
            Some(Reply::Replaced) | None => return Ok(Exchange::Missed),
        }
        wire::wait_at_most(daemon, None)?;
        Ok(match Reply::receive(daemon)? {
            Some(Reply::Ended(outcome)) => Exchange::Ended(outcome),
            _ => Exchange::Crashed,
        })
    }
}

/// A folder that only this user can enter. It does not follow `TMPDIR`, which
/// some shells set anew: they would have a second daemon at the same files.
fn runtime_folder() -> io::Result<PathBuf> {
    let user = rustix::process::geteuid().as_raw();
    let folder = Path::new("/tmp").join(format!("proverb-{user}"));
    match DirBuilder::new().mode(0o700).create(&folder) {
        Err(e) if e.kind() != ErrorKind::AlreadyExists => return Err(e),
        _ => {}
    }
    let found = folder.symlink_metadata()?;
    if !found.is_dir() || found.uid() != user || found.mode() & 0o077 != 0 {
        return Err(io::Error::other(format!(
            "{} must be a folder that only this user can enter",
            folder.display()
        )));
    }
    Ok(folder)
}
