//! What a command and the daemon say to each other over a Unix socket.
use crate::exit::{ExitCode, Outcome};
#[cfg(jit)]
use crate::jit::Program;
#[cfg(jit)]
use jitter::isolate::Whole;
use rustix::io::Errno;
use rustix::net::{
    RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, SendAncillaryBuffer,
    SendAncillaryMessage, SendFlags, recvmsg, sendmsg,
};
#[cfg(jit)]
use std::sync::Arc;
use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    io::{self, IoSlice, IoSliceMut, Read, Write},
    mem::MaybeUninit,
    os::{
        fd::{BorrowedFd, OwnedFd},
        unix::{
            ffi::{OsStrExt, OsStringExt},
            fs::MetadataExt,
            net::UnixStream,
        },
    },
    path::PathBuf,
    time::Duration,
};

#[cfg(jit)]
use std::os::fd::AsFd;

pub(super) type Environment = BTreeMap<OsString, OsString>;

/// The compiler that a process runs, and its settings. A file that a process
/// runs from keeps its inode for as long, and nobody can write to it.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Identity(Vec<u8>);

impl Identity {
    pub fn of(environment: &Environment) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        let file = std::fs::metadata("/proc/self/exe")?;
        #[cfg(not(target_os = "linux"))]
        let file = std::fs::metadata(std::env::current_exe()?)?;
        let mut id = format!("{}:{}", file.dev(), file.ino()).into_bytes();
        // They select what the compiler opens once and keeps.
        for (name, value) in environment {
            if name.as_bytes().starts_with(b"PROVERB_") {
                id.push(b'\n');
                id.extend([name.as_bytes(), b"=", value.as_bytes()].concat());
            }
        }
        Ok(Self(id))
    }
}

/// A command, with what it would have taken from its own process.
pub(super) struct Request {
    pub identity: Identity,
    pub started_ns: Option<u64>,
    pub directory: PathBuf,
    pub arguments: Vec<String>,
    pub environment: Environment,
}

const LONGEST: usize = 64 << 20;

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "malformed request")
}

impl Request {
    /// None of the strings holds a zero byte: the system passes them to a
    /// process as C strings.
    fn encode(&self) -> Vec<u8> {
        let started = self.started_ns.map_or(String::new(), |ns| ns.to_string());
        let count = self.arguments.len().to_string();
        let mut fields = vec![
            self.identity.0.as_slice(),
            started.as_bytes(),
            self.directory.as_os_str().as_bytes(),
            count.as_bytes(),
        ];
        fields.extend(self.arguments.iter().map(|a| a.as_bytes()));
        for (name, value) in &self.environment {
            fields.extend([name.as_bytes(), value.as_bytes()]);
        }
        fields.join(&0)
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let owned = |bytes: &[u8]| OsStr::from_bytes(bytes).to_owned();
        let text = |bytes: &[u8]| std::str::from_utf8(bytes).ok().map(str::to_owned);
        let mut fields = bytes.split(|b| *b == 0);
        let identity = Identity(fields.next()?.into());
        let started_ns = match fields.next()? {
            [] => None,
            ns => Some(text(ns)?.parse().ok()?),
        };
        let directory = owned(fields.next()?).into();
        let count: usize = text(fields.next()?)?.parse().ok()?;
        let arguments = (0..count).map(|_| text(fields.next()?));
        let arguments = arguments.collect::<Option<_>>()?;
        let mut environment = Environment::new();
        while let Some(name) = fields.next() {
            environment.insert(owned(name), owned(fields.next()?));
        }
        Some(Self {
            identity,
            started_ns,
            directory,
            arguments,
            environment,
        })
    }

    /// The first bytes carry the standard streams of the command.
    pub fn send(&self, mut to: &UnixStream, streams: &[BorrowedFd; 3]) -> io::Result<()> {
        let bytes = self.encode();
        send_with(to, &(bytes.len() as u64).to_le_bytes(), streams)?;
        to.write_all(&bytes)
    }

    pub fn receive(mut from: &UnixStream) -> io::Result<(Self, [OwnedFd; 3])> {
        let mut size = [0; 8];
        let streams = receive_with(from, &mut size)?;
        let size = usize::try_from(u64::from_le_bytes(size)).ok();
        let size = size.filter(|n| *n <= LONGEST).ok_or_else(invalid)?;
        let mut bytes = vec![0; size];
        from.read_exact(&mut bytes)?;
        Ok((Self::decode(&bytes).ok_or_else(invalid)?, streams))
    }
}

const MOST: usize = 3;

/// Send bytes of which the first carry these descriptors, at most [`MOST`].
fn send_with(mut to: &UnixStream, bytes: &[u8], fds: &[BorrowedFd]) -> io::Result<()> {
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST))];
    let mut control = SendAncillaryBuffer::new(&mut space);
    control.push(SendAncillaryMessage::ScmRights(fds));
    let sent = rustix::io::retry_on_intr(|| {
        sendmsg(to, &[IoSlice::new(bytes)], &mut control, SendFlags::empty())
    })?;
    to.write_all(&bytes[sent..])
}

fn receive_with<const N: usize>(
    mut from: &UnixStream,
    bytes: &mut [u8],
) -> io::Result<[OwnedFd; N]> {
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST))];
    let mut control = RecvAncillaryBuffer::new(&mut space);
    #[cfg(target_os = "linux")]
    let flags = RecvFlags::CMSG_CLOEXEC;
    #[cfg(not(target_os = "linux"))]
    let flags = RecvFlags::empty();
    let got = rustix::io::retry_on_intr(|| {
        recvmsg(from, &mut [IoSliceMut::new(bytes)], &mut control, flags)
    })?;
    let mut fds = vec![];
    for message in control.drain() {
        if let RecvAncillaryMessage::ScmRights(more) = message {
            fds.extend(more);
        }
    }
    #[cfg(not(target_os = "linux"))]
    for fd in &fds {
        rustix::io::fcntl_setfd(fd, rustix::io::FdFlags::CLOEXEC)?;
    }
    from.read_exact(&mut bytes[got.bytes..])?;
    fds.try_into().map_err(|_| invalid())
}

/// What the daemon answers, in order: that it has begun, then how it ended.
#[derive(Debug)]
pub(super) enum Reply {
    /// Another compiler, or other settings. This daemon makes room.
    Replaced,
    Begun,
    Ended(Outcome),
}

impl Reply {
    pub fn send(&self, mut to: &UnixStream) -> io::Result<()> {
        match self {
            Self::Replaced => to.write_all(b"R"),
            Self::Begun => to.write_all(b"B"),
            Self::Ended(Outcome::Exit(code)) => to.write_all(&[b'X', u8::from(*code)]),
            // To the end of the stream.
            Self::Ended(Outcome::Run(program)) => {
                to.write_all(&[b"P", program.as_os_str().as_bytes()].concat())
            }
            #[cfg(jit)]
            Self::Ended(Outcome::Enter(Program { whole, returns })) => {
                to.write_all(b"M")?;
                let mut bytes = [u8::from(*returns); 9];
                bytes[1..].copy_from_slice(&whole.entry.to_le_bytes());
                send_with(to, &bytes, &[whole.text.as_fd(), whole.slots.as_fd()])?;
                // To the end of the stream.
                let library = whole
                    .library
                    .as_deref()
                    .map_or(&[][..], |l| l.as_os_str().as_bytes());
                to.write_all(&[library, b"\0"].concat())?;
                let names = whole.outside.iter();
                let names: Vec<u8> = names
                    .flat_map(|name| [name.as_bytes(), b"\0"].concat())
                    .collect();
                to.write_all(&names)?;
                // macOS can lose a descriptor that is closed here before it
                // arrived. The command closes its end when it has them.
                #[cfg(target_os = "macos")]
                {
                    to.shutdown(std::net::Shutdown::Write)?;
                    wait_at_most(to, Some(Duration::from_secs(1)))?;
                    let _ = to.read(&mut [0]);
                }
                Ok(())
            }
        }
    }

    /// `None` if the daemon went away.
    pub fn receive(mut from: &UnixStream) -> io::Result<Option<Self>> {
        let mut byte = [0];
        let mut next = || match from.read_exact(&mut byte) {
            Ok(()) => Ok(Some(byte[0])),
            Err(e) if gone(&e) => Ok(None),
            Err(e) => Err(e),
        };
        Ok(match next()? {
            None => None,
            Some(b'R') => Some(Self::Replaced),
            Some(b'B') => Some(Self::Begun),
            Some(b'X') => next()?.map(|code| Self::Ended(ExitCode::from(code).into())),
            Some(b'P') => {
                let mut path = vec![];
                from.read_to_end(&mut path)?;
                Some(Self::Ended(Outcome::Run(OsString::from_vec(path).into())))
            }
            #[cfg(jit)]
            Some(b'M') => {
                let mut bytes = [0; 9];
                let [text, slots] = receive_with(from, &mut bytes)?;
                let [returns, entry @ ..] = bytes;
                let entry = u64::from_le_bytes(entry);
                let mut rest = vec![];
                from.read_to_end(&mut rest)?;
                let end = rest.iter().position(|b| *b == 0).ok_or_else(invalid)?;
                let library = (end > 0).then(|| OsString::from_vec(rest[..end].to_vec()).into());
                let names = std::str::from_utf8(&rest[end + 1..]).map_err(|_| invalid())?;
                let outside = names.split_terminator('\0').map(Arc::from).collect();
                Some(Self::Ended(Outcome::Enter(Program {
                    whole: Whole {
                        text,
                        slots,
                        entry,
                        outside,
                        library,
                    },
                    returns: returns != 0,
                })))
            }
            Some(_) => return Err(invalid()),
        })
    }
}

/// Limit how long a read waits. macOS refuses that when the other end is closed
/// already. What came before can still be read, and then nothing waits.
pub(super) fn wait_at_most(from: &UnixStream, limit: Option<Duration>) -> io::Result<()> {
    match from.set_read_timeout(limit) {
        Err(e) if cfg!(target_os = "macos") && Errno::from_io_error(&e) == Some(Errno::INVAL) => {
            Ok(())
        }
        done => done,
    }
}

/// Whether the other end of a socket is closed.
pub(super) fn gone(e: &io::Error) -> bool {
    use io::ErrorKind::{BrokenPipe, ConnectionReset, UnexpectedEof};
    matches!(e.kind(), UnexpectedEof | BrokenPipe | ConnectionReset)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::File;
    use std::os::fd::AsFd;

    #[test]
    fn a_request_arrives_with_its_streams() {
        let (command, daemon) = UnixStream::pair().unwrap();
        let odd = OsString::from_vec(vec![b'a', 0xff]);
        let request = || Request {
            identity: Identity(b"1:2\nPROVERB_X=y".into()),
            started_ns: Some(7),
            directory: "/some where".into(),
            arguments: vec!["check".into(), String::new(), "--cfg".into()],
            environment: [("EMPTY".into(), "".into()), ("ODD".into(), odd.clone())].into(),
        };
        let (mut out, theirs) = io::pipe().unwrap();
        let null = File::open("/dev/null").unwrap();
        let streams = [null.as_fd(), theirs.as_fd(), null.as_fd()];
        request().send(&command, &streams).unwrap();
        drop(theirs);
        let (got, streams) = Request::receive(&daemon).unwrap();
        assert_eq!(got.encode(), request().encode());
        assert_eq!(got.environment, request().environment);
        let [_, theirs, _] = streams;
        File::from(theirs).write_all(b"hello").unwrap();
        let mut text = String::new();
        out.read_to_string(&mut text).unwrap();
        assert_eq!(text, "hello");
    }

    #[test]
    fn replies_arrive_in_order_and_an_end_is_seen() {
        let (command, daemon) = UnixStream::pair().unwrap();
        let received = || Reply::receive(&command).unwrap().map(|r| format!("{r:?}"));
        for sent in [
            Reply::Begun,
            Reply::Ended(ExitCode::from(101).into()),
            Reply::Replaced,
        ] {
            sent.send(&daemon).unwrap();
            assert_eq!(received(), Some(format!("{sent:?}")));
        }
        let run = Reply::Ended(Outcome::Run("/a b".into()));
        run.send(&daemon).unwrap();
        drop(daemon);
        assert_eq!(received(), Some(format!("{run:?}")));
        assert_eq!(received(), None);
    }

    #[test]
    fn an_answer_arrives_from_a_daemon_that_is_gone() {
        let (command, daemon) = UnixStream::pair().unwrap();
        Reply::Begun.send(&daemon).unwrap();
        let end = Reply::Ended(ExitCode::from(2).into());
        end.send(&daemon).unwrap();
        drop(daemon);
        for sent in [Reply::Begun, end] {
            wait_at_most(&command, None).unwrap();
            let got = Reply::receive(&command).unwrap();
            assert_eq!(format!("{got:?}"), format!("{:?}", Some(sent)));
        }
    }

    #[cfg(jit)]
    #[test]
    fn a_program_in_memory_arrives_with_its_descriptors() {
        let entry = u64::MAX - 7;
        for returns in [true, false] {
            let (command, daemon) = UnixStream::pair().unwrap();
            let outside: Vec<Arc<str>> = match returns {
                true => vec!["abs".into(), "strlen".into()],
                false => vec![],
            };
            let library = returns.then(|| PathBuf::from("/some/lib.so"));
            let (mut text, theirs) = io::pipe().unwrap();
            let (text_fd, slots) = (theirs.into(), File::open("/dev/null").unwrap().into());
            let whole = Whole {
                text: text_fd,
                slots,
                entry,
                outside: outside.clone(),
                library: library.clone(),
            };
            let program = Program { whole, returns };
            Reply::Ended(Outcome::Enter(program)).send(&daemon).unwrap();
            drop(daemon);
            let got = Reply::receive(&command).unwrap();
            let Some(Reply::Ended(Outcome::Enter(got))) = got else {
                panic!("{got:?}")
            };
            assert_eq!((got.whole.entry, got.returns), (entry, returns));
            assert_eq!(got.whole.outside, outside);
            assert_eq!(got.whole.library, library);
            File::from(got.whole.text).write_all(b"x").unwrap();
            let mut byte = [0];
            text.read_exact(&mut byte).unwrap();
        }
    }
}
