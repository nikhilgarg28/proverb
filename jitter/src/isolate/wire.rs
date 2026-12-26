//! What the compiler, its worker and the processes that run tests send each
//! other. Every message is one packet of a few words, as both ends are the
//! same executable, and can bring descriptors.
use rustix::{
    event::{PollFd, PollFlags, poll},
    net::*,
};
use std::{
    io::{self, IoSlice, IoSliceMut},
    mem::MaybeUninit,
    os::fd::{AsFd, BorrowedFd, OwnedFd},
    time::Instant,
};

/// What a run says, with one word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Event {
    /// It called a function that has no address yet, and waits for one.
    Need(u32),
    Return(u64),
    Abort(u64),
}

impl Event {
    pub fn words(self) -> [u64; 2] {
        match self {
            Self::Need(function) => [0, function.into()],
            Self::Return(value) => [1, value],
            Self::Abort(payload) => [2, payload],
        }
    }

    pub fn read([kind, value]: [u64; 2]) -> io::Result<Self> {
        match kind {
            0 => (u32::try_from(value).map(Self::Need)).map_err(|_| invalid()),
            1 => Ok(Self::Return(value)),
            2 => Ok(Self::Abort(value)),
            _ => Err(invalid()),
        }
    }
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "unexpected message")
}

const MOST_WORDS: usize = 16;
const MOST_FDS: usize = 2;

/// One end of a connection. Packets of several threads do not mix.
pub(super) struct Socket(OwnedFd);

impl From<OwnedFd> for Socket {
    fn from(fd: OwnedFd) -> Self {
        Self(fd)
    }
}

impl From<Socket> for OwnedFd {
    fn from(socket: Socket) -> Self {
        socket.0
    }
}

impl AsFd for Socket {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.0.as_fd()
    }
}

impl Socket {
    pub fn pair() -> io::Result<(Self, Self)> {
        let flags = SocketFlags::CLOEXEC;
        let (a, b) = socketpair(AddressFamily::UNIX, SocketType::SEQPACKET, flags, None)?;
        Ok((Self(a), Self(b)))
    }

    pub fn send(&self, words: &[u64], fds: &[BorrowedFd]) -> io::Result<()> {
        let mut packet = [0; MOST_WORDS * 8];
        for (to, word) in packet.chunks_exact_mut(8).zip(words) {
            to.copy_from_slice(&word.to_le_bytes());
        }
        let packet = &packet[..words.len() * 8];
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST_FDS))];
        let mut control = SendAncillaryBuffer::new(&mut space);
        if !fds.is_empty() && !control.push(SendAncillaryMessage::ScmRights(fds)) {
            return Err(io::Error::other("too many descriptors for a message"));
        }
        let flags = SendFlags::NOSIGNAL;
        rustix::io::retry_on_intr(|| {
            sendmsg(&self.0, &[IoSlice::new(packet)], &mut control, flags)
        })?;
        Ok(())
    }

    /// Wait for a message of `W` words and `F` descriptors.
    pub fn recv<const W: usize, const F: usize>(&self) -> io::Result<([u64; W], [OwnedFd; F])> {
        let mut packet = [0; MOST_WORDS * 8];
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST_FDS))];
        let mut control = RecvAncillaryBuffer::new(&mut space);
        let flags = RecvFlags::CMSG_CLOEXEC;
        let got = rustix::io::retry_on_intr(|| {
            recvmsg(
                &self.0,
                &mut [IoSliceMut::new(&mut packet)],
                &mut control,
                flags,
            )
        })?;
        if got.bytes == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        let mut fds = Vec::new();
        for message in control.drain() {
            if let RecvAncillaryMessage::ScmRights(more) = message {
                fds.extend(more);
            }
        }
        let (words, _) = packet.as_chunks();
        match fds.try_into() {
            Ok(fds) if got.bytes == W * 8 => {
                Ok((std::array::from_fn(|i| u64::from_le_bytes(words[i])), fds))
            }
            _ => Err(invalid()),
        }
    }

    /// Whether there is a message, or the other end is gone, before that
    /// time.
    pub fn wait(&self, deadline: Instant) -> io::Result<bool> {
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let left = left.try_into().map_err(io::Error::other)?;
            match poll(&mut [PollFd::new(&self.0, PollFlags::IN)], Some(&left)) {
                Ok(ready) => return Ok(ready > 0),
                Err(rustix::io::Errno::INTR) => {}
                Err(e) => return Err(e.into()),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn messages_keep_their_words_descriptors_and_ends() {
        let (a, b) = Socket::pair().unwrap();
        assert!(!b.wait(Instant::now()).unwrap());
        let events = [
            Event::Need(u32::MAX),
            Event::Return(u64::MAX),
            Event::Abort(3),
        ];
        for event in events {
            a.send(&event.words(), &[]).unwrap();
        }
        let (c, d) = Socket::pair().unwrap();
        a.send(&[7], &[c.as_fd(), a.as_fd()]).unwrap();
        for event in events {
            assert!(b.wait(Instant::now()).unwrap());
            let (words, []) = b.recv().unwrap();
            assert_eq!(Event::read(words).unwrap(), event);
        }
        let ([word], [e, _a]) = b.recv().unwrap();
        assert_eq!(word, 7);
        drop(c);
        Socket::from(e).send(&[8], &[]).unwrap();
        assert_eq!(d.recv::<1, 0>().unwrap().0, [8]);
        assert!(d.recv::<1, 0>().is_err(), "the other end is gone");

        a.send(&[1, 2], &[]).unwrap();
        assert!(b.recv::<1, 0>().is_err(), "a longer message");
        a.send(&[1], &[]).unwrap();
        assert!(
            b.recv::<1, 1>().is_err(),
            "a message without its descriptor"
        );
        let started = Instant::now();
        assert!(!b.wait(started + Duration::from_millis(10)).unwrap());
        assert!(started.elapsed() >= Duration::from_millis(10));
        assert!(Event::read([0, 1 << 32]).is_err() && Event::read([3, 0]).is_err());
    }
}
