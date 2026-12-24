//! What the compiler, its worker and the processes that run tests send each
//! other. Every message is a few words, as both ends are one executable.
use rustix::net::*;
use std::{
    io::{self, IoSlice, IoSliceMut, Read, Write},
    mem::MaybeUninit,
    os::fd::{AsFd, BorrowedFd, OwnedFd},
};
use tokio::io::{AsyncReadExt, AsyncWriteExt};

/// To the worker, with the space's memory.
pub(super) const START: u8 = 1;
/// To the worker: a socket for the process to fork, and its image's slots.
pub(super) const FORK: u8 = 2;
/// From a forked process: a pidfd of itself.
pub(super) const PID: u8 = 3;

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
        let invalid = || io::Error::new(io::ErrorKind::InvalidData, "unknown event");
        match kind {
            0 => (u32::try_from(value).map(Self::Need)).map_err(|_| invalid()),
            1 => Ok(Self::Return(value)),
            2 => Ok(Self::Abort(value)),
            _ => Err(invalid()),
        }
    }
}

fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    let (chunks, _) = bytes.as_chunks();
    std::array::from_fn(|i| u64::from_le_bytes(chunks[i]))
}

pub(super) fn send(stream: &mut impl Write, message: &[u64]) -> io::Result<()> {
    stream.write_all(&bytes(message))
}

pub(super) fn recv<const N: usize>(stream: &mut impl Read) -> io::Result<[u64; N]> {
    let mut buffer = vec![0; N * 8];
    stream.read_exact(&mut buffer)?;
    Ok(words(&buffer))
}

pub(super) async fn write(
    stream: &mut (impl AsyncWriteExt + Unpin),
    message: &[u64],
) -> io::Result<()> {
    stream.write_all(&bytes(message)).await
}

pub(super) async fn read<const N: usize>(
    stream: &mut (impl AsyncReadExt + Unpin),
) -> io::Result<[u64; N]> {
    let mut buffer = vec![0; N * 8];
    stream.read_exact(&mut buffer).await?;
    Ok(words(&buffer))
}

const MOST: usize = 2;

/// One byte with the descriptors that belong to it, which arrive together
/// also when several tasks send to one socket.
pub(super) fn pass(sock: &impl AsFd, fds: &[BorrowedFd], tag: u8) -> io::Result<()> {
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST))];
    let mut buf = SendAncillaryBuffer::new(&mut space);
    if !buf.push(SendAncillaryMessage::ScmRights(fds)) {
        return Err(io::Error::other("descriptor buffer full"));
    }
    let n = sendmsg(sock, &[IoSlice::new(&[tag])], &mut buf, SendFlags::NOSIGNAL)?;
    if n != 1 {
        return Err(io::Error::other("descriptor send failed"));
    }
    Ok(())
}

pub(super) fn receive<const N: usize>(sock: &impl AsFd, tag: u8) -> io::Result<[OwnedFd; N]> {
    let mut got = [0];
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(MOST))];
    let mut buf = RecvAncillaryBuffer::new(&mut space);
    let msg = recvmsg(
        sock,
        &mut [IoSliceMut::new(&mut got)],
        &mut buf,
        RecvFlags::CMSG_CLOEXEC,
    )?;
    if msg.bytes == 0 {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    let mut fds = Vec::with_capacity(N);
    for message in buf.drain() {
        if let RecvAncillaryMessage::ScmRights(more) = message {
            fds.extend(more);
        }
    }
    match fds.try_into() {
        Ok(fds) if got == [tag] => Ok(fds),
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "unexpected message",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn messages_arrive_whole_however_they_are_cut() {
        for capacity in [1, 7, 64] {
            let (mut tx, mut rx) = tokio::io::duplex(capacity);
            let events = [
                Event::Need(u32::MAX),
                Event::Return(u64::MAX),
                Event::Abort(3),
            ];
            let send = async {
                for event in events {
                    write(&mut tx, &event.words()).await.unwrap();
                }
            };
            let receive = async {
                for event in events {
                    assert_eq!(Event::read(read(&mut rx).await.unwrap()).unwrap(), event);
                }
            };
            tokio::join!(send, receive);
        }
        assert!(Event::read([0, 1 << 32]).is_err() && Event::read([3, 0]).is_err());
    }
}
