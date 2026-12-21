//! One private duplex stream per test. Metadata is length-prefixed JSON.
//! Objects follow their reply header as raw bytes.
use crate::Timing;
use rustix::net::*;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    io::{self, IoSlice, IoSliceMut, Read, Write},
    mem::MaybeUninit,
    os::fd::{AsFd, OwnedFd},
};
use tokio::io::{AsyncReadExt, AsyncWriteExt};

/// Sent only by a successfully initialized blank factory.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Ready {
    pub orc: std::time::Duration,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Init {
    pub factory: bool,
    pub roots: Vec<String>,
    pub timed: bool,
    pub memory_bytes: u64,
}
#[derive(Serialize, Deserialize)]
pub(super) struct Call {
    pub entry: String,
    pub arg: u64,
    pub promote: bool,
}
#[derive(Serialize, Deserialize)]
pub(super) enum Outcome {
    Return(u64),
    Abort(u64),
}
#[derive(Serialize, Deserialize)]
pub(super) enum Event {
    Need(String),
    Data(String),
    Ready,
    Done {
        value: Result<Outcome, String>,
        loaded: Vec<String>,
        events: Vec<Timing>,
    },
}
#[derive(Serialize, Deserialize)]
pub(super) struct Header {
    pub size: usize,
    pub stage: Option<Timing>,
    pub error: Option<String>,
}

pub(super) const MAX: usize = 64 * 1024 * 1024;
fn check(n: usize) -> io::Result<()> {
    if n > MAX {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "oversized image message",
        ));
    }
    Ok(())
}

fn frame(v: &impl Serialize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::with_capacity(128);
    bytes.extend_from_slice(&[0; 4]);
    serde_json::to_writer(&mut bytes, v)?;
    let size = bytes.len() - 4;
    check(size)?;
    bytes[..4].copy_from_slice(&(size as u32).to_le_bytes());
    Ok(bytes)
}

pub(super) fn send(stream: &mut impl Write, v: &impl Serialize) -> io::Result<()> {
    stream.write_all(&frame(v)?)
}
pub(super) fn recv<T: DeserializeOwned>(stream: &mut impl Read) -> io::Result<T> {
    let mut len = [0; 4];
    stream.read_exact(&mut len)?;
    let n = u32::from_le_bytes(len) as usize;
    check(n)?;
    let mut bytes = vec![0; n];
    stream.read_exact(&mut bytes)?;
    Ok(serde_json::from_slice(&bytes)?)
}
pub(super) async fn write(
    stream: &mut tokio::net::UnixStream,
    v: &impl Serialize,
) -> io::Result<()> {
    stream.write_all(&frame(v)?).await
}

/// Ship metadata and its raw payload in one write when they fit. A stream
/// can accept a prefix of either slice, including just part of the length.
pub(super) async fn write_payload(
    stream: &mut (impl tokio::io::AsyncWrite + Unpin),
    v: &impl Serialize,
    payload: &[u8],
) -> io::Result<()> {
    let header = frame(v)?;
    let mut parts = &mut [IoSlice::new(&header), IoSlice::new(payload)][..];
    while !parts.is_empty() {
        let n = stream.write_vectored(parts).await?;
        if n == 0 {
            return Err(io::ErrorKind::WriteZero.into());
        }
        IoSlice::advance_slices(&mut parts, n);
    }
    Ok(())
}

pub(super) async fn read<T: DeserializeOwned>(
    stream: &mut tokio::net::UnixStream,
) -> io::Result<T> {
    let n = stream.read_u32_le().await? as usize;
    check(n)?;
    let mut bytes = vec![0; n];
    stream.read_exact(&mut bytes).await?;
    Ok(serde_json::from_slice(&bytes)?)
}

// A single byte associates exactly one descriptor with each launch, even
// when many tasks concurrently send to the same template control socket.
pub(super) const IMAGE: u8 = 4;
pub(super) const FORK: u8 = 1;
pub(super) const PROMOTE: u8 = 2;
pub(super) const PID: u8 = 3;
pub(super) fn pass(sock: &impl AsFd, fd: &impl AsFd, tag: u8) -> io::Result<()> {
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
    let mut buf = SendAncillaryBuffer::new(&mut space);
    let fds = [fd.as_fd()];
    if !buf.push(SendAncillaryMessage::ScmRights(&fds)) {
        return Err(io::Error::other("descriptor buffer full"));
    }
    let n = sendmsg(sock, &[IoSlice::new(&[tag])], &mut buf, SendFlags::NOSIGNAL)?;
    if n != 1 {
        return Err(io::Error::other("descriptor send failed"));
    }
    Ok(())
}
pub(super) fn receive(sock: &impl AsFd) -> io::Result<(u8, OwnedFd)> {
    let mut tag = [0];
    let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
    let mut buf = RecvAncillaryBuffer::new(&mut space);
    let msg = recvmsg(
        sock,
        &mut [IoSliceMut::new(&mut tag)],
        &mut buf,
        RecvFlags::CMSG_CLOEXEC,
    )?;
    if msg.bytes == 0 {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    if let Some(RecvAncillaryMessage::ScmRights(mut fds)) = buf.drain().next()
        && let Some(fd) = fds.next()
    {
        return Ok((tag[0], fd));
    }
    Err(io::Error::other("missing descriptor"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn partial_payload_writes_preserve_framing() {
        // Cut through the length, JSON and payload. Verify against the
        // blocking reader used by the template, including an empty error.
        for capacity in [1, 7, 64] {
            let (mut tx, mut rx) = tokio::io::duplex(capacity);
            let body = [0x9a; 257];
            let mut received = Vec::new();
            let send = async {
                write_payload(&mut tx, &("a", body.len()), &body)
                    .await
                    .unwrap();
                write_payload(&mut tx, &("b", 0), &[]).await.unwrap();
                drop(tx);
            };
            let (_, result) = tokio::join!(send, rx.read_to_end(&mut received));
            result.unwrap();
            let mut input = &received[..];
            assert_eq!(
                recv::<(String, usize)>(&mut input).unwrap(),
                ("a".into(), body.len())
            );
            assert_eq!(&input[..body.len()], &body);
            input = &input[body.len()..];
            assert_eq!(
                recv::<(String, usize)>(&mut input).unwrap(),
                ("b".into(), 0)
            );
            assert!(input.is_empty());
        }
    }
}
