//! Names for instances of Tokio's channel, and what is shorter in Rust.
use tokio::sync::mpsc;

pub type Numbers = mpsc::Receiver<u32>;
pub type Give = mpsc::Sender<u32>;
pub fn channel(room: usize) -> (Give, Numbers) { mpsc::channel(room) }
pub fn same(a: &str, b: &str) -> bool { a == b }
