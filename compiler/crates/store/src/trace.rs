//! Study only: records what the store is asked, one file per thread.
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::panic::Location;

pub const NODE: u32 = 1; // serial, id
pub const INFO: u32 = 2; // serial, id
pub const MAKE: u32 = 3; // serial, tag, a, b, c, id, depth (0 own, n layers down, 255 new)
pub const ITEMS: u32 = 4; // serial, list
pub const NAME: u32 = 5; // serial, sym
pub const LIST: u32 = 6; // serial, list, new?, length, items..
pub const SYM: u32 = 7; // serial, sym, new?
pub const OVER: u32 = 8; // serial, base serial, base nodes, 1 if frozen
pub const SEAL: u32 = 9; // serial after, nodes
pub const TABLE: u32 = 10; // id: a kernel table read by id
pub const MEMO: u32 = 11; // which, hit
pub const DROP: u32 = 12; // serial
pub const MARK: u32 = 13; // what

struct Buf {
    left: u64,
    out: std::io::BufWriter<std::fs::File>,
    sites: HashMap<(usize, u32), u32>,
    names: std::fs::File,
}
impl Drop for Buf {
    fn drop(&mut self) {
        let _ = self.out.flush();
    }
}
static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
thread_local! {
    static BUF: RefCell<Option<Buf>> = RefCell::new(open());
}
fn open() -> Option<Buf> {
    let dir = std::env::var("STORE_TRACE").ok()?;
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let pid = std::process::id();
    let f = std::fs::File::create(format!("{dir}/t{pid}-{n}.bin")).ok()?;
    Some(Buf {
        left: std::env::var("STORE_TRACE_MAX").ok().and_then(|x| x.parse().ok()).unwrap_or(u64::MAX),
        out: std::io::BufWriter::with_capacity(1 << 20, f),
        sites: HashMap::new(),
        names: std::fs::File::create(format!("{dir}/t{pid}-{n}.sites")).ok()?,
    })
}
/// kind in the low 8 bits, words that follow in the next 8, site above
pub fn put(at: &'static Location<'static>, kind: u32, words: &[u32]) {
    let _ = BUF.try_with(|b| {
        let Ok(mut b) = b.try_borrow_mut() else { return };
        let Some(b) = b.as_mut() else { return };
        let cost = 4 + 4 * words.len() as u64;
        if b.left < cost { return; }
        b.left -= cost;
        let key = (at.file().as_ptr() as usize, at.line());
        let next = b.sites.len() as u32;
        let site = *b.sites.entry(key).or_insert_with(|| {
            let _ = writeln!(b.names, "{next} {}:{}", at.file(), at.line());
            next
        });
        let len = words.len().min(255) as u32;
        let _ = b.out.write_all(&(kind | len << 8 | site << 16).to_le_bytes());
        for w in &words[..len as usize] {
            let _ = b.out.write_all(&w.to_le_bytes());
        }
    });
}
pub fn flush() {
    let _ = BUF.try_with(|b| {
        if let Ok(mut b) = b.try_borrow_mut()
            && let Some(b) = b.as_mut()
        {
            let _ = b.out.flush();
        }
    });
}

/// The file at the bottom, once per file.
pub fn dump_frozen(serial: u64, n: u32, node: impl Fn(u32) -> crate::terms::Node, info: impl Fn(u32) -> u32) {
    let Ok(dir) = std::env::var("STORE_TRACE") else { return };
    static DONE: std::sync::Mutex<Vec<u64>> = std::sync::Mutex::new(vec![]);
    let mut done = DONE.lock().unwrap();
    if done.contains(&serial) { return; }
    done.push(serial);
    let mut out = Vec::with_capacity(20 * n as usize);
    for i in 0..n {
        let x = node(i);
        for w in [x.tag, x.ops[0], x.ops[1], x.ops[2], info(i)] {
            out.extend(w.to_le_bytes());
        }
    }
    let _ = std::fs::write(format!("{dir}/frozen{}-{serial}.bin", std::process::id()), out);
}

