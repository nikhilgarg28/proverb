//! `table/block_builder.cc`: a block of a table while it is being built. C++
//! holds a `BlockBuilder` by its address and never looks inside.

use crate::runtime::or_abort;
use proverb_support::TryPush;

/// What a block will hold. Keys share the start of the key before them, but
/// every `interval` entries one is written out in full, at a restart point.
#[must_use]
pub struct BlockBuilder {
    interval: usize,
    /// Entries since the last restart point.
    counter: usize,
    buffer: Vec<u8>,
    restarts: Vec<u32>,
    last_key: Vec<u8>,
}

/// Gives the memory of a vector back.
fn end<T>(v: Vec<T>) {
    let mut v = v;
    v.clear();
    drop(v);
}

fn append(to: &mut Vec<u8>, from: &[u8]) {
    or_abort(to.try_extend_from_slice(from))
}

fn put_varint32(to: &mut Vec<u8>, v: u32) {
    let mut rest = v;
    while rest >= 128 {
        or_abort(to.try_push(rest as u8 | 128));
        rest = rest >> 7;
    }
    or_abort(to.try_push(rest as u8));
}

pub fn block_builder_new(interval: usize) -> Box<BlockBuilder> {
    let mut restarts: Vec<u32> = Vec::new();
    // the first entry starts at 0 and is written in full
    or_abort(restarts.try_push(0));
    Box::new(BlockBuilder {
        interval,
        counter: 0,
        buffer: Vec::new(),
        restarts,
        last_key: Vec::new(),
    })
}

pub fn block_builder_free(b: Box<BlockBuilder>) {
    let BlockBuilder {
        interval: _,
        counter: _,
        buffer,
        restarts,
        last_key,
    } = *b;
    end(buffer);
    end(restarts);
    end(last_key);
}

pub fn block_builder_reset(b: &mut BlockBuilder) {
    b.buffer.clear();
    b.restarts.clear();
    or_abort(b.restarts.try_push(0));
    b.counter = 0;
    b.last_key.clear();
}

/// How much of `key` is the start of the key before it.
///
/// Gives, for the result `n`:
/// - `n <= key.len()`
fn shared(last: &[u8], key: &[u8]) -> usize {
    let mut n = 0usize;
    while n < key.len() && n < last.len() && last[n] == key[n] {
        n = n + 1;
    }
    n
}

pub fn block_builder_add(b: &mut BlockBuilder, key: &[u8], value: &[u8]) {
    if b.counter >= b.interval {
        // a restart point: the entry shares nothing with the one before
        or_abort(b.restarts.try_push(b.buffer.len() as u32));
        b.counter = 0;
        b.last_key.clear();
    }
    let same = shared(b.last_key.as_slice(), key);
    put_varint32(&mut b.buffer, same as u32);
    put_varint32(&mut b.buffer, (key.len() - same) as u32);
    put_varint32(&mut b.buffer, value.len() as u32);
    append(&mut b.buffer, &key[same..]);
    append(&mut b.buffer, value);
    b.last_key.clear();
    append(&mut b.last_key, key);
    b.counter = b.counter.wrapping_add(1);
}

/// How long the block would be if it were finished now.
pub fn block_builder_size(b: &BlockBuilder) -> usize {
    b.buffer
        .len()
        .wrapping_add(b.restarts.len().wrapping_mul(4))
        .wrapping_add(4)
}

pub fn block_builder_is_empty(b: &BlockBuilder) -> bool {
    b.buffer.len() == 0
}

fn put_fixed32(to: &mut Vec<u8>, v: u32) {
    or_abort(to.try_push(v as u8));
    or_abort(to.try_push((v >> 8) as u8));
    or_abort(to.try_push((v >> 16) as u8));
    or_abort(to.try_push((v >> 24) as u8));
}

/// Ends the block with its restart points. Its bytes stay valid until the
/// builder changes.
pub fn block_builder_finish(b: &mut BlockBuilder) -> &[u8] {
    let mut i = 0usize;
    while i < b.restarts.len() {
        put_fixed32(&mut b.buffer, b.restarts[i]);
        i = i + 1;
    }
    put_fixed32(&mut b.buffer, b.restarts.len() as u32);
    b.buffer.as_slice()
}
