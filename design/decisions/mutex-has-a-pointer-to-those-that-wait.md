# Every `Mutex` has a pointer to those that wait in `lock_when`, beside its word

- **Aliases:** —
- **Date (UTC):** 2026-12-31 23:35Z
- **Rules or area:** `std.lock.when`, `std.cell.lock`
- **Source:** the owner, answering "Sure that works" to the recommendation to keep a separate pointer for now and pack it into the word later, in the thread that builds concurrency
- **Serves:** —
- **Recorded in:** RFC 0231
- **Audit:** a `Mutex<u32>` takes 16 bytes and a `Mutex<u64>` 24 on a 64-bit machine; the layout is not promised
