pub fn sum_bytes(data: &[u8], seed: u32) -> u32 {
    data.iter().fold(seed, |h, b| h.wrapping_add(*b as u32))
}
#[cfg(feature = "c-api")]
mod c_api {
    /// # Safety
    /// `data` points to `data_len` readable bytes, or `data_len` is 0.
    // SAFETY: the combined link reserves the name sum_bytes for this adapter.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn sum_bytes(data: *const u8, data_len: usize, seed: u32) -> u32 {
        // SAFETY: for nonempty input the caller lends one live, initialized
        // region of at most isize::MAX bytes, with no conflicting writes.
        // For length zero any pointer is allowed, including null.
        let data = if data_len == 0 {
            &[]
        } else {
            unsafe { std::slice::from_raw_parts(data, data_len) }
        };
        super::sum_bytes(data, seed)
    }
}
