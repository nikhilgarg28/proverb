#![cfg_attr(within, feature(vec_push_within_capacity))]

fn main() {
    for seed in 0..32u32 {
        let mut v: Vec<u32> = Vec::new();
        v.try_reserve(1_000_000).unwrap();
        #[cfg(push)]
        for i in 0..1_000_000u32 {
            v.push(i.wrapping_add(seed));
        }
        #[cfg(extend)]
        v.extend((0..1_000_000u32).map(|i| i.wrapping_add(seed)));
        #[cfg(within)]
        for i in 0..1_000_000u32 {
            v.push_within_capacity(i.wrapping_add(seed)).unwrap();
        }
        #[cfg(raw)]
        // SAFETY: try_reserve succeeded on an empty vector. Each of the
        // million slots is initialized once before the length is published.
        unsafe {
            let ptr = v.as_mut_ptr();
            for i in 0..1_000_000u32 {
                ptr.add(i as usize).write(i.wrapping_add(seed));
            }
            v.set_len(1_000_000);
        }
        assert_eq!(v.len(), 1_000_000);
        assert_eq!(v[0], seed);
        assert_eq!(v[999_999], seed + 999_999);
        let total = v.iter().copied().fold(0u32, u32::wrapping_add);
        let expected = 1_783_293_664u32.wrapping_add(seed.wrapping_mul(1_000_000));
        assert_eq!(total, expected);
    }
}
