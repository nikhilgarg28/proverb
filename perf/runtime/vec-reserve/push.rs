fn main() {
    for seed in 0..32u32 {
        let mut v = Vec::new();
        v.try_reserve(1_000_000).unwrap();
        for i in 0..1_000_000u32 {
            v.push(i.wrapping_add(seed));
        }
        assert_eq!(v.len(), 1_000_000);
        assert_eq!(v[0], seed);
        assert_eq!(v[999_999], seed + 999_999);
        let total = v.iter().copied().fold(0u32, u32::wrapping_add);
        let expected = 1_783_293_664u32.wrapping_add(seed.wrapping_mul(1_000_000));
        assert_eq!(total, expected);
    }
}
