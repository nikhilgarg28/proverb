fn main() {
    for seed in 0..32u32 {
        let mut v = Vec::new();
        v.try_reserve(1_000_000).unwrap();
        for i in 0..1_000_000u32 {
            v.push(i.wrapping_add(seed));
        }
        let values = std::hint::black_box(&v);
        assert_eq!(values.len(), 1_000_000);
        assert_eq!(values[0], seed);
        assert_eq!(values[999_999], seed + 999_999);
    }
}
