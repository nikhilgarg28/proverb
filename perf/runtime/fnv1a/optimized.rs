#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n <= 65536 {
        let mut hash = 2166136261u32;
        let mut i = 0u32;
        while i < (n & 4294967292) {
            hash = (hash ^ (i & 255)).wrapping_mul(16777619);
            i = i.wrapping_add(1);
            hash = (hash ^ (i & 255)).wrapping_mul(16777619);
            i = i.wrapping_add(1);
            hash = (hash ^ (i & 255)).wrapping_mul(16777619);
            i = i.wrapping_add(1);
            hash = (hash ^ (i & 255)).wrapping_mul(16777619);
            i = i.wrapping_add(1);
        }
        while i < n {
            hash = (hash ^ (i & 255)).wrapping_mul(16777619);
            i = i.wrapping_add(1);
        }
        hash
    } else {
        4294967295
    }
}
