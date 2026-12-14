#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n <= 32768 {
        let len = (n + 1) / 2;
        if len > 16384 { return 4294967295; }
        let mut composite = [0u8; 16384];
        let mut count = 0u32;
        if n >= 2 {
            count = 1;
        }
        let mut i = 1u32;
        // Slot i represents 2*i + 1. For n <= 32768, 181 is the last
        // odd candidate whose square can be in range.
        while i < len {
            if i > 90 { break; }
            if composite[i as usize] == 0 {
                count = count.wrapping_add(1);
                let p = i + i + 1;
                let mut j = p.wrapping_mul(p) / 2;
                while j < len {
                    composite[j as usize] = 1;
                    j = j.wrapping_add(p);
                }
            }
            i = i + 1;
        }
        while i < len {
            count = count.wrapping_add(1u32.wrapping_sub(composite[i as usize] as u32));
            i = i + 1;
        }
        count
    } else {
        4294967295
    }
}
