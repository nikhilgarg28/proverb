#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n <= 32768 {
        let mut composite = [0u8; 32769];
        let mut count = 0u32;
        if n >= 2 {
            count = 1;
        }
        let mut i = 3u32;
        while i <= n {
            if i > 181 { break; }
            if composite[i as usize] == 0 {
                count = count.wrapping_add(1);
                let mut j = i.wrapping_mul(i);
                while j <= n {
                    composite[j as usize] = 1;
                    j = j.wrapping_add(i + i);
                }
            }
            i = i + 2;
        }
        while i <= n {
            count = count.wrapping_add(1u32.wrapping_sub(composite[i as usize] as u32));
            i = i + 2;
        }
        count
    } else {
        4294967295
    }
}
