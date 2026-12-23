#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n <= 32768 {
        let mut composite = [0u32; 32769];
        let mut count = 0u32;

        let mut i = 2u32;
        while i <= n {
            if composite[i as usize] == 0 {
                count = count.wrapping_add(1);
                let mut j = i.wrapping_mul(i);
                while j <= n {
                    composite[j as usize] = 1;
                    j = j.wrapping_add(i);
                }
            }
            i = i + 1;
        }
        count
    } else {
        4294967295
    }
}
