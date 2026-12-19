#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 16384 {
        return u32::MAX;
    }
    let mut due = [0u32; 16384];
    for step in n + 1..=n + 64 {
        let mut j = step;
        while j < 16384 {
            due[j as usize] = 1;
            j += step;
        }
    }
    due.into_iter().sum()
}
