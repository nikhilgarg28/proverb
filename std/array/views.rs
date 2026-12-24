// Elements are digits 1..=4. A 9 separates consecutive groups.
fn encode<'a>(parts: impl Iterator<Item = &'a [u32]>) -> u64 {
    let mut result = 0;
    for part in parts {
        result = result * 10 + 9;
        for &x in part {
            result = result * 10 + u64::from(x);
        }
    }
    result
}

fn main() {
    let a = [1, 2, 3, 4];
    for lo in 0..=a.len() {
        for hi in lo..=a.len() {
            let s = &a[lo..hi];
            for width in 1..=5 {
                println!(
                    "{lo} {hi} {width} {} {} {}",
                    encode(s.windows(width)),
                    encode(s.chunks(width)),
                    encode(s.rchunks(width))
                );
            }
        }
    }
}
