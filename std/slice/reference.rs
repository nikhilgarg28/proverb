// Emit one row per checked split of each subslice, including invalid cuts.
fn main() {
    let data = [13u32, 29, 41];
    for start in 0..=data.len() {
        for end in start..=data.len() {
            let s = &data[start..end];
            for mid in 0..=s.len() + 1 {
                let (valid, left, right) = match s.split_at_checked(mid) {
                    Some((left, right)) => (true, left, right),
                    None => (false, &[][..], &[][..]),
                };
                println!(
                    "{start} {end} {mid} {valid} {} {} {} {} {} {} {}",
                    s.get(mid).copied().unwrap_or(0),
                    s.first().copied().unwrap_or(0),
                    s.last().copied().unwrap_or(0),
                    left.len(),
                    right.len(),
                    left.last().copied().unwrap_or(0),
                    right.first().copied().unwrap_or(0),
                );
            }
        }
    }
}
