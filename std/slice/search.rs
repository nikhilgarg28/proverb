// Expected lengths and all three possible elements of each returned view.
// Zero is padding only. The inputs have distinct nonzero values and repeats.
fn view(s: &[u32]) -> String {
    let mut values = [0; 3];
    values[..s.len()].copy_from_slice(s);
    let [a, b, c] = values;
    format!("{} {a} {b} {c}", s.len())
}

fn main() {
    let data = [11u32, 22, 11, 33];
    for n in 0..=3 {
        let s = &data[..n];
        for key in [11, 22, 33] {
            println!("lookup {n} {key} {}", s.contains(&key));
        }
        for (lo, hi) in [(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 4), (3, 4)] {
            let p = &data[lo..hi];
            let a = s.trim_prefix(p);
            let b = s.trim_suffix(p);
            assert_eq!(s.strip_prefix(p).unwrap_or(s), a);
            assert_eq!(s.strip_suffix(p).unwrap_or(s), b);
            println!("prefix {n} {lo} {hi} {} {}", s.starts_with(p), view(a));
            println!("suffix {n} {lo} {hi} {} {}", s.ends_with(p), view(b));
        }
    }
}
