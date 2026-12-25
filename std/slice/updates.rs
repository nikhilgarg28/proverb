// Check both guards and all cells, even for empty interior ranges.
fn main() {
    for lo in 0..=5 {
        for hi in lo..=5 {
            for copy in [false, true] {
                let mut data = [97u32, 11, 22, 33, 99];
                if copy {
                    data[lo..hi].copy_from_slice(&[6, 5, 4, 3, 2][lo..hi]);
                } else {
                    data[lo..hi].fill(42);
                }
                let [a, b, c, d, e] = data;
                println!("{lo} {hi} {copy} {a} {b} {c} {d} {e}");
            }
        }
    }
}
