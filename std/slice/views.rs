// Every subslice, including empty ones at either end of the payload.
fn main() {
    for lo in 0..=3 {
        for hi in lo..=3 {
            for width in 1..=4 {
                let mut data = [97u32, 11, 22, 33, 99];
                let s = &mut data[1..4][lo..hi];
                let front = s.chunks(width).next().unwrap_or_default();
                let n = front.len();
                let cut = s.len() - s.rchunks(width).next().unwrap_or_default().len();
                let first = front.first().copied().unwrap_or_default();
                let last = s.windows(width).last().map_or(0, |w| w[0]);
                if let Some(x) = s.chunks_mut(width).next().and_then(|v| v.last_mut()) {
                    *x = 51;
                }
                if let Some(x) = s.get_mut(n) {
                    *x = 52;
                }
                if let Some(x) = s.get_mut(cut) {
                    *x = 53;
                }
                let [a, b, c, d, e] = data;
                println!("{lo} {hi} {width} {n} {cut} {first} {last} {a} {b} {c} {d} {e}");
            }
        }
    }
}
