// A 9 marks each group, including empty groups. Input digits are 0..=3.
// With at most five elements all encodings fit in u64.
fn read<'a>(groups: impl Iterator<Item = &'a [u32]>) -> u64 {
    let mut out = 0;
    for group in groups {
        out = out * 10 + 9;
        for &x in group {
            out = out * 10 + u64::from(x);
        }
    }
    out
}

fn paint<'a>(groups: impl Iterator<Item = &'a mut [u32]>) {
    for (i, group) in groups.enumerate() {
        for x in group {
            *x += i as u32 + 1;
        }
    }
}

fn main() {
    let data = [1, 0, 0, 2, 3];
    let zero = |x: &u32| *x == 0;
    let rising = |x: &u32, y: &u32| x < y;
    for lo in 0..=data.len() {
        for hi in lo..=data.len() {
            let s = &data[lo..hi];
            macro_rules! case {
                ($name:ident, $exclusive:ident, $n:expr, $($arg:expr),+) => {{
                    let mut a = data;
                    let seq = read(s.$name($($arg),+));
                    paint(a[lo..hi].$exclusive($($arg),+));
                    let after = read([a.as_slice()].into_iter());
                    println!("{} {lo} {hi} {} {seq} {after}", stringify!($name), $n);
                }};
            }
            for w in [1, 2, 3, 6] {
                case!(chunks, chunks_mut, w, w);
                case!(rchunks, rchunks_mut, w, w);
                case!(chunks_exact, chunks_exact_mut, w, w);
                case!(rchunks_exact, rchunks_exact_mut, w, w);
            }
            case!(split, split_mut, 0, zero);
            case!(rsplit, rsplit_mut, 0, zero);
            case!(split_inclusive, split_inclusive_mut, 0, zero);
            case!(chunk_by, chunk_by_mut, 0, rising);
            for n in [0, 1, 2, 5] {
                case!(splitn, splitn_mut, n, n, zero);
                case!(rsplitn, rsplitn_mut, n, n, zero);
            }
        }
    }
}
