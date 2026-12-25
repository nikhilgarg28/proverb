fn read(s: Option<&[u32]>) -> u64 {
    s.map_or(0, |s| s.iter().fold(9, |n, &x| n * 10 + u64::from(x)))
}

fn main() {
    for n in 0..=4 {
        for mid in 0..=5 {
            for prefix in [false, true] {
                let mut a = [1, 2, 3, 4];
                let mut s = &a[..n];
                let part = if prefix {
                    s.split_off(..mid)
                } else {
                    s.split_off(mid..)
                };
                let front = s.split_off_first().copied().unwrap_or(0);
                let back = s.split_off_last().copied().unwrap_or(0);
                let (part, rest) = (read(part), read(Some(s)));
                let mut v = &mut a[..n];
                let group = if prefix {
                    v.split_off_mut(..mid)
                } else {
                    v.split_off_mut(mid..)
                };
                let first = v.split_off_first_mut();
                let last = v.split_off_last_mut();
                if let Some(x) = last {
                    *x = 8;
                }
                if let Some(x) = first {
                    *x = 7;
                }
                if let Some(xs) = group {
                    xs.fill(6);
                }
                let after = read(Some(&a));
                println!("{n} {mid} {prefix} {part} {front} {back} {rest} {after}");
            }
        }
    }
}
