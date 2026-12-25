// Keep the first two mutable references live while advancing to the end.
fn main() {
    for lo in 0..=4 {
        for hi in lo..=4 {
            let mut a = [3u32, 7, 11, 19];
            let it = a[lo..hi].iter_mut();
            let mut it = it.into_slice().iter_mut();
            let first = it.next();
            let second = it.next();
            let mut it = it.into_slice().iter_mut();
            for x in it.by_ref() {
                *x = 13;
            }
            assert!(it.next().is_none());
            assert!(it.into_slice().is_empty());
            if let Some(x) = second {
                *x = 17;
            }
            if let Some(x) = first {
                *x = 25;
            }
            assert!(a.get(hi..5).is_none());
            let Some(selected) = a.get(lo..hi) else {
                return;
            };
            let total: u32 = selected.iter().sum();
            let mut cursor = a.iter();
            for _ in 0..lo {
                cursor.next();
            }
            let remaining = cursor.as_slice();
            cursor.next();
            let suffix_total: u32 = remaining.iter().sum();
            let [p, q, r, s] = a;
            println!("{lo} {hi} {p} {q} {r} {s} {total} {suffix_total}");
        }
    }
}
