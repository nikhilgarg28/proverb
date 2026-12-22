fn windows<const N: usize>() {
    for lo in 0..=5 - N {
        let hi = lo + N;
        let mut a = [3u32, 5, 7, 11, 13];
        let view: &[u32; N] = (&a[lo..hi]).try_into().unwrap();
        let first = view.first().copied().unwrap_or(0);
        let view: &mut [u32; N] = (&mut a[lo..hi]).try_into().unwrap();
        view.fill(37);
        let [p, q, r, s, t] = a;
        println!("fixed_case<{N}> {lo} {hi} {first} {p} {q} {r} {s} {t}");
    }
}

fn main() {
    windows::<0>();
    windows::<1>();
    windows::<2>();
    windows::<3>();
    windows::<4>();
    windows::<5>();
}
