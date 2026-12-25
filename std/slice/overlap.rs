fn main() {
    for count in 0..=5 {
        for src in 0..=5 - count {
            for dst in 0..=5 - count {
                let mut a = [3u32, 5, 7, 11, 13];
                a.copy_within(src..src + count, dst);
                let [p, q, r, s, t] = a;
                println!("move_case {src} {count} {dst} {p} {q} {r} {s} {t}");
            }
        }
    }
}
