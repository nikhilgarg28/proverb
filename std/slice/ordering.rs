// Include both ends of the slice, equal elements and distinct elements
// with equal keys. The final cell outside a short view must stay untouched.
fn main() {
    for a in [
        [23u32, 11, 21, 11, 12],
        [0, 1, 2, 3, 4],
        [42, 41, 32, 22, 11],
        [11; 5],
        [19, 11, 14, 12, 10],
        [u32::MAX, 0, 12, 11, 0],
    ] {
        for n in 0..=a.len() {
            let mut asc = a;
            let mut desc = a;
            let mut keys = a;
            let sorted = a[..n].is_sorted();
            let by = a[..n].is_sorted_by(|x, y| x <= y);
            let by_key = a[..n].is_sorted_by_key(|x| x / 10);
            asc[..n].sort();
            desc[..n].sort_by(|a, b| b.cmp(a));
            keys[..n].sort_by_key(|x| x / 10);
            // Proverb promises the last duplicate. Rust binary_search may
            // choose any equal entry, so check that extra guarantee directly.
            let last = asc[..n].iter().rposition(|v| *v == a[0]).unwrap_or(0);
            print!("order_case {n} {sorted} {by} {by_key} {last}");
            for v in [a, asc, desc, keys].into_iter().flatten() {
                print!(" {v}");
            }
            println!();
        }
    }
    let a = [1u32, 11, 11, 14, 32];
    for n in 0..=a.len() {
        let s = &a[..n];
        for x in [0, 1, 2, 10, 11, 12, 14, 31, 32, 33, u32::MAX] {
            let cut = s.partition_point(|v| *v < x);
            print!("search_order_case {n} {x} {cut}");
            for result in [
                s.binary_search(&x),
                s.binary_search_by(|v| v.cmp(&x)),
                s.binary_search_by_key(&(x / 10), |v| v / 10),
            ] {
                match result {
                    Ok(i) => print!(" true {i}"),
                    Err(i) => print!(" false {i}"),
                }
            }
            println!();
        }
    }
}
