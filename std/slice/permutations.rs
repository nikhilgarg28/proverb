// Compare entire backing arrays, including the guards around the view.
fn main() {
    let seed = [3u32, 5, 7, 11, 13];
    for lo in 0..=5 {
        for hi in lo..=5 {
            let mut a = seed;
            let mut b = [17, 19, 23, 29, 31];
            a[lo..hi].swap_with_slice(&mut b[lo..hi]);
            let [p, q, r, s, t] = a;
            let [u, v, w, x, y] = b;
            println!("swap_case {lo} {hi} {p} {q} {r} {s} {t} {u} {v} {w} {x} {y}");
            for k in 0..=hi - lo {
                for left in [true, false] {
                    let mut a = seed;
                    if left {
                        a[lo..hi].rotate_left(k);
                    } else {
                        a[lo..hi].rotate_right(k);
                    }
                    let [p, q, r, s, t] = a;
                    println!("rotation_case {lo} {hi} {k} {left} {p} {q} {r} {s} {t}");
                }
            }
        }
    }
    struct Parcel(u32);
    for lo in 0..=2 {
        for hi in lo..=2 {
            let mut a = [Parcel(3), Parcel(5)];
            let mut b = [Parcel(7), Parcel(11)];
            a[lo..hi].swap_with_slice(&mut b[lo..hi]);
            let [Parcel(p), Parcel(q)] = a;
            let [Parcel(r), Parcel(s)] = b;
            println!("owned_swap {lo} {hi} {p} {q} {r} {s}");
        }
    }
}
