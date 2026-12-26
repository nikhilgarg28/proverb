// Compare entire backing arrays, including the guards around the view.
fn main() {
    for i in 0..3 {
        for j in 0..3 {
            move_case(0, i, j);
        }
    }
    for i in 0..=3 {
        move_case(1, i, 0);
        move_case(2, i, 0);
    }
    for op in 3..=5 {
        move_case(op, 0, 0);
    }
    let seed = [3u32, 5, 7, 11, 13];
    for lo in 0..=5 {
        for hi in lo..=5 {
            let mut a = seed;
            let mut b = [17, 19, 23, 29, 31];
            a[lo..hi].swap_with_slice(&mut b[lo..hi]);
            let [p, q, r, s, t] = a;
            let [u, v, w, x, y] = b;
            println!("swap_case {lo} {hi} {p} {q} {r} {s} {t} {u} {v} {w} {x} {y}");
            let mut a = seed;
            a[lo..hi].reverse();
            let [p, q, r, s, t] = a;
            println!("reverse_case {lo} {hi} {p} {q} {r} {s} {t}");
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

fn move_case(op: usize, i: usize, j: usize) {
    struct Parcel(u32);
    let mut a = [Parcel(7), Parcel(3), Parcel(5)];
    match op {
        0 => a.swap(i, j),
        1 => a.rotate_left(i),
        2 => a.rotate_right(i),
        3 => a.reverse(),
        4 => a.sort_by(|x, y| x.0.cmp(&y.0)),
        _ => a.sort_unstable_by(|x, y| x.0.cmp(&y.0)),
    }
    let [Parcel(p), Parcel(q), Parcel(r)] = a;
    println!("move_case {op} {i} {j} {p} {q} {r}");
}
