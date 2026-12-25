// Each case starts fresh. Compare all five cells, including both guards.
fn main() {
    // Endpoint splits on a nonempty subslice, then ordinary indexed writes.
    let mut values = [97u32, 11, 22, 33, 99];
    let s = &mut values[1..4];
    if let Some((head, tail)) = s.split_first_mut() {
        *head = 51;
        if let Some(x) = tail.first_mut() {
            *x = 52;
        }
    }
    if let Some((last, rest)) = s.split_last_mut() {
        *last = 53;
        if let Some(x) = rest.last_mut() {
            *x = 54;
        }
    }
    let [a, b, c, d, e] = values;
    println!("{a} {b} {c} {d} {e}");
    for i in 0..=4 {
        let mut data = [97u32, 11, 22, 33, 99];
        let s = &mut data[1..4];
        let old = if let Some(x) = s.get_mut(i) {
            let old = std::mem::replace(x, 61);
            *x = 62;
            old
        } else {
            0
        };
        let ok = if let Some(x) = s.get_mut(i) {
            *x = 63;
            true
        } else {
            false
        };
        let [a, b, c, d, e] = data;
        println!("{i} {old} {ok} {a} {b} {c} {d} {e}");
    }
    for i in 0..3 {
        for j in 0..3 {
            let mut data = [97u32, 11, 22, 33, 99];
            data[1..4].swap(i, j);
            let [a, b, c, d, e] = data;
            println!("{i} {j} {a} {b} {c} {d} {e}");
        }
    }
    // A second index identifies a cell that must survive the loan.
    for i in 0..3 {
        for j in 0..3 {
            if i == j {
                continue;
            }
            let mut data = [97u32, 11, 22, 33, 99];
            let cell = &mut data[1..4][i];
            let old = *cell;
            *cell = 71;
            *cell = 72;
            let [a, b, c, d, e] = data;
            println!("{i} {j} {old} {a} {b} {c} {d} {e}");
        }
    }
    for lo in 1..=4 {
        for hi in lo..=4 {
            for mid in 0..=hi - lo + 1 {
                let mut data = [97u32, 11, 22, 33, 99];
                let s = &mut data[lo..hi];
                let valid = if let Some((a, b)) = s.split_at_mut_checked(mid) {
                    if let Some(x) = a.last_mut() {
                        *x = 41;
                    }
                    if let Some(x) = b.first_mut() {
                        *x = 42;
                    }
                    true
                } else {
                    false
                };
                let [a, b, c, d, e] = data;
                println!("{lo} {hi} {mid} {valid} {a} {b} {c} {d} {e}");
            }
        }
    }
    struct Parcel(u32);
    for i in 0..3 {
        let mut data = [Parcel(11), Parcel(22), Parcel(33)];
        let old = std::mem::replace(&mut data[i], Parcel(67));
        let [Parcel(a), Parcel(b), Parcel(c)] = data;
        println!("{i} {} {a} {b} {c}", old.0);
    }
}
