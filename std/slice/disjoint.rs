fn run(kind: usize, i: usize, j: usize, k: usize, l: usize) {
    let mut data = [91u32, 3, 5, 7, 93];
    let s = &mut data[1..4];
    match kind {
        0 => {
            let (left, rest) = s.split_at_mut(i);
            let (pivot, right) = rest.split_first_mut().unwrap();
            left.fill(11);
            *pivot = 13;
            right.fill(17);
        }
        1 => {
            let (prefix, right) = s.split_at_mut(j);
            let (left, middle) = prefix.split_at_mut(i);
            left.fill(11);
            middle.fill(13);
            right.fill(17);
        }
        2 => {
            let [x, y] = s.get_disjoint_mut([i, j]).unwrap();
            *x = 11;
            *y = 13;
        }
        3 => {
            let [x, y, z] = s.get_disjoint_mut([i, j, k]).unwrap();
            *x = 11;
            *y = 13;
            *z = 17;
        }
        4 => {
            let [a, b] = s.get_disjoint_mut([i..j, k..l]).unwrap();
            a.fill(11);
            b.fill(13);
        }
        _ => {
            let [x, a] = s.get_disjoint_mut([i..i + 1, j..k]).unwrap();
            x[0] = 11;
            a.fill(13);
        }
    }
    let [p, q, r, t, u] = data;
    println!("separate {kind} {i} {j} {k} {l} {p} {q} {r} {t} {u}");
}

fn main() {
    for i in 0..3 {
        run(0, i, 0, 0, 0);
        for j in 0..3 {
            if i != j {
                run(2, i, j, 0, 0);
                run(3, i, j, 3 - i - j, 0);
            }
        }
        for j in 0..=3 {
            for k in j..=3 {
                if i < j || k <= i {
                    run(5, i, j, k, 0);
                }
            }
        }
    }
    for i in 0..=3 {
        for j in i..=3 {
            run(1, i, j, 0, 0);
            for k in 0..=3 {
                for l in k..=3 {
                    if j <= k || l <= i {
                        run(4, i, j, k, l);
                    }
                }
            }
        }
    }
}
