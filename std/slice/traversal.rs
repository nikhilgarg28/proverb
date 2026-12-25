// Every subslice, including the six distinct empty views.
fn main() {
    chunks::<0, 5>();
    chunks::<1, 4>();
    chunks::<2, 3>();
    chunks::<3, 2>();
    chunks::<4, 1>();
    chunks::<5, 0>();
    for lo in 0..=5 {
        for hi in lo..=5 {
            let mut a = [3u32, 5, 7, 11, 13];
            a[lo..hi].reverse();
            println!("{lo} {hi} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4]);
        }
    }
    for n in 0..=3 {
        let mut a = [3u32, 5, 7];
        let last = a[..n].last().copied().unwrap_or_default();
        a[..n].fill(17);
        println!("{n} {last} {} {} {}", a[0], a[1], a[2]);
    }
}

fn chunks<const L: usize, const R: usize>() {
    let mut a = [3u32, 5, 7, 11, 13];
    let (left, rest) = a.split_first_chunk::<L>().unwrap();
    let (prefix, right) = a.split_last_chunk::<R>().unwrap();
    assert_eq!(left, a.first_chunk::<L>().unwrap());
    assert_eq!(right, a.last_chunk::<R>().unwrap());
    assert_eq!(left, prefix);
    assert_eq!(right, rest);
    a.first_chunk_mut::<L>().unwrap().reverse();
    println!("0 {L} {R} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4]);
    a = [3, 5, 7, 11, 13];
    a.last_chunk_mut::<R>().unwrap().reverse();
    println!("1 {L} {R} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4]);
    a = [3, 5, 7, 11, 13];
    let (x, y) = a.split_first_chunk_mut::<L>().unwrap();
    x.fill(1);
    y.fill(2);
    println!("2 {L} {R} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4]);
    a = [3, 5, 7, 11, 13];
    let (x, y) = a.split_last_chunk_mut::<R>().unwrap();
    x.reverse();
    y.reverse();
    println!("3 {L} {R} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4]);
}
