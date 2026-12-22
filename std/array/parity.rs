// Oracle for the exclusive and shared two-ended traversal in client.prvb.in.
fn same<T, const N: usize>(a: &[T; N]) -> &[T; N] {
    a
}

fn forward<const M: usize>(a: &[u32; M]) -> &[u32; M] {
    same(a)
}

fn main() {
    let empty: [u32; 0] = [];
    assert_eq!(same(&empty).iter().next(), None);
    let pair = forward(&[5, 6]);
    let triple = same::<u32, 3>(&[7, 8, 9]);
    println!("{} {}", pair[1], triple[2]);
    let mut a = [5u32, 1, 4];
    let mut iter = a.iter_mut();
    *iter.next().unwrap() = 40;
    *iter.next_back().unwrap() = 2;
    assert_eq!(iter.len(), 1);
    let mut iter = a.iter();
    let front = iter.next().unwrap();
    let back = iter.next_back().unwrap();
    println!(
        "{} {} {} {}",
        front,
        back,
        iter.len(),
        a.iter().sum::<u32>()
    );
}
