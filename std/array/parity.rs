// Oracle for the exclusive and shared two-ended traversal in client.prvb.in.
fn main() {
    let empty: [u32; 0] = [];
    assert_eq!(empty.iter().next(), None);
    let mut a = [5u32, 1, 4];
    let mut iter = a.iter_mut();
    *iter.next().unwrap() = 40;
    *iter.next_back().unwrap() = 2;
    assert_eq!(iter.len(), 1);
    let mut iter = a.iter();
    let front = iter.next().unwrap();
    let back = iter.next_back().unwrap();
    println!("{} {} {} {}", front, back, iter.len(), a.iter().sum::<u32>());
}
