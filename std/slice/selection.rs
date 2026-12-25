// Compare ranks, without assuming how Rust arranges either partition.
fn main() {
    for input in [
        [23u32, 11, 21, 11, 12],
        [0, 1, 2, 3, 4],
        [42, 41, 32, 22, 11],
        [11; 5],
        [19, 11, 14, 12, 10],
        [u32::MAX, 0, 12, 11, 0],
    ] {
        for n in 1..=input.len() {
            for i in 0..n {
                let mut natural = input;
                let mut descending = input;
                let mut keyed = input;
                let (left, pivot, right) = natural[..n].select_nth_unstable(i);
                let rank = *pivot;
                left.sort_unstable();
                right.sort_unstable();
                let (left, pivot, right) =
                    descending[..n].select_nth_unstable_by(i, |x, y| y.cmp(x));
                let reverse = *pivot;
                left.fill(101);
                *pivot = 102;
                right.fill(103);
                let (_, pivot, _) = keyed[..n].select_nth_unstable_by_key(i, |x| x / 10);
                let key = *pivot / 10;
                // Equal keys may choose different payloads.
                keyed[..n].sort_unstable();
                assert_eq!(keyed, natural);
                print!("select_case {n} {i} {rank} {reverse} {key}");
                for x in [input, natural, descending].into_iter().flatten() {
                    print!(" {x}");
                }
                println!();
            }
        }
    }
}
