//! The run of numbers that conditions rule out (`layout.spare.read`), against
//! a count of all 256 numbers of one byte.

use proverb_target::layout::{Bound, Compare, Spare, conditioned};

const COMPARES: [Compare; 6] = [
    Compare::Lt,
    Compare::Le,
    Compare::Gt,
    Compare::Ge,
    Compare::Eq,
    Compare::Ne,
];

fn holds(compare: Compare, x: i32, b: i32) -> bool {
    match compare {
        Compare::Lt => x < b,
        Compare::Le => x <= b,
        Compare::Gt => x > b,
        Compare::Ge => x >= b,
        Compare::Eq => x == b,
        Compare::Ne => x != b,
    }
}

fn counted(signed: bool, conditions: &[(Compare, i32)]) -> Option<Spare> {
    let low = if signed { -128 } else { 0 };
    let kept: Vec<bool> = (low..low + 256)
        .map(|x| conditions.iter().all(|&(c, b)| holds(c, x, b)))
        .collect();
    let mut best = (0, 0);
    for start in 0..256 {
        let run = (0..256).take_while(|i| !kept[(start + i) % 256]).count();
        if run > best.0 {
            best = (run, start);
        }
    }
    let (run, start) = best;
    if run == 0 || run == 256 {
        return None;
    }
    let bits = |at: usize| ((low + (at % 256) as i32) & 255) as u128;
    Spare::new(1, bits(start + run), bits(start + 255))
}

#[test]
fn the_longest_run_is_that_of_a_count() {
    let mut seed = 7u64;
    let mut next = |n: u64| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    let mut some = 0;
    for _ in 0..20_000 {
        let signed = next(2) == 1;
        let low = if signed { -128 } else { 0 };
        let conditions: Vec<(Compare, i32)> = (0..=next(4))
            .map(|_| (COMPARES[next(6) as usize], low - 3 + next(262) as i32))
            .collect();
        let placed: Vec<(Compare, Bound)> = conditions
            .iter()
            .map(|&(c, b)| match b - low {
                ..0 => (c, Bound::Below),
                at @ 0..256 => (c, Bound::At(at as u128)),
                _ => (c, Bound::Above),
            })
            .collect();
        let found = conditioned(1, signed, &placed);
        assert_eq!(
            found,
            counted(signed, &conditions),
            "{signed} {conditions:?}"
        );
        some += usize::from(found.is_some());
    }
    assert!(some > 5_000);
}

#[test]
fn the_widest_numbers_do_not_overflow() {
    let max = u128::MAX;
    let one = |c, b| conditioned(16, false, &[(c, b)]);
    assert_eq!(one(Compare::Ne, Bound::At(0)), Spare::new(16, 1, max));
    assert_eq!(one(Compare::Ne, Bound::At(max)), Spare::new(16, 0, max - 1));
    assert_eq!(one(Compare::Lt, Bound::Above), None);
    assert_eq!(one(Compare::Gt, Bound::At(max)), None);
    assert_eq!(one(Compare::Eq, Bound::At(5)), Spare::new(16, 5, 5));
}
