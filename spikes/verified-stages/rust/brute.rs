//! Runs the generated resolver on every program of up to `max` tokens (7,
//! or the argument) and compares it with a direct, slow reading of the
//! specification. Prints the numbers `stage/brute.c` and `lean/Eval.lean`
//! print.
#![forbid(unsafe_code)]

mod scopes {
    include!("generated/scopes.rs");

    pub fn lookup(kinds: &[u32], names: &[u32], i: usize, name: u32) -> Option<usize> {
        resolve(kinds, names, i, name)
    }
}

/// How many blocks are open before each token.
fn levels(kinds: &[u32]) -> Vec<i64> {
    let mut out = vec![0];
    for (x, kind) in kinds.iter().enumerate() {
        out.push(out[x] + i64::from(*kind == 1) - i64::from(*kind == 2));
    }
    out
}

fn main() {
    let max: usize = std::env::args()
        .nth(1)
        .map_or(7, |n| n.parse().expect("a number"));
    const TOKENS: [(u32, u32); 5] = [(1, 0), (2, 0), (3, 7), (3, 8), (4, 7)];
    let (mut lookups, mut found, mut hash) = (0u64, 0u64, 7u64);
    for len in 0..=max {
        for code in 0..5usize.pow(len as u32) {
            let program: Vec<_> = (0..len)
                .map(|x| TOKENS[code / 5usize.pow(x as u32) % 5])
                .collect();
            let (kinds, names): (Vec<u32>, Vec<u32>) = program.into_iter().unzip();
            let levels = levels(&kinds);
            for i in 0..=len {
                for name in 7..=8 {
                    let visible = |&j: &usize| {
                        kinds[j] == 3
                            && names[j] == name
                            && levels[j..=i].iter().all(|l| *l >= levels[j])
                    };
                    let want = (0..i).rev().find(visible);
                    let got = scopes::lookup(&kinds, &names, i, name);
                    assert_eq!(got, want, "{kinds:?} {names:?} at {i}, name {name}");
                    lookups += 1;
                    found += u64::from(got.is_some());
                    hash = hash
                        .wrapping_mul(31)
                        .wrapping_add(got.map_or(0, |j| j as u64 + 1));
                }
            }
        }
    }
    println!("{lookups} lookups, {found} found a declaration, hash {hash}");
}
