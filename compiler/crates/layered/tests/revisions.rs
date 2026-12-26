use proverb_layered::LayeredVec;

#[test]
fn divergent_forks_match_a_dense_diff_and_require_the_same_prefix() {
    let prefix = || {
        let mut base = LayeredVec::from(vec![1, 2, 3]);
        base.freeze();
        base
    };
    let base = prefix();
    for n in [0, 1, 32, 33, 1024, 1025, 32769] {
        let client = |prefix| {
            let mut v = LayeredVec::from(vec![0; n]).after(prefix);
            v.share_clients();
            v
        };
        let a = client(&base);
        let mut b = a.clone();
        let mut c = a.clone();
        assert_eq!(a.client_changes(&client(&prefix())), None);
        if n == 0 {
            // An empty tail stays dense. All rows of another one are new to it.
            assert!(!a.shared_clients());
            assert_eq!(b.client_changes(&c), Some(vec![]));
            c.extend([4, 5]);
            assert_eq!(b.client_changes(&c), Some(vec![3, 4]));
            assert_eq!(c.client_changes(&b), Some(vec![3, 4]));
            continue;
        }
        for i in (3..n + 3).step_by(31) {
            b[i] = i;
        }
        for i in (3..n + 3).step_by(17) {
            c[i] = i;
        }
        let expected = (3..n + 3)
            .filter(|i| (i - 3).is_multiple_of(31) ^ (i - 3).is_multiple_of(17))
            .collect::<Vec<_>>();
        assert_eq!(b.client_changes(&c).unwrap(), expected);
        assert_eq!(c.client_changes(&b).unwrap(), expected);
        // A table stays shared as it grows and shrinks. The rows that only
        // one of them has differ too.
        c.push(0);
        let longer: Vec<_> = expected.iter().copied().chain([n + 3]).collect();
        assert_eq!(b.client_changes(&c).unwrap(), longer);
        assert_eq!(c.client_changes(&b).unwrap(), longer);
        c.swap_remove(n + 3);
        assert_eq!(c.client_changes(&b).unwrap(), expected);
    }
}
