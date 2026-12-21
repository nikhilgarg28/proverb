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
            // Empty tails stay dense and take the ordinary comparison path.
            assert!(!a.shared_clients());
            assert_eq!(b.client_changes(&c), None);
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
        c.push(0);
        c.share_clients();
        assert_eq!(b.client_changes(&c), None);
    }
}
