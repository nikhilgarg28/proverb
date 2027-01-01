use proverb_resolve::{PackageSource, resolve};
fn errors(s: &str) -> String {
    let r = resolve(PackageSource::from_example(s));
    assert_eq!(r.errors(), 0, "{}", r.render());
    proverb_types::check(&r, 1).render(&r)
}

fn report(name: &str) -> String {
    let path = format!("../../../litmus-packages/blanket/{name}.reject.json");
    let case: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    errors(case["files"]["app/src/lib.prvb"].as_str().unwrap())
}

#[test]
fn explain_blanket_failures() {
    for (name, code, why) in [
        ("bounds", "P0235", "impl<I: Iter> IntoIter for I"),
        ("law-cycle", "P0236", "`B` requires `A` requires `B`"),
        (
            "missing",
            "P0225",
            "the implementation of `B` requires `U: A`",
        ),
        ("super-missing", "P0225", "requires `u32: A`"),
        ("model", "P0238", "a blanket implementation of `Model`"),
        (
            "const-overlap",
            "P0235",
            "overlapping implementations of `Tag`",
        ),
        ("ambiguous", "P0219", "2 methods named `count`"),
    ] {
        let text = report(name);
        assert!(text.contains(code) && text.contains(why), "{name}: {text}");
        assert_eq!(text.matches("error[").count(), 1, "{name}: {text}");
    }
    assert!(report("bounds").contains("impl<T> IntoIter for Bag<T>"));
}

#[test]
fn separate_cycles_terminate() {
    let text = errors(
        "trait A {} trait B {} trait C: A + B {} impl<T:A> A for T {} impl<T:B> B for T {} impl C for u8 {}",
    );
    assert!(text.contains("P0236"), "{text}");
}

#[test]
fn blanket_bounds_point_to_the_other_parameter() {
    for (name, location, bound) in [
        ("other-parameter", ":3:12", "X: A"),
        ("swap", ":3:32", "U: From<T>"),
    ] {
        let text = report(name);
        assert!(
            text.contains("error[P0236]")
                && text.contains("bounds only on `T`, the implemented parameter"),
            "{text}"
        );
        assert!(
            text.contains(location)
                && text.contains(&format!("the bound `{bound}` is on a different type")),
            "{text}"
        );
        assert!(!text.contains("more often"), "{text}");
    }
}
