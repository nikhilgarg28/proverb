//! Compare prefix checking to a fresh, complete Core check of each private program.
use super::*;
use proverb_resolve::{PackageSource, resolve};
use proverb_target::{Endian, PointerWidth};
use proverb_types::typed_out::{
    self,
    macro_code::{Expand, Program},
};
use std::sync::atomic::{AtomicUsize, Ordering};

fn shared_declarations(base: &Prelude) {
    let child = Store::over_sealed(base.store.clone());
    let program = c::Program::default().after(&base.program);
    let admitted = base.kernel.prefix(&child, &program).unwrap();
    let types = &admitted.inductives;
    assert!(!types.is_empty());
    assert_eq!(program.inductives.shared_prefix_len(types), types.len());
}

#[test]
fn exact_store_only() {
    let base = prelude().expect("the compiler prelude checks independently");
    let child = Store::over_sealed(base.store.clone());
    shared_declarations(base);
    assert!(base.kernel.prefix(&child, c::prelude()).is_some());
    assert!(base.kernel.prefix(&c::new_store(), c::prelude()).is_none());
    assert!(std::ptr::eq(base, prelude().unwrap()));
}

#[test]
fn every_guest_is_checked_including_edited_and_unplaced_operands() {
    static TRIALS: AtomicUsize = AtomicUsize::new(0);
    fn compare(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        input: &mut Program,
    ) -> Result<Expand, Rejection> {
        assert!(!input.runs.is_empty());
        let check = |prefix| {
            erase_guest(resolved, target, &input.runs, prefix).map_err(|e| (e.reason, e.source))
        };
        let full = check(None);
        static STORED: std::sync::OnceLock<Prelude> = std::sync::OnceLock::new();
        let stored = STORED.get_or_init(|| {
            let image = checked_prelude_image().unwrap();
            assert!(Prelude::restore(&image[..image.len() - 1]).is_none());
            let base = Prelude::restore(&image).unwrap();
            shared_declarations(&base);
            assert_eq!(&base.program, c::prelude());
            base
        });
        assert_eq!(full, check(Some(stored)));
        let shared = check(Some(prelude().unwrap()));
        assert_eq!(full, shared);
        let image = checked_guest_image(resolved, target, &input.runs);
        match &full {
            Ok(erased) => {
                let image = image.unwrap();
                assert_eq!(
                    restore_guest(&image, target, &input.runs).as_ref(),
                    Some(erased)
                );
                assert!(restore_guest(&image, target, &[]).is_none());
                let mut other = target;
                other.endian = Endian::Big;
                assert!(restore_guest(&image, other, &input.runs).is_none());
                assert!(restore_guest(&image[..image.len() - 1], target, &input.runs).is_none());
                let mut trailing = image;
                trailing.push(0);
                assert!(restore_guest(&trailing, target, &input.runs).is_none());
            }
            Err(_) => assert!(image.is_err()),
        }
        let ordinary = crate::macro_code::prepare(resolved, target, input);
        match (&full, &ordinary) {
            (Ok(_), Ok(_)) => {}
            (Err((reason, source)), Err(rejection)) => {
                assert_eq!(reason, &rejection.reason);
                assert_eq!(source, &rejection.source);
                let (_, diagnostic) = source.as_deref().unwrap();
                assert!(
                    diagnostic.message.contains("cannot prove"),
                    "{diagnostic:?}"
                );
            }
            _ => panic!("production preparation disagrees with a full check"),
        }
        TRIALS.fetch_add(1, Ordering::Relaxed);
        ordinary
    }
    let producer = r#"use std::macros::{Struct, Impl};
fn build<T: ?Discard>(s: Struct<T>) -> Impl<T> {
    let n = s.fields.len();
    `impl T { fn metric() -> usize { $(if n == 2usize { n + 7usize } else { 0usize }) } }`
}
macro fn make<S: ?Discard>(s: Struct<S>) -> Impl<S> { build(s) }
"#;
    for target in [
        Target::LITTLE_64,
        Target::new(PointerWidth::W32, Endian::Little),
    ] {
        for (add, placed, valid) in [
            (7, true, true),
            (8, true, true),
            (9, false, false),
            (9, true, false),
            (7, true, true),
        ] {
            let mut code = producer.replace("7usize", &format!("{add}usize"));
            if !valid {
                code = code
                    .replace("if n == 2usize { ", "")
                    .replace(" } else { 0usize }", "");
            }
            if placed {
                code.push_str("#[derive(make)] struct Pair { x: u32, y: bool }\n");
            }
            let resolved = resolve(PackageSource::from_example(&code));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let checked = proverb_types::check_beside_checked_std(&resolved, 1, true, target);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let mut methods = 0;
            let mut failures = 0;
            let start = TRIALS.load(Ordering::Relaxed);
            for (_, tree) in typed_out::emit_all_using(&resolved, &checked, Some(compare)) {
                match tree {
                    Ok(d) => methods += usize::from(d.path_of(d.path).ends_with("::Pair::metric")),
                    Err(e) => {
                        assert!(e.what.contains("elab.hole"), "{}", e.what);
                        failures += 1;
                    }
                }
            }
            assert_eq!(TRIALS.load(Ordering::Relaxed), start + 1);
            assert_eq!(methods, usize::from(valid && placed));
            assert_eq!(failures > 0, !valid);
        }
    }
}

#[test]
fn stored_integer_constants_keep_their_sign_and_full_width() {
    use proverb_erase::IntegerValue::{Signed, Unsigned};
    let values = [
        Signed(i128::MIN),
        Signed(7),
        Unsigned(7),
        Unsigned(u128::MAX),
    ];
    let binary = postcard::to_allocvec(&values).unwrap();
    assert_eq!(
        postcard::from_bytes::<[proverb_erase::IntegerValue; 4]>(&binary).unwrap(),
        values,
    );
    assert_eq!(
        serde_json::to_string(&values).unwrap(),
        format!("[{},7,7,{}]", i128::MIN, u128::MAX),
    );
}
