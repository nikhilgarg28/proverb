//! The forms of Core the library file holds read back as written: the file
//! is MessagePack with field names, and a form that skips empty fields must
//! say how many it writes.
use proverb_core::chapter13 as c;

fn round_trip<T>(st: &mut proverb_store::terms::Store, v: &T)
where
    T: serde::Serialize + serde::de::DeserializeOwned + std::fmt::Debug + PartialEq,
{
    let mut bytes = Vec::new();
    c::terms::with_store(st, || rmp_serde::encode::write_named(&mut bytes, v)).unwrap();
    let back: T = c::terms::with_store(st, || rmp_serde::from_slice(&bytes)).unwrap();
    assert_eq!(&back, v);
}

#[test]
fn bounds_read_back_with_any_fields_present() {
    let u32_ty = c::Ty::Int {
        width: 32,
        signed: false,
        size: false,
    };
    let st = &mut c::new_store();
    let key = c::tree::id(st, &c::TmTree::Var { x: "k".into() });
    for (args, indices) in [
        (vec![], vec![]),
        (vec![u32_ty.clone()], vec![]),
        (vec![], vec![key]),
        (vec![u32_ty], vec![key]),
    ] {
        round_trip(
            st,
            &c::Bound {
                r#trait: "T".into(),
                args,
                indices,
            },
        );
    }
}
