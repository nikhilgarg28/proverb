//! Draft RFC 0244, through elaboration and the independent kernel.
use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

#[test]
fn blanket() {
    let st = &mut c::new_store();
    let r = resolve(PackageSource::from_example("fn main() {}"));
    let t = check_with_locals(&r, 1);
    assert_eq!(t.errors(), 0, "{}", t.render(&r));
    let (library, view, _) = std_library(st, &r, &t, 1).unwrap();
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();
    let mut bad = vec![];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let mut cases = vec![(
        "bound-method.accept".to_string(),
        std::fs::read_to_string(root.join("litmus/blanket/bound-method.accept.prvb")).unwrap(),
    )];
    cases.push(("derived-super.accept".into(),
        "trait Count { fn count(&self) -> u32; } derive impl<T> Count for T { fn count(&self) -> u32 { 1u32 } } trait Two: Count {} impl Two for u32 {} fn read<T: Count>(x: &T) -> u32 { x.count() } fn test() -> u32 { let x=0u32; read<u32>(&x) }".into()));
    for file in std::fs::read_dir(root.join("litmus-packages/blanket")).unwrap() {
        let path = file.unwrap().path();
        let case: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let files = case["files"].as_object().unwrap();
        if files.len() != 2 {
            continue;
        }
        let src = files["app/src/lib.prvb"].as_str().unwrap();

        cases.push((
            path.file_stem().unwrap().to_str().unwrap().to_string(),
            src.to_string(),
        ));
    }
    cases.sort();
    for (name, src) in cases {
        let r = resolve(PackageSource::from_example(&src));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let t = check_with_locals(&r, 1);
        let result = if t.errors() != 0 {
            Err(t.render(&r))
        } else {
            chapter13_program_after(st, &r, &t, &view, &library)
                .map_err(|e| format!("ELAB {}", e.why))
                .and_then(|(p, _)| {
                    c::check::check_program_over(st, &p, Some(&FactSearch), &kernel)
                        .map(|_| ())
                        .map_err(|e| format!("CORE {e}"))
                })
        };
        let correct = match &result {
            Ok(()) => name.ends_with(".accept"),
            Err(msg) if name == "law-body.reject" => {
                msg.starts_with("ELAB") && msg.contains("depends on itself")
            }
            Err(msg) if name == "law-associated.reject" => {
                msg.starts_with("ELAB")
                    && msg.contains("a bound on something other than a type parameter")
            }
            Err(_) => name.ends_with(".reject") && t.errors() != 0,
        };
        if !correct {
            bad.push((name, result));
        }
    }
    assert!(bad.is_empty(), "{bad:?}");
}
