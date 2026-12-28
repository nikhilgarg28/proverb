//! Binding checks for a fixed expression template, before placement.
use proverb_resolve::{PackageSource, codes, resolve};

const EXAMPLE: &str = r#"// file: dep/lib.prvb
pub struct Expr<T> {}
fn clamp(n: u32) -> u32 { n }
pub macro fn checked(e: Expr<u32>) -> Expr<u32> { `clamp($e)` }
// file: app/lib.prvb
use dep::checked;
fn clamp(n: bool) -> bool { n }
fn f(e: u32) -> u32 { checked!(e) }
"#;

#[test]
fn the_template_and_argument_resolve_in_their_own_packages() {
    let resolved = resolve(PackageSource::from_example(EXAMPLE));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let names = resolved.dump();
    assert!(names.contains("clamp = function dep::clamp"), "{names}");
    assert!(!names.contains("clamp = function app::clamp"), "{names}");
    assert_eq!(
        names.matches("checked = macro dep::checked").count(),
        2,
        "{names}"
    );
    assert_eq!(names.matches("e = parameter at").count(), 2, "{names}");
}

#[test]
fn visibility_names_and_namespace_are_checked_before_placement() {
    for (old, new, code) in [
        ("pub macro", "macro", codes::NOT_VISIBLE),
        ("$e", "$missing", codes::UNRESOLVED),
        (
            "fn clamp(n: u32)",
            "fn checked(n: u32) -> u32 { n }\nfn clamp(n: u32)",
            codes::DECLARED_TWICE,
        ),
    ] {
        let text = EXAMPLE.replace(old, new);
        let resolved = resolve(PackageSource::from_example(&text));
        let errors: Vec<_> = resolved
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .map(|d| d.code)
            .collect();
        assert_eq!(errors, [code], "{text}\n{}", resolved.render());
    }
}
