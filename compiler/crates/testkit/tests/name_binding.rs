//! Source identities and scopes survive core lowering and both backends.
use proverb_resolve::{PackageSource, resolve};

#[test]
fn aliases_namespaces_and_private_helpers_execute_by_declaration_identity() {
    let source = r#"
// file: app/main.prvb
use geometry::{Point as P, offset as delta};
fn main() -> u32 {
    let value = tail();
    fn helper() -> u32 { 4 }
    let unused = { 0 };
    fn tail() -> u32 { helper() }
    let p: P = P(value + delta());
    let again = p;
    again.x + p.x + first() + second()
}
// file: app/a.prvb
fn helper() -> u32 { 10 }
pub(mod) fn first() -> u32 { helper() }
// file: app/b.prvb
fn helper() -> u32 { 20 }
pub(mod) fn second() -> u32 { helper() }
// file: geometry/main.prvb
use std::marker::{Copy as Duplicable};
#[derive(Duplicable)]
pub struct Point { pub x: u32 }
pub fn Point(x: u32) -> Point { Point { x } }
pub fn offset() -> u32 { 3 }
"#;
    let resolved = resolve(PackageSource::from_example(source.trim_start()));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    assert!(proverb_elab::check_core(&resolved, &lowered).is_none());
    assert_eq!(
        proverb_testkit::run_program(&lowered.program, true, true)
            .unwrap()
            .trim(),
        "returns 44"
    );
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        for optimized in [false, true] {
            assert_eq!(
                proverb_testkit::run_cranelift(&lowered.program, optimized)
                    .unwrap()
                    .trim(),
                "returns 44"
            );
        }
    }
}
