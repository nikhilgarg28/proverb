use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;
#[test]
fn probe() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    if resolved.errors() > 0 { println!("RESOLVE:\n{}", resolved.render()); return; }
    let checked = check_with_locals(&resolved, 1);
    println!("TYPES:\n{}", checked.render(&resolved));
}
