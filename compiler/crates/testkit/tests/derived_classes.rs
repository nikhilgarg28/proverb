//! A class written in `#[derive(..)]` is read by every stage that needs it
//! (RFC 0004). Each program here means something else if the class is lost.
use proverb_resolve::{PackageSource, resolve};

/// Whether the front end and the core accept a one-file program, and the
/// first complaint if not.
fn verdict(source: &str) -> Result<(), String> {
    let text = format!("// file: app/main.prvb\n{source}");
    let resolved = resolve(PackageSource::from_example(&text));
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let checked = proverb_types::check_with_locals(&resolved, 1);
    if checked.errors() != 0 {
        return Err(checked.render(&resolved));
    }
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    if !lowered.diags.is_empty() {
        return Err(lowered.render(&resolved));
    }
    match proverb_elab::check_core(&resolved, &lowered) {
        None => Ok(()),
        Some(e) => Err(format!("{e:?}")),
    }
}

const TWICE: &str = "struct Point { x: u32, y: u32 }
fn first(p: Point) -> u32 { p.x }
fn twice(p: Point) -> u32 { first(p) + first(p) }
";

#[test]
fn a_derived_copy_value_is_used_twice() {
    verdict(&format!("#[derive(Copy)]\n{TWICE}")).unwrap();
    let moved = verdict(TWICE).unwrap_err();
    assert!(moved.contains("not whole"), "{moved}");
}

const TICKET: &str = "struct Ticket { id: u32 }
fn lose(t: Ticket) { }
";

#[test]
fn a_derived_linear_value_is_not_dropped() {
    let kept = verdict(&format!("#[derive(!Discard)]\n{TICKET}")).unwrap_err();
    assert!(kept.contains("cannot be discarded"), "{kept}");
    verdict(TICKET).unwrap();
}

#[test]
fn a_derived_logical_type_is_the_type_of_a_logical_parameter() {
    let edge = "struct Edge<g: GraphId> { to: u32, same: @(g === g) }\n";
    let resolved = |source: String| {
        let text = format!("// file: app/main.prvb\n{source}");
        resolve(PackageSource::from_example(&text))
    };
    let logical = resolved(format!(
        "#[derive(Logical)]\nstruct GraphId {{ n: Nat }}\n{edge}"
    ));
    assert_eq!(logical.errors(), 0, "{}", logical.render());
    // Without the class `g` is a type parameter, and is no value to compare.
    let runtime = resolved(format!("struct GraphId {{ n: u32 }}\n{edge}"));
    assert!(
        runtime.render().contains("nothing named `g`"),
        "{}",
        runtime.render()
    );
}
