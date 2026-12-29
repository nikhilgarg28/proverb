//! What the contracts of std do not let a caller do.
//!
//! Every function in `tests/std-refusals/` asks std for more than it gives:
//! it skips a condition, claims a result that is too strong, or lets a
//! borrow leave the block that lends it. Each is checked alone, next to
//! the file's imports and types, because the compiler stops at the first
//! function it cannot prove. It must be refused with the code its one
//! `//~ error[Pnnnn]` mark names, on that line, and with nothing else.

use std::fs;
use std::path::Path;

use proverb_syntax::{Kind, parse};
use proverb_testkit::litmus::{marks, report};

/// A file's functions: the name of each, and the file without the others.
/// Their text is blanked, so that every line keeps its number.
fn alone(text: &str) -> Vec<(String, String)> {
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "the file must parse");
    let functions: Vec<_> = parsed
        .tree
        .root()
        .declarations()
        .filter(|item| item.kind() == Kind::FnItem)
        .collect();
    functions
        .iter()
        .map(|kept| {
            let mut bytes = text.as_bytes().to_vec();
            for other in functions.iter().filter(|f| f.index() != kept.index()) {
                let span = other.span();
                for byte in &mut bytes[span.start as usize..span.end as usize] {
                    if *byte != b'\n' {
                        *byte = b' ';
                    }
                }
            }
            let name = kept.child(Kind::Ident).unwrap().text(text);
            (name.to_string(), String::from_utf8(bytes).unwrap())
        })
        .collect()
}

/// Why the program is not refused as its one mark says, if it is not.
fn wrong(program: &str) -> Option<String> {
    let marks = marks(program);
    let [(code, line)] = &marks[..] else {
        return Some(format!("has {} marks, not one", marks.len()));
    };
    let report = report(program);
    let errors: Vec<_> = report.all().collect();
    match errors[..] {
        [] => Some("is accepted".into()),
        [error] if error.code == *code && error.line == Some(*line) => None,
        _ => {
            let rendered: String = errors.iter().map(|e| e.rendered.as_str()).collect();
            Some(format!(
                "is not refused by one {code} on line {line}:\n{rendered}"
            ))
        }
    }
}

fn each_is_refused(file: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/std-refusals")
        .join(file);
    let functions = alone(&fs::read_to_string(path).unwrap());
    assert!(!functions.is_empty(), "{file} has no functions");
    let failures: String = functions
        .iter()
        .filter_map(|(name, program)| Some(format!("{file}: `{name}` {}\n", wrong(program)?)))
        .collect();
    assert!(failures.is_empty(), "{failures}");
}

#[test]
fn slices_refuse_what_their_contracts_exclude() {
    each_is_refused("slices.prvb");
}

#[test]
fn results_require_variant_and_discard_evidence() {
    each_is_refused("results.prvb");
}

#[test]
fn arrays_refuse_what_their_contracts_exclude() {
    each_is_refused("arrays.prvb");
}

#[test]
fn borrows_do_not_leave_the_block_that_lends_them() {
    each_is_refused("escapes.prvb");
}

#[test]
fn cloning_preserves_neither_storage_identity_nor_a_right_to_escape() {
    each_is_refused("cow.prvb");
}

#[test]
fn a_memory_cell_keeps_the_exact_type_of_its_value() {
    each_is_refused("records.prvb");
}

#[test]
fn a_function_that_should_not_pass_fails_this_test() {
    let text = "\
fn in_bounds(s: &[u32]) needs(@(0 < s.len())) {
    let _x = s[0]; //~ error[P0312]
}

fn out_of_bounds(s: &[u32]) {
    let _x = s[0]; //~ error[P0312]
}

fn on_another_line(s: &[u32]) {
    //~ error[P0312]
    let _x = s[0];
}

fn unmarked(s: &[u32]) {
    let _x = s[0];
}
";
    let found: Vec<_> = alone(text)
        .into_iter()
        .map(|(name, program)| {
            let problem = wrong(&program);
            let first = problem.map(|p| p.lines().next().unwrap().to_string());
            (name, first)
        })
        .collect();
    let expected = [
        ("in_bounds", Some("is accepted")),
        ("out_of_bounds", None),
        (
            "on_another_line",
            Some("is not refused by one P0312 on line 10:"),
        ),
        ("unmarked", Some("has 0 marks, not one")),
    ]
    .map(|(name, problem)| (name.to_string(), problem.map(str::to_string)));
    assert_eq!(found, expected);
}

#[test]
fn hash_must_feed_the_declared_trace() {
    let program = include_str!("std-refusals/hash.prvb");
    if let Some(failure) = wrong(program) {
        panic!("inconsistent hash implementation {failure}");
    }
}

#[test]
fn equivalent_keys_cannot_trace_an_ignored_field() {
    // The write now agrees with the trace. Only the equality law should fail.
    let program = include_str!("std-refusals/hash.prvb")
        .replace(" //~ error[P0312]", "")
        .replace("List::Cons(x.id,", "List::Cons(x.ignored,")
        .replace(
            "g.search(names!(Self::trace))",
            "g.search(names!(Self::trace)) //~ error[P0312]",
        );
    if let Some(failure) = wrong(&program) {
        panic!("hash of ignored field {failure}");
    }
}

#[test]
fn narrowing_needs_the_bound_or_abort_authority() {
    each_is_refused("convert.prvb");
}

#[test]
fn borrowing_neither_splits_nor_collapses_keys() {
    let source = include_str!("source-runs/borrow.prvb");
    let proof = "g.search(names!(Self::view))";
    let marked = format!("{proof} //~ error[P0312]");
    // Returning ignored instead of id splits equal keys. Mapping every
    // model to zero preserves equality but cannot reflect it.
    let split = source
        .replace("x.id", "x.ignored")
        .replace("&self.id", "&self.ignored")
        .replacen(proof, &marked, 1);
    let (before, after) = source.rsplit_once(proof).unwrap();
    let collapse = format!("{before}{marked}{after}").replace("x.id", "0");
    for (law, program) in [("preserves", split), ("reflects", collapse)] {
        if let Some(failure) = wrong(&program) {
            panic!("{law} {failure}");
        }
    }
}

#[test]
fn equality_requires_a_borrow_law_even_without_a_lookup() {
    let (key, _) = include_str!("source-runs/borrow.prvb")
        .split_once("    logic fn preserves(")
        .unwrap();
    let program = format!("{key}}}").replace(
        "impl Borrow<u32> for Key {",
        "impl Borrow<u32> for Key { //~ error[P0225]",
    );
    if let Some(failure) = wrong(&program) {
        panic!("missing equality methods {failure}");
    }
}

#[test]
fn borrowing_alone_does_not_supply_the_trace_law() {
    let program = "
use std::borrow::Borrow;
use std::hash::Hash;
use std::logical::ModelOf;

logic fn separate<K: Borrow<u32>>(x: ModelOf<K>) {
    let _h = <K as Borrow<u32>>::preserves_trace(x); //~ error[P0225]
}";
    if let Some(failure) = wrong(program) {
        panic!("missing Hash bound {failure}");
    }
}

#[test]
fn clone_checks_the_model_and_the_copy_law_independently() {
    let source = include_str!("source-runs/clone.prvb");
    let (reading, _) = source.split_once("struct Cached").unwrap();
    // A model-preserving reset of the hidden tag violates snapshot identity.
    let reset = reading.replace(
        "        self\n",
        "        Reading { value: self.value, tag: 0 } //~ error[P0312]\n",
    );
    // The trivial predicate cannot justify the Copy law.
    let weak = reading
        .replacen("        r === x\n", "        true\n", 1)
        .replace("        h\n", "        h //~ error[P0312]\n");
    // A non-Copy implementation still owes identity of the public model.
    let value = source.replace(
        "Cached { value: self.value, tag: 0 }",
        "Cached { value: 0, tag: 0 } //~ error[P0312]",
    );
    let missing = source
        .replace(
            "impl Clone for Cached {",
            "impl Clone for Cached { //~ error[P0225]",
        )
        .replace("struct Cached {", "#[derive(Copy)]\nstruct Cached {");
    for (case, program) in [
        ("tag", reset),
        ("law", weak),
        ("value", value),
        ("missing", missing),
    ] {
        if let Some(failure) = wrong(&program) {
            panic!("{case} {failure}");
        }
    }
}

#[test]
fn partial_comparisons_cannot_disagree_with_the_model() {
    let (id, _) = include_str!("source-runs/order.prvb")
        .split_once("use std::cmp::compare_agreement;")
        .unwrap();
    for body in [
        "None",
        "Some(Ordering::Equal)",
        "other.n.partial_cmp(&self.n)",
    ] {
        let program = id.replace(
            "self.n.partial_cmp(&other.n)",
            &format!("{body} //~ error[P0312]"),
        );
        if let Some(failure) = wrong(&program) {
            panic!("{body} {failure}");
        }
    }
    let (key, rest) = id.split_once("impl PartialOrd for Id").unwrap();
    let (_, cmp) = rest.split_once("impl Ord for Id {").unwrap();
    let missing = format!("{key}impl Ord for Id {{ //~ error[P0225]{cmp}");
    if let Some(failure) = wrong(&missing) {
        panic!("missing PartialOrd {failure}");
    }
}

#[test]
fn incomparability_rules_out_negating_the_opposite_test() {
    let source = r#"
fn in_order<T: PartialOrd>(x: &T, y: &T) -> (r: bool) gives(@(r <==> x <= y)) {
    !(x > y) //~ error[P0312]
}"#;
    if let Some(failure) = wrong(source) {
        panic!("{failure}");
    }
}

#[test]
fn validated_text_requires_evidence_and_keeps_bytes_read_only() {
    each_is_refused("text.prvb");
}

#[test]
fn hash_map_rejects_unconditional_hits_growth_and_unchecked_indices() {
    each_is_refused("hash-map.prvb");
}
