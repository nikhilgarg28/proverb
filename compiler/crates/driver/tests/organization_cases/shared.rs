//! Render the same visibility and import graphs in both languages and Lean.

use super::{Scratch, check, package, proverb, reference, rustc, write};
use serde_json::{Value, json};
use std::path::Path;

struct SharedCase {
    label: String,
    source: String,
    errors: Option<(&'static str, &'static str)>,
    // Lean returns a visibility verdict or the set of candidate identities.
    model: Value,
    answer: Value,
}

impl SharedCase {
    fn execute(&self, directory: &Path) {
        write(directory, "src/lib.rs", &self.source);
        check(
            &self.label,
            "rustc",
            &rustc(directory, "fixture", &[]),
            self.errors.map(|(rust, _)| rust),
        );
        self.execute_proverb(directory);
    }

    fn execute_proverb(&self, directory: &Path) {
        package(directory, "fixture", "", &self.source);
        let output = proverb(directory, &[]);
        check(
            &self.label,
            "Proverb",
            &output,
            self.errors.map(|(_, proverb)| proverb),
        );
        // The same Proverb diagnostic code covers both lookup failures.
        let reason = match self.errors.map(|(rust, _)| rust) {
            Some("E0659") => "is ambiguous",
            Some("E0425") => "nothing named",
            Some("E0742") => "visibility restriction must name an ancestor",
            _ => return,
        };
        let render = String::from_utf8_lossy(&output.stdout);
        assert!(render.contains(reason), "{}: {render}", self.label);
    }
}

fn module(path: &[&str]) -> Value {
    json!({ "crateId": "fixture", "path": path })
}

fn visibility_matrix() -> Vec<SharedCase> {
    let modifiers = [
        ("", json!("moduleOnly"), &["a", "owner"][..]),
        (
            "pub(self) ",
            json!({"restricted":{"parents":0,"suffix":[]}}),
            &["a", "owner"][..],
        ),
        (
            "pub(super) ",
            json!({"restricted":{"parents":1,"suffix":[]}}),
            &["a"][..],
        ),
        (
            "pub(in crate::a) ",
            json!({"restricted":{"parents":null,"suffix":["a"]}}),
            &["a"][..],
        ),
        ("pub(crate) ", json!("crateWide"), &[][..]),
        ("pub ", json!("exported"), &[][..]),
    ];
    let callers: [&[&str]; 6] = [
        &[],
        &["a"],
        &["a", "peer"],
        &["a", "owner"],
        &["a", "owner", "child"],
        &["other"],
    ];
    let mut cases = Vec::new();
    for (modifier, syntax, visible_from) in modifiers {
        for caller in callers {
            for field in [false, true] {
                let admitted = caller.starts_with(visible_from);
                let declaration = if field {
                    format!("pub struct S {{ {modifier}field: u32 }}")
                } else {
                    format!("{modifier}fn item() {{}}")
                };
                let probe = if field {
                    "fn probe() -> crate::a::owner::S { crate::a::owner::S { field: 1u32 } }"
                } else {
                    "fn probe() { crate::a::owner::item(); }"
                };
                let at = |path: &[&str]| if path == caller { probe } else { "" };
                let source = format!(
                    "{} pub mod a {{ {} pub mod owner {{ {declaration} {} mod child {{ {} }} }}
                    mod peer {{ {} }} }} pub mod other {{ {} }}",
                    at(&[]),
                    at(&["a"]),
                    at(&["a", "owner"]),
                    at(&["a", "owner", "child"]),
                    at(&["a", "peer"]),
                    at(&["other"]),
                );
                cases.push(SharedCase {
                    label: format!("visibility {modifier:?} from {caller:?}, field={field}"),
                    source,
                    errors: (!admitted).then_some(if field {
                        ("E0451", "P0204")
                    } else {
                        ("E0603", "P0102")
                    }),
                    model: json!({
                        "kind":"visibility", "owner":module(&["a","owner"]),
                        "caller":module(caller), "visibility":syntax,
                    }),
                    answer: json!(admitted),
                });
            }
        }
    }
    cases.push(SharedCase {
        label: "visibility restricted to a sibling".into(),
        source: "mod a { pub(in crate::b) fn f() {} } mod b {}".into(),
        errors: Some(("E0742", "P0903")),
        model: json!({
            "kind":"visibility","owner":module(&["a"]), "caller":module(&["a"]),
            "visibility":{"restricted":{"parents":null,"suffix":["b"]}}
        }),
        answer: Value::Null,
    });
    cases
}

const MODULES: [&str; 3] = ["a", "b", "c"];
const ARCS: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];

/// Walk visible paths independently of the model's iterative glob expansion.
/// A declaration stops lookup downwards in that module for this name.
fn reachable_definitions(arcs: &[(usize, usize)], declarations: u8) -> Vec<&'static str> {
    let mut nodes = vec![0];
    let mut seen = [false; 3];
    let mut candidates = Vec::new();
    while let Some(node) = nodes.pop() {
        if std::mem::replace(&mut seen[node], true) {
            continue;
        }
        match (node, declarations & (1 << node) != 0) {
            (1, true) => candidates.push("First"),
            (2, true) => candidates.push("Second"),
            _ => nodes.extend(
                arcs.iter()
                    .filter(|&&(from, _)| from == node)
                    .map(|&(_, to)| to),
            ),
        }
    }
    candidates.sort_unstable();
    candidates
}

fn glob_matrix() -> Vec<SharedCase> {
    let mut cases = Vec::new();
    for mask in 0..1 << ARCS.len() {
        let arcs: Vec<_> = ARCS
            .iter()
            .enumerate()
            .filter(|(index, _)| mask & (1 << index) != 0)
            .map(|(_, arc)| *arc)
            .collect();
        for declarations in [0, 2, 4, 6] {
            let candidates = reachable_definitions(&arcs, declarations);
            let mut bindings = Vec::new();
            let mut source = String::from("pub struct First {} pub struct Second {}");
            for (node, name) in MODULES.into_iter().enumerate() {
                source.push_str(&format!("pub mod {name} {{"));
                if declarations & (1 << node) != 0 {
                    let ty = if node == 1 { "First" } else { "Second" };
                    // The distinct result types witness declaration identity
                    // even when the competing resolution would also compile.
                    source.push_str(&format!(
                        "pub fn pick() -> crate::{ty} {{ crate::{ty} {{}} }}"
                    ));
                    bindings.push(json!({
                        "scope":module(&[name]), "name":"pick", "space":"value",
                        "identity":ty, "visibility":"everywhere",
                    }));
                }
                for &(_, to) in arcs.iter().filter(|&&(from, _)| from == node) {
                    source.push_str(&format!("pub use crate::{}::*;", MODULES[to]));
                }
                source.push('}');
            }
            let mut imports: Vec<_> = arcs
                .iter()
                .map(|&(from, to)| {
                    json!({
                        "source":module(&[MODULES[to]]), "target":module(&[MODULES[from]]),
                        "visibility":"everywhere",
                    })
                })
                .collect();
            imports.push(
                json!({"source":module(&["a"]),"target":module(&[]),"visibility":"everywhere"}),
            );
            source.push_str("use crate::a::*;");
            let errors = match candidates.as_slice() {
                [] => Some(("E0425", "P0100")),
                [ty] => {
                    source.push_str(&format!("fn probe() -> {ty} {{ pick() }}"));
                    None
                }
                _ => Some(("E0659", "P0100")),
            };
            if errors.is_some() {
                source.push_str("fn probe() { pick(); }");
            }
            cases.push(SharedCase {
                label: format!("glob edges {arcs:?}, declarations {declarations:#b}"),
                source,
                errors,
                model: json!({"kind":"glob","bindings":bindings,"imports":imports,
                    "caller":module(&[]),"name":"pick","space":"value"}),
                answer: json!(candidates),
            });
        }
    }
    cases
}

#[test]
fn descendant_and_field_privacy_agree_with_rustc() {
    let scratch = Scratch::new();
    for (index, case) in visibility_matrix().iter().enumerate() {
        case.execute(&scratch.0.join(index.to_string()));
    }
}

#[test]
fn cyclic_globs_and_declaration_identity_agree_with_rustc() {
    let scratch = Scratch::new();
    for (index, case) in glob_matrix().iter().enumerate() {
        case.execute(&scratch.0.join(index.to_string()));
    }
}

#[test]
#[ignore = "requires the executable Lean reference"]
fn shared_module_rules_agree_with_the_lean_model() {
    let scratch = Scratch::new();
    let cases: Vec<_> = visibility_matrix()
        .into_iter()
        .chain(glob_matrix())
        .collect();
    let queries: Vec<_> = cases.iter().map(|c| &c.model).collect();
    for (index, (case, answer)) in cases.iter().zip(reference(&queries, &scratch)).enumerate() {
        if answer.is_array() {
            let set = |value: &Value| {
                value
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|id| id.as_str().unwrap().to_owned())
                    .collect::<std::collections::BTreeSet<_>>()
            };
            assert_eq!(
                set(&answer),
                set(&case.answer),
                "{}: {}",
                case.label,
                case.model
            );
        } else {
            assert_eq!(answer, case.answer, "{}: {}", case.label, case.model);
        }
        case.execute_proverb(&scratch.0.join(index.to_string()));
    }
}
