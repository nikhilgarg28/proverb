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

#[test]
fn descendant_and_field_privacy_agree_with_rustc() {
    let scratch = Scratch::new();
    for (index, case) in visibility_matrix().iter().enumerate() {
        case.execute(&scratch.0.join(index.to_string()));
    }
}

#[test]
#[ignore = "requires the executable Lean reference"]
fn shared_module_rules_agree_with_the_lean_model() {
    let scratch = Scratch::new();
    let cases: Vec<_> = visibility_matrix();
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
