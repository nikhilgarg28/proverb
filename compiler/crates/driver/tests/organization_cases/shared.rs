//! Render the same visibility and import graphs in both languages and Lean.

use super::{Scratch, check, every, package, proverb, reference, rustc, rustc_warning, write};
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

/// RFC 0050 U1: which imports nothing uses. Each import is on its own
/// line, so both compilers' warnings are compared by line.
struct UnusedCase {
    label: String,
    source: String,
    /// the lines of the unused imports, and their names for the model
    unused: Vec<(usize, &'static str)>,
    model: Value,
}

/// The imports of the matrix, by line: each with its name, what it binds,
/// whether it is a re-export, and the bit of the case that uses it.
const IMPORTS: [(&str, &str, &str, bool, u8); 6] = [
    ("use crate::m::f;", "f", "f", false, 0),
    ("use crate::m::S;", "S", "S", false, 1),
    ("use crate::m::T;", "T", "T", false, 2),
    ("use crate::m::U as _;", "_", "U", false, 3),
    ("pub use crate::m::g;", "g", "g", true, 6),
    ("use crate::m::f as h;", "h", "f", false, 4),
];

fn unused_import_matrix() -> Vec<UnusedCase> {
    let module = "pub mod m {\n\
        pub fn f() -> u32 { 1u32 }\n\
        pub fn g() -> u32 { 2u32 }\n\
        pub struct S {}\n\
        pub trait T { fn t(&self) -> u32; }\n\
        pub trait U { fn u(&self) -> u32; }\n\
        impl T for S { fn t(&self) -> u32 { 3u32 } }\n\
        impl U for S { fn u(&self) -> u32 { 4u32 } }\n\
        }\n";
    let first_line = module.lines().count() + 1;
    let mut cases = Vec::new();
    for mask in 0u8..32 {
        let used = |bit: u8| mask & (1 << bit) != 0;
        let mut source = String::from(module);
        let mut unused = Vec::new();
        let (mut entries, mut uses) = (Vec::new(), Vec::new());
        // the block import is the last line, inside `probe`
        for (line, &(text, name, identity, reexport, bit)) in IMPORTS[..5].iter().enumerate() {
            source.push_str(text);
            source.push('\n');
            if !reexport && !used(bit) {
                unused.push((first_line + line, name));
            }
            entries.push(
                json!({"scope":"root","name":name,"identities":[identity],"reexport":reexport}),
            );
        }
        let receiver = if used(1) { "S" } else { "crate::m::S" };
        source.push_str(&format!("pub fn probe(s: {receiver}) -> u32 {{\n"));
        let block = first_line + IMPORTS.len();
        source.push_str("    use crate::m::f as h;\n");
        let (_, name, identity, _, bit) = IMPORTS[5];
        entries.push(json!({"scope":"probe","name":name,"identities":[identity],"reexport":false}));
        if !used(bit) {
            unused.push((block, name));
        }
        if used(1) {
            uses.push(json!({"scope":"root","name":"S","identity":"S"}));
        }
        let mut sum = String::from("0u32");
        let mut call = |text: &str, scope: &str, name: Option<&str>, identity: &str| {
            sum.push_str(" + ");
            sum.push_str(text);
            uses.push(json!({"scope":scope,"name":name,"identity":identity}));
        };
        if used(0) {
            call("f()", "root", Some("f"), "f");
        }
        if used(2) {
            call("s.t()", "root", None, "T");
        }
        if used(3) {
            call("s.u()", "root", None, "U");
        }
        if used(4) {
            call("h()", "probe", Some("h"), "f");
        }
        source.push_str(&format!("    {sum}\n}}\n"));
        unused.sort();
        cases.push(UnusedCase {
            label: format!("unused imports, uses {mask:#07b}"),
            source,
            unused,
            model: json!({"kind":"unusedImports","entries":entries,"uses":uses}),
        });
    }
    cases
}

impl UnusedCase {
    /// The lines each compiler warns about as unused imports.
    fn execute(&self, directory: &Path) {
        write(directory, "src/lib.rs", &self.source);
        let rustc = rustc_warning(directory, "fixture", &[], &["unused-imports"]);
        let lines = |stream: &[u8], rust: bool| {
            let mut lines: Vec<usize> = String::from_utf8_lossy(stream)
                .lines()
                .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                .filter(|d| {
                    if rust {
                        d["code"]["code"] == "unused_imports"
                    } else {
                        d["code"] == "W0001"
                    }
                })
                .flat_map(|d| {
                    if rust {
                        d["spans"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|s| s["line_start"].as_u64().unwrap() as usize)
                            .collect::<Vec<_>>()
                    } else {
                        vec![d["primary"]["line"].as_u64().unwrap() as usize]
                    }
                })
                .collect();
            lines.sort();
            lines.dedup();
            lines
        };
        let expected: Vec<usize> = self.unused.iter().map(|(line, _)| *line).collect();
        assert!(rustc.status.success(), "{}: {rustc:?}", self.label);
        assert_eq!(
            lines(&rustc.stderr, true),
            expected,
            "{}: rustc\n{}",
            self.label,
            self.source
        );
        package(directory, "fixture", "", &self.source);
        let proverb = proverb(directory, &[]);
        assert!(proverb.status.success(), "{}: {proverb:?}", self.label);
        assert_eq!(
            lines(&proverb.stdout, false),
            expected,
            "{}: Proverb\n{}",
            self.label,
            self.source
        );
    }
}

#[test]
fn unused_imports_agree_with_rustc() {
    let scratch = Scratch::new();
    every(
        &unused_import_matrix(),
        |case| &case.label,
        |index, case| case.execute(&scratch.0.join(index.to_string())),
    );
}

#[test]
#[ignore = "requires the executable Lean reference"]
fn unused_imports_agree_with_the_lean_model() {
    let scratch = Scratch::new();
    let cases = unused_import_matrix();
    let queries: Vec<_> = cases.iter().map(|c| &c.model).collect();
    for (case, answer) in cases.iter().zip(reference(&queries, &scratch)) {
        let mut names: Vec<&str> = answer
            .as_array()
            .unwrap()
            .iter()
            .map(|n| n.as_str().unwrap())
            .collect();
        let mut expected: Vec<&str> = case.unused.iter().map(|(_, name)| *name).collect();
        names.sort();
        expected.sort();
        assert_eq!(names, expected, "{}: {}", case.label, case.model);
    }
}

#[test]
fn descendant_and_field_privacy_agree_with_rustc() {
    let scratch = Scratch::new();
    every(
        &visibility_matrix(),
        |case| &case.label,
        |index, case| case.execute(&scratch.0.join(index.to_string())),
    );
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
