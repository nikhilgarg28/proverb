//! What the contracts of std's slices and arrays do not let a caller do.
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
fn arrays_refuse_what_their_contracts_exclude() {
    each_is_refused("arrays.prvb");
}

#[test]
fn borrows_do_not_leave_the_block_that_lends_them() {
    each_is_refused("escapes.prvb");
}

#[test]
fn a_memory_cell_keeps_the_exact_type_of_its_value() {
    each_is_refused("records.prvb");
}

/// The programs are whole files here: most of each is the Corp itself.
#[test]
fn a_corp_never_allows_accesses_that_clash() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corp-refusals");
    for name in ["corp-readers-write.prvb", "store-without-right.prvb"] {
        let text = fs::read_to_string(folder.join(name)).unwrap();
        assert_eq!(wrong(&text), None, "{name}");
    }
}

#[test]
fn threads_are_joined_once_by_who_may_wait() {
    each_is_refused("threads.prvb");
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
fn shared_values_refuse_what_their_contracts_exclude() {
    each_is_refused("shared.prvb");
}

#[test]
fn cells_refuse_what_their_contracts_exclude() {
    each_is_refused("cells.prvb");
}

#[test]
fn links_refuse_orders_that_carry_nothing() {
    each_is_refused("atomic-links.prvb");
}

#[test]
fn protocols_refuse_what_their_contracts_exclude() {
    each_is_refused("cell-protocols.prvb");
}

#[test]
fn a_mutex_refuses_what_its_contracts_exclude() {
    each_is_refused("mutex.prvb");
}

/// What lies at a cell has no bytes, and it may be lost with the cell.
#[test]
fn a_deposit_is_a_permission_that_may_be_lost() {
    for deposit in ["u32", "Must"] {
        let program = format!(
            "use std::cell::Protocol;
use std::logical::Snap;
#[derive(!Discard, Phantom)]
pub struct Must {{}}
pub struct Rule {{}}
impl Protocol<u32> for Rule {{
    type Deposit = {deposit}; //~ error[P0225]
    open logic fn brings(v: Snap<u32>, d: {deposit}) -> Prop {{ v === v }}
}}
fn main() {{}}
"
        );
        assert_eq!(wrong(&program), None, "{deposit}");
    }
}

/// The proofs behind an atomic step go by what an order says of itself, so
/// nobody else may declare one, with or without the trait that seals them.
#[test]
fn nobody_adds_an_order_of_their_own() {
    let order = "use foundation::corp::atomic::StepOrder;
struct Mine {}
impl StepOrder for Mine { //~ error[P0225]
    logic fn releases() -> bool { true }
    logic fn acquires() -> bool { true }
}
fn main() {}
";
    assert_eq!(wrong(order), None);
    let weaker = "use std::sync::{Link, Reads, Relaxed};
impl Reads<Link> for Relaxed {} //~ error[P0109]
fn main() {}
";
    assert_eq!(wrong(weaker), None);
    let word = "use std::sync::{Atom, Plain};
struct Mine {}
impl Atom for Mine { //~ error[P0225]
    type Kind = Plain;
}
fn main() {}
";
    assert_eq!(wrong(word), None);
    let seal = "use foundation::corp::atomic::known::Known; //~ error[P0103]
fn main() {}
";
    assert_eq!(wrong(seal), None);
}
