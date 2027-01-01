//! What the compiler says about a fact on a value of a type that contains
//! itself in a way proofs cannot follow (`types.snapshot.recursive`).

#[path = "common/runs.rs"]
#[allow(dead_code)]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;
use runs::refused;

const QUAD: &str = "
#[derive(!Discard)]
struct Quad { value: u32, parts: [Option<Box<Quad, Malloc>>; 4] }
";

fn says(program: &str, text: &str) {
    let program = format!(
        "use std::boxed::Box;\nuse std::logical::Snap;\nuse std::vec::Vec;\n{program}\nfn main() {{}}\n"
    );
    refused(&program, "P0291", text);
}

#[test]
fn a_fact_is_refused_wherever_it_is_written() {
    let why = "`Quad` has no value in proofs, because its field `parts` is an array";
    for fact in [
        "fn f(q: &Quad) -> u32 needs(@(q.value === 3)) { q.value }",
        "fn f(q: &Quad) -> (v: u32) gives(@(v === q.value)) { q.value }",
        "fn f(q: &Quad) -> (v: u32, @(v === q.value)) { let v = q.value; (v, _) }",
        "fn f(q: &Quad) -> u32 { let v = q.value; let _same: @(v === q.value) = _; v }",
        "fn f(q: &Quad) -> u32 { let v = q.value; prove!(v === q.value); v }",
        "logic fn f(q: Snap<Quad>) -> Prop { q.value === 3 }",
        "#[derive(!Discard)]\nstruct Holder { quad: Quad, n: u32 }
         fn f(h: &Holder) -> (v: u32) gives(@(v === h.n)) { h.n }",
        "#[derive(!Discard)]\nstruct Three { quad: Quad, three: @(quad.value === 3) }",
    ] {
        says(&format!("{QUAD}{fact}"), why);
    }
}

#[test]
fn the_error_names_what_keeps_the_type_out() {
    for (types, why) in [
        (
            "#[derive(!Discard)]
             struct T { value: u32, more: Vec<(u32, [Option<Box<T, Malloc>>; 2]), Malloc> }",
            "its field `more` holds it in an array",
        ),
        (
            "#[derive(!Discard)]\nstruct Two<A: ?Discard> { items: [A; 2] }
             #[derive(!Discard)]\nstruct T { value: u32, more: Vec<Two<T>, Malloc> }",
            "`Two` keeps it in an array, its `items`",
        ),
        (
            "#[derive(!Discard)]\nstruct Same<A: ?Discard> { left: A, right: A, same: @(left === right) }
             #[derive(!Discard)]\nstruct T { value: u32, more: Vec<Same<T>, Malloc> }",
            "`Same` has a proof about its `right`",
        ),
        (
            "struct T { value: u32, run: fn(Option<T>) -> u32 }",
            "its field `run` is a function",
        ),
    ] {
        let fact = "fn f(t: &T) -> (v: u32) gives(@(v === t.value)) { t.value }";
        says(
            &format!("{types}\n{fact}"),
            &format!("`T` has no value in proofs, because {why}"),
        );
    }
}

/// The same of types that contain each other (`types.group.snapshot`): the
/// type at fault may be another than the one whose field holds it.
#[test]
fn the_error_names_what_keeps_a_group_out() {
    for (types, why) in [
        (
            "#[derive(!Discard)]\nstruct T { value: u32, first: Option<Box<Entry<u32>, Malloc>> }
             #[derive(!Discard)]\nstruct Entry<A> { tag: A, of: [Option<Box<T, Malloc>>; 2] }",
            "`T` has no value in proofs, because its field `first` names `Entry` at other arguments",
        ),
        (
            "#[derive(!Discard)]\nstruct T { value: u32, all: [Option<Box<Entry, Malloc>>; 2] }
             #[derive(!Discard)]\nstruct Entry { of: Option<Box<T, Malloc>> }",
            "`T` has no value in proofs, because its field `all` holds `Entry` in an array",
        ),
        (
            "#[derive(!Discard)]\nstruct T { value: u32, first: Option<Box<Entry, Malloc>> }
             #[derive(!Discard)]\nstruct Entry { of: Option<Box<T, Malloc>>, run: fn(Option<T>) -> u32 }",
            "`Entry` has no value in proofs, because its field `run` holds `T` in a function",
        ),
    ] {
        let fact = "fn f(t: &T) -> (v: u32) gives(@(v === t.value)) { t.value }";
        says(&format!("{types}\n{fact}"), why);
    }
}

#[test]
fn a_proof_field_about_the_other_types_of_a_group_is_refused() {
    let dir = |field: &str| {
        format!(
            "#[derive(!Discard)]
             struct Dir {{ n: u32, first: Option<Box<Entry, Malloc>>, same: {field} }}
             #[derive(!Discard)]\nstruct Entry {{ of: Option<Box<Dir, Malloc>> }}"
        )
    };
    says(
        &dir("@(first === None)"),
        "`same` is about parts that contain `Dir` itself",
    );
    says(
        &dir("@(forall |e: Snap<Entry>| e === e)"),
        "`same` is about `Entry`, which contains `Dir`",
    );
}

/// A pointer to such a type, or a body that states nothing about its
/// value, is no fact about it.
#[test]
fn other_facts_beside_such_a_type_are_checked() {
    runs::runs(&format!(
        "use std::boxed::Box;
{QUAD}
fn at(p: Ptr<Quad>, n: u32) -> (r: Ptr<Quad>) needs(@(n === 3)) gives(@(r === p)) {{ p }}
fn take(q: &Quad) -> u32 {{ let _one: @(1 === 1) = _; q.value }}
fn main() -> u32 {{ 42 }}
"
    ));
}
