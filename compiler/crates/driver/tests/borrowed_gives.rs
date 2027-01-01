#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

const DECLARATIONS: &str = r#"
use std::perm::Abort;
struct Held { n: u32, a: Abort }
fn look(h: &Held) -> u32 gives(pass: &Abort) { h.n # (h.a) }
fn t(h: &Held) -> (u32, u32) gives(&Abort) { (h.n, 1) # (h.a) }
fn look_mut(h: &mut Held) -> u32 gives(pass: &mut Abort) { h.n # (h.a) }
fn need(x: u32) -> u32 needs(&Abort) { x }
fn need_mut(x: u32) -> u32 needs(&mut Abort) { x }
fn plain(x: u32) -> u32 { x }
"#;

fn check(source: &str, error: Option<&str>) {
    let work = Workspace::new();
    work.write("case.prvb", source);
    let out = work.run(&["check", "case.prvb"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    match error {
        None => assert!(out.status.success(), "{stderr}"),
        Some(expected) => {
            assert!(!out.status.success(), "expected {expected}");
            assert!(stderr.contains(expected), "expected {expected}\n{stderr}");
        }
    }
}

fn case(body: &str, error: Option<&str>) {
    check(&format!("{DECLARATIONS}\n{body}"), error);
}

#[test]
fn keeps_a_borrowed_entry_under_an_explicit_borrow() {
    for body in [
        "let x # a = &look(&h); need(x) # (&a)",
        "let x # {pass: a} = &look(&h); need(x) # (&a)",
        "let x = &look(&h); need(x)",
        "let x # a = &look_mut(&mut h); need(x) # (&a)",
        "let x # a = &mut look_mut(&mut h); need_mut(x) # (&mut a)",
    ] {
        case(&format!("fn test(h: &mut Held) -> u32 {{ {body} }}"), None);
    }
}

#[test]
fn a_plain_call_releases_the_borrow() {
    case("fn test(h: &mut Held) { h.n = look(&h); }", None);
    case(
        "fn test(h: &Held) -> u32 { let x = look(&h); look(&h); let _ = plain(look(&h)); x }",
        None,
    );
    case(
        "fn test(h: &Held) -> u32 { let x = look(&h); need(x) }",
        Some("Abort"),
    );
    case(
        "fn test(h: &Held) -> u32 { let x # a = look(&h); x }",
        Some("this name needs an explicit borrow of the call"),
    );
}

#[test]
fn directly_matches_the_owned_result() {
    for body in [
        "match look(&h) { 0 => 1, _ => 2 }",
        "let k = match look(&h) { 0 => 1, _ => 2 }; k",
    ] {
        case(&format!("fn test(h: &Held) -> u32 {{ {body} }}"), None);
    }
}

#[test]
fn forwards_the_borrowed_entry_at_return() {
    for body in [
        "look(&h)",
        "return look(&h);",
        "if c { look(&h) } else { h.n # (h.a) }",
    ] {
        case(
            &format!("fn test(h: &Held, c: bool) -> u32 gives(&Abort) {{ {body} }}"),
            None,
        );
    }
}

#[test]
fn directly_destructures_and_projects_the_owned_tuple() {
    for body in ["let (x, y) = t(&h); x.wrapping_add(y)", "t(&h).0"] {
        case(&format!("fn test(h: &Held) -> u32 {{ {body} }}"), None);
    }
}

#[test]
fn checks_the_mode_and_origin_of_borrowed_entries() {
    case(
        "fn test(h: &Held) -> u32 { let x # a = &mut look(&h); x }",
        Some("gives a shared place"),
    );
    case(
        "fn test(h: &mut Held) -> u32 { let x # a = &look(&h); h.n = 0; need(x) # (&a) }",
        Some("borrow"),
    );
    case(
        "fn bad(a: Abort) -> u32 gives(&Abort) { 0 # (a) }",
        Some("the returned place is local to this function"),
    );
}

#[test]
fn borrowed_gives_package_examples() {
    for (json, error) in [
        (
            include_str!(
                "../../../../litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json"
            ),
            None,
        ),
        (
            include_str!(
                "../../../../litmus-packages/contracts-as-parameters/borrowed-entry-through-if.reject.json"
            ),
            Some("a borrowed entry does not leave"),
        ),
    ] {
        let fixture: serde_json::Value = serde_json::from_str(json).unwrap();
        check(
            fixture["files"]["app/src/lib.prvb"].as_str().unwrap(),
            error,
        );
    }
}

#[test]
fn trait_implementations_keep_the_entry_mode() {
    let source = r#"
trait Look { fn get(&mut self) -> u32 gives(&Abort); }
impl Look for Held {
    fn get(&mut self) -> u32 gives(&Abort) { self.n # (self.a) }
}
fn test(h: &mut Held) -> u32 {
    let n # a = &h.get();
    need(n) # (&a)
}
"#;
    case(source, None);
    case(
        &source.replace("gives(&Abort) {", "gives(&mut Abort) {"),
        Some("gives a permission"),
    );
}

#[test]
fn final_proof_refers_to_the_borrowed_entry() {
    case(
        r#"
fn loan(h: &mut Held) -> u32 gives(pass: &mut Abort, @(final!(pass) === pass)) {
    h.n # (h.a, _)
}
fn test(h: &mut Held) -> u32 {
    let n = {
        let x # a = &mut loan(&mut h);
        need_mut(x) # (&mut a)
    };
    n
}
"#,
        None,
    );
}

#[test]
fn module_implementations_keep_the_entry_mode() {
    let source = r#"
spec mod permission {
    use std::perm::Abort;
    pub fn view(a: &mut Abort) -> u32 gives(&Abort);
}
impl mod permission {
    fn view(a: &mut Abort) -> u32 gives(&Abort) { 0 # (a) }
}
"#;
    check(source, None);
    check(
        &source.replace("gives(&Abort) {", "gives(&mut Abort) {"),
        Some("the `gives` entries differ"),
    );
}

/// Where the written result is a place too, the call is that place: the
/// entries of `gives` are held beside it and are no part of it.
#[test]
fn a_yielded_place_is_used_as_one_beside_a_borrowed_entry() {
    const PLACES: &str = "struct Two { n: u32, t: (u32, u32), a: Abort }
fn one(h: &Two) -> &u32 gives(&Abort) { h.n # (h.a) }
fn one_mut(h: &mut Two) -> &mut u32 gives(&Abort) { h.n # (h.a) }
fn pair(h: &Two) -> &(u32, u32) gives(&Abort) { h.t # (h.a) }
fn two(h: &Two) -> (&u32, &u32) gives(&Abort) { (h.n, h.t.0) # (h.a) }
fn read(x: &u32) -> u32 { x }
fn write(x: &mut u32) { x = 7; }
fn sum(t: &(u32, u32)) -> u32 { t.0.wrapping_add(t.1) }";
    for body in [
        "one(&h)",
        "read(&one(&h))",
        "match &one(&h) { 0 => 1, n => n }",
        "match one(&h) { 0 => 1, _ => 2 }",
        "let x # a = &one(&h); need(x) # (&a)",
        "one_mut(&mut h) = 7; h.n",
        "write(&mut one_mut(&mut h)); h.n",
        "pair(&h).0",
        "sum(&pair(&h))",
        "let t = &pair(&h); sum(&t)",
        "sum(&two(&h))",
    ] {
        case(
            &format!("{PLACES}\nfn test(h: &mut Two) -> u32 {{ {body} }}"),
            None,
        );
    }
}

/// An entry that a `let` does not name enters scope unnamed, whatever it is:
/// a permission, a value with data or a proof, owned or borrowed
/// (`fn.contract.explicit`).
#[test]
fn every_kind_of_entry_enters_scope_unnamed() {
    const ENTRIES: &str = r#"
#[derive(Fungible)]
struct Tag { unit: () }
struct Both { n: u32, a: Abort, t: Tag }
fn tag() -> u32 gives(Tag) { let t = Tag { unit: () }; 3 # (t) }
fn small() -> (r: u32) gives(@(r < 5)) { 3 }
fn a_shr(h: &Both) -> u32 gives(&Abort) { h.n # (h.a) }
fn t_shr(h: &Both) -> u32 gives(&Tag) { h.n # (h.t) }
fn a_mut(h: &mut Both) -> u32 gives(&mut Abort) { h.n # (h.a) }
fn t_mut(h: &mut Both) -> u32 gives(&mut Tag) { h.n # (h.t) }
fn two(h: &Both) -> u32 gives(&Abort, &Tag) { h.n # (h.a, h.t) }
fn proved(h: &Both) -> (r: u32) gives(@(r < 5), &Tag) { 3 # (_, h.t) }
fn use_a(x: u32) -> u32 needs(&Abort) { x }
fn use_t(x: u32) -> u32 needs(&Tag) { x }
fn mut_a(x: u32) -> u32 needs(&mut Abort) { x }
fn mut_t(x: u32) -> u32 needs(&mut Tag) { x }
fn own_t(x: u32) -> u32 needs(Tag) { x }
fn below(x: u32) -> u32 needs(@(x < 5)) { x }
"#;
    let missing = Some("is in scope for this call");
    for (body, error) in [
        ("let x = tag(); own_t(x)", None),
        ("let x = tag(); mut_t(x)", None),
        ("let x = small(); below(x)", None),
        ("let x = &a_shr(&h); use_a(x)", None),
        ("let x = &t_shr(&h); use_t(x)", None),
        ("let x = &mut a_mut(&mut h); mut_a(x)", None),
        ("let x = &mut t_mut(&mut h); mut_t(mut_t(x))", None),
        ("let x = &mut t_mut(&mut h); use_t(x)", None),
        ("let x = &two(&h); use_t(use_a(x))", None),
        ("let x = &proved(&h); use_t(below(x))", None),
        // the access decides what the entry serves
        ("let x = &t_shr(&h); mut_t(x)", missing),
        ("let x = &t_mut(&mut h); mut_t(x)", missing),
        ("let x = &mut t_mut(&mut h); own_t(x)", missing),
        ("let x = t_mut(&mut h); mut_t(x)", missing),
        // and holds what it borrows
        ("let x = &t_shr(&h); h.n = 1; use_t(x)", Some("borrow")),
        (
            "let x = &mut a_mut(&mut h); h.n = 1; mut_a(x)",
            Some("borrow"),
        ),
    ] {
        check(
            &format!(
                "use std::perm::Abort;\nuse std::perm::Fungible;\n{ENTRIES}\nfn test(h: &mut Both) -> u32 {{ {body} }}"
            ),
            error,
        );
    }
}
