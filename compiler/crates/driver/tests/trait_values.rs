//! A public opaque result keeps its signature when the provider changes
//! its private witness. The client must repackage the new implementation.
#[path = "common/workspace.rs"]
mod workspace;

use std::fs;
use workspace::Workspace;

#[test]
fn changing_a_private_witness_refreshes_the_importers_any_table() {
    let w = Workspace::new();
    for package in ["app", "codec"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    w.write("codec/Proverb.toml", "[package]\nname = \"codec\"\n");
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "app"
[dependencies]
codec = { path = "../codec" }
"#,
    );
    w.write(
        "app/src/main.prvb",
        "
use codec::{Format, Marker, tag};
type Message = Any<|F: Format| -> (Marker<F>, u32)>;
fn main() -> u32 {
    let m: Message = Any((tag(), 298u32));
    let Any::<F>(p) = m;
    F::decode(p.1)
}
",
    );
    let library = "
use std::marker::Phantom;
pub trait Format { fn decode(bits: u32) -> u32; }
struct Low {}
struct High {}
impl Format for Low { fn decode(bits: u32) -> u32 { bits & 255u32 } }
impl Format for High { fn decode(bits: u32) -> u32 { 17u32 } }
#[derive(Phantom)]
pub struct Marker<F> {}
fn marker<F>() -> Marker<F> { Marker {} }
pub fn tag() -> Some<|S: Format| -> Marker<S>> { marker<Low>() }
";
    for (witness, expected) in [("Low", 42), ("High", 17), ("Low", 42)] {
        w.write(
            "codec/src/lib.prvb",
            library.replace("marker<Low>", &format!("marker<{witness}>")),
        );
        let out = w.run(&["run", "app", "--backend", "c"]);
        assert_eq!(out.status.code(), Some(expected), "{out:?}");
    }
}

#[test]
fn moving_a_hidden_copy_value_reports_the_second_use() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 0 } }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn main() -> u32 {
    let a = one();
    let b = a;
    a.show()
}
",
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("P0310"),
        "{out:?}"
    );
}

#[test]
fn patterns_repetition_and_scope_exit_use_the_opaque_promises() {
    let w = Workspace::new();
    let prelude = "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { 0 } }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn linear() -> Some<|S: Show + ?Discard| -> S> { 1u32 }
fn eat<T>(_v: T) {}
";
    for (body, code) in [
        (
            "let x = (one(), one()); let (a,b) = x; let (c,d) = x;",
            "P0310",
        ),
        (
            "let x = Some(one()); match x { Some(a) => eat(a), None => {} } match x { Some(b) => eat(b), None => {} }",
            "P0310",
        ),
        (
            "let x = Some(one()); if let Some(a) = x { eat(a); } if let Some(b) = x { eat(b); }",
            "P0310",
        ),
        ("let x = one(); let a = [x; 2];", "P0225"),
        ("let _x = linear();", "P0311"),
        ("linear();", "P0289"),
        ("let y = (linear(), 1u32); let (_, z) = y;", "P0311"),
        ("let _ = linear();", "P0245"),
        ("let mut x = linear(); x = linear();", "P0311"),
        ("let _x: Some<|T: Show + ?Discard| -> T> = 1u32;", "P0311"),
    ] {
        w.write("main.prvb", format!("{prelude} fn main() {{ {body} }}"));
        let out = w.run(&["check", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && err.contains(code) && !err.contains("P0907"),
            "{body}: {err}"
        );
    }
}

#[test]
fn a_returned_payload_borrow_requires_a_borrowed_owner() {
    let w = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/any-payload.prvb");
    w.write(
        "main.prvb",
        format!("{src}\nfn owned(m: Message) -> &u32 {{ let Any::<F>(p) = &m; p.1 }}"),
    );
    let out = w.run(&["check", "main.prvb"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && err.contains("P0307") && !err.contains("P0907"),
        "{err}"
    );
}

/// Two ABI cases still outside the first implementation. An unsupported
/// operation must stop before code generation. When the calling convention
/// grows to cover it, the same example must run with the right result.
#[test]
fn hidden_calls_require_a_compatible_abi() {
    let w = Workspace::new();
    for source in [
        "
trait Show { fn show(&self) -> u32; }
impl Show for u32 { fn show(&self) -> u32 { self } }
type Factory = Any<|S: Show| -> fn() -> S>;
fn make() -> u32 { 42 }
fn call(m: Factory) -> u32 { let Any(f) = m; f().show() }
fn main() -> u32 { let f: fn() -> u32 = make; call(Any(f)) }
",
        "
trait Format { fn decode(bits: u32) -> u32; }
struct Raw {}
impl Format for Raw { fn decode(bits: u32) -> u32 { bits } }
struct Twice<F: Format> {}
impl<F: Format> Format for Twice<F> {
    fn decode(bits: u32) -> u32 { F::decode(bits) }
}
struct Marker<T> {}
fn marker<T>() -> Marker<T> { Marker {} }
fn dec<F: Format>(_m: Marker<F>) -> u32 { F::decode(42u32) }
type Message = Any<|F: Format| -> Marker<F>>;
fn call(m: Message) -> u32 {
    let Any::<F>(_p) = m;
    dec(marker<Twice<F>>())
}
fn main() -> u32 { call(Any(marker<Raw>())) }
",
    ] {
        w.write("main.prvb", source);
        let out = w.run(&["run", "main.prvb", "--backend", "c"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.code() == Some(42)
                || (out.status.code() == Some(1)
                    && error.contains("P0300")
                    && !error.contains("P0907")),
            "{source}: {out:?}"
        );
    }
}

#[test]
fn opaque_ownership_is_independent_of_the_private_witness() {
    let w = Workspace::new();
    let prelude = "
trait Show { fn show(&self) -> u32; }
struct Num { n: u32 }
#[derive(!Discard)]
struct Linear { n: u32 }
impl Show for Num { fn show(&self) -> u32 { self.n } }
impl Show for Linear { fn show(&self) -> u32 { self.n } }
impl Show for u32 { fn show(&self) -> u32 { self } }
struct W<T> { v: T, n: u32 }
fn eat<T>(_v: T) {}
fn end<T: ?Discard>(_v: T) { loop {} }
";
    for (one, nd) in [("1u32", "1u32"), ("Num { n: 1 }", "Linear { n: 1 }")] {
        for (body, expected) in [
            (
                "let x = W { v: one(), n: 1 }; let W { v, .. } = x; let W { v: u, .. } = x;",
                "P0310",
            ),
            (
                "let x = W { v: one(), n: 1 }; let W { v, .. } = x; eat(v); eat(x);",
                "P0304",
            ),
            (
                "let x = W { v: one(), n: 1 }; match x { W { v, .. } => eat(v) } eat(x.v);",
                "P0310",
            ),
            ("let mut t = nd(); t = nd(); end(t);", "P0311"),
            ("let t = (nd(), nd()); end(t.0);", "P0311"),
            ("let n = (nd(), 7u32).1;", "P0311"),
            ("end((nd(), 7u32).0);", ""),
            ("let mut y = (nd(), 7u32); y.0 = nd(); end(y.0);", "P0311"),
            ("let mut y = (nd(), 7u32); y.1 = 8u32; end(y.0);", ""),
            ("match Some(nd()) { Some(_) => {}, None => {} }", "P0245"),
            ("let n = nd().show();", "P0311"),
            (
                "let y = (one(), one()); let (a, _) = y; eat(a); eat(y.1);",
                "",
            ),
            (
                "let y = (one(), one()); let (a, _) = y; let (_, b) = y; eat(a); eat(b);",
                "",
            ),
            ("let y = (nd(), nd()); end(y.0); end(y.1);", ""),
            (
                "let y = (one(), one()); let (a, _) = y; eat(a); eat(y.0);",
                "P0310",
            ),
        ] {
            w.write(
                "main.prvb",
                format!(
                    "{prelude}
                fn one() -> Some<|S: Show| -> S> {{ {one} }}
                fn nd() -> Some<|S: Show + ?Discard| -> S> {{ {nd} }}
                fn main() {{ {body} }}"
                ),
            );
            let out = w.run(&["check", "main.prvb"]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() == expected.is_empty()
                    && err.contains(expected)
                    && !err.contains("P09"),
                "{one}, {nd}, {body}: {err}"
            );
        }
    }
}

#[test]
fn opaque_results_hide_singleton_models_and_private_bounds() {
    let w = Workspace::new();
    for witness in ["()", "1u32"] {
        for (goal, success) in [
            ("a === a", true),
            ("a === b", false),
            ("(a === b) && (a === a)", false),
            ("(a === a) || (a === b)", true),
        ] {
            w.write(
                "main.prvb",
                format!(
                    "fn make() -> Some<|S: Copy| -> S> {{ {witness} }}
                 fn main() {{ let a = make(); let b = make(); prove!({goal}); }}"
                ),
            );
            let out = w.run(&["check", "main.prvb"]);
            assert_eq!(out.status.success(), success, "{witness}, {goal}: {out:?}");
            if !success {
                assert!(
                    String::from_utf8_lossy(&out.stderr).contains("P0312"),
                    "{out:?}"
                );
            }
        }
    }
    w.write(
        "main.prvb",
        "
        trait Show {}
        trait Other {}
        impl Show for u32 {}
        impl Other for u32 {}
        fn hide() -> Some<|S: Other| -> S> {
            let x: Some<|S: Show| -> S> = 42u32;
            x
        }
        fn main() {}
    ",
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("P0225"),
        "{out:?}"
    );
}

#[test]
fn a_trait_value_itself_cannot_be_an_impl_receiver() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "
        trait Show {}
        trait Other {}
        type Message = Any<|S: Show| -> Ptr<S>>;
        impl Other for Message {}
        fn main() {}
    ",
    );
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("P0225"),
        "{out:?}"
    );
}

#[test]
fn a_local_opaque_result_does_not_promote_its_witness_to_send() {
    let w = Workspace::new();
    for (mark, accepted) in [("", true), (" + ?Send", false)] {
        w.write(
            "main.prvb",
            format!(
                "
trait Show: ?Send {{ fn show(&self) -> u32; }}
impl Show for u32 {{ fn show(&self) -> u32 {{ self }} }}
fn hidden() -> Some<|S: Show{mark}| -> S> {{ 42u32 }}
fn send<T>(_x: T) {{}}
fn main() {{ send(hidden()); }}
"
            ),
        );
        let out = w.run(&["check", "main.prvb"]);
        assert_eq!(out.status.success(), accepted, "{out:?}");
        if !accepted {
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(error.contains("P0225") && error.contains("Send"), "{error}");
        }
    }
}

#[test]
fn a_trait_value_cannot_hide_a_linear_payload_from_clear() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "
use std::boxed::Box;
trait Show { fn show(&self) -> u32; }
type Message = Any<|S: Show| -> Box<S, Malloc>>;
fn clear(v: &mut Vec<Message, Malloc>) { v.clear(); }
fn main() {}
",
    );
    let out = w.run(&["check", "main.prvb"]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(
        error.contains("P0225") && error.contains("Discard") && !error.contains("P0907"),
        "{error}"
    );
}
