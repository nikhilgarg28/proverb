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
    let out = check_opaque(&w);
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
        let out = check_opaque(&w);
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
        format!("{src}\nfn owned(m: Message) -> &u32 {{ let Any::<F>(p) = &m; &p.1 }}"),
    );
    let out = check_opaque(&w);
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
impl Show for u32 { fn show(&self) -> u32 { *self } }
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
impl Show for u32 { fn show(&self) -> u32 { *self } }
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
            let out = check_opaque(&w);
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
            let out = check_opaque(&w);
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
    let out = check_opaque(&w);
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
    let out = check_opaque(&w);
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
impl Show for u32 {{ fn show(&self) -> u32 {{ *self }} }}
fn hidden() -> Some<|S: Show{mark}| -> S> {{ 42u32 }}
fn send<T>(_x: T) {{}}
fn main() {{ send(hidden()); }}
"
            ),
        );
        let out = check_opaque(&w);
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
    // Name Vec's method directly so that a failed bound cannot send
    // method lookup through Deref to a slice. Check Discard independently
    // since clear now requires Drop<Gives = ()>.
    for (body, bound) in [
        (
            "fn clear(v: &mut Vec<Message, Malloc>) { Vec::clear(&mut v); }",
            "Drop",
        ),
        (
            "fn require<T: Discard>(_x: &T) {} fn reject(v: &Message) { require(&v); }",
            "Discard",
        ),
    ] {
        w.write(
            "main.prvb",
            format!(
                "
use std::boxed::Box;
trait Show {{ fn show(&self) -> u32; }}
type Message = Any<|S: Show| -> Box<S, Malloc>>;
{body}
fn main() {{}}
"
            ),
        );
        let out = check_opaque(&w);
        let error = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(
            error.contains("P0225")
                && error.contains(&format!("does not satisfy `{bound}`"))
                && !error.contains("P0907"),
            "{error}"
        );
    }
}

#[test]
fn linear_some_is_consumed_field_by_field_on_every_path() {
    let w = Workspace::new();
    let prelude = "
trait Show { fn show(&self) -> u32; fn end(self); }
impl Show for u32 { fn show(&self) -> u32 { *self } fn end(self) {} }
struct L<T: ?Discard> { v: T, n: u32 }
fn nd() -> Some<|S: Show + ?Discard| -> S> { 1u32 }
fn stop<T: Show + ?Discard>(t: T) { t.end() }
fn pass<T: ?Discard>(t:T)->T{t}
";
    for (body, code) in [
        ("let x=L {v:nd(), n:1}; stop(x.v);", ""),
        ("let x=L {v:nd(), n:1}; let L {v,n}=x; stop(v);", ""),
        (
            "let mut x=L {v:nd(), n:1}; stop(x.v); x.v=nd(); stop(x.v);",
            "",
        ),
        ("let x=nd(); if x.show()==1 {stop(x);} else {stop(x);}", ""),
        ("let x=nd(); if x.show()==1 {stop(x);}", "P0311"),
        ("let x=nd(); match x.show(){1=>stop(x), _=>{}}", "P0311"),
        ("let x=nd(); while x.show()==1 {stop(x);}", "P0311"),
        ("let x=nd(); let y=x.show()==1 && {stop(x); true};", "P0311"),
        ("let mut t=nd(); {let r=&mut t; *r=nd();} stop(t);", "P0311"),
        ("if let None = Some(nd()) {}", "P0245"),
        (
            "let x:Some<|S: Show + ?Discard| -> S> = 1u32; let n=L {v:x,n:1}.n;",
            "P0311",
        ),
        (
            "let x:Some<|S: Show + ?Discard| -> S> = 1u32; let n=pass((x,2u32)).1;",
            "P0311",
        ),
    ] {
        w.write("main.prvb", format!("{prelude} fn main() {{ {body} }}"));
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() == code.is_empty() && err.contains(code) && !err.contains("P09"),
            "{body}: {err}"
        );
    }
}

#[test]
fn some_proofs_use_public_facts_and_abstract_snapshots() {
    let w = Workspace::new();
    for hidden in ["()", "3u32"] {
        for (body, ok) in [
            ("let b=same(a); prove!(b === a); prove!(a === b);", true),
            ("let b=same(a); let c=same(b); prove!(c === a);", true),
            ("let b=if n==1 {a} else {a}; prove!(b === a);", true),
            (
                "let b=same(a); let x=W {v:a}; let y=W {v:b}; prove!(x === y);",
                true,
            ),
            ("let p=(a,1u32); prove!(p === p);", true),
            ("let w=M {v:a,n:1}; need(&w,&w,_);", true),
            ("let p=Some(a); prove!(p === p);", true),
            (
                "let b=same(a); let p=(a,1u32); let q=(b,1u32); prove!(p === q);",
                true,
            ),
            (
                "let b=same(a); prove!(forall |k:Nat| k === k ==> b === a);",
                true,
            ),
            (
                "let b=mk(); let s=snap!(a); let t=snap!(b); prove!(s === t);",
                false,
            ),
            ("let (x,y)=pair(); prove!(x === y);", false),
            (
                "let b=mk(); let p=(a,1u32); let q=(b,1u32); prove!(p === q);",
                false,
            ),
            ("let x=(); prove!(a === a && x === ());", true),
            ("let b=mk(); need(&a,&b,_);", false),
            ("let b=mk(); let h: @(a === b) = _;", false),
            ("let b=mk(); prove!(n === 1u32 ==> a === b);", false),
            ("let b=mk(); prove!(forall |n: Nat| a === b);", false),
            ("let b=mk(); prove!(!!(a === b));", false),
            ("let b=mk(); prove!(id(snap!(a)) === id(snap!(b)));", false),
        ] {
            w.write(
                "main.prvb",
                format!(
                    "
fn mk() -> Some<|S: Copy| -> S> {{ {hidden} }}
fn same<T: Copy>(x: T) -> (r: T) gives(@(r === x)) {{ x }}
fn need<T>(x: &T, y: &T, _h: @(x === y)) {{}}
struct W<T> {{v:T}}
struct M<T> {{v:T,n:u32}}
fn pair() -> Some<|S: Copy| -> (S,S)> {{ ({hidden},{hidden}) }}
logic fn id<T: Logical + Copy>(x:T)->T {{x}}
fn f(n:u32) {{let a=mk(); {body} }}
fn main() {{}}
"
                ),
            );
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() == ok && (ok || err.contains("P0312")) && !err.contains("P09"),
                "{hidden}, {body}: {err}"
            );
        }
    }
    w.write(
        "main.prvb",
        r#"#[derive(Copy)]
struct Empty {}
fn mk() -> Some<|S:Copy|->S> { Empty {} }
fn main(){let a=mk();let b=mk();prove!(a===b);}
"#,
    );
    let out = check_opaque(&w);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("P0312"));
}
#[test]
fn any_payload_classes_follow_the_body_and_its_binders() {
    let w = Workspace::new();
    for (ty, argument, missing) in [
        ("Any<|S:Show| -> (Box<S, Malloc>, u32)>", "x", "Discard"),
        ("Any<|S:Show| -> Box<S, Malloc>>", "Some(x)", "Discard"),
        ("Any<|S:Show + ?Send| -> Hold<S>>", "x", "Send"),
        ("Any<|S:Show| -> Hold<S>>", "x", ""),
    ] {
        w.write(
            "main.prvb",
            format!(
                "
use std::boxed::Box;
trait Show {{ fn show(&self) -> u32; }}
struct Hold<T: ?Send> {{v:Ptr<T>}}
fn eat<T>(_v:T) {{}}
fn test(x:{ty}) {{eat({argument});}}
fn main() {{}}
"
            ),
        );
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() == missing.is_empty()
                && (missing.is_empty() || err.contains("P0225") && err.contains(missing))
                && !err.contains("P09"),
            "{ty}: {err}"
        );
    }
}

#[test]
fn a_fixed_associated_item_can_be_copy_without_an_opaque_result() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
fn sum<I: Iterator<Item = u32>>(source: I) -> u32 needs(&I::Needs, &mut I::NeedsMut) {
    let mut total = 0u32;
    for x in source {
        total = total.wrapping_add(x);
    }
    total
}
fn main() {}
"#,
    );
    let out = check_opaque(&w);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn opaque_enum_ownership_follows_the_active_variant() {
    let w = Workspace::new();
    for hidden in ["1u32", "Lin { n: 1 }"] {
        for (body, code) in [
            (
                "let x = Slot::Full(make()); match x { Slot::Full(v) => v.end(), Slot::Empty => {} }",
                "",
            ),
            (
                "let x = Slot::Full(make()); if let Slot::Full(v) = x { v.end(); }",
                "",
            ),
            (
                "let v: Some<|S: Show + ?Discard| -> S> = make(); let x = Slot::Full(v); match x { Slot::Full(a) => a.end(), Slot::Empty => {} }",
                "",
            ),
            (
                "let x = Flag::Full(make()); match x { Flag::Full(v) => v.end(), Flag::Other(n) => {} }",
                "",
            ),
            (
                "let x = Slot::Full(make()); match x { Slot::Full(_) => {}, Slot::Empty => {} }",
                "P0311",
            ),
            (
                "let x = Outer { a: L { v: make(), n: 1 }, n: 2 }; if c { let p = x.a; stop(p.v); } else { stop(x.a.v); }",
                "P0305",
            ),
            (
                "let x = Outer { a: L { v: make(), n: 1 }, n: 2 }; if c { stop(x.a.v); } else { stop(x.a.v); }",
                "",
            ),
        ] {
            w.write(
                "main.prvb",
                format!(
                    "
trait Show {{ fn end(self); }}
impl Show for u32 {{ fn end(self) {{}} }}
#[derive(!Discard)]
struct Lin {{ n: u32 }}
impl Show for Lin {{ fn end(self) {{ let Lin {{ n }} = self; }} }}
struct L<T: ?Discard> {{ v: T, n: u32 }}
struct Outer<T: ?Discard> {{ a: L<T>, n: u32 }}
enum Slot<T: ?Discard> {{ Full(T), Empty }}
enum Flag<T: ?Discard> {{ Full(T), Other(u32) }}
fn make() -> Some<|S: Show + ?Discard| -> S> {{ {hidden} }}
fn stop<T: Show + ?Discard>(t: T) {{ t.end() }}
fn test(c: bool) {{ {body} }}
fn main() {{}}"
                ),
            );
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() == code.is_empty()
                    && err.contains(code)
                    && !err.contains("P09"),
                "{hidden}, {body}: {err}"
            );
        }
    }
}

#[test]
fn associated_copy_requires_a_public_promise() {
    let w = Workspace::new();
    for (bound, ok) in [("Peek", false), ("Peek + Copy", true)] {
        w.write(
            "main.prvb",
            format!(
                "
trait Peek {{ fn tag(&self) -> u32; }}
impl Peek for u32 {{ fn tag(&self) -> u32 {{ *self }} }}
trait Mk {{ type Out: {bound}; fn mk(self) -> Self::Out; }}
impl Mk for u32 {{ type Out = u32; fn mk(self) -> u32 {{ self }} }}
fn h0() -> Some<|S: Mk| -> S> {{ 3u32 }}
fn main() -> u32 {{ let m = h0().mk(); let _k = m; m.tag() }}"
            ),
        );
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() == ok && (ok || err.contains("P0310")),
            "{bound}: {err}"
        );
    }
}

#[test]
fn opaque_proofs_agree_with_generic_callers() {
    let w = Workspace::new();
    for (body, valid) in [
        ("let p = [a, a]; prove!(p === p);", true),
        ("let p = Some((a, 1u32)); prove!(p === p);", true),
        ("let p = ((a, 1u32), 2u32); prove!(p === p);", true),
        (
            "let p = M { v: a, n: 1 }; let q = M { v: a, n: 1 }; prove!(p === q);",
            true,
        ),
        ("let p = (a, 1u32); let q = same(p); prove!(p === q);", true),
        ("let (u,b)=pair();let c=same(u);prove!(u===c);", true),
        ("let p=pair(); let (u,b)=p;let q=(u,b);prove!(p===q);", true),
        ("let p=[a,a];let q=same(p);prove!(p===q);", true),
        ("let b=same(a);let p=[a,a];let q=[a,b];prove!(p===q);", true),
        ("let (u,b) = pair(); prove!(u === b);", false),
        ("let b=mk(); let p=[a,a];let q=[a,b];prove!(p===q);", false),
        (
            "let b=mk(); let p=Some((a,1u32));let q=Some((b,1u32));prove!(p===q);",
            false,
        ),
    ] {
        for witness in [
            "generic",
            "3u32",
            "()",
            "true",
            "[1u32,2u32]",
            "(1u32,2u32)",
        ] {
            let caller = if witness == "generic" {
                format!(
                    "fn f<S:Copy>(a:S,b:S,ab:(S,S)){{ {} }}",
                    body.replace("pair()", "ab").replace("let b=mk();", "")
                )
            } else {
                format!(
                    "fn mk()->Some<|S: Copy| -> S> {{ {witness} }}
                    fn pair()->Some<|S: Copy| -> (S,S)> {{ ({witness},{witness}) }}
                    fn f(){{let a=mk(); {body} }}"
                )
            };
            w.write(
                "main.prvb",
                format!(
                    "struct M<T> {{ v:T, n:u32 }}
                fn same<T: Copy>(x:T)->(r:T) gives(@(r === x)) {{x}}
                {caller}
                fn main(){{}}"
                ),
            );
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() == valid
                    && (valid || err.contains("P0312"))
                    && !err.contains("P09"),
                "{witness}: {body}: {err}"
            );
        }
    }
}

#[test]
fn associated_discard_requires_a_public_promise() {
    let w = Workspace::new();
    for hidden in ["A", "B"] {
        for (body, valid) in [
            ("let m=h().mk();", false),
            ("let _=h().mk();", false),
            ("let p=W{v:h().mk()};", false),
            (
                "let x=Slot::Full(h().mk());match x {Slot::Full(_)=>{},Slot::Empty=>{}}",
                false,
            ),
            ("let v=h().mk();if c {v.end();}", false),
            ("let x=h().mk();x.end();", true),
            (
                "let x=Slot::Full(h().mk());match x {Slot::Full(a)=>a.end(),Slot::Empty=>{}}",
                true,
            ),
        ] {
            w.write(
                "main.prvb",
                format!(
                    "trait Fin {{fn end(self);}}
impl Fin for u32 {{ fn end(self){{}} }}
trait Mk {{ type Out: Fin + ?Discard; fn mk(self) -> Self::Out; }}
struct A {{}}
struct B {{}}
#[derive(!Discard)]
struct Linear {{ n:u32 }}
impl Fin for Linear {{ fn end(self) {{let Linear {{n}}=self;}} }}
impl Mk for A {{ type Out=u32; fn mk(self)->u32 {{1u32}} }}
impl Mk for B {{ type Out=Linear; fn mk(self)->Linear {{ Linear {{n: 1}} }} }}
struct W<T:?Discard>{{v:T}}
enum Slot<T:?Discard> {{Full(T),Empty}}
fn h() -> Some<|S: Mk| -> S> {{ {hidden} {{}} }}
fn f(c:bool){{{body}}}
fn main(){{}}"
                ),
            );
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() == valid
                    && (valid || err.contains("P0311") || err.contains("P0245"))
                    && !err.contains("P09"),
                "{hidden}: {body}: {err}"
            );
        }
    }
}

/// Cross the constructors rather than testing each at just one depth.
/// Keep the generic caller and its existential versions in the same live
/// workspace so that changes in function numbering also exercise replay.
#[test]
fn opaque_constructor_products_preserve_public_equations() {
    let w = Workspace::new();
    let constructors = [
        "(@,1u32)",
        "(2u32,@)",
        "Some(@)",
        "[@,@]",
        "M{v:@,n:1}",
        "E::L(@)",
    ];
    for witness in [
        "generic",
        "3u32",
        "()",
        "true",
        "[1u32,2u32]",
        "(1u32,2u32)",
    ] {
        let mut program = String::from(
            "#[derive(Copy)]
struct M<T> { v:T, n:u32 }
#[derive(Copy)]
enum E<T> { L(T), R }
logic fn id<T: Logical + Copy>(x:T)->T {x}
fn same<T:Copy>(x:T)->(r:T) gives(@(r === x)) { x }
fn main() {}
",
        );
        if witness != "generic" {
            program.push_str(&format!("fn mk()->Some<|S:Copy|->S>{{{witness}}}\n"));
        }
        for (i, outer) in constructors.iter().enumerate() {
            for (j, inner) in constructors.iter().enumerate() {
                let shape = outer.replace('@', inner);
                let make = |name: &str| shape.replace('@', name);
                let head = if witness == "generic" {
                    "<S:Copy>(a:S){"
                } else {
                    "(){let a=mk();"
                };
                program.push_str(&format!(
                    "fn test{i}_{j}{head}
                    let b=same(a);
                    let p={};
                    let q={};
                    let r={};
                    let t=same(p);
                    prove!(p === q);
                    prove!(p === r);
                    prove!(p === t);
                    prove!(id(p) === id(q));
                    prove!(id(p) === id(r));
                    prove!(id(p) === id(t));
                }}\n",
                    make("a"),
                    make("a"),
                    make("b")
                ));
            }
        }
        w.write("main.prvb", program);
        let out = check_opaque(&w);
        assert!(
            out.status.success(),
            "{witness}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn projected_types_and_branch_facts_do_not_reveal_singletons() {
    let w = Workspace::new();
    for (ty, value) in [("()", "()"), ("u32", "1u32"), ("bool", "true")] {
        for source in ["h().mk()", "mk()"] {
            for (claim, ok) in [
                ("prove!(a === b);", false),
                ("let s=snap!(a);let t=snap!(b);prove!(s === t);", false),
                (
                    "let p=Some((a,1u32));let q=Some((b,1u32));prove!(p===q);",
                    false,
                ),
                ("if different(a,b){unreachable(_)}", false),
                ("if different(a,b){prove!(true);}", true),
                ("let c=same(a);prove!(c===a);", true),
            ] {
                w.write(
                    "main.prvb",
                    format!(
                        "trait Mk {{type Out: Copy;fn mk(self)->Self::Out;}}
struct A {{}}
impl Mk for A {{type Out={ty}; fn mk(self)->Self::Out {{{value}}}}}
fn h()->Some<|S:Mk|->S>{{A{{}}}}
fn mk()->Some<|S:Copy|->S>{{{value}}}
fn same<T:Copy>(x:T)->(r:T) gives(@(r===x)){{x}}
fn different<T:Copy>(x:T,y:T)->(r:bool) gives(@(r === true ==> !(x === y))) {{false}}
fn main(){{let a={source};let b={source};{claim}}}"
                    ),
                );
                let out = check_opaque(&w);
                let err = String::from_utf8_lossy(&out.stderr);
                assert!(
                    out.status.success() == ok
                        && (ok || err.contains("P0312"))
                        && !err.contains("P09"),
                    "{ty} {source} {claim}: {err}"
                );
            }
        }
    }
}

#[test]
fn opaque_results_in_allocating_containers() {
    let w = Workspace::new();
    for source in ["1u32", "one()"] {
        w.write(
            "main.prvb",
            r#"
trait Show { fn show(&self) -> u32; fn end(self); }
impl Show for u32 { fn show(&self) -> u32 { *self } fn end(self) {} }
fn one() -> Some<|S: Show| -> S> { 1u32 }
fn eat<T: Show>(b: Box<T, Malloc>) needs(&Heap, &Abort) { b.into_inner().end() }
fn boxed<T: ?Discard>(b: Box<T, Malloc>) -> Box<T, Malloc> { b }
fn vector<T>(x:T) -> Vec<T,Malloc> needs(&Heap,&Abort) {
    let mut v:Vec<T,Malloc> = Vec::new();
    v.push(x).or_abort();
    v
}
fn main() needs(Heap, Abort) {
    eat(Box::new(VALUE).or_abort());
    let b: Any<|S:Show| -> Box<S,Malloc>> = Any(Box::new(VALUE).or_abort());
    let Any(inner) = b;
    eat(inner);
    let pair = boxed(Box::new((VALUE,1u32)).or_abort());
    let (x,n) = pair.into_inner();
    x.end();
    let nested = boxed(Box::new(boxed(Box::new(VALUE).or_abort())).or_abort());
    eat(nested.into_inner());
    let mut v = vector(VALUE);
    if let Some(y) = v.pop() { y.end(); }
    v.clear();
    v.deinit();
}
"#
            .replace("VALUE", source),
        );
        let out = check_opaque(&w);
        assert!(
            out.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// A snapshot's type takes one argument for each type in the body that is
/// not a binder.
#[test]
fn proofs_mention_trait_values_with_other_types_in_the_body() {
    let w = Workspace::new();
    for body in [
        "Tag<S,()>",
        "Tag<S,u32>",
        "Tag<S,Y>",
        "Tag<S,Tag<u32,Y>>",
        "Box<S,Malloc>",
    ] {
        w.write(
            "main.prvb",
            format!(
                "trait Show {{ fn show(&self) -> u32; }}
struct Tag<X,Y> {{ n:u32, y:Y }}
type T1<Y> = Any<|S: Show| -> {body}>;
fn one<Y>(v:&T1<Y>) {{ let e=snap!(v); prove!(e === e); }}
fn both<Y>(a:&T1<Y>, _b:&T1<Y>, _h:@(snap!(a) === snap!(_b))) {{ let e=snap!(a); prove!(e === snap!(_b)); }}
fn inside<Y>(v:&Option<T1<Y>>) {{ let e=snap!(v); prove!(e === e); }}
fn main() {{}}"
            ),
        );
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{body}: {err}");
    }
}

/// What a call requires, and what a trait member promises, is read at the
/// types that the caller sees, also where the hidden type selects an
/// implementation with a contract of its own.
#[test]
fn opaque_calls_use_public_conditions_and_member_contracts() {
    let w = Workspace::new();
    let prelude = "
#[derive(Copy)]
struct M<T> { v:T, n:u32 }
#[derive(Copy)]
enum K<T> { A(T), B }
trait Tr {
    logic fn good(n:u32) -> Prop;
    fn num(self) -> (n:u32) gives(@(Self::good(n)));
    fn none(self) -> (r:Option<Self>) gives(@(r === None));
    fn some(self) -> (r:Option<Self>) gives(@(r === Some(self)));
    fn or(self, o:Option<Self>) -> (r:Self) gives(@(r === match o {Some(x)=>x,None=>self}));
    fn with<U:Copy>(self, u:U) -> (r:(Option<Self>,U)) gives(@(r === (None,u)));
    fn put(&mut self, v:Self) gives(@(final!(self) === v));
    fn want(&self, _o:&Option<Self>, _h:@(_o === None)) {}
}
IMPLS
impl<T:Copy> Tr for Option<T> {
    logic fn good(n:u32) -> Prop { n === 3u32 }
    fn num(self) -> (n:u32) gives(@(n === 3u32)) { 3 }
    fn none(self) -> (r:Option<Self>) gives(@(r === None)) { None }
    fn some(self) -> (r:Option<Self>) gives(@(r === Some(self))) { Some(self) }
    fn or(self, o:Option<Self>) -> (r:Self) gives(@(r === match o {Some(x)=>x,None=>self}))
    { match o {Some(x)=>x,None=>self} }
    fn with<U:Copy>(self, u:U) -> (r:(Option<Self>,U)) gives(@(r === (None,u))) { (None,u) }
    fn put(&mut self, v:Self) gives(@(final!(self) === v)) { *self=v; }
}
fn none<T:Copy>(_o:Option<T>, _h:@(_o === None)) {}
fn isnt<T:Copy>(_k:K<T>, _h:@(!(_k === K::B))) {}
fn either<T:Copy>(_o:Option<T>, _y:T, _h:@(_o === None || _o === Some(_y))) {}
fn second<T:Copy>(_p:[Option<T>;2], _h:@(_p[1] === None)) {}
fn good<T:Tr>(_a:&T, _n:u32, _h:@(T::good(_n))) {}
fn place<T:Copy>(_p:&mut Option<T>, _h:@(_p === None)) {}
fn setp<T:Copy>(p:&mut T, v:T) gives(@(final!(p) === v)) { *p=v; }
fn main() {}
";
    let methods = |ty: &str, three: &str| {
        format!(
            "impl Tr for {ty} {{
    logic fn good(n:u32) -> Prop {{ n === {three} }}
    fn num(self) -> (n:u32) gives(@(n === {three})) {{ {three} }}
    fn none(self) -> (r:Option<Self>) gives(@(r === None)) {{ None }}
    fn some(self) -> (r:Option<Self>) gives(@(r === Some(self))) {{ Some(self) }}
    fn or(self, o:Option<Self>) -> (r:Self) gives(@(r === match o {{Some(x)=>x,None=>self}}))
    {{ match o {{Some(x)=>x,None=>self}} }}
    fn with<U:Copy>(self, u:U) -> (r:(Option<Self>,U)) gives(@(r === (None,u))) {{ (None,u) }}
    fn put(&mut self, v:Self) gives(@(final!(self) === v)) {{ *self=v; }}
}}
"
        )
    };
    let impls: String = ["u32", "bool", "()", "(u32,u32)", "M<u32>"]
        .map(|ty| methods(ty, "3u32"))
        .concat();
    let prelude = prelude.replace("IMPLS", &impls);
    let valid = [
        "let mut o=Some(a);o=None;none(o,_);",
        "let mut o=Some(a);o=None;let h:@(o===None)=_;none(o,h);",
        "let k=K::A(a);isnt(k,_);",
        "let mut o=Some(a);o=None;either(o,a,_);",
        "let o=Some(a);either(o,a,_);",
        "let p=[Some(a),None];second(p,_);",
        "let mut o=Some(a);o=None;place(&mut o,_);",
        "let r=a.none();prove!(r===None);",
        "let r=a.none();none(r,_);",
        "let r=a.none();if let Some(_)=r {unreachable(_)}",
        "let r=a.some();prove!(r===Some(a));",
        "let r=a.or(Some(c));prove!(r===c);",
        "let r=a.or(None);prove!(r===a);",
        "let r=a.with(c);prove!(r.0===None);prove!(r.1===c);",
        "let r=a.with(2u32);prove!(r===(None,2u32));",
        "let mut x=a;x.put(c);prove!(x===c);",
        "let mut p=M{v:a,n:1};p.v.put(c);prove!(p.v===c);",
        "let mut o=Some(a);o=None;a.want(&o,_);",
        "let m=a.num();good(&a,m,_);",
        "let m=a.num();let k=c.num();if m<k {good(&c,m,_);} else {good(&a,k,_);}",
        "let o=Some(a);let r=o.none();prove!(r===None);",
        "let o=Some(a);let r=o.or(Some(None));prove!(r===None);",
        "let o=Some(a);let r=o.with(c);prove!(r===(None,c));",
        "let o=Some(a);let n=o.num();prove!(n===3u32);",
        "let mut p=[M{v:a,n:1},M{v:a,n:2}];setp(&mut p[1].v,c);prove!(p[1].v===c);",
        "let mut p=[(a,1u32),(a,2u32)];setp(&mut p[1].0,c);prove!(p[1].0===c);",
        "let mut p=[M{v:(a,1u32),n:1}];setp(&mut p[0].v.0,c);prove!(p[0].v.0===c);",
        "let mut p=[M{v:a,n:1}];setp(&mut p[0].n,4u32);prove!(p[0].v===a);",
    ];
    let invalid = [
        "let o=Some(a);none(o,_);",
        "let mut k=K::A(a);if n<4 {k=K::B;} isnt(k,_);",
        "let o=Some(a);either(o,c,_);",
        "let r=a.or(Some(c));prove!(r===a);",
        "let mut x=a;x.put(c);prove!(x===a);",
        // only the hidden type's own implementation says so
        "let m=a.num();prove!(m===3u32);",
        "good(&a,3u32,_);",
        "let mut p=[(a,1u32),(a,2u32)];setp(&mut p[1].0,c);prove!(p[1].0===a);",
    ];
    for hidden in [
        "generic",
        "3u32",
        "true",
        "()",
        "(1u32,2u32)",
        "M{v:1u32,n:2}",
    ] {
        let caller = |i: usize, body: &str| match hidden {
            "generic" => format!("fn f{i}<S:Tr+Copy>(n:u32,a:S,c:S){{{body}}}\n"),
            _ => format!("fn f{i}(n:u32){{let a=mk();let c=mk();{body}}}\n"),
        };
        let mut header = prelude.clone();
        if hidden != "generic" {
            header.push_str(&format!("fn mk()->Some<|S:Tr+Copy|->S>{{{hidden}}}\n"));
        }
        let all: String = (valid.iter().enumerate())
            .map(|(i, body)| caller(i, body))
            .collect();
        w.write("main.prvb", format!("{header}{all}"));
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{hidden}: {err}");
        for body in invalid {
            w.write("main.prvb", format!("{header}{}", caller(0, body)));
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && err.contains("P0312") && !err.contains("P09"),
                "{hidden}, {body}: {err}"
            );
        }
    }
}

// A successful proof of an unrelated proposition can mask a lost
// contract. Check the translation itself, even for expected rejections.
fn check_opaque(w: &Workspace) -> std::process::Output {
    let out = w
        .command(&["check", "main.prvb"])
        .env("PROVERB_TRACE_OPAQUE", "1")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    for diagnostic in [
        "omitted opaque fact",
        "invalid opaque goal",
        "mismatched opaque pair",
    ] {
        assert!(!err.contains(diagnostic), "{err}");
    }
    out
}

#[test]
fn opaque_witnesses_may_capture_a_scoped_lifetime() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
use std::lifetime::{Lifetime, Ref};
struct Table { a: u32, b: u32 }
trait Tag { fn tag(&self) -> u32; }
impl<k: Lifetime> Tag for Ref<k, Table> { fn tag(&self) -> u32 { 7u32 } }
fn hide<T: Tag>(t: T) -> Some<|S: Tag| -> S> { t }
fn main() {
    let t = Table { a: 5u32, b: 42u32 };
    using *t.lend() as r { let h = hide(r); };
    using *t.lend() as r {
        let h = if true { hide(r) } else { hide(r) };
        let other = Table { a: 1u32, b: 2u32 };
        using *other.lend() as r2 { let g = hide(r2); let _x = g.tag(); };
        let _n = h.tag();
    };
}
"#,
    );
    let out = check_opaque(&w);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn opaque_proofs_follow_values_through_control_flow_and_updates() {
    let w = Workspace::new();
    let prelude = r#"
#[derive(Copy)]
struct M<T> { v:T, n:u32 }
fn same<T:Copy>(x:T) -> (r:T) gives(@(r === x)) { x }
logic fn id<T:Logical + Copy>(x:T) -> T { x }
fn echo<T:Copy>(x:T) -> (r:T) gives(@(id(r) === id(x))) { x }
fn mkm<A:Copy>(x:A) -> (r:M<A>) gives(@(r.v === x)) { M {v:x,n:1} }
fn sw<A:Copy,B:Copy>(x:A,y:B) -> (r:(B,A)) gives(@(r.0 === y), @(r.1 === x)) { (y,x) }
fn setp<T:Copy>(p:&mut T,v:T) gives(@(final!(p) === v)) { *p=v; }
#[derive(Copy)]
enum K<T> { A(T), B }
fn either<T:Copy>(x:T)->(r:Option<T>) gives(@(r===None || r===Some(x))) {Some(x)}
fn readp<T:Copy>(p:&(T,u32))->(r:T) gives(@(r===p.0)){p.0}
fn unchanged<T:Copy>(p:&mut M<T>) gives(@(final!(p)===p)){}
fn first<T:Copy>(p:&[T;2])->(r:Option<T>) gives(@(r===Some(p[0]))){Some(p[0])}
fn none<T:Copy>(_x:T)->(r:Option<T>) gives(@(r===None)){None}
fn clr<T:Copy>(p:&mut Option<T>) gives(@(final!(p)===None)){*p=None;}
fn setmv<T:Copy>(p:&mut M<T>,v:T) gives(@(final!(p).v===v)){p.v=v;}
fn rmv<T:Copy>(p:M<T>)->(r:T) gives(@(r===p.v)){p.v}
fn readmv<T:Copy>(p:&M<T>)->(r:T) gives(@(r===p.v)){p.v}
fn sel<T:Copy>(o:Option<T>,d:T)->(r:T)
    gives(@(r===match o {Some(x)=>x,None=>d})){match o {Some(x)=>x,None=>d}}
fn present<T:Copy>(o:Option<T>) -> (r:bool)
    gives(@(r === match o { Some(_) => true, None => false }))
{ match o { Some(_) => true, None => false } }
fn number<T:Copy>(o:Option<T>) -> (r:u32)
    gives(@(r === match o { Some(_) => 1u32, None => 2u32 }))
{ match o { Some(_) => 1u32, None => 2u32 } }
fn main() {}
"#;
    // Keep witnesses with the same representation as the ordinary fields,
    // the integer bounds proofs, and the containers under test.
    for hidden in [
        "generic",
        "3u32",
        "true",
        "()",
        "(1u32,2u32)",
        "[1u32,2u32]",
    ] {
        let caller = |i: usize, body: &str| {
            if hidden == "generic" {
                format!("fn f{i}<S:Copy>(n:u32,a:S,c:S){{{body}}}\n")
            } else {
                format!("fn f{i}(n:u32){{let a=mk();let c=mk();{body}}}\n")
            }
        };
        let mut header = prelude.to_string();
        if hidden != "generic" {
            header.push_str(&format!("fn mk()->Some<|S:Copy|->S>{{{hidden}}}\nfn pair()->Some<|S:Copy|->(S,S)>{{({hidden},{hidden})}}\n"));
        }
        // Generate nested eliminations separately from nested patterns.
        // Each new match scrutinizes the preceding arm's bound variable.
        let mut valid = header.clone();
        // Re-inspecting an outer binder after refinement can compile
        // to a constructor application instead of a bare variable.
        // The second match has one impossible runtime arm (RFC 0202).
        // Keep both constructors in the contract and in the caller's goal.
        for (j, (branches, runtime)) in [
            (
                "Some(_) => match i {Some(_) => true,None => false}, None => false",
                "Some(_) => match i {Some(_) => true,None => unreachable(_)}, None => false",
            ),
            (
                "Some(_) => true, None => match i {Some(_) => false, None => true}",
                "Some(_) => true, None => match i {Some(_) => unreachable(_), None => true}",
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let nested =
                |arms: &str| format!("match o {{Some(i) => match i {{{arms}}},None => false}}");
            let m = nested(branches);
            let body = nested(runtime);
            valid.push_str(&format!(
                "fn again{j}<T:Copy>(o:Option<Option<T>>)->(r:bool) gives(@(r==={m})) {{ {body} }}\n"
            ));
            valid.push_str(&caller(
                110 + j,
                &format!("let o=Some(Some(a));let r=again{j}(o);prove!(r==={m});"),
            ));
        }
        let mut ty = String::from("T");
        let mut value = String::from("a");
        let mut claim = String::from("true");
        for depth in 1..=4 {
            ty = format!("Option<{ty}>");
            value = format!("Some({value})");
            claim = format!(
                "match x{depth} {{ Some(x{}) => {claim}, None => false }}",
                depth - 1
            );
            if depth == 1 {
                continue;
            }
            let fun = format!(
                "fn nested{depth}<T:Copy>(x{depth}:{ty})->(r:bool) gives(@(r==={claim})) {{ {claim} }}\n"
            );
            let call = format!("let x{depth}={value}; let r=nested{depth}(x{depth});");
            valid.push_str(&fun);
            valid.push_str(&caller(
                100 + depth,
                &format!("{call} prove!(r==={claim});"),
            ));
            let wrong = claim.replace("true", "false");
            let invalid = caller(0, &format!("{call} prove!(r==={wrong});"));
            w.write("main.prvb", format!("{header}{fun}{invalid}"));
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && err.contains("P0312") && !err.contains("P09"),
                "{hidden}, depth {depth}: {err}"
            );
        }
        let pair = if hidden == "generic" {
            "(a,c)"
        } else {
            "pair()"
        };
        let projection = format!("let p={pair}; prove!(id(p.0)===id(p.0));");
        for (i, body) in [
            projection.as_str(),
            // No payload supplies the type of the right-hand constructor.
            "let mut o=Some(a);o=None;prove!(o===None);",
            "let o=none(a);prove!(o===None);",
            "let mut o=K::A(a);o=K::B;prove!(o===K::B);",
            "let r=either(a);prove!(r===None || r===Some(a));",
            "let p=(a,3u32);let r=readp(&p);prove!(r===a);",
            "let mut p=M{v:a,n:3};unchanged(&mut p);prove!(p.v===a);",
            "let p=[a,a];let r=first(&p);prove!(r===Some(a));",
            "let mut o=Some(a);o=None;let h:@(o===None)=_;",
            "let p=[([a],false)];let q=same(p);prove!(p===q);",
            "let mut o=Some(a);clr(&mut o);prove!(o===None);",
            "let mut p=M{v:a,n:3};setmv(&mut p,c);prove!(p.v===c);",
            "let p=M{v:a,n:3};let r=rmv(p);prove!(r===a);",
            "let p=M{v:a,n:3};let r=readmv(&p);prove!(r===a);",
            "let r=sel(None,a);prove!(r===a);",
            "let mut p=[Some(a),Some(a)];p[1]=None;prove!(p[1]===None);",
            "let o=Some(a);prove!(!(o===None));",
            "let mut o=Some(Some(a));o=Some(None);prove!(o===Some(None));",
            "let o=Some(a); let r=present(o); prove!(r===match o {Some(_)=>true,None=>false});",
            "let o=Some(a); let r=number(o); prove!(r===match o {Some(_)=>1u32,None=>2u32});",
            "let o=Some((a,true)); let r=present(o); prove!(r===match o {Some(_)=>true,None=>false});",
            "let o=Some((true,a)); let r=present(o); prove!(r===match o {Some(_)=>true,None=>false});",
            "let o=Some(Some(a)); let r=present(o); prove!(r===match o {Some(_)=>true,None=>false});",
            "let r=mkm(a); prove!(r.v===a);",
            "let r=sw(a,2u32); prove!(r.1===a); prove!(r.0===2u32);",
            "let mut x=a; setp(&mut x,c); prove!(x===c);",
            "let p=[a,c]; let mut i=0usize; while i<2 {let x=p[i];let b=same(x);prove!(b===x);i=i+1;}",
            "let r=mkm((a,c)); prove!(r.v===(a,c));",
            "let r=mkm((a,true)); prove!(r.v===(a,true));",
            "let r=mkm((true,a)); prove!(r.v===(true,a));",
            "let r=mkm(Some(a)); prove!(r.v===Some(a));",
            "let p=mkm(a); let r=mkm(p); prove!(r.v===p);",
            "let p=[a,c]; let r=mkm(p); prove!(r.v===p);",
            "let r=sw((a,c),2u32); prove!(r.1===(a,c));",
            "let r=sw(a,c); let s=sw(r.0,r.1); prove!(s.0===a);",
            "let mut p=M{v:a,n:1}; setp(&mut p.v,c); prove!(p.v===c);",
            "let mut p=(a,c); setp(&mut p.0,c); prove!(p.0===c);",
            "let mut p=[a,c]; setp(&mut p[0],c); prove!(p[0]===c);",
            "let mut p=(a,c); setp(&mut p,(c,a)); prove!(p===(c,a));",
            "let p=[a,c]; let mut i=0usize; while i<2 {let b=same(p[i]);prove!(b===p[i]);i=i+1;}",
            "let p=[a,c]; let mut i=0usize; while i<2 {prove!(id(p[i])===id(p[i]));i=i+1;}",
            "let p=[(a,true),(c,false)]; let mut i=0usize; while i<2 {let x=p[i];prove!(x===p[i]);i=i+1;}",
            "let mut x=a; if n<5 { x=c; } let b=same(x); if n<10 { let m=n+1; } prove!(b===x);",
            "let mut x=a; while n<5 { let b=same(x); prove!(b===x); x=c; } let b=same(x); prove!(x===b);",
            "let mut x=a; while n<5 { x=same(x); } let b=same(x); if n<10 { let m=n+1; }",
            "let x=if n<4 {a} else {c}; let b=same(x); prove!(b===x);",
            "let x=Some(Some(a)); if let Some(Some(y))=x { let b=same(y); prove!(b===y); }",
            "let x=Some(Some(Some(a))); if let Some(Some(Some(y)))=x { prove!(id(y)===id(y)); }",
            "if let Some(x)=Some(a) { prove!(x===a); let b=same(x); if n<10 { let m=n+1; } }",
            "let p=[a,a]; let q=p[1]; prove!(p[0]===a); prove!(q===a);",
            "let mut p=M {v:a,n:1}; p.n=2; prove!(p.v===a); p.v=c; prove!(p.n===2u32);",
            "let mut p=M {v:a,n:1}; if n<10 {p.n=2;} prove!(p.v===a);",
            "let b=echo(a); if n<10 {let m=n+1;} prove!(id(b)===id(a));",
            "prove!(id(a)===id(a));",
            "let x=Some(a);let y=same(x);prove!(id(x)===id(y));",
            "let x=id(a); prove!(x===x);",
            "let p=[(a,false)]; let q=same(p); prove!(p===q);",
            "let p=[(false,a)]; let q=same(p); prove!(p===q);",
            "let p=[Some((a,false))]; let q=same(p); prove!(p===q);",
            "let p=[[(a,false)]]; let q=same(p); prove!(p===q);",
            "let p=[(a,false)]; prove!(p[0]===(a,false));",
            "let x=snap!(a); let y=snap!(a); prove!(id(x)===id(y));",
            "let p=[[a,a],[c,c]]; let q=p[1]; prove!(q[0]===c); prove!(p[1][0]===c);",
            "let mut p=M{v:a,n:1}; p.n=2; let q=same(p); prove!(p===q);",
            "let mut p=[a,a]; p[1]=c; let q=same(p); prove!(p===q);",
            "let mut p=M{v:a,n:1}; p.v=c; let q=M{v:c,n:1}; prove!(p===q);",
            "let mut p=M{v:a,n:1}; if n<5 {p.v=c;} let q=same(p); prove!(p===q);",
            "prove!(id((a,1u32))===id((a,1u32)));",
            "let p=[a,c]; prove!(id(p[0])===id(a));",
            "let mut p=[a,a]; p[0]=c; prove!(p[0]===c); prove!(p[1]===a);",
            "let mut p=M {v:a,n:1}; if n<10 {p.v=c;} let b=same(p.v); prove!(p.v===b);",
            "let mut p=M {v:a,n:1}; while n<10 {p.v=c;} let b=same(p.v); prove!(b===p.v);",
            "let p=[(a,1u32),(c,2u32)]; let (v,m)=p[1]; prove!(v===c);",
        ].into_iter().enumerate() {
            valid.push_str(&caller(i,body));
        }
        w.write("main.prvb", valid);
        let out = check_opaque(&w);
        assert!(
            out.status.success(),
            "{hidden}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // Check negatives separately so a failure cannot mask another claim.
        for body in [
            "let o=Some(a);let r=present(o);prove!(r===match o {Some(_)=>false,None=>true});",
            "let o=Some(a);prove!(o===None);",
            "let o=K::A(a);prove!(o===K::B);",
            "let r=either(a);prove!(r===None);",
            "let o=none(a);prove!(o===Some(a));",
            "let mut p=M{v:a,n:3};setmv(&mut p,c);prove!(p.v===a);",
            "let r=sel(None,a);prove!(r===c);",
            "let r=mkm(a); prove!(r.v===c);",
            "let r=sw(a,2u32); prove!(r.1===c);",
            "let mut x=a; setp(&mut x,c); prove!(x===a);",
            "let r=mkm((a,c)); prove!(r.v===(c,a));",
            "let mut p=[a,c]; setp(&mut p[0],c); prove!(p[0]===a);",
            "let p=[a,c];let mut i=0usize;while i<2 {let b=same(p[i]);prove!(b===a);i=i+1;}",
            "let x=if n<4 {a} else {c}; prove!(x===a);",
            "let p=[a,c]; prove!(p[1]===a);",
            "let p=[(a,false)]; let q=[(a,true)]; prove!(p===q);",
            "let mut p=M {v:a,n:1}; p.v=c; prove!(p.v===a);",
            "if let Some(x)=Some(a) { prove!(x===c); }",
            "let x=Some(Some(a)); if let Some(Some(y))=x { prove!(c===y); }",
            "let b=echo(a); prove!(id(b)===id(c));",
            "let mut p=[a,c]; p[0]=c; prove!(p[0]===a);",
            "let mut p=M{v:a,n:1}; if n<5 {p.v=c;} prove!(p.v===a);",
            "let x=snap!(a); let y=snap!(c); prove!(id(x)===id(y));",
            // A model equality gives no equality of snapshots.
            "let b=same(a); prove!(id(snap!(b))===id(snap!(a)));",
        ] {
            w.write("main.prvb", format!("{header}{}", caller(0, body)));
            let out = check_opaque(&w);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && err.contains("P0312") && !err.contains("P09"),
                "{hidden}, {body}: {err}"
            );
        }
    }
}

/// `<<S as Out>::X as Two>::Y` of a hidden `S` is stored as the witness has
/// it, and the caller still knows it by its bounds only.
#[test]
fn projections_of_projections_of_hidden_types_are_stored() {
    let w = Workspace::new();
    let prelude = "
trait Two { type Y: Copy; fn y(&self) -> Self::Y; }
trait Out { type X: Two; fn x(&self) -> Self::X; }
trait Top { type Z: Out; fn z(&self) -> Self::Z; }
impl Two for u8 { type Y = (); fn y(&self) -> () { () } }
impl Out for u16 { type X = u8; fn x(&self) -> u8 { 1 } }
impl Top for u64 { type Z = u16; fn z(&self) -> u16 { 1 } }
fn mk() -> Some<|S: Out| -> S> { 1u16 }
fn top() -> Some<|S: Top| -> S> { 1u64 }
fn at<T: Copy>(_t: T) -> Some<|S: Out| -> S> { 1u16 }
fn last<T: Out>(a: T) -> <T::X as Two>::Y { a.x().y() }
";
    let bodies = [
        ("let _x = mk().x().y();", None),
        ("let a = mk().x(); let _x = a.y();", None),
        ("let _x = last(mk());", None),
        ("let _x = top().z().x().y();", None),
        ("let _p = [Some(mk().x().y()), None];", None),
        (
            "let a: Some<|S: Out| -> S> = 1u16; let _x = a.x().y();",
            None,
        ),
        ("let _x = at(1u32).x().y();", None),
        ("let _x: () = mk().x().y();", Some("P0200")),
        (
            "let a = mk().x().y(); let b = mk().x().y(); prove!(a === b);",
            Some("P0312"),
        ),
    ];
    for (body, code) in bodies {
        w.write("main.prvb", format!("{prelude}fn main() {{ {body} }}\n"));
        let out = check_opaque(&w);
        let err = String::from_utf8_lossy(&out.stderr);
        match code {
            None => assert!(out.status.success(), "{body}: {err}"),
            Some(code) => assert!(
                !out.status.success() && err.contains(code) && !err.contains("P09"),
                "{body}: {err}"
            ),
        }
    }
}
