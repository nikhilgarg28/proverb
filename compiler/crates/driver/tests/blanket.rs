//! RFC 0244 on generated impls and on an executable generic call.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn a_declared_method_wins() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        format!(
            "{}\nfn main() -> u32 {{ chosen() }}",
            include_str!("../../../../litmus/blanket/bound-method.accept.prvb")
        ),
    );
    let out = w.run(&["run", "main.prvb", "--backend", "c"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn generated_closure_overlaps() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"trait Step { fn apply(&self, n:u32) -> u32; }
impl<T> Step for T { fn apply(&self, n:u32) -> u32 { n } }
fn run<F: Step>(f:F) -> u32 { f.apply(2u32) }
fn main() -> u32 { run(|n| n) }
"#,
    );
    let out = w.run(&["check", "main.prvb"]);
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && text.contains("P0235") && text.contains("Step"),
        "{out:?}"
    );
}

#[test]
fn packages() {
    let w = Workspace::new();
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages/blanket");
    let mut wrong = Vec::new();
    for name in [
        "module.accept",
        "sibling.reject",
        "ordinary-return.reject",
        "downstream.accept",
        "downstream-hit.reject",
        "uncovered.reject",
    ] {
        let case: serde_json::Value =
            serde_json::from_slice(&std::fs::read(fixtures.join(format!("{name}.json"))).unwrap())
                .unwrap();
        let files = serde_json::from_value(case["files"].clone()).unwrap();
        proverb_testkit::package_fixture::materialize(&w.0.join(name), "app", &files).unwrap();
        let out = w.run(&["check", &format!("{name}/app")]);
        let text = String::from_utf8_lossy(&out.stderr);
        let success = match case["error"]["contains"].as_str() {
            Some(why) => {
                !out.status.success() && text.contains(why) && text.contains("app/src/lib.prvb")
            }
            None => out.status.success(),
        };
        if !success {
            wrong.push(format!("{name}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn execute(src: &str, expected: i32, backend: &str, profile: &str) {
    let w = Workspace::new();
    w.write("main.prvb", src);
    let out = w.run(&[
        "run",
        "main.prvb",
        "--aot",
        "--backend",
        backend,
        "--profile",
        profile,
    ]);
    assert_eq!(
        out.status.code(),
        Some(expected),
        "{backend} {profile}: {src}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pass_blanket_tables() {
    let source = r#"
trait A { fn a(&self) -> u32; }
trait B { fn b(&self) -> u32; }
impl<T: A> B for T { fn b(&self) -> u32 { self.a().wrapping_add(1u32) } }
impl A for u8 { fn a(&self) -> u32 { 4u32 } }
trait Count { fn count(&self)->u32; }
impl<T> Count for T {fn count(&self)->u32 {2u32}}
fn read<T:Count>(x:&T)->u32 {x.count()}
fn open<T>(x:&T)->u32 {read<T>(&x)}
fn h<T: B>(x: &T) -> u32 { x.b() }
fn g<T: A>(x: &T) -> u32 { h(x) }
fn outer<T:A>(x:&T)->u32 {g(x)}
fn main() -> u32 { let x = 1u8; outer(&x).wrapping_add(open(&x)) }
"#;
    for backend in ["c", "llvm", "cranelift"] {
        for profile in ["dev", "release"] {
            execute(source, 7, backend, profile);
        }
    }
}

#[test]
fn run_package_examples() {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages/blanket");
    for (name, extra, body, want) in [
        (
            "bound",
            "impl A for u8 {fn a(&self)->u32 {5u32}}",
            "let x=1u8; f(&x)",
            5,
        ),
        ("concrete-bound", "", "test()", 43),
        ("super", "", "test()", 43),
        ("projection", "", "g(f<bool>(6u32))", 6),
        ("method", "", "let x=1u8; f(&x)", 1),
        ("bound-output", "impl A for u8 {}", "f<u8>(7u32)", 7),
        (
            "abstract-item",
            "impl A for u8 {} impl Source for bool {type Item=u8;}",
            "let x=1u8; f<bool>(&x); 9u32",
            9,
        ),
        (
            "linear",
            "",
            "let x=Lin {a:1u32}; let n=test(&x); let Lin {a}=x; n.wrapping_add(a)",
            44,
        ),
        (
            "packed",
            "impl Show for u8 {} logic fn one() -> @(foundation::mem::is_pow2(1)) {foundation::mem::pow2_is_pow2(0)}",
            "let _h=one(); let (_a,p,b,t)=std::heap::nothing(1usize); let x:Pack=Any(p); test(&x); std::heap::forget_nothing(b,t); 6u32",
            6,
        ),
    ] {
        let case: serde_json::Value = serde_json::from_slice(
            &std::fs::read(path.join(format!("{name}.accept.json"))).unwrap(),
        )
        .unwrap();
        let src = case["files"]["app/src/lib.prvb"].as_str().unwrap();
        execute(
            &format!("{src}\n{extra}\nfn main()->u32 {{ {body} }}"),
            want,
            "c",
            "dev",
        );
    }
}

#[test]
fn opened_witness_passes_a_nested_premise() {
    let case: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../litmus-packages/blanket/opened.accept.json"
    ))
    .unwrap();
    let source = case["files"]["app/src/lib.prvb"].as_str().unwrap();
    for backend in ["c", "cranelift", "llvm"] {
        for profile in ["dev", "release"] {
            execute(source, 9, backend, profile);
        }
    }
}

#[test]
fn drop_reads_the_table_of_a_constructor_argument() {
    let source = r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
trait A { fn tag(&self)->i32; }
impl A for u8 {fn tag(&self)->i32 {65i32}}
trait B {fn emit_tag(&self);}
impl<T:A> B for T {fn emit_tag(&self){let _=putchar(self.tag());}}
struct W<T:B> { x:T }
impl<T:B> Drop for W<T> {
    type Needs=();
    type NeedsMut=();
    type Gives=();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { self.x.emit_tag(); }
}
fn consume<X>(_x:X) {}
fn wrap<T:A>(x:T) { consume<W<T>>(W {x}) }
fn main(){wrap(0u8)}
"#;
    let w = Workspace::new();
    w.write("main.prvb", source);
    for profile in ["dev", "release"] {
        let out = w.run(&["run", "main.prvb", "--backend", "c", "--profile", profile]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"A");
    }
}
