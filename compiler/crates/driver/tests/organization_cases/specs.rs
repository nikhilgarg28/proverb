//! Module specs (RFC 0051, chapter 51): programs written from a description
//! of a module's two blocks, checked by the compiler and by the Lean model
//! (`lean/Reference/Organization/Specs.lean`) from the same description.
//!
//! Each variation adds declarations with names of its own to one module
//! `m`, so variations combine. A case is one variation or two.

use super::{Scratch, package, proverb, reference};
use serde_json::{Value, json};

/// The rule each diagnostic code of the compiler reports for module specs.
pub(crate) const RULES: &[(&str, &str)] = &[
    ("P0120", "mod.spec"),
    ("P0121", "mod.spec.items"),
    ("P0122", "mod.spec.closed"),
    ("P0123", "mod.spec.final"),
    ("P0124", "mod.spec.restate"),
    ("P0126", "mod.spec.private"),
    ("P0127", "mod.spec.complete"),
    ("P0251", "mod.spec.restate"),
    ("P0252", "mod.spec.fields"),
];

/// The warning that reports an incomplete module (`mod.spec.complete`).
pub(crate) const INCOMPLETE: &str = "W0006";

fn decl(target: &str) -> Value {
    json!({"decl": {"target": target}})
}
fn bound(name: &str) -> Value {
    json!({"bound": {"name": name}})
}
fn lit(text: &str) -> Value {
    json!({"lit": {"text": text}})
}
fn app(head: &str, args: Vec<Value>) -> Value {
    json!({"app": {"head": decl(head), "args": args}})
}
fn param(name: &str, ty: &str) -> Value {
    json!({"name": name, "mode": "", "ty": decl(ty)})
}
fn entry(prop: Value) -> Value {
    json!({"name": null, "prop": prop})
}

/// A runtime function `fn(x: u32) -> (r: u32)` with the given contract.
fn sig(x: &str, r: &str, needs: Vec<Value>, gives: Vec<Value>, trusted: Option<&str>) -> Value {
    json!({
        "kind": "fn", "trusted": trusted, "ext": false, "generics": [],
        "params": [param(x, "u32")], "results": [param(r, "u32")],
        "needs": needs.into_iter().map(entry).collect::<Vec<_>>(),
        "gives": gives.into_iter().map(entry).collect::<Vec<_>>(),
        "wheres": [],
    })
}

fn item(name: &str, kind: &str, block: &str) -> Value {
    json!({
        "name": name, "kind": kind, "block": block, "visibility": false, "sig": null,
        "complete": true, "fields": [], "ext": false, "attributes": [],
    })
}

fn with(mut value: Value, key: &str, v: Value) -> Value {
    value[key] = v;
    value
}

fn field(name: &str, ty: &str) -> Value {
    json!({"name": name, "ty": decl(ty)})
}

/// One way to write part of module `m`.
#[derive(Clone)]
struct Variation {
    label: &'static str,
    /// declarations in `pub spec mod m { .. }`
    spec: String,
    /// declarations in `impl mod m { .. }`
    implementation: String,
    /// declarations after both blocks, at the top of the crate
    outside: String,
    /// what it adds to the description: lists are appended, numbers added
    model: Value,
}

fn variation(label: &'static str, spec: &str, implementation: &str, model: Value) -> Variation {
    Variation {
        label,
        spec: spec.into(),
        implementation: implementation.into(),
        outside: String::new(),
        model,
    }
}

fn variations() -> Vec<Variation> {
    let lt100 = |x: &str| app("<", vec![bound(x), lit("100")]);
    let plus1 = |r: &str, x: &str| app("===", vec![bound(r), app("+", vec![bound(x), lit("1")])]);
    let next = |x: &str, r: &str, needs: Value, trusted: Option<&str>| {
        sig(x, r, vec![needs], vec![plus1(r, x)], trusted)
    };
    let open_fn = |name: &str, s: Value| {
        with(
            with(item(name, "function", "spec"), "sig", s),
            "complete",
            json!(false),
        )
    };
    let impl_fn = |name: &str, s: Value| with(item(name, "function", "impl"), "sig", s);
    let spec_next = "pub fn next(x: u32) -> (r: u32) needs(@(x < 100)) gives(@(r === x + 1));";
    let impl_next = |x: &str, r: &str, needs: &str, marks: &str| {
        format!(
            "{marks}fn next({x}: u32) -> ({r}: u32) needs(@({needs})) gives(@({r} === {x} + 1)) {{ {x} + 1 }}"
        )
    };
    let refs = |name: &str, target: &str, via_import: bool| json!({"refs": [{"name": name, "target": target, "traitImportedInImpl": via_import}]});
    let added = |a: Value| json!({"added": [a]});
    let trait_impl = |t: &str, trait_origin: &str, head_origin: &str| {
        json!({"traitImpl": {"trait": t, "traitOrigin": trait_origin,
            "headOrigin": head_origin, "declared": false}})
    };
    let mut v = vec![
        variation(
            "an open function restated",
            spec_next,
            &impl_next("x", "r", "x < 100", ""),
            json!({"items": [open_fn("next", next("x", "r", lt100("x"), None)),
                             impl_fn("next", next("x", "r", lt100("x"), None))]}),
        ),
        variation(
            "restated with renamed parameter and result",
            spec_next,
            &impl_next("y", "s", "y < 100", ""),
            json!({"items": [open_fn("next", next("x", "r", lt100("x"), None)),
                             impl_fn("next", next("y", "s", lt100("y"), None))]}),
        ),
        variation(
            "restated with another contract",
            spec_next,
            &impl_next("x", "r", "x <= 99", ""),
            json!({"items": [open_fn("next", next("x", "r", lt100("x"), None)),
                             impl_fn("next", next("x", "r",
                                app("<=", vec![bound("x"), lit("99")]), None))]}),
        ),
        variation(
            "restated with a trusted mark the spec does not write",
            spec_next,
            &impl_next("x", "r", "x < 100", "trusted \"believe me\" "),
            json!({"items": [open_fn("next", next("x", "r", lt100("x"), None)),
                             impl_fn("next", next("x", "r", lt100("x"), Some("believe me")))],
                   "added": [{"trusted": {"fn": "next", "declared": true}}]}),
        ),
        variation(
            "an open function the implementation leaves out",
            "pub fn left(x: u32) -> (r: u32) needs(@(x < 100)) gives(@(r === x + 1));",
            "",
            json!({"items": [open_fn("left", next("x", "r", lt100("x"), None))]}),
        ),
        variation(
            "a complete function written again",
            "pub fn once() -> u32 { 1 }",
            "fn once() -> u32 { 1 }",
            json!({"items": [item("once", "function", "spec"), item("once", "function", "impl")]}),
        ),
        variation(
            "a visibility written in the implementation",
            "",
            "pub fn helper() -> u32 { 1 }",
            json!({"items": [with(item("helper", "function", "impl"), "visibility", json!(true))]}),
        ),
        variation(
            "an open struct with a hidden field",
            "pub struct Stats { pub pushes: u64, .. }",
            "struct Stats { pushes: u64, dropped: u64 }",
            json!({"items": [
                with(with(item("Stats", "struct", "spec"), "complete", json!(false)),
                     "fields", json!([field("pushes", "u64")])),
                with(item("Stats", "struct", "impl"), "fields",
                     json!([field("pushes", "u64"), field("dropped", "u64")]))]}),
        ),
        variation(
            "an open struct whose listed field has another type",
            "pub struct Counts { pub pushes: u64, .. }",
            "struct Counts { pushes: u32, dropped: u64 }",
            json!({"items": [
                with(with(item("Counts", "struct", "spec"), "complete", json!(false)),
                     "fields", json!([field("pushes", "u64")])),
                with(item("Counts", "struct", "impl"), "fields",
                     json!([field("pushes", "u32"), field("dropped", "u64")]))]}),
        ),
        variation(
            "a spec naming a type the implementation declares",
            "type Alias = Hidden;",
            "struct Hidden { n: u32 }",
            refs("Hidden", "impl", false),
        ),
        variation(
            "a spec signature opening a body in the implementation",
            "pub logic fn small(n: Nat) -> Prop; \
             pub fn guarded(x: u32) -> u32 needs(@(unfold!(small(x))));",
            "logic fn small(n: Nat) -> Prop { n < 100 } \
             fn guarded(x: u32) -> u32 needs(@(unfold!(small(x)))) { x }",
            json!({"unfolds": [{"fn": "small", "inRuntimeBody": false, "body": "impl",
                                "bodyNamesImpl": false}]}),
        ),
        variation(
            "an undeclared impl of the spec's trait for u32",
            "pub trait Tag { fn id() -> u32; }",
            "impl Tag for u32 { fn id() -> u32 { 7 } }",
            added(trait_impl("Tag", "spec", "outside")),
        ),
        variation(
            "an impl of the spec's trait for a type of the implementation",
            "pub trait Mark { fn mark() -> u32; }",
            "struct Inner { n: u32 } impl Mark for Inner { fn mark() -> u32 { 1 } }",
            added(trait_impl("Mark", "spec", "impl")),
        ),
        variation(
            "a public method added to another module's type",
            "",
            "mod h { impl crate::other::Widget { pub fn len(&self) -> u32 { 0 } } }",
            added(
                json!({"inherent": {"member": "len", "typeOrigin": "outside",
                                      "wide": true, "declared": false}}),
            ),
        ),
        variation(
            "a method limited to the module added to another module's type",
            "",
            "mod k { impl crate::other::Widget { pub(super) fn size(&self) -> u32 { 0 } } }",
            added(
                json!({"inherent": {"member": "size", "typeOrigin": "outside",
                                      "wide": false, "declared": false}}),
            ),
        ),
        variation(
            "an undeclared trusted helper",
            "",
            "trusted \"believe me\" fn z() -> (r: u32) gives(@(r === 0)) { 0 }",
            added(json!({"trusted": {"fn": "z", "declared": false}})),
        ),
        variation(
            "a pub extern struct in a child module of the implementation",
            "",
            "mod abi { pub extern struct Pkt { pub a: u32 } }",
            added(json!({"pubExtern": {"name": "Pkt"}})),
        ),
        variation(
            "a spec mod inside the implementation",
            "",
            "spec mod cache { pub(super) fn get(k: u32) -> u32 { k } }",
            added(json!({"specMod": {"name": "cache"}})),
        ),
    ];
    // `crate::other::Widget` for the inherent-member variations
    for x in &mut v {
        if x.implementation.contains("crate::other::Widget") {
            x.outside = "pub mod other { pub struct Widget { pub n: u32 } }".into();
        }
    }
    v
}

fn empty_module() -> Value {
    json!({
        "name": "m", "specs": 1, "impls": 1, "implVisibility": false, "sameFile": false,
        "plainChildInSpec": false, "items": [], "nestedMissing": [], "refs": [],
        "unfolds": [], "added": [], "definitions": [],
    })
}

fn merge(into: &mut Value, part: &Value) {
    for (key, value) in part.as_object().unwrap() {
        match value {
            Value::Array(list) => into[key]
                .as_array_mut()
                .unwrap()
                .extend(list.iter().cloned()),
            Value::Number(n) => {
                into[key] = json!(into[key].as_u64().unwrap() + n.as_u64().unwrap())
            }
            other => into[key] = other.clone(),
        }
    }
}

struct Case {
    label: String,
    source: String,
    model: Value,
}

fn case(parts: &[&Variation], with_implementation: bool) -> Case {
    let mut model = empty_module();
    let mut spec = String::new();
    let mut implementation = String::new();
    let mut outside = String::new();
    for p in parts {
        merge(&mut model, &p.model);
        spec.push_str(&format!("    {}\n", p.spec));
        implementation.push_str(&format!("    {}\n", p.implementation));
        if !p.outside.is_empty() && !outside.contains(&p.outside) {
            outside.push_str(&p.outside);
            outside.push('\n');
        }
    }
    let mut source = format!("pub spec mod m {{\n{spec}}}\n");
    if with_implementation {
        source.push_str(&format!("impl mod m {{\n{implementation}}}\n"));
    } else {
        model["impls"] = json!(0);
        // only what the spec writes is described
        let items: Vec<Value> = model["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|i| i["block"] == "spec")
            .cloned()
            .collect();
        model["items"] = json!(items);
        for key in ["added", "unfolds", "refs"] {
            model[key] = json!([]);
        }
    }
    source.push_str(&outside);
    let label = parts.iter().map(|p| p.label).collect::<Vec<_>>().join("; ");
    Case {
        label: if with_implementation {
            label
        } else {
            format!("{label}; no implementation")
        },
        source,
        model: json!({"kind": "moduleSpec", "module": model}),
    }
}

fn cases() -> Vec<Case> {
    let all = variations();
    let mut out = Vec::new();
    for (i, a) in all.iter().enumerate() {
        out.push(case(&[a], true));
        // pairs with the first variation, so every rule is also checked
        // beside a correct restatement; not where both write `next`, which
        // would declare it twice
        if i > 0 && !a.spec.contains("fn next(") {
            out.push(case(&[&all[0], a], true));
        }
    }
    // without an implementation only the spec's own rules apply
    out.push(case(&[&all[0]], false));
    out.push(case(&[&all[7]], false));
    out
}

/// The rules a compiler's output breaks, sorted, and whether it reported an
/// incomplete module.
fn compiler_verdict(output: &std::process::Output) -> (Vec<String>, bool) {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut rules = Vec::new();
    let mut incomplete = false;
    for diag in stdout
        .lines()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
    {
        let code = diag["code"].as_str().unwrap_or_default();
        if code == INCOMPLETE {
            incomplete = true;
            continue;
        }
        if diag["severity"] == "warning" {
            continue;
        }
        let rule = RULES
            .iter()
            .find(|(c, _)| *c == code)
            .map_or_else(|| format!("other {code}"), |(_, r)| (*r).to_string());
        rules.push(rule);
    }
    rules.sort();
    (rules, incomplete)
}

#[test]
#[ignore = "requires the executable Lean reference"]
fn module_specs_agree_with_the_lean_model() {
    let scratch = Scratch::new();
    let cases = cases();
    let queries: Vec<_> = cases.iter().map(|c| &c.model).collect();
    for (index, (case, answer)) in cases.iter().zip(reference(&queries, &scratch)).enumerate() {
        let mut expected: Vec<String> = answer["violations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v[0].as_str().unwrap().to_string())
            .collect();
        expected.sort();
        let directory = scratch.0.join(index.to_string());
        package(&directory, "fixture", "", &case.source);
        let (got, incomplete) = compiler_verdict(&proverb(&directory, &[]));
        assert_eq!(
            (got, incomplete),
            (expected, answer["incomplete"].as_bool().unwrap()),
            "{}\n{}\n{}",
            case.label,
            case.source,
            case.model
        );
    }
}
