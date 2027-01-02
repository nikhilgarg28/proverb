use serde_json::{Value, json};
use std::path::PathBuf;
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

const VALUE: &str = "primitive-runs-a-wrapping-conversion-of-a-negative-value-to-u32.accept.json";

fn export(w: &Workspace, source: &str) -> Value {
    w.write("main.prvb", source);
    let out = w.run(&["elab", "--core", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut de = serde_json::Deserializer::from_slice(&out.stdout);
    // one level or more for each statement
    de.disable_recursion_limit();
    serde::Deserialize::deserialize(&mut de).unwrap()
}
use std::process::Command;

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-chapter13")
        .join(name)
        .display()
        .to_string()
}
fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn stage_outputs_and_core_rejection() {
    let good = fixture(VALUE);
    let out = run(&["erase", "--threads", "2", &good]);
    assert!(out.status.success());
    let ir: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(
        ir["functions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["name"] == "main")
    );
    let out = run(&["emit-c", &good]);
    assert!(out.status.success());
    assert!(String::from_utf8(out.stdout).unwrap().contains("uint32_t"));
    let bad = fixture("primitive-operations-a-shift-by-a-signed-amount.reject.json");
    let out = run(&["erase", &bad]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "error[P0900]: core rejected the program: op: core.check.prim: the signature is not the primitive operation's\n  --> {bad}\nhelp: If this core was produced from source, this is a compiler bug; include the input file in a report.\n"
        )
    );
    let out = run(&["erase", "--json", &bad]);
    assert!(!out.status.success());
    assert!(out.stderr.is_empty());
    let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        e,
        serde_json::json!({"code":"P0900","file":bad,"message":"core rejected the program: op: core.check.prim: the signature is not the primitive operation's","help":"If this core was produced from source, this is a compiler bug; include the input file in a report."})
    );
}

#[test]
fn unbound_trusted_code_is_reported_in_both_renderings() {
    for code in ["P0900", "P0901"] {
        let explained = run(&["explain", code]);
        assert!(explained.status.success());
        assert!(
            String::from_utf8(explained.stdout)
                .unwrap()
                .starts_with(&format!("# {code}: "))
        );
    }
    let w = Workspace::new();
    let mut input: Value = serde_json::from_slice(&std::fs::read(fixture(VALUE)).unwrap()).unwrap();
    let program = &mut input["program"];
    program["fns"][0][0] = json!("mint");
    program["fns"][0][1]["intrinsic"] = Value::Null;
    program["bodies"][0][1]["var"]["rest"]["assign"]["r"]["call"]["f"]["callee"]["fn"]["g"] =
        json!("mint");
    w.write("mint.json", serde_json::to_vec(&input).unwrap());
    let file = w.0.join("mint.json").display().to_string();
    let out = run(&["emit-c", &file]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "error[P0901]: mint: no trusted runtime binding was supplied\n  --> {file}\nhelp: Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`.\n"
        )
    );
    let out = run(&["emit-c", "--json", &file]);
    assert!(!out.status.success());
    assert!(out.stderr.is_empty());
    let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        e,
        serde_json::json!({"code":"P0901","file":file,"message":"mint: no trusted runtime binding was supplied","help":"Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`."})
    );
    assert!(!run(&["erase", "--threads", "bad", &file]).status.success());
}

#[test]
fn foreign_headers_and_rejections_are_reported_before_erasure() {
    let w = Workspace::new();
    let input = export(
        &w,
        "#[derive(Copy)] pub extern struct ProverbPair {pub left:u32, pub right:u32}
        pub extern type ProverbAlias = ProverbPair; pub extern type ProverbCount = u32;",
    );
    w.write("header.json", serde_json::to_vec(&input).unwrap());
    let good = w.0.join("header.json").display().to_string();
    let out = run(&["emit-header", &good]);
    assert!(out.status.success());
    let header = String::from_utf8(out.stdout).unwrap();
    assert!(
        header.contains("ProverbPair")
            && header.contains("ProverbAlias")
            && header.contains("ProverbCount")
    );
    assert!(!header.contains("pv_f"));
    let bad = fixture("foreign-entries-caller-obligation.reject.json");
    for command in ["erase", "emit-c", "emit-header"] {
        let text = run(&[command, &bad]);
        assert!(!text.status.success());
        assert!(text.stdout.is_empty());
        let expected = "core rejected the program: external: core.check.foreign: defined extern functions cannot have a nonempty needs block";
        assert_eq!(
            String::from_utf8(text.stderr).unwrap(),
            format!(
                "error[P0900]: {expected}\n  --> {bad}\nhelp: If this core was produced from source, this is a compiler bug; include the input file in a report.\n"
            )
        );
        let json = run(&[command, "--json", &bad]);
        assert!(!json.status.success());
        let e: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
        assert_eq!(e["code"], "P0900");
        assert_eq!(e["message"], expected);
        assert!(json.stderr.is_empty());
    }
}

#[test]
fn publication_errors_belong_to_the_backend() {
    let w = Workspace::new();
    let mut input = export(
        &w,
        "pub extern fn first(x:u32)->u32 {x} pub extern fn second(x:u32)->u32 {x}",
    );
    let names = input["foreign"]["functions"].as_object_mut().unwrap();
    assert_eq!(names.len(), 2);
    for external in names.values_mut() {
        *external = json!("proverb_identity");
    }
    w.write("duplicate.json", serde_json::to_vec(&input).unwrap());
    let file = w.0.join("duplicate.json").display().to_string();
    assert!(run(&["erase", &file]).status.success());
    for command in ["emit-c", "emit-header"] {
        let expected = "proverb_identity: foreign export name is duplicated";
        let out = run(&[command, &file]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!(
                "error[P0901]: {expected}\n  --> {file}\nhelp: Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`.\n"
            )
        );
        let out = run(&[command, "--json", &file]);
        assert!(!out.status.success());
        assert!(out.stderr.is_empty());
        let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(e["code"], "P0901");
        assert_eq!(e["message"], expected);
    }
}

#[test]
fn fixture_fills_are_checked_even_when_a_proof_is_available_in_scope() {
    let w = Workspace::new();
    let file = fixture("holes-a-hole-is-the-fact-in-scope.accept.json");
    let mut input: Value = serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
    input["accept"] = json!(false);
    w.write("case.json", serde_json::to_vec(&input).unwrap());
    assert!(w.run(&["check", "--core", "case.json"]).status.success());

    input["accept"] = json!(true);
    input["fills"] = Value::Null;
    w.write("case.json", serde_json::to_vec(&input).unwrap());
    for command in [
        &["check", "--core", "case.json"][..],
        &["erase", "case.json"],
    ] {
        let result = w.run(command);
        assert!(!result.status.success());
        let message = String::from_utf8_lossy(&result.stderr);
        assert!(
            message.contains("left for elaboration to fill in"),
            "{message}"
        );
    }
}

#[test]
fn exported_program_requires_its_original_library_and_width() {
    let w = Workspace::new();
    let mut input = export(&w, "fn main() -> u32 { 42 }");
    assert_eq!(input["program"]["fns"].as_array().unwrap().len(), 1);
    let width = input["program"]["pointerWidth"].as_u64().unwrap();
    input["program"]["pointerWidth"] = json!(if width == 64 { 32 } else { 64 });
    w.write("bad.json", serde_json::to_vec(&input).unwrap());
    let result = w.run(&["check", "--core", "bad.json"]);
    assert!(String::from_utf8_lossy(&result.stderr).contains("pointer widths disagree"));
    input["program"]["pointerWidth"] = json!(width);
    input["library"][0] = json!(input["library"][0].as_u64().unwrap() ^ 1);
    w.write("bad.json", serde_json::to_vec(&input).unwrap());
    let result = w.run(&["check", "--core", "bad.json"]);
    assert!(String::from_utf8_lossy(&result.stderr).contains("standard library revision differs"));
}

/// The forms of a Core body in the order they run, kept to the two that
/// `mach.assign` orders: `replace` and calls of `$drop`.
fn replace_and_drops(body: &Value, out: &mut Vec<&'static str>) {
    match body {
        Value::Object(map) => {
            if map.contains_key("replace") {
                out.push("replace");
            }
            if map.get("g") == Some(&json!("$drop")) {
                out.push("drop");
            }
            // `rest` is the statement after this one: walk it last.
            for (_, value) in map.iter().filter(|(k, _)| *k != "rest") {
                replace_and_drops(value, out);
            }
            if let Some(rest) = map.get("rest") {
                replace_and_drops(rest, out);
            }
        }
        Value::Array(items) => items.iter().for_each(|v| replace_and_drops(v, out)),
        _ => {}
    }
}

/// Assignment installs the new value and then drops the old one, for a
/// whole local and for a field alike (`mach.assign`).
#[test]
fn assignment_replaces_then_drops_the_old_value() {
    let w = Workspace::new();
    let input = export(
        &w,
        "struct Res { v: u32 }
impl Drop for Res {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Holder { r: Res, n: u32 }

fn local() -> u32 {
    let mut a = Res { v: 1 };
    a = Res { v: 2 };
    a.v
}

fn field() -> u32 {
    let mut h = Holder { r: Res { v: 1 }, n: 3 };
    h.r = Res { v: 4 };
    h.r.v
}

fn main() -> u32 { field() }
",
    );
    let bodies = input["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        &bodies
            .iter()
            .find(|b| b[0] == json!(name))
            .unwrap_or_else(|| panic!("no body for {name}"))[1]
    };
    // The assignment's replace, its drop of the old value, then the drop
    // of the new value when the local ends.
    for name in ["main::local", "main::field"] {
        let mut order = Vec::new();
        replace_and_drops(body(name), &mut order);
        assert_eq!(order, ["replace", "drop", "drop"], "{name}");
    }
}

/// Every place of a `using` head is held before the first scope is
/// entered, and the scopes are exited right to left (`ops.using.order`).
#[test]
fn a_using_head_is_held_whole_before_it_is_entered() {
    let core = export(
        &Workspace::new(),
        "fn main() -> u32 {
            let mut a = 1u32;
            let b = 7u32;
            using (a.lend_mut(), b.lend()) as (mut x, y) { x.deref_mut() = y.get(); }
            a
        }",
    );
    // the scopes' own statements, in the order they are written
    fn steps(v: &Value, entered: &mut Vec<String>, out: &mut Vec<String>) {
        match v {
            Value::Object(o) => {
                for (key, inner) in o {
                    match key.as_str() {
                        "enter" => {
                            let x = inner["x"].as_str().unwrap().to_owned();
                            out.push(format!("enter {x}"));
                            entered.push(x);
                        }
                        "hold" => out.push(format!("hold {}", inner["x"].as_str().unwrap())),
                        "release" => out.push(format!("release {}", inner["x"].as_str().unwrap())),
                        _ => {}
                    }
                    steps(inner, entered, out);
                }
            }
            Value::Array(a) => a.iter().for_each(|v| steps(v, entered, out)),
            _ => {}
        }
    }
    let bodies = core["program"]["bodies"].as_array().unwrap();
    let mut entered = vec![];
    let mut out = vec![];
    bodies.iter().for_each(|f| steps(f, &mut entered, &mut out));
    out.retain(|s| entered.iter().any(|x| s.split(' ').nth(1) == Some(x)));
    let [first, second] = entered.as_slice() else {
        panic!("two scopes are entered: {out:?}")
    };
    assert_eq!(
        out,
        [
            format!("hold {first}"),
            format!("hold {second}"),
            format!("enter {first}"),
            format!("enter {second}"),
            format!("release {second}"),
            format!("release {first}"),
        ]
    );
}

/// The writes of a value to `place`, and the types `$drop` is called at, in
/// the order they run.
fn writes_and_drops(body: &Value, place: &Value, out: &mut Vec<String>) {
    match body {
        Value::Object(map) => {
            // `assign` holds its value in `r`, and `replace` in `o`.
            if map.get("p") == Some(place) && (map.contains_key("r") || map.contains_key("o")) {
                out.push("write".into());
            }
            if map
                .get("f")
                .is_some_and(|f| f["callee"]["fn"]["g"] == json!("$drop"))
            {
                let name = map["f"]["types"][0]["named"]["name"].as_str().unwrap();
                out.push(format!("drop {name}"));
            }
            for (_, value) in map.iter().filter(|(k, _)| *k != "rest") {
                writes_and_drops(value, place, out);
            }
            if let Some(rest) = map.get("rest") {
                writes_and_drops(rest, place, out);
            }
        }
        Value::Array(items) => {
            for v in items {
                writes_and_drops(v, place, out);
            }
        }
        _ => {}
    }
}

/// Assignment over a value that is missing a field: the new value is
/// written first here too, and then the fields still in the old one are
/// dropped (`mach.assign`, `values.open.owned`).
#[test]
fn assignment_over_an_open_place_drops_what_is_left_after_the_write() {
    let w = Workspace::new();
    let input = export(
        &w,
        "struct Seal { n: u32 }
impl Drop for Seal {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Cord { n: u32 }
impl Drop for Cord {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Doc { cord: Cord, seal: Seal, n: u32 }
struct Desk { doc: Doc, n: u32 }

fn local(new: Doc) -> Cord {
    let mut d = Doc { cord: Cord { n: 1 }, seal: Seal { n: 1 }, n: 1 };
    let cord = d.cord;
    d = new;
    cord
}

fn field(k: &mut Desk, new: Doc) -> Cord {
    let cord = k.doc.cord;
    k.doc = new;
    cord
}

fn main() -> u32 { 0 }
",
    );
    let bodies = input["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        &bodies
            .iter()
            .find(|b| b[0] == json!(name))
            .unwrap_or_else(|| panic!("no body for {name}"))[1]
    };
    let mut order = Vec::new();
    writes_and_drops(body("main::local"), &json!({"loc": {"x": "d"}}), &mut order);
    // The first value, the second and the seal the first still had, and the
    // two fields of the second when `d` ends.
    assert_eq!(
        order,
        [
            "write",
            "write",
            "drop main::Seal",
            "drop main::Cord",
            "drop main::Seal"
        ]
    );
    let mut order = Vec::new();
    let place = json!({"field": {"p": {"loc": {"x": "k"}}, "f": "doc"}});
    writes_and_drops(body("main::field"), &place, &mut order);
    assert_eq!(order, ["write", "drop main::Seal"]);
}

/// A pattern that only copies fields leaves the value whole, at every
/// depth, so its own `drop` still runs where it ends (`values.open.owned`).
#[test]
fn a_pattern_that_only_copies_keeps_the_drop() {
    let w = Workspace::new();
    let input = export(
        &w,
        "struct Seal { n: u32 }
impl Drop for Seal {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Doc { seal: Seal, n: u32 }
struct Desk { doc: Doc, n: u32 }
impl Drop for Desk {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}

fn flat(s: Seal) -> u32 { let Seal { n, .. } = s; n }

fn deep(k: Desk) -> u32 {
    let Desk { doc: Doc { seal: Seal { n, .. }, .. }, .. } = k;
    n
}

fn overwritten(k: Desk, new: Desk) -> u32 {
    let mut k = k;
    let Desk { doc: Doc { seal: Seal { n, .. }, .. }, .. } = k;
    k = new;
    n
}

fn main() -> u32 { 0 }
",
    );
    let bodies = input["program"]["bodies"].as_array().unwrap();
    let drops = |name: &str| {
        let body = &bodies.iter().find(|b| b[0] == json!(name)).unwrap()[1];
        let mut order = Vec::new();
        writes_and_drops(body, &Value::Null, &mut order);
        order
    };
    assert_eq!(drops("main::flat"), ["drop main::Seal"]);
    assert_eq!(drops("main::deep"), ["drop main::Desk"]);
    assert_eq!(
        drops("main::overwritten"),
        ["drop main::Desk", "drop main::Desk"]
    );
}

/// A field read straight off a call: what is left of the value is dropped
/// before the statement goes on, so before an assignment installs the field
/// and drops the value it replaces (`values.place.fresh.rest`,
/// `mach.assign`).
#[test]
fn a_field_read_off_a_call_drops_the_rest_at_once() {
    let w = Workspace::new();
    let input = export(
        &w,
        "struct Seal { n: u32 }
impl Drop for Seal {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Cord { n: u32 }
impl Drop for Cord {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { }
}
struct Doc { cord: Cord, seal: Seal, n: u32 }

fn make(k: u32) -> Doc { Doc { cord: Cord { n: k }, seal: Seal { n: k }, n: k } }

fn assigned(d: &mut Doc) { d.cord = make(2).cord; }

fn copied(d: &mut Doc) { d.n = make(2).n; }

fn main() -> u32 { 0 }
",
    );
    let bodies = input["program"]["bodies"].as_array().unwrap();
    let order = |name: &str, field: &str| {
        let body = &bodies
            .iter()
            .find(|b| b[0] == json!(name))
            .unwrap_or_else(|| panic!("no body for {name}"))[1];
        let place = json!({"field": {"p": {"loc": {"x": "d"}}, "f": field}});
        let mut out = Vec::new();
        writes_and_drops(body, &place, &mut out);
        out
    };
    // The seal is left in the unnamed value; the cord `d` had is replaced.
    assert_eq!(
        order("main::assigned", "cord"),
        ["drop main::Seal", "write", "drop main::Cord"]
    );
    // Nothing was moved out: the whole value is dropped, field by field.
    assert_eq!(
        order("main::copied", "n"),
        ["drop main::Cord", "drop main::Seal", "write"]
    );
}
