//! `cargo xtask lean-compare place`: placing a macro's typed template at
//! its uses (`proverb_typed::place`) against its Lean reference
//! (`lean/Reference/Place.lean`).
//!
//! Each program compared is type checked, and its typed trees are taken
//! twice: as type checking leaves them, each use of a macro still a call,
//! and with the uses placed. The first, with each macro's typed template,
//! is what the reference reads. Both results are then put in one form in
//! which nothing depends on how a declaration's tables are numbered: each
//! type, path and term written out where it is named, and each local
//! numbered by where the body first names it, with its declaration there.
//! The two must be equal, and the reference must refuse exactly the
//! declarations the compiler does.
//!
//! A tree is written for the reference with each part marked with what it
//! is, by [`marked`]: the reference tells a type from a local by the name
//! of the Rust type, not by where a number stands.

use proverb_resolve::{PackageSource, resolve};
use proverb_typed::TypedDecl;
use proverb_types::{check_with_locals, typed_out};
use serde::ser::{self, Serialize};
use serde_json::{Map, Value as J, json};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A value as a tree in which a struct, a named reference and a variant
/// of an enum each say what they are:
/// `{"s": name, "f": {..}}`, `{"n": name, "v": x}`, and
/// `{"e": enum, "c": variant}` with `"v"`, `"t"` or `"f"`.
pub fn marked<T: Serialize>(value: &T) -> J {
    value.serialize(Marked).expect("a typed tree is written")
}

#[derive(Debug)]
struct NotWritten(String);

impl std::fmt::Display for NotWritten {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for NotWritten {}

impl ser::Error for NotWritten {
    fn custom<T: std::fmt::Display>(msg: T) -> Self {
        NotWritten(msg.to_string())
    }
}

struct Marked;

struct Parts {
    head: Map<String, J>,
    /// the key the parts go under: `f` for named parts, `t` for parts in
    /// order, none for a plain sequence
    under: Option<&'static str>,
    named: Map<String, J>,
    listed: Vec<J>,
    key: Option<J>,
}

impl Parts {
    fn new(head: Map<String, J>, under: Option<&'static str>) -> Parts {
        Parts {
            head,
            under,
            named: Map::new(),
            listed: Vec::new(),
            key: None,
        }
    }

    fn done(mut self) -> J {
        match self.under {
            None => J::Array(self.listed),
            Some("f") => {
                self.head.insert("f".into(), J::Object(self.named));
                J::Object(self.head)
            }
            Some(key) => {
                self.head.insert(key.into(), J::Array(self.listed));
                J::Object(self.head)
            }
        }
    }
}

fn head(pairs: &[(&str, &str)]) -> Map<String, J> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), J::String(v.to_string())))
        .collect()
}

impl ser::Serializer for Marked {
    type Ok = J;
    type Error = NotWritten;
    type SerializeSeq = Parts;
    type SerializeTuple = Parts;
    type SerializeTupleStruct = Parts;
    type SerializeTupleVariant = Parts;
    type SerializeMap = Parts;
    type SerializeStruct = Parts;
    type SerializeStructVariant = Parts;

    fn serialize_bool(self, v: bool) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_i8(self, v: i8) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_i16(self, v: i16) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_i32(self, v: i32) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_i64(self, v: i64) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_i128(self, v: i128) -> Result<J, NotWritten> {
        Ok(json!({ "big": v.to_string() }))
    }
    fn serialize_u8(self, v: u8) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_u16(self, v: u16) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_u32(self, v: u32) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_u64(self, v: u64) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_u128(self, v: u128) -> Result<J, NotWritten> {
        Ok(json!({ "big": v.to_string() }))
    }
    fn serialize_f32(self, v: f32) -> Result<J, NotWritten> {
        Ok(json!({ "float": v.to_string() }))
    }
    fn serialize_f64(self, v: f64) -> Result<J, NotWritten> {
        Ok(json!({ "float": v.to_string() }))
    }
    fn serialize_char(self, v: char) -> Result<J, NotWritten> {
        Ok(json!(v.to_string()))
    }
    fn serialize_str(self, v: &str) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_bytes(self, v: &[u8]) -> Result<J, NotWritten> {
        Ok(json!(v))
    }
    fn serialize_none(self) -> Result<J, NotWritten> {
        Ok(J::Null)
    }
    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<J, NotWritten> {
        value.serialize(Marked)
    }
    fn serialize_unit(self) -> Result<J, NotWritten> {
        Ok(J::Null)
    }
    fn serialize_unit_struct(self, _name: &'static str) -> Result<J, NotWritten> {
        Ok(J::Null)
    }
    fn serialize_unit_variant(
        self,
        name: &'static str,
        _index: u32,
        variant: &'static str,
    ) -> Result<J, NotWritten> {
        Ok(J::Object(head(&[("e", name), ("c", variant)])))
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        value: &T,
    ) -> Result<J, NotWritten> {
        let mut out = head(&[("n", name)]);
        out.insert("v".into(), value.serialize(Marked)?);
        Ok(J::Object(out))
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        _index: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<J, NotWritten> {
        let mut out = head(&[("e", name), ("c", variant)]);
        out.insert("v".into(), value.serialize(Marked)?);
        Ok(J::Object(out))
    }
    fn serialize_seq(self, _len: Option<usize>) -> Result<Parts, NotWritten> {
        Ok(Parts::new(Map::new(), None))
    }
    fn serialize_tuple(self, _len: usize) -> Result<Parts, NotWritten> {
        Ok(Parts::new(Map::new(), None))
    }
    fn serialize_tuple_struct(self, name: &'static str, _len: usize) -> Result<Parts, NotWritten> {
        Ok(Parts::new(head(&[("s", name)]), Some("t")))
    }
    fn serialize_tuple_variant(
        self,
        name: &'static str,
        _index: u32,
        variant: &'static str,
        _len: usize,
    ) -> Result<Parts, NotWritten> {
        Ok(Parts::new(head(&[("e", name), ("c", variant)]), Some("t")))
    }
    fn serialize_map(self, _len: Option<usize>) -> Result<Parts, NotWritten> {
        Ok(Parts::new(Map::new(), Some("m")))
    }
    fn serialize_struct(self, name: &'static str, _len: usize) -> Result<Parts, NotWritten> {
        Ok(Parts::new(head(&[("s", name)]), Some("f")))
    }
    fn serialize_struct_variant(
        self,
        name: &'static str,
        _index: u32,
        variant: &'static str,
        _len: usize,
    ) -> Result<Parts, NotWritten> {
        Ok(Parts::new(head(&[("e", name), ("c", variant)]), Some("f")))
    }
}

impl ser::SerializeSeq for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), NotWritten> {
        self.listed.push(value.serialize(Marked)?);
        Ok(())
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeTuple for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), NotWritten> {
        ser::SerializeSeq::serialize_element(self, value)
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeTupleStruct for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), NotWritten> {
        ser::SerializeSeq::serialize_element(self, value)
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeTupleVariant for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), NotWritten> {
        ser::SerializeSeq::serialize_element(self, value)
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeMap for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), NotWritten> {
        self.key = Some(key.serialize(Marked)?);
        Ok(())
    }
    fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), NotWritten> {
        let key = self.key.take().unwrap_or(J::Null);
        self.listed.push(json!([key, value.serialize(Marked)?]));
        Ok(())
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeStruct for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), NotWritten> {
        self.named.insert(key.into(), value.serialize(Marked)?);
        Ok(())
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

impl ser::SerializeStructVariant for Parts {
    type Ok = J;
    type Error = NotWritten;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), NotWritten> {
        self.named.insert(key.into(), value.serialize(Marked)?);
        Ok(())
    }
    fn end(self) -> Result<J, NotWritten> {
        Ok(self.done())
    }
}

fn reference(j: &J, name: &str) -> Option<u64> {
    (j.get("n")?.as_str()? == name).then(|| j.get("v")?.as_u64())?
}

/// A marked tree with every type, path and term written out where it is
/// named, from the declaration's tables.
fn written(decl: &J, j: &J) -> J {
    let table = |name: &str, at: u64| decl["f"][name][at as usize].clone();
    if let Some(at) = reference(j, "TyId") {
        return written(decl, &table("tys", at));
    }
    if let Some(at) = reference(j, "TermId") {
        return written(decl, &table("terms", at));
    }
    if let Some(at) = reference(j, "PathId") {
        return json!({ "n": "PathId", "v": table("paths", at) });
    }
    match j {
        J::Array(xs) => J::Array(xs.iter().map(|x| written(decl, x)).collect()),
        J::Object(kvs) => J::Object(
            kvs.iter()
                .map(|(k, v)| (k.clone(), written(decl, v)))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// A written-out body with each local numbered by where the body first
/// names it, and declared there.
fn renumbered(j: &J, locals: &[J], seen: &mut Vec<u64>) -> J {
    if let Some(at) = reference(j, "LocalId") {
        return match seen.iter().position(|l| *l == at) {
            Some(n) => json!({ "local": n }),
            None => {
                seen.push(at);
                let n = seen.len() - 1;
                let declared = locals.get(at as usize).cloned().unwrap_or(J::Null);
                json!({ "local": n, "declared": renumbered(&declared, locals, seen) })
            }
        };
    }
    match j {
        J::Array(xs) => J::Array(xs.iter().map(|x| renumbered(x, locals, seen)).collect()),
        J::Object(kvs) => {
            // in the order of the keys, whatever order the map keeps
            let mut keys: Vec<&String> = kvs.keys().collect();
            keys.sort();
            J::Object(
                keys.into_iter()
                    .map(|k| (k.clone(), renumbered(&kvs[k], locals, seen)))
                    .collect(),
            )
        }
        other => other.clone(),
    }
}

/// The body of a declaration the compiler placed, in the compared form.
fn compiler_form(decl: &TypedDecl) -> J {
    let tree = marked(decl);
    let kind = written(&tree, &tree["f"]["kind"]);
    let is_fn = matches!(kind["c"].as_str(), Some("fn" | "logicFn"));
    let f = &kind["v"]["f"];
    let (body, locals) = if is_fn {
        (
            f["body"].clone(),
            f["locals"].as_array().cloned().unwrap_or_default(),
        )
    } else {
        (J::Null, Vec::new())
    };
    renumbered(&body, &locals, &mut Vec::new())
}

/// The programs compared: every `.prvb` under the placement cases, the
/// typed-tree cases and the source runs that uses a macro.
fn corpus(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for dir in [
        "compiler/crates/types/tests/placed",
        "compiler/crates/types/tests/typed",
        "compiler/crates/testkit/tests/source-runs",
    ] {
        let Ok(entries) = fs::read_dir(root.join(dir)) else {
            continue;
        };
        for path in entries.map(|e| e.unwrap().path()) {
            if path.extension().is_some_and(|e| e == "prvb")
                && fs::read_to_string(&path).is_ok_and(|t| t.contains("macro fn "))
            {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// What one run of a macro's code yielded, as recorded beside a program.
#[derive(serde::Deserialize)]
struct Recorded {
    constants: Vec<proverb_typed::Lit>,
    made: proverb_typed::Made,
}

pub fn compare(root: &Path, filter: Option<&str>, verbose: bool) -> bool {
    let exe = root.join("lean/.lake/build/bin/reference");
    if !exe.is_file() {
        eprintln!("error: build the reference first: `cd lean && lake build reference`");
        return false;
    }
    let mut cases = Vec::new();
    let mut ours: Vec<Vec<Result<J, String>>> = Vec::new();
    let mut names = Vec::new();
    for path in corpus(root) {
        let name = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        if filter.is_some_and(|f| !name.contains(f)) {
            continue;
        }
        let Ok(package) = PackageSource::read(&path) else {
            continue;
        };
        let resolved = resolve(vec![package]);
        if resolved.errors() != 0 {
            eprintln!("error: {name} does not resolve:\n{}", resolved.render());
            return false;
        }
        // A program that derives through a declaring macro is checked
        // only once the uses have run and their declarations are in
        // (`macro.fn.tier`); `lean-compare types` compares those from
        // recorded runs. Placement here is of expression macros.
        let declaring = proverb_types::check_declaring(
            &resolved,
            1,
            true,
            proverb_target::Target::host(),
            None,
        );
        if declaring
            .declaring
            .as_ref()
            .is_some_and(|d| !d.uses.is_empty())
        {
            continue;
        }
        let checked = check_with_locals(&resolved, 1);
        if checked.errors() != 0 {
            eprintln!(
                "error: {name} does not type check:\n{}",
                checked.render(&resolved)
            );
            return false;
        }
        let (before, templates) = typed_out::emit_before_placing(&resolved, &checked);
        // What each run of a macro's code yielded, recorded beside the
        // program by the macro's path. No code is run here: a use whose
        // run is not recorded is refused by both.
        let recorded: std::collections::BTreeMap<String, Vec<Recorded>> =
            fs::read_to_string(path.with_extension("runs.json"))
                .ok()
                .map(|text| serde_json::from_str(&text).expect("recorded runs are read"))
                .unwrap_or_default();
        let mut run = |m: &proverb_typed::Macro, constants: &[proverb_typed::Lit]| {
            recorded
                .get(&m.path)
                .and_then(|runs| runs.iter().find(|r| r.constants == constants))
                .map(|r| r.made.clone())
                .ok_or_else(|| "a macro whose code was not run".to_string())
        };
        let mut after = typed_out::emit_unplaced(&resolved, &checked);
        typed_out::place_macros(&templates, &mut after, &mut run);
        assert_eq!(before.len(), after.len());
        let mut decls = Vec::new();
        let mut placed = Vec::new();
        for ((_, b), (_, _, a)) in before.iter().zip(&after) {
            // a declaration with no tree before placement is not placement's
            let Ok(b) = b else { continue };
            decls.push(marked(b));
            placed.push(match a {
                Ok(a) => Ok(compiler_form(a)),
                Err(why) => Err(why.what.clone()),
            });
        }
        let macros: Vec<J> = templates
            .iter()
            .map(|(path, tree)| {
                let runs: Vec<J> = recorded
                    .get(path)
                    .into_iter()
                    .flatten()
                    .map(|r| json!({ "constants": marked(&r.constants), "made": marked(&r.made) }))
                    .collect();
                json!({ "path": path, "tree": tree.as_ref().ok().map(marked), "runs": runs })
            })
            .collect();
        cases.push(json!({ "name": name, "decls": decls, "macros": macros }));
        ours.push(placed);
        names.push(name);
    }
    if cases.is_empty() {
        eprintln!("error: no program that uses a macro to compare");
        return false;
    }
    let dir = root.join("compiler/target/lean-compare");
    fs::create_dir_all(&dir).unwrap();
    let (inp, out) = (dir.join("place-in.json"), dir.join("place-out.json"));
    fs::write(&inp, json!({ "cases": cases }).to_string()).unwrap();
    let status = Command::new(&exe)
        .arg("place")
        .arg(&inp)
        .arg(&out)
        .status()
        .expect("the reference runs");
    if !status.success() {
        eprintln!("error: the reference failed");
        return false;
    }
    let theirs: J = serde_json::from_str(&fs::read_to_string(&out).unwrap()).unwrap();
    let (mut compared, mut refused, mut bad, mut uses) = (0, 0, 0, 0);
    for (i, name) in names.iter().enumerate() {
        let reference = theirs["cases"][i]["decls"].as_array().unwrap();
        assert_eq!(reference.len(), ours[i].len());
        for (n, (mine, theirs)) in ours[i].iter().zip(reference).enumerate() {
            compared += 1;
            let line = match (mine, theirs["refused"].as_str()) {
                (Err(why), Some(theirs)) => {
                    refused += 1;
                    if verbose {
                        eprintln!("refused by both: {name}, declaration {n}: {why} / {theirs}");
                    }
                    continue;
                }
                (Err(why), None) => format!("the compiler refuses ({why}), the reference places"),
                (Ok(_), Some(why)) => format!("the compiler places, the reference refuses ({why})"),
                (Ok(mine), None) => {
                    let locals = theirs["locals"].as_array().cloned().unwrap_or_default();
                    let theirs = renumbered(&theirs["body"], &locals, &mut Vec::new());
                    if *mine == theirs {
                        uses += usize::from(marked_body_differs(&cases[i]["decls"][n], mine));
                        continue;
                    }
                    if verbose {
                        format!("bodies differ:\n  compiler:  {mine}\n  reference: {theirs}")
                    } else {
                        "bodies differ (--verbose shows them)".to_string()
                    }
                }
            };
            bad += 1;
            eprintln!("disagreement: {name}, declaration {n}: {line}");
        }
    }
    println!(
        "place: {} programs, {compared} declarations compared ({uses} changed by placement, {refused} refused by both), {bad} disagree",
        names.len()
    );
    bad == 0
}

/// Whether placement changed the body of a declaration: its form before
/// differs from its form after.
fn marked_body_differs(before: &J, after: &J) -> bool {
    let kind = written(before, &before["f"]["kind"]);
    let f = &kind["v"]["f"];
    let locals = f["locals"].as_array().cloned().unwrap_or_default();
    renumbered(&f["body"], &locals, &mut Vec::new()) != *after
}
