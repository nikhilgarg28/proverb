//! What `proverb bridge show` and `status` print: the Proverb signatures of Rust items, and
//! the reason for each one that has none.
use crate::facts::Facts;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub fn text(facts: &Facts, files: &BTreeMap<String, String>) -> String {
    let (types, functions) = signatures(&files["src/lib.prvb"]);
    let mut out = String::new();
    let mut told = BTreeSet::new();
    for whole in &facts.shown {
        let (module, name) = whole.rsplit_once("::").unwrap_or(("", whole));
        let names = facts.names.get(module).into_iter().flatten();
        let known = names.rev().find(|(n, _)| n == name);
        let known = known.map_or(name, |(_, known)| known);
        writeln!(out, "rust::{whole}").unwrap();
        if let Some(lines) = types.get(known) {
            lines.iter().for_each(|l| writeln!(out, "    {l}").unwrap());
        } else if let Some(line) = functions.get(known) {
            writeln!(out, "    {line}").unwrap();
        } else if facts.traits.contains(name) {
            let about =
                "a trait. Its methods are on each type that has it, if the program imports it";
            writeln!(out, "    {about}").unwrap();
        }
        out.push('\n');
        told.insert(known);
    }
    let mut refused: Vec<String> = facts
        .refused
        .iter()
        .map(|(n, e)| format!("{n}: {e}"))
        .collect();
    refused.extend(facts.left_out.iter().filter_map(|line| {
        let owner = line.split_once(": ")?.0.rsplit_once("::")?.0;
        told.contains(owner).then(|| line.clone())
    }));
    for (title, lines) in [
        ("Not available", refused),
        ("Modules", facts.modules.clone()),
    ] {
        if !lines.is_empty() {
            writeln!(out, "{title}:").unwrap();
            lines.iter().for_each(|l| writeln!(out, "    {l}").unwrap());
            out.push('\n');
        }
    }
    out
}

/// For `proverb bridge status`: how many functions cross, of how many, and how
/// many types wait for somebody to name an instance.
pub fn count(facts: &Facts) -> String {
    let functions = facts.handles.iter().flat_map(|h| &h.functions);
    let functions = functions.chain(facts.mirrors.iter().flat_map(|(_, of, _)| of));
    let functions = functions.chain(&facts.functions);
    let cross = functions.filter(|f| !f.again).count();
    let generic = |why: &str| why.contains("has type parameters");
    let generic = facts.refused.iter().filter(|(_, why)| generic(why)).count();
    let missing = (facts.left_out.iter()).filter(|why| !why.ends_with(crate::facts::UNTRUE));
    format!("{cross}\t{}\t{generic}", cross + missing.count())
}

/// The signatures in the package that the bridge printed: by type, and of functions.
fn signatures(text: &str) -> (BTreeMap<&str, Vec<&str>>, BTreeMap<&str, &str>) {
    let (mut types, mut functions) = (BTreeMap::<_, Vec<_>>::new(), BTreeMap::new());
    let mut within = None;
    for line in text.lines() {
        let signature = line.trim().split(" {").next().unwrap_or_default();
        if let Some(rest) = line.strip_prefix("pub enum ") {
            types.entry(name(rest)).or_default().push(line);
        } else if let Some(rest) = line.strip_prefix("pub struct ") {
            types.entry(name(rest)).or_default();
        } else if line.starts_with("impl") && !signature.contains(" for ") {
            let header = signature.trim_start_matches("impl");
            // past the parameters of the `impl`, as `<k: Lifetime>`
            let header = header.split_once("> ").map_or(header, |(_, rest)| rest);
            within = Some(name(header.trim()));
        } else if line == "}" {
            within = None;
        } else if let Some(rest) = line.trim().strip_prefix("pub fn ") {
            match within {
                Some(owner) => types.entry(owner).or_default().push(signature),
                None => drop(functions.insert(name(rest), signature)),
            }
        }
    }
    (types, functions)
}

fn name(text: &str) -> &str {
    let end = text.find(|c: char| c != '_' && !c.is_alphanumeric());
    &text[..end.unwrap_or(text.len())]
}
