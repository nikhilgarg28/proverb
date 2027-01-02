//! What a bridged Rust crate's functions and types are called in Rust.
//!
//! In Rust there is no bridge: generated code calls the crate itself. The
//! names are read from the text of the bridge's shim, whose `check` functions
//! hold one call each; a bridge made for this would write them down instead.

use std::collections::HashMap;

use crate::world::Package;

#[derive(Default)]
pub struct Bridge {
    /// `rust::Regex` is `regex::Regex`.
    types: HashMap<String, String>,
    fns: HashMap<String, Foreign>,
    /// The names of the fields of `LoadError::BadCount`, which the bridge drops.
    fields: HashMap<String, Vec<String>>,
}

#[derive(Clone, Debug)]
pub struct Foreign {
    /// `<regex::Regex>::find`, `serde_json::from_str`
    pub path: String,
    /// The types that rustc gives its arguments and its result.
    pub args: Vec<String>,
    pub ret: String,
}

impl Bridge {
    pub fn read(packages: &[Package]) -> Bridge {
        let mut out = Bridge::default();
        for p in packages {
            let Some(manifest) = &p.rust else { continue };
            let read = |f: &str| std::fs::read_to_string(p.folder.join(f)).unwrap_or_default();
            let (shim, api, own) = (read("shim/src/lib.rs"), read("src/lib.prvb"), read("src/lib.rs"));
            let wrapper = manifest
                .parse::<toml::Table>()
                .ok()
                .and_then(|t| Some(t.get("package")?.get("name")?.as_str()?.replace('-', "_")))
                .unwrap_or_default();
            for line in own.lines() {
                let name = line.trim().strip_prefix("pub type ").and_then(|l| l.split(['=', '<', ' ']).next());
                out.types.extend(name.map(|n| (format!("rust::{n}"), format!("{wrapper}::{n}"))));
            }
            for (module, text) in modules(&p.folder.join("src")) {
                for line in text.lines() {
                    let Some(of) = line.strip_prefix("pub use crate::").and_then(|l| l.strip_suffix(';')) else { continue };
                    let (known, name) = of.split_once(" as ").unwrap_or((of, of));
                    let path = format!("{module}::{name}").replace("rust_std::", "std::");
                    out.types.entry(format!("rust::{known}")).or_insert(path);
                }
            }
            for line in shim.lines().filter(|l| l.contains("fn free_")) {
                let name = line.split("fn free_").nth(1).and_then(|l| l.split('(').next());
                let path = line.split(".cast::<").nth(1).and_then(|l| l.rsplit_once(">())")).map(|(l, _)| l);
                if let (Some(name), Some(path)) = (name, path) {
                    let path = path.split('<').next().unwrap_or(path);
                    out.types.entry(format!("rust::{name}")).or_insert(path.to_string());
                }
            }
            for (at, _) in shim.match_indices(" { ") {
                let path = shim[..at].rsplit(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':')).next().unwrap_or_default();
                let inside = shim[at + 3..].split(" }").next().unwrap_or_default();
                let names: Option<Vec<String>> = inside.split(", ").map(|f| Some(f.split_once(": v")?.0.to_string())).collect();
                let mut parts = path.rsplit("::");
                if let (Some(names), Some(variant), Some(of)) = (names, parts.next(), parts.next()) {
                    out.fields.insert(format!("rust::{of}::{variant}"), names);
                }
            }
            let mut checks = HashMap::new();
            for line in shim.lines().filter_map(|l| l.strip_prefix("fn check")) {
                let id: String = line.chars().take_while(|c| c.is_ascii_digit()).collect();
                let Some((head, body)) = line.split_once(" { ") else { continue };
                let Some((args, ret)) = head.split_once('(').and_then(|(_, r)| r.rsplit_once(") -> ")) else { continue };
                let args = arguments(args);
                let path = body.rsplit_once('(').map_or(body, |(p, _)| p).to_string();
                checks.insert(id, Foreign { path, args, ret: ret.to_string() });
            }
            let mut owner = String::new();
            let mut name = String::new();
            for line in api.lines() {
                if let Some(of) = line.strip_prefix("impl") {
                    let of = of.trim_start();
                    let of = if of.starts_with('<') { of.split_once("> ").map_or(of, |(_, t)| t) } else { of };
                    owner = of.split(['<', ' ']).next().unwrap_or_default().to_string();
                } else if line == "}" {
                    owner.clear();
                }
                if let Some(of) = line.trim().strip_prefix("pub fn ") {
                    name = of.split(['(', '<']).next().unwrap_or_default().to_string();
                }
                let id: Option<String> = line.split("raw::rs").nth(1).map(|l| l.chars().take_while(|c| c.is_ascii_digit()).collect());
                if let Some(f) = id.and_then(|id| checks.get(&id)) {
                    let path = if owner.is_empty() { format!("rust::{name}") } else { format!("rust::{owner}::{name}") };
                    out.fns.entry(path).or_insert(f.clone());
                }
            }
        }
        out
    }

    pub fn ty(&self, path: &str) -> Option<&str> {
        self.types.get(path).map(String::as_str)
    }

    pub fn fields(&self, path: &str, variant: &str) -> Option<&Vec<String>> {
        self.fields.get(&format!("{path}::{variant}"))
    }

    pub fn function(&self, path: &str) -> Option<&Foreign> {
        self.fns.get(path)
    }
}

/// The types in `a0: &str, a1: (u32, u32)`.
fn arguments(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.strip_prefix(&format!("a{}: ", out.len())) {
        let next = format!(", a{}: ", out.len() + 1);
        let (one, more) = start.split_once(&next).map_or((start, ""), |(one, _)| (one, &start[one.len() + 2..]));
        out.push(one.to_string());
        rest = more;
    }
    out
}

/// The files of the bridge's modules, as `regex::..` and their text.
fn modules(folder: &std::path::Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if path.is_dir() {
            for (inside, text) in modules(&path) {
                out.push((if inside.is_empty() { name.clone() } else { format!("{name}::{inside}") }, text));
            }
        } else if name == "mod.prvb" {
            out.push((String::new(), std::fs::read_to_string(path).unwrap_or_default()));
        }
    }
    out
}
