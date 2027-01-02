//! A package as a Rust crate: a file for each file, its items in their
//! order, and a crate for each package that it depends on.

use std::collections::BTreeMap;
use std::path::Path;

use proverb_syntax::{Kind, Node, parse_module};
use proverb_typed::{DeclKind, TypedDecl};

use crate::items;
use crate::types::{Cx, Uses};
use crate::world::{R, World};

pub fn write(world: &World, out: &Path) -> R<()> {
    let put = |path: &Path, text: &str| -> R<()> {
        let e = |e: std::io::Error| format!("{}: {e}", path.display());
        std::fs::create_dir_all(path.parent().unwrap()).map_err(e)?;
        std::fs::write(path, text).map_err(e)
    };
    let support = concat!(env!("CARGO_MANIFEST_DIR"), "/support");
    let mut errors = Vec::new();
    let mut members = Vec::new();
    for (i, package) in world.packages.iter().enumerate() {
        if package.rust.is_some() {
            continue;
        }
        members.push(format!("{:?}", package.name));
        let folder = out.join(&package.name);
        let mut supported = false;
        for (path, text) in files(world, i, &mut errors) {
            supported |= text.contains("proverb_support");
            // `join` with a whole path would leave the folder
            if Path::new(&path).components().any(|c| !matches!(c, std::path::Component::Normal(_))) {
                return Err(format!("{path}: outside the package's `src`"));
            }
            put(&folder.join("src").join(path), &text)?;
        }
        let mut dependencies = BTreeMap::new();
        if supported {
            dependencies.insert("proverb-support".to_string(), format!("{{ path = {support:?} }}"));
        }
        for (_, of) in &package.uses {
            let of = &world.packages[*of];
            match &of.rust {
                None => _ = dependencies.insert(of.name.clone(), format!("{{ path = \"../{}\" }}", of.name)),
                // the crates themselves, and the program's own Rust
                Some(manifest) => {
                    let manifest: toml::Table = manifest.parse().map_err(|e| format!("Cargo.toml: {e}"))?;
                    for (name, what) in manifest.get("dependencies").and_then(|d| d.as_table()).into_iter().flatten() {
                        let mut what = what.clone();
                        if let Some(path) = what.get_mut("path") {
                            let full = of.folder.join(path.as_str().unwrap_or_default());
                            *path = toml::Value::String(full.canonicalize().unwrap_or(full).display().to_string());
                        }
                        dependencies.insert(name.clone(), what.to_string());
                    }
                    let name = manifest["package"]["name"].as_str().unwrap_or_default();
                    dependencies.insert(name.into(), format!("{{ path = {:?} }}", of.folder));
                }
            }
        }
        let dependencies: String = dependencies.iter().map(|(n, v)| format!("{n} = {v}\n")).collect();
        put(
            &folder.join("Cargo.toml"),
            &format!("[package]\nname = \"{}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{dependencies}", package.name),
        )?;
    }
    put(&out.join("Cargo.toml"), &format!("[workspace]\nresolver = \"3\"\nmembers = [{}]\n", members.join(", ")))?;
    if errors.is_empty() { Ok(()) } else { Err(errors.join("\n")) }
}

/// The files of a package. An item with no Rust form becomes a `todo` where
/// it stood, and an error.
fn files(world: &World, package: usize, errors: &mut Vec<String>) -> Vec<(String, String)> {
    let all = &world.resolved.world;
    let first = all.root_package().0 as usize;
    let mut out = Vec::new();
    let root = world.packages[package].folder.join(&world.packages[package].root);
    let source = root.parent().unwrap_or(&root).to_path_buf();
    // an inline module is a file of its own to the compiler, with the same path
    let mut parts: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (id, file) in all.files.iter().enumerate() {
        if all.modules[file.module.0 as usize].package.0 as usize == first + package {
            parts.entry(&file.path).or_default().push(id);
        }
    }
    for (path, ids) in parts {
        let text = &all.files[ids[0]].text;
        let whole = parse_module(text);
        let decls = world.decls[..world.own]
            .iter()
            .filter(|d| ids.contains(&(d.file as usize)))
            .map(|d| (items::source(world, d).node.span().end, d))
            .collect();
        let main = if world.packages[package].binary { "main.prvb" } else { "lib.prvb" };
        let path = if Path::new(path) == root { source.join(main).display().to_string() } else { path.to_string() };
        let name = Path::new(&path).strip_prefix(&source).unwrap_or(Path::new(&path)).display().to_string();
        let mut walk = Walk { text: text.to_string(), name: name.clone(), world, decls, errors, package };
        let mut docs: String = whole
            .comments
            .iter()
            .map(|c| &walk.text[c.start as usize..c.end as usize])
            .filter(|c| c.starts_with("//!"))
            .map(|c| format!("{c}\n"))
            .collect();
        if !docs.is_empty() {
            docs.push('\n');
        }
        let text = docs + &walk.module(whole.tree.root());
        out.push((name.replace(".prvb", ".rs"), text));
    }
    out
}

struct Walk<'w, 'e> {
    world: &'w World,
    text: String,
    name: String,
    decls: BTreeMap<u32, &'w TypedDecl>,
    errors: &'e mut Vec<String>,
    package: usize,
}

impl<'w> Walk<'w, '_> {
    fn module(&mut self, list: Node<'_>) -> String {
        let world = self.world;
        let whole = self.text.clone();
        let text = |n: Node<'_>| whole[n.span().start as usize..n.span().end as usize].to_string();
        let mut uses = Uses::default();
        for item in list.children() {
            if let Some(d) = self.decls.get(&item.span().end).filter(|d| !matches!(d.kind, DeclKind::Impl(_))) {
                uses.reserve(d.path_of(d.path).rsplit("::").next().unwrap_or_default());
            }
        }
        let (mut exports, mut body) = (String::new(), String::new());
        for item in list.children() {
            let attributes: String = item
                .children()
                .filter(|c| c.kind() == Kind::Attr)
                .map(text)
                .filter(|a| a.starts_with("#[cfg") || a == "#[test]")
                .map(|a| format!("{a}\n"))
                .collect();
            match item.kind() {
                Kind::UseItem => {
                    if item.child(Kind::Vis).is_some() {
                        exports.push_str(&format!("{}\n", text(item).replace("pub(pkg)", "pub(crate)")));
                    }
                }
                Kind::ModItem => {
                    let head = text(item);
                    let vis = item.child(Kind::Vis).map(|v| format!("{} ", text(v).replace("pub(pkg)", "pub(crate)"))).unwrap_or_default();
                    let name = item.children().filter(|c| c.kind() == Kind::Ident).last().map(text).unwrap_or_default();
                    match item.children().find(|c| c.kind() == Kind::ItemList) {
                        Some(inside) => {
                            let inside = self.module(inside);
                            body.push_str(&format!("{attributes}{vis}mod {name} {{\n{inside}}}\n\n"));
                        }
                        None if head.ends_with(';') => exports.push_str(&format!("{attributes}{vis}mod {name};\n")),
                        None => {}
                    }
                }
                _ => {
                    let Some(d) = self.decls.get(&item.span().end).copied() else { continue };
                    let mut cx = Cx { world, decl: d, uses: &mut uses };
                    match items::item(&mut cx) {
                        Ok(Some(mut rust)) => {
                            // Rust's `main` has no number to return
                            if self.name == "main.prvb" && rust.starts_with("fn main() -> u32 {") {
                                rust = rust.replacen("fn main()", "fn run()", 1);
                                rust.push_str("\nfn main() -> std::process::ExitCode {\nstd::process::ExitCode::from(run() as u8)\n}\n");
                            }
                            body.push_str(&items::source(world, d).comments_above());
                            body.push_str(&attributes);
                            body.push_str(&rust);
                            body.push('\n');
                        }
                        Ok(None) => {}
                        Err(e) => {
                            let at = if e.contains("line ") { e } else { format!("line {}: {e}", world.line(d, d.node.0)) };
                            body.push_str(&format!("// TODO not generated: {at}\n\n"));
                            self.errors.push(format!("{}/{}: {at}", world.packages[self.package].name, self.name));
                        }
                    }
                }
            }
        }
        // a name that a `pub use` brings in needs no second `use`
        let public: Vec<&str> = exports.split(|c: char| !c.is_alphanumeric() && c != '_').collect();
        uses.0.retain(|name, _| !(exports.contains("pub use") && public.contains(&name.as_str())));
        let lines = uses.lines();
        format!("{lines}{exports}{}{body}", if lines.is_empty() && exports.is_empty() { "" } else { "\n" })
    }
}
