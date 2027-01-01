//! One crate so checked calls across packages need no public escape hatch.
//! Root library paths go into Cargo.toml. Keep a dependency's own file tree.
use std::collections::BTreeMap;
use std::path::Path;

use proverb_syntax::{Kind, Node, parse_module};
use proverb_typed::{DeclKind, TypedDecl};

use crate::items;
use crate::types::{Cx, Uses};
use crate::world::{R, World};

pub fn write(world: &World, out: &Path) -> R<()> {
    let root = &world.packages[0];
    let mut errors = Vec::new();
    let mut output = BTreeMap::new();
    let mut modules = String::new();
    for (i, p) in world.packages.iter().enumerate() {
        if p.rust {
            continue;
        }
        let prefix = if i == 0 {
            String::new()
        } else {
            modules.push_str(&format!(
                "#[path = \"{}/lib.rs\"]\nmod {};\n",
                p.name, p.name
            ));
            format!("{}/", p.name)
        };
        for (path, text) in files(world, i, &mut errors) {
            let path = format!("{prefix}{path}");
            if Path::new(&path)
                .components()
                .any(|c| !matches!(c, std::path::Component::Normal(_)))
                || output.insert(path.clone(), text).is_some()
            {
                return Err(format!("invalid output path or collision: {path}"));
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    let put = |path: &Path, text: &str| -> R<()> {
        let e = |e: std::io::Error| format!("{}: {e}", path.display());
        std::fs::create_dir_all(path.parent().unwrap()).map_err(e)?;
        std::fs::write(path, text).map_err(e)
    };
    let mut dependencies = String::new();
    if output.values().any(|s| s.contains("proverb_support")) {
        dependencies.push_str("proverb-support = { path = \"support\" }\n");
        put(
            &out.join("support/src/lib.rs"),
            include_str!("../support/src/lib.rs"),
        )?;
        put(
            &out.join("support/Cargo.toml"),
            include_str!("../support/Cargo.toml")
                .trim_end()
                .trim_end_matches("[workspace]"),
        )?;
    }
    if world.packages.iter().any(|p| p.rust) {
        let read = |file: &str| -> R<toml::Table> {
            std::fs::read_to_string(root.folder.join(file))
                .map_err(|e| e.to_string())?
                .parse()
                .map_err(|e| format!("{e}"))
        };
        let manifest = read("Proverb.toml")?;
        for (name, entry) in manifest["dependencies"]["rust"]
            .as_table()
            .ok_or("Rust dependencies")?
        {
            if let Some(path) = entry.get("path").and_then(|p| p.as_str()) {
                if path != "helpers" {
                    return Err("only the small local crate in the trial".into());
                }
                for file in ["Cargo.toml", "src/lib.rs"] {
                    let file = format!("{path}/{file}");
                    put(
                        &out.join(&file),
                        &std::fs::read_to_string(root.folder.join(&file))
                            .map_err(|e| e.to_string())?,
                    )?;
                }
            }
            dependencies.push_str(&format!("{name} = {entry}\n"));
        }
        // One synthetic workspace member in this experiment. Retain Cargo's
        // third-party entries including their sources, versions and checksums.
        let mut lock = read("Proverb.lock")?["cargo"].clone();
        let name = format!("proverb-{}", root.name);
        let package = lock
            .get_mut("package")
            .and_then(|v| v.as_array_mut())
            .ok_or("cargo.package")?
            .iter_mut()
            .find(|p| p["name"].as_str() == Some(&name))
            .ok_or("missing lock entry")?;
        package["name"] = toml::Value::String(root.name.clone());
        package["version"] = toml::Value::String("0.1.0".into());
        put(
            &out.join("Cargo.lock"),
            &toml::to_string(&lock).map_err(|e| e.to_string())?,
        )?;
    }
    let base = if root.root.starts_with("src/") {
        "src/"
    } else {
        ""
    };
    let file = Path::new(&root.root).file_stem().unwrap().to_str().unwrap();
    let kind = if root.binary {
        "".to_string()
    } else {
        format!("[lib]\npath = \"{base}{file}.rs\"\n")
    };
    let uses = |name: &str| {
        output.values().any(|text| {
            text.lines().any(|line| {
                line.starts_with("use crate::runtime::")
                    && line
                        .split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(|part| part == name)
            })
        })
    };
    if uses("assert") || uses("abort") || uses("or_abort") {
        let mut helper = String::from("pub(crate) use std::process::abort;\n");
        if uses("assert") {
            helper += "pub(crate) fn assert(ok: bool) { if !ok { abort() } }\n";
        }
        if uses("or_abort") {
            helper += "pub(crate) fn or_abort<T, E>(result: Result<T, E>) -> T { match result { Ok(v) => v, Err(_) => abort() } }\n";
        }
        modules += "mod runtime;\n";
        put(&out.join(format!("{base}runtime.rs")), &helper)?;
    }
    if output
        .values()
        .any(|s| s.contains("crate::testing::strict();"))
    {
        modules += "#[cfg(test)]\nmod testing;\n";
        put(
            &out.join(format!("{base}testing.rs")),
            include_str!("../marked/src/testing.rs"),
        )?;
    }
    for (path, mut text) in output {
        if path == format!("{file}.rs") {
            text += &modules;
            // These six fixtures have no caller-provided trait or closure.
            // Exercise the nominated guard scope, including its limits.
            if world.packages.iter().any(|p| p.rust) {
                text += "\n#[cfg(panic = \"unwind\")]\ncompile_error!(\"Proverb requires panic = abort in the workspace root\");\n";
            }
        }
        put(&out.join(format!("{base}{path}")), &text)?;
    }
    put(
        &out.join("Cargo.toml"),
        &format!(
            "[package]\nname = {:?}\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"1.101\"\n{kind}\n[dependencies]\n{dependencies}\n[workspace]\nresolver = \"3\"\n[profile.dev]\npanic = \"abort\"\n[profile.release]\npanic = \"abort\"\n",
            root.name
        ),
    )
}

/// The files of a package. An item with no Rust form becomes a `todo` where
/// it stood, and an error.
fn files(world: &World, package: usize, errors: &mut Vec<String>) -> Vec<(String, String)> {
    let all = &world.resolved.world;
    let first = all.root_package().0 as usize;
    let mut out = Vec::new();
    let root = world.packages[package]
        .folder
        .join(&world.packages[package].root);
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
        let name = Path::new(&path)
            .strip_prefix(&source)
            .unwrap_or(Path::new(&path))
            .display()
            .to_string();
        let mut walk = Walk {
            text: text.to_string(),
            name: name.clone(),
            world,
            decls,
            errors,
            package,
        };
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
            if let Some(d) = self
                .decls
                .get(&item.span().end)
                .filter(|d| !matches!(d.kind, DeclKind::Impl(_)))
            {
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
                Kind::ForeignBlock => {
                    // These four hand-written adapters are the spike's boundary.
                    let block = text(item);
                    let adapter = match block.split('"').nth(1) {
                        Some("answer.h") => include_str!("../adapters/answer.rs"),
                        Some("log_writer_c.h") => include_str!("../adapters/log.rs"),
                        Some("write_batch_c.h") => include_str!("../adapters/batch.rs"),
                        Some("filter_policy_c.h") => include_str!("../adapters/filter.rs"),
                        _ => {
                            self.errors
                                .push(format!("{}: unknown foreign block", self.name));
                            continue;
                        }
                    };
                    let mut printed = adapter.to_string();
                    let spans = parse_module(&whole).comments;
                    if let Some(list) = item.child(Kind::ItemList) {
                        for node in list.children() {
                            let docs = items::Source {
                                text: &whole,
                                node,
                                comments: &spans,
                            }
                            .comments_above();
                            if docs.is_empty() {
                                continue;
                            }
                            let Some((_, rust)) = [
                                ("log_sink", "LogSink"),
                                ("batch_handler", "BatchHandler"),
                                ("filter_policy", "FilterPolicy"),
                                ("cxx_string", "CxxString"),
                            ]
                            .into_iter()
                            .find(|(name, _)| text(node).contains(&format!("struct {name};"))) else {
                                continue;
                            };
                            let marker = format!("pub(crate) struct {rust}(");
                            printed = printed.replacen(&marker, &format!("{docs}{marker}"), 1);
                        }
                    }
                    body.push_str(&printed);
                }
                Kind::ConstItem => {
                    // This spike handles the unsigned scalar constants in the
                    // fixtures. Rebuild the declaration from its parts.
                    let declaration = text(item);
                    let scalar = declaration
                        .strip_prefix("const ")
                        .and_then(|s| s.strip_suffix(';'))
                        .and_then(|s| s.split_once('='))
                        .and_then(|(head, rhs)| {
                            let (name, ty) = head.split_once(':')?;
                            let (name, ty, digits) = (name.trim(), ty.trim(), rhs.trim());
                            (matches!(ty, "u8" | "u16" | "u32" | "u64" | "usize")
                                && digits.bytes().all(|c| c.is_ascii_digit() || c == b'_'))
                            .then_some((name, ty, digits))
                        });
                    let Some((name, ty, digits)) = scalar else {
                        self.errors
                            .push(format!("{}: unsupported constant {declaration}", self.name));
                        continue;
                    };
                    let spans = parse_module(&whole).comments;
                    body += &items::Source {
                        text: &whole,
                        node: item,
                        comments: &spans,
                    }
                    .comments_above();
                    body += &format!("{attributes}const {name}: {ty} = {digits};\n");
                }
                Kind::UseItem => {
                    if item.child(Kind::Vis).is_some() {
                        exports.push_str(&format!(
                            "{}\n",
                            text(item).replace("pub(pkg)", "pub(crate)")
                        ));
                    }
                }
                Kind::ModItem => {
                    let head = text(item);
                    let vis = item
                        .child(Kind::Vis)
                        .map(|v| format!("{} ", text(v).replace("pub(pkg)", "pub(crate)")))
                        .unwrap_or_default();
                    let name = item
                        .children()
                        .filter(|c| c.kind() == Kind::Ident)
                        .last()
                        .map(text)
                        .unwrap_or_default();
                    match item.children().find(|c| c.kind() == Kind::ItemList) {
                        Some(inside) => {
                            let inside = self.module(inside);
                            body.push_str(&format!(
                                "{attributes}{vis}mod {name} {{\n{inside}}}\n\n"
                            ));
                        }
                        None if head.ends_with(';') => {
                            exports.push_str(&format!("{attributes}{vis}mod {name};\n"))
                        }
                        None => {}
                    }
                }
                _ => {
                    let Some(d) = self.decls.get(&item.span().end).copied() else {
                        continue;
                    };
                    let mut cx = Cx {
                        test: attributes.lines().any(|line| line == "#[test]"),
                        world,
                        decl: d,
                        uses: &mut uses,
                    };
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
                            let at = if e.contains("line ") {
                                e
                            } else {
                                format!("line {}: {e}", world.line(d, d.node.0))
                            };
                            body.push_str(&format!("// TODO not generated: {at}\n\n"));
                            self.errors.push(format!(
                                "{}/{}: {at}",
                                world.packages[self.package].name, self.name
                            ));
                        }
                    }
                }
            }
        }
        // a name that a `pub use` brings in needs no second `use`
        let public: Vec<&str> = exports
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .collect();
        uses.0
            .retain(|name, _| !(exports.contains("pub use") && public.contains(&name.as_str())));
        if body.contains("crate::testing::strict();") && body.contains("assert!(") {
            exports.push_str("#[cfg(test)]\nuse crate::testing::assert;\n");
        }
        let lines = uses.lines();
        format!(
            "{lines}{exports}{}{body}",
            if lines.is_empty() && exports.is_empty() {
                ""
            } else {
                "\n"
            }
        )
    }
}
