//! Explicit module file discovery, before constructing the resolver world.

use crate::PackageSource;
use proverb_syntax::configuration::{Configuration, decode_string, select};
use proverb_syntax::{Kind, Node, Parsed, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

pub struct ModuleInput {
    pub logical_path: Vec<String>,
    pub physical_path: PathBuf,
    pub public: bool,
    pub crate_visible: bool,
}

pub struct OrganizedCrate {
    pub source: PackageSource,
    pub parsed: Vec<Parsed>,
    pub modules: Vec<ModuleInput>,
}

struct Loader<'a> {
    package: PathBuf,
    configuration: &'a Configuration,
    out: OrganizedCrate,
    ancestors: Vec<PathBuf>,
    definitions: BTreeSet<Vec<String>>,
    texts: BTreeMap<PathBuf, String>,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(ErrorKind::InvalidInput, message.into())
}

impl Loader<'_> {
    fn canonical_file(&self, file: &Path) -> io::Result<PathBuf> {
        let canonical = file.canonicalize()?;
        let relative = canonical.strip_prefix(&self.package).map_err(|_| {
            invalid(format!(
                "module file {} is outside its package",
                file.display()
            ))
        })?;
        let mut ancestor = self.package.clone();
        for part in relative.parent().into_iter().flat_map(Path::components) {
            ancestor.push(part);
            if ancestor.join("Proverb.toml").exists() {
                return Err(invalid(format!(
                    "module file {} crosses a nested package",
                    file.display()
                )));
            }
        }
        Ok(canonical)
    }

    fn file(
        &mut self,
        file: &Path,
        child_dir: &Path,
        logical: Vec<String>,
        public: bool,
        crate_visible: bool,
    ) -> io::Result<()> {
        let canonical = self.canonical_file(file)?;
        if self.ancestors.contains(&canonical) {
            return Err(invalid(format!(
                "recursive module inclusion of {}",
                file.display()
            )));
        }
        let text = match self.texts.get(&canonical) {
            Some(text) => text.clone(),
            None => {
                let text = fs::read_to_string(&canonical)?;
                self.texts.insert(canonical.clone(), text.clone());
                text
            }
        };
        let parsed = select(parse_module(&text), &text, self.configuration);
        self.ancestors.push(canonical);
        let result = self.items(
            &text,
            &parsed,
            parsed.tree.root(),
            file,
            child_dir,
            logical,
            public,
            crate_visible,
            true,
        );
        self.ancestors.pop();
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn items(
        &mut self,
        text: &str,
        parsed: &Parsed,
        items: Node<'_>,
        file: &Path,
        child_dir: &Path,
        logical: Vec<String>,
        public: bool,
        crate_visible: bool,
        include_diagnostics: bool,
    ) -> io::Result<()> {
        if logical.len() >= 256 {
            return Err(invalid("module nesting exceeds 255 levels"));
        }
        if !self.definitions.insert(logical.clone()) {
            return Err(invalid(format!(
                "module {} is declared twice",
                logical.join("::")
            )));
        }
        self.out
            .source
            .files
            .push((file.display().to_string(), text.into()));
        self.out.parsed.push(Parsed {
            tree: parsed.tree.module_items(items),
            diags: if include_diagnostics {
                parsed.diags.clone()
            } else {
                vec![]
            },
            comments: vec![],
        });
        self.out.modules.push(ModuleInput {
            logical_path: logical.clone(),
            physical_path: file.to_path_buf(),
            public,
            crate_visible,
        });
        if !parsed.diags.is_empty() {
            return Ok(());
        }
        for declaration in items.children().filter(|n| n.kind() == Kind::ModItem) {
            let Some(name) = declaration
                .children()
                .filter(|n| n.kind() == Kind::Ident)
                .nth(1)
            else {
                continue;
            };
            let name = name.text(text);
            let mut child = logical.clone();
            child.push(name.into());
            let vis = declaration.child(Kind::Vis);
            let public = vis.is_some_and(|v| v.child(Kind::LParen).is_none());
            let crate_visible = vis.is_some_and(|v| {
                v.child(Kind::Ident)
                    .is_some_and(|n| n.text(text) == "crate")
            });
            let path = path_attribute(declaration, text)?;
            if let Some(body) = declaration.child(Kind::ItemList) {
                let dir = match path {
                    Some(path) => {
                        let base = if items.kind() == Kind::File {
                            file.parent().expect("module file has a parent")
                        } else {
                            child_dir
                        };
                        base.join(path)
                    }
                    None => child_dir.join(name),
                };
                self.items(
                    text,
                    parsed,
                    body,
                    file,
                    &dir,
                    child,
                    public,
                    crate_visible,
                    false,
                )?;
            } else if let Some(path) = path {
                let dir = if items.kind() == Kind::File {
                    file.parent().expect("module file has a parent")
                } else {
                    child_dir
                };
                let source = dir.join(path);
                self.file(
                    &source,
                    source.parent().expect("module file has a parent"),
                    child,
                    public,
                    crate_visible,
                )?;
            } else {
                let flat = child_dir.join(format!("{name}.prvb"));
                let dir = child_dir.join(name);
                let nested = dir.join("mod.prvb");
                let source = match (flat.try_exists()?, nested.try_exists()?) {
                    (true, false) => flat,
                    (false, true) => nested,
                    (false, false) => {
                        return Err(invalid(format!(
                            "module `{name}` has no source at {} or {}",
                            flat.display(),
                            nested.display()
                        )));
                    }
                    (true, true) => {
                        return Err(invalid(format!(
                            "module `{name}` has two sources at {} and {}",
                            flat.display(),
                            nested.display()
                        )));
                    }
                };
                self.file(&source, &dir, child, public, crate_visible)?;
            }
        }
        Ok(())
    }
}

fn path_attribute(item: Node<'_>, text: &str) -> io::Result<Option<PathBuf>> {
    let mut path = None;
    for attr in item.children().filter(|n| n.kind() == Kind::Attr) {
        let parts = attr.children().collect::<Vec<_>>();
        if !parts.first().is_some_and(|n| n.text(text) == "path") {
            continue;
        }
        let [_, eq, value] = parts.as_slice() else {
            return Err(invalid("expected #[path = \"file\"]"));
        };
        if eq.kind() != Kind::Eq || value.kind() != Kind::Str || path.is_some() {
            return Err(invalid("expected one path attribute with a string literal"));
        }
        let value = PathBuf::from(decode_string(value.text(text)).map_err(invalid)?);
        if value.is_absolute() {
            return Err(invalid("a module path must be relative"));
        }
        path = Some(value);
    }
    Ok(path)
}

pub fn read_crate(
    package: &Path,
    root: &Path,
    name: &str,
    cfg: &Configuration,
) -> io::Result<OrganizedCrate> {
    let package = package.canonicalize()?;
    let root = package.join(root);
    let mut loader = Loader {
        package,
        configuration: cfg,
        out: OrganizedCrate {
            source: PackageSource {
                name: name.into(),
                standard: false,
                shown_under: String::new(),
                files: vec![],
            },
            parsed: vec![],
            modules: vec![],
        },
        ancestors: vec![],
        definitions: BTreeSet::new(),
        texts: BTreeMap::new(),
    };
    loader.file(
        &root,
        root.parent()
            .ok_or_else(|| invalid("crate root has no parent"))?,
        vec![],
        true,
        true,
    )?;
    Ok(loader.out)
}
