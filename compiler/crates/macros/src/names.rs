//! What a name written in a template means where its macro is declared:
//! the declarations of the macro's module and the imports of its file.

use proverb_syntax::{Kind, Node, Parsed};
use std::collections::HashMap;

/// The names visible where a macro is declared that are not local, each
/// with a path that names the same thing from anywhere.
#[derive(Default, Clone)]
pub struct Names {
    paths: HashMap<String, String>,
}

impl Names {
    pub fn path_of(&self, name: &str) -> Option<String> {
        self.paths.get(name).cloned()
    }
}

pub fn is_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
        && proverb_syntax::Kind::keyword(s).is_none()
}

/// The module a file is in: its package, then the directories of its path.
pub fn module_path(package: &str, path: &str) -> String {
    let mut parts = vec![package.to_string()];
    let mut dirs: Vec<&str> = path.split('/').collect();
    dirs.pop();
    parts.extend(dirs.into_iter().map(str::to_string));
    parts.join("::")
}

/// The name an item declares, if it declares one.
pub fn item_name<'t>(item: Node<'t>, text: &'t str) -> Option<&'t str> {
    match item.kind() {
        Kind::FnItem
        | Kind::StructItem
        | Kind::EnumItem
        | Kind::UnionItem
        | Kind::TraitItem
        | Kind::TypeItem
        | Kind::ConstItem
        | Kind::StaticItem
        | Kind::PropItem
        | Kind::PermItem => item
            .children()
            .filter(|c| c.kind() == Kind::Ident)
            .map(|c| c.text(text))
            .find(|t| *t != "perm"),
        _ => None,
    }
}

/// The names of a file: the declarations of its module, given as
/// `(name, module path)`, and its own imports.
pub fn of_file(module: &str, declared: &[String], parsed: &Parsed, text: &str) -> Names {
    let mut paths: HashMap<String, String> = declared
        .iter()
        .map(|n| (n.clone(), format!("{module}::{n}")))
        .collect();
    for item in parsed.tree.root().children() {
        if item.kind() != Kind::UseItem || item.child(Kind::Str).is_some() {
            continue;
        }
        let mut prefix: Vec<&str> = Vec::new();
        let mut alias_next = false;
        let mut alias: Option<&str> = None;
        for c in item.children() {
            match c.kind() {
                Kind::Ident if alias_next => alias = Some(c.text(text)),
                Kind::Ident => prefix.push(c.text(text)),
                Kind::As => alias_next = true,
                Kind::ImportList => {
                    let toks: Vec<Node> = c.children().filter(|t| t.is_token()).collect();
                    let mut i = 0;
                    while i < toks.len() {
                        if toks[i].kind() == Kind::Ident {
                            let name = toks[i].text(text);
                            let mut local = name;
                            if toks.get(i + 1).is_some_and(|t| t.kind() == Kind::As)
                                && let Some(a) = toks.get(i + 2)
                            {
                                local = a.text(text);
                                i += 2;
                            }
                            let mut full = prefix.clone();
                            full.push(name);
                            paths.insert(local.to_string(), full.join("::"));
                        }
                        i += 1;
                    }
                }
                _ => {}
            }
        }
        if item.child(Kind::ImportList).is_none()
            && let Some(last) = prefix.last()
        {
            let local = alias.unwrap_or(last);
            paths.insert(local.to_string(), prefix.join("::"));
        }
    }
    // the module `macros` names nothing a template can mention
    paths.retain(|_, p| !p.starts_with("macros::"));
    Names { paths }
}
