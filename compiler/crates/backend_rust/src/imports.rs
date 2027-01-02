//! Check the path behind each local spelling before reusing it. A call
//! through an alias and a qualified call to the same function can coexist.
use crate::{Result, name};
use proverb_syntax::{Kind, Node};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Imports {
    aliases: BTreeMap<String, String>,
    pub filtered: BTreeMap<u32, String>,
}

impl Imports {
    pub fn collect(
        list: Node<'_>,
        text: &str,
        module: &[String],
        erased: &BTreeSet<&str>,
    ) -> Result<Self> {
        let mut imports = Self::default();
        for item in list.children().filter(|n| n.kind() == Kind::UseItem) {
            let tree = item.child(Kind::UseTree).ok_or("unsupported import")?;
            let mut leaves = Vec::new();
            Self::tree(tree, text, module, None, &mut leaves)?;
            let changed = leaves
                .iter()
                .any(|(_, path)| erased.contains(path.as_str()));
            let mut kept = Vec::new();
            for (local, path) in leaves {
                if changed {
                    if erased.contains(path.as_str()) {
                        continue;
                    }
                    let alias = if path.rsplit("::").next() == Some(local.as_str()) {
                        String::new()
                    } else {
                        format!(" as {local}")
                    };
                    kept.push(format!("use crate::{path}{alias};"));
                }
                if imports.aliases.insert(local.clone(), path).is_some() {
                    return Err(format!("multiple imports named `{local}`"));
                }
            }
            if changed {
                imports.filtered.insert(item.span().start, kept.join("\n"));
            }
        }
        Ok(imports)
    }

    fn tree(
        tree: Node<'_>,
        text: &str,
        module: &[String],
        prefix: Option<&[String]>,
        leaves: &mut Vec<(String, String)>,
    ) -> Result<()> {
        let mut parts = prefix.unwrap_or_default().to_vec();
        let mut anchored = prefix.is_some();
        let mut alias = None;
        let mut nodes = tree.children();
        while let Some(n) = nodes.next() {
            let word = n.text(text);
            match n.kind() {
                Kind::ColonColon if anchored => {}
                Kind::Ident | Kind::SelfLower => match word {
                    "crate" if !anchored => anchored = true,
                    "self" if !anchored => {
                        anchored = true;
                        parts = module.to_vec();
                    }
                    "super" => {
                        if !anchored {
                            anchored = true;
                            parts = module.to_vec();
                        }
                        parts.pop().ok_or("import above the crate root")?;
                    }
                    _ if anchored => parts.push(name(word)?.to_owned()),
                    _ => {
                        return Err(format!(
                            "unsupported import `{}`. Use a path starting with crate, self or super",
                            tree.text(text)
                        ));
                    }
                },
                Kind::As => {
                    alias = Some(name(
                        nodes.next().ok_or("missing import alias")?.text(text),
                    )?)
                }
                Kind::ImportList => {
                    for child in n.children().filter(|n| n.kind() == Kind::UseTree) {
                        Self::tree(child, text, module, anchored.then_some(&parts), leaves)?;
                    }
                    return Ok(());
                }
                _ => return Err(format!("unsupported import `{}`", tree.text(text))),
            }
        }
        let local = alias.unwrap_or(parts.last().ok_or("empty import")?);
        leaves.push((local.to_owned(), parts.join("::")));
        Ok(())
    }

    pub fn spelling(&self, call: Node<'_>, text: &str, resolved: &str) -> Option<String> {
        // The import can name a module or the function itself. Require
        // the complete path after expanding the first segment to agree.
        let mut parts = call
            .child(Kind::PathExpr)?
            .children()
            .filter(|n| n.kind() == Kind::PathSeg)
            .map(|n| n.text(text));
        let alias = parts.next()?;
        let imported = self.aliases.get(alias)?;
        let (_, path) = resolved.split_once("::")?;
        let mut rest = path.strip_prefix(imported.as_str())?;
        let mut spelling = alias.to_owned();
        for part in parts {
            let id = name(part).ok()?;
            rest = rest.strip_prefix("::")?.strip_prefix(id)?;
            spelling.push_str("::");
            spelling.push_str(id);
        }
        rest.is_empty().then_some(spelling)
    }
}
