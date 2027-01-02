//! Check the path behind each local spelling before reusing it. A call
//! through an alias and a qualified call to the same function can coexist.
use crate::{Result, name};
use proverb_syntax::{Kind, Node};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Imports(BTreeMap<String, String>);

impl Imports {
    pub fn collect(list: Node<'_>, text: &str, module: &[String]) -> Result<Self> {
        let mut imports = Self::default();
        for item in list.children().filter(|n| n.kind() == Kind::UseItem) {
            if crate::host::permission_use(item, text)
                || matches!(
                    item.text(text),
                    "use std::vec::Vec;"
                        | "use std::boxed::Box;"
                        | "use std::ops::abort;"
                        | "use std::ffi::Foreign;"
                        | "use foundation::logical::length;"
                )
            {
                continue;
            }
            let tree = item.child(Kind::UseTree).ok_or("unsupported import")?;
            imports.tree(tree, text, module, None)?;
        }
        Ok(imports)
    }

    fn tree(
        &mut self,
        tree: Node<'_>,
        text: &str,
        module: &[String],
        prefix: Option<&[String]>,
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
                        self.tree(child, text, module, anchored.then_some(&parts))?;
                    }
                    return Ok(());
                }
                _ => return Err(format!("unsupported import `{}`", tree.text(text))),
            }
        }
        let local = alias.unwrap_or(parts.last().ok_or("empty import")?);
        if self.0.insert(local.to_owned(), parts.join("::")).is_some() {
            return Err(format!("multiple imports named `{local}`"));
        }
        Ok(())
    }

    pub fn spelling(&self, call: &str, resolved: &str) -> Option<String> {
        let (ident, _) = call.split_once('(')?;
        let ident = ident.trim();
        let (_, path) = resolved.split_once("::")?;
        (self.0.get(ident)?.as_str() == path).then(|| ident.to_owned())
    }
}
