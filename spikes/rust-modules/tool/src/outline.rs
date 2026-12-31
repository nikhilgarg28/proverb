//! A module's types and signatures, from its syntax alone.
//!
//! It runs before anything is known of the Rust code that the module uses, so
//! it copies the names of types as they are written, and leaves out what is
//! only for proofs.

use proverb_syntax::{Kind, Node, parse};

pub fn outline(own: &str, text: &str) -> Result<String, String> {
    let parsed = parse(text);
    if let Some(d) = parsed.diags.first() {
        return Err(d.message.clone());
    }
    let mut out = String::from("#![allow(unused)]\n");
    for item in parsed.tree.root().children() {
        out.push_str(&self::item(own, item, text)?);
    }
    Ok(out)
}

fn item(own: &str, item: Node<'_>, text: &str) -> Result<String, String> {
    Ok(match item.kind() {
        Kind::UseItem => {
            let line = item.text(text);
            if line.contains("std::logical") || line.contains("std::perm") {
                return Ok(String::new());
            }
            line.replace(&format!("use {own}::"), "use crate::") + "\n"
        }
        Kind::FnItem => function(item, text)?,
        Kind::StructItem | Kind::EnumItem => {
            let copy = item
                .children()
                .any(|c| c.kind() == Kind::Bounds && c.text(text).contains("Copy"));
            let mut words = Vec::new();
            for part in item
                .children()
                .filter(|c| !matches!(c.kind(), Kind::Attr | Kind::Bounds))
            {
                words.push(if part.kind() == Kind::FieldList {
                    let fields = part.children().filter(|f| {
                        f.kind() == Kind::Field
                            && !f.children().any(|t| t.kind() == Kind::ProofType)
                    });
                    format!(
                        "{{ {} }}",
                        fields.map(|f| f.text(text)).collect::<Vec<_>>().join(", ")
                    )
                } else {
                    part.text(text).to_string()
                });
            }
            let derive = if copy { "#[derive(Clone, Copy)]\n" } else { "" };
            format!("{derive}{}\n", words.join(" "))
        }
        // members are left out of the prototype, and so is all that only
        // proofs use
        Kind::ImplItem | Kind::TraitItem => return Err("an outline of `impl` or `trait`".into()),
        _ => String::new(),
    })
}

fn function(item: Node<'_>, text: &str) -> Result<String, String> {
    // a private function is nobody else's business
    if item.child(Kind::Vis).is_none() {
        return Ok(String::new());
    }
    let mut out = Vec::new();
    for part in item.children() {
        out.push(match part.kind() {
            Kind::Attr | Kind::Bounds | Kind::Needs | Kind::Gives | Kind::Block => continue,
            Kind::Params => {
                let params = part.children().filter(|p| {
                    matches!(p.kind(), Kind::Param | Kind::SelfParam)
                        && !p.children().any(|t| t.kind() == Kind::ProofType)
                });
                format!(
                    "({})",
                    params.map(|p| p.text(text)).collect::<Vec<_>>().join(", ")
                )
            }
            Kind::Ret => match part.child(Kind::NamedRet) {
                // `(r: T)` is `T`
                Some(named) => {
                    let whole = named.text(text);
                    let (_, ty) = whole.split_once(':').ok_or("a result without a type")?;
                    ty.trim_end()
                        .strip_suffix(')')
                        .unwrap_or(ty)
                        .trim()
                        .to_string()
                }
                None => part.text(text).to_string(),
            },
            _ => part.text(text).to_string(),
        });
    }
    Ok(format!("{} {{ loop {{}} }}\n", out.join(" ")))
}
