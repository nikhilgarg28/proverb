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
        let rust = self::item(own, item, text)?;
        // `// rust: #[..]` above an item is an attribute that only Rust reads
        for line in text[..item.span().start as usize].lines().rev() {
            match line.trim().strip_prefix("// ") {
                Some(comment) => {
                    if let Some(attribute) = comment.strip_prefix("rust: ") {
                        out.push_str(&format!("{attribute}\n"));
                    }
                }
                None => break,
            }
        }
        out.push_str(&references(&rust));
    }
    Ok(out)
}

/// `Ref<k, T>` as `&'k T`, and `<k: Lifetime>` as `<'k>`.
fn references(item: &str) -> String {
    let mut out = item.to_string();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    while let Some(at) = out.find(": Lifetime") {
        let start = out[..at].rfind(|c| !word(c)).map_or(0, |i| i + 1);
        let key = out[start..at].to_string();
        out.replace_range(start..at + ": Lifetime".len(), &format!("'{key}"));
        for (name, mutable) in [("RefMut", "mut "), ("Ref", "")] {
            while let Some(at) = out.find(&format!("{name}<{key}, ")) {
                let mut depth = 0;
                let close = out[at..].char_indices().find(|&(i, c)| {
                    depth += i32::from(c == '<') - i32::from(c == '>' && !out[..at + i].ends_with('-'));
                    c == '>' && depth == 0
                });
                let Some((close, _)) = close else { break };
                out.remove(at + close);
                let head = name.len() + key.len() + 3;
                out.replace_range(at..at + head, &format!("&'{key} {mutable}"));
            }
        }
        // as an argument of another type
        for before in ["<", ", "] {
            for after in [">", ", "] {
                if before == "<" || after == ">" {
                    out = out.replace(&format!("{before}{key}{after}"), &format!("{before}'{key}{after}"));
                }
            }
        }
    }
    out
}

fn item(own: &str, item: Node<'_>, text: &str) -> Result<String, String> {
    Ok(match item.kind() {
        Kind::UseItem => {
            let line = item.text(text);
            if ["std::logical", "std::perm", "std::lifetime", "std::ops"].iter().any(|m| line.starts_with(&format!("use {m}"))) {
                return Ok(String::new());
            }
            line.replace(&format!("use {own}::"), "use crate::")
                .replace("use rust_std::", "use std::")
                + "\n"
        }
        Kind::FnItem => function(item, text, false)?,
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
        Kind::ImplItem => {
            let of_trait = item.child(Kind::For).is_some();
            if of_trait && !rust_trait(item, text) {
                return Ok(String::new());
            }
            let mut words = Vec::new();
            for part in item.children() {
                match part.kind() {
                    Kind::Attr | Kind::Bounds => {}
                    Kind::ItemList => {
                        words.push("{\n".into());
                        for member in part.children().filter(|m| m.kind() == Kind::FnItem) {
                            words.push(function(member, text, of_trait)?);
                        }
                        words.push("}\n".into());
                    }
                    _ => words.push(part.text(text).to_string()),
                }
            }
            words.join(" ")
        }
        Kind::TraitItem => return Err("an outline of a `trait`".into()),
        // it would be left out without a word
        Kind::ModItem => return Err("a module inside another one".into()),
        // the rest is for proofs
        _ => String::new(),
    })
}

/// Whether the trait is imported from Rust. Only Proverb reads the others.
fn rust_trait(item: Node<'_>, text: &str) -> bool {
    let head = item.text(text).split(" for ").next().unwrap_or_default();
    let name = head.rsplit([' ', '>']).next().unwrap_or_default();
    text.lines().any(|line| {
        line.starts_with("use ")
            && !line.starts_with("use std::")
            && line.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == name)
    })
}

fn function(item: Node<'_>, text: &str, of_trait: bool) -> Result<String, String> {
    // a private function is nobody else's business
    if (item.child(Kind::Vis).is_none() && !of_trait) || item.child(Kind::Logic).is_some() {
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
