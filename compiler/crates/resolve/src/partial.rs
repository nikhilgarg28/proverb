//! Expand a product companion (RFC 0075) into ordinary source. Every
//! generated constructor, payload access and method body goes through the
//! usual visibility, ownership and proof checks. There is no cast here.
//!
//! The initial expansion covers named products in the same module file.
//! Other leaves are opaque. Do not inspect a definition in another module
//! or widen the visibility of one of its fields.
use proverb_syntax::{Kind as K, Node, Parsed};
use std::collections::BTreeMap;
use std::fmt::Write;

struct Product<'a> {
    visibility: &'a str,
    fields: Vec<Field<'a>>,
}

struct Field<'a> {
    visibility: &'a str,
    name: &'a str,
    ty: &'a str,
}

fn visibility<'a>(n: Node<'a>, text: &'a str) -> &'a str {
    n.child(K::Vis).map_or("", |v| v.text(text))
}

fn derives(n: Node<'_>, text: &str) -> bool {
    n.children().filter(|b| b.kind() == K::Bounds).any(|b| {
        b.children()
            .any(|a| a.kind() == K::Bound && a.text(text) == "Partible")
    })
}

type Products<'a> = BTreeMap<&'a str, Product<'a>>;

// Collect the leaf paths of a nested construction. Limit macro output
// before attempting to expand a recursive or exponentially large shape.
fn leaves(
    products: &Products<'_>,
    name: &str,
    path: &str,
    depth: usize,
    out: &mut Vec<String>,
) -> Option<()> {
    if depth > 32 || out.len() >= 1024 {
        return None;
    }
    if let Some(p) = products.get(name) {
        for field in &p.fields {
            leaves(
                products,
                field.ty,
                &format!("{path}.{}", field.name),
                depth + 1,
                out,
            )?;
        }
    } else {
        out.push(path.to_string());
    }
    Some(())
}

fn contract(paths: &[String], clause: &str, root: &str, tag: &str) -> String {
    let tests = paths
        .iter()
        .map(|path| format!("@(matches!({root}{path}, std::partial::Slot::{tag}))"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{clause}({tests})")
}

fn generate(products: &Products<'_>, name: &str, p: &Product<'_>, code: &mut String) -> Option<()> {
    let mut paths = Vec::new();
    leaves(products, name, "", 0, &mut paths)?;
    let vis = p.visibility;
    let convert = if p.fields.iter().all(|f| f.visibility == "pub") {
        vis
    } else {
        ""
    };
    let mut fields = vec![];
    let mut empty = vec![];
    let mut opened = vec![];
    let mut finished = vec![];
    for field in &p.fields {
        let Field {
            visibility,
            name: x,
            ty: t,
        } = field;
        if products.contains_key(t) {
            fields.push(format!("{visibility} {x}: Partial{t}"));
            empty.push(format!("{x}: {t}::uninit()"));
            opened.push(format!("{x}: self.{x}.open()"));
            finished.push(format!("{x}: self.{x}.finish()"));
        } else {
            fields.push(format!("{visibility} {x}: std::partial::Slot<{t}>"));
            empty.push(format!("{x}: std::partial::Slot::Empty"));
            opened.push(format!("{x}: std::partial::Slot::Full(self.{x})"));
            finished.push(format!("{x}: self.{x}.finish()"));
        }
    }
    writeln!(
        code,
        "
{vis} struct Partial{name} {{ {} }}
impl std::partial::Partible for {name} {{
    type Partial = Partial{name};
}}
impl {name} {{
    {vis} fn uninit() -> (p: Partial{name})
        {}
    {{ Partial{name} {{ {} }} }}

    {convert} fn open(self) -> (p: Partial{name})
        {}
    {{ Partial{name} {{ {} }} }}
}}
impl Partial{name} {{
    {convert} fn finish(self) -> {name}
        {}
    {{ {name} {{ {} }} }}
}}",
        fields.join(", "),
        contract(&paths, "gives", "p", "Empty"),
        empty.join(", "),
        contract(&paths, "gives", "p", "Full(_)"),
        opened.join(", "),
        contract(&paths, "needs", "self", "Full(_)"),
        finished.join(", ")
    )
    .ok()?;
    Some(())
}

pub(super) fn companions(parsed: &Parsed, text: &str) -> Result<String, String> {
    if !text.contains("Partible") || !parsed.diags.is_empty() {
        return Ok(String::new());
    }
    let mut products = Products::new();
    for item in parsed.tree.root().children().filter(|i| derives(*i, text)) {
        let unsupported =
            || "Partible requires a non-generic product with named runtime fields".to_string();
        if item.kind() != K::StructItem
            || item.children().any(|n| {
                !matches!(
                    n.kind(),
                    K::Bounds | K::Struct | K::Ident | K::FieldList | K::Vis
                )
            })
            || item
                .children()
                .filter(|n| n.kind() == K::Bounds)
                .flat_map(|n| n.children())
                .any(|n| n.kind() == K::Bound && !matches!(n.text(text), "Partible" | "Copy"))
        {
            return Err(unsupported());
        }
        let name = item.child(K::Ident).ok_or_else(unsupported)?.text(text);
        let fields = item.child(K::FieldList).ok_or_else(unsupported)?;
        let fields = fields
            .children()
            .filter(|n| n.kind() == K::Field)
            .map(|n| {
                let ty = n
                    .children()
                    .find(|t| matches!(t.kind(), K::PathType | K::ArrayType | K::TupleType))
                    .ok_or_else(unsupported)?;
                Ok(Field {
                    name: n.child(K::Ident).ok_or_else(unsupported)?.text(text),
                    ty: ty.text(text),
                    visibility: visibility(n, text),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if fields.is_empty() {
            return Err(unsupported());
        }
        products.insert(
            name,
            Product {
                visibility: visibility(item, text),
                fields,
            },
        );
    }
    let mut generated = String::new();
    for (name, p) in &products {
        generate(&products, name, p, &mut generated)
            .ok_or_else(|| format!("the Partible companion of {name} is recursive or too large"))?;
    }
    Ok(generated)
}
