//! Expand a product companion (RFC 0075) into ordinary source. Every
//! generated constructor, payload access and method body goes through the
//! usual visibility, ownership and proof checks. There is no cast here.
//!
//! A child module can supply the public paths of a derived companion.
//! Qualified names still go through ordinary resolution. Private fields
//! and companions without public constructors stay behind the boundary.
use crate::partial_alias::{self, Written};
use proverb_syntax::{Kind as K, Node, Parsed};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use std::sync::Arc;

pub(super) struct Product<'a> {
    copy: bool,
    generics: &'a str,
    args: String,
    pub(super) bounds: Vec<&'a str>,
    visibility: &'a str,
    fields: Vec<Field<'a>>,
}

struct Field<'a> {
    visibility: &'a str,
    name: &'a str,
    ty: Shape<'a>,
}

fn visibility<'a>(n: Node<'a>, text: &'a str) -> &'a str {
    n.child(K::Vis).map_or("", |v| v.text(text))
}

pub fn derives_partible(n: Node<'_>, text: &str) -> bool {
    // A supertrait list and a derive list are both Bounds. Only a
    // derive attribute designates a companion (partial.partible).
    n.children().filter(|b| b.kind() == K::Bounds).any(|b| {
        b.child(K::Hash).is_some()
            && b.children()
                .any(|a| a.kind() == K::Bound && a.text(text) == "Partible")
    })
}

pub(super) type Products<'a> = BTreeMap<&'a str, Product<'a>>;

// Structural syntax is read from the parser, never from split strings. A
// named component has its own methods. A tuple or fixed array has no
// declaration to attach those methods to, so generate component expressions
// in place. The checked implementation validates the resulting types again.
// Module path followed by the name in the declaring file. The table
// belongs to one crate load, after configuration selection.
type Paths = BTreeMap<Vec<String>, Arc<[String]>>;

/// Public leaf paths for checked companion generation. Each selected
/// package has its own set. Dependency paths are not re-exported unless
/// the package explicitly publishes a name for them.
#[derive(Default)]
pub struct CompanionPaths {
    local: Paths,
    external: Paths,
}

impl CompanionPaths {
    pub fn dependency(&mut self, alias: &str, other: &Self) {
        for (path, leaves) in &other.local {
            let key = std::iter::once(alias.to_owned())
                .chain(path.iter().cloned())
                .collect();
            self.external.insert(key, leaves.clone());
        }
    }

    fn lookup(&self, module: &[String], path: &[String]) -> Option<&Arc<[String]>> {
        let key: Vec<_> = module.iter().chain(path).cloned().collect();
        self.local.get(&key).or_else(|| self.external.get(path))
    }
}

type Children<'a, 'm> = Option<(&'m [String], &'a CompanionPaths)>;

struct Names<'a, 'm> {
    children: Children<'a, 'm>,
    imports: &'m HashMap<&'a str, Vec<&'a str>>,
    generics: Option<Node<'a>>,
    aliases: &'m partial_alias::Names<'a>,
}

enum Shape<'a> {
    Named(String, &'a str),
    Child(String, &'a [String]),
    Tuple(Vec<Shape<'a>>),
    Array(Box<Shape<'a>>, usize),
}

#[derive(Clone, Copy)]
enum Form {
    Type,
    Empty,
    Open,
    Finish,
}

impl<'a> Shape<'a> {
    fn read(
        ty: Written<'a>,
        text: &'a str,
        names: &Names<'a, '_>,
        budget: &mut usize,
        depth: usize,
    ) -> Option<Self> {
        if depth > 32 {
            return None;
        }
        *budget = budget.checked_sub(1)?;
        let ty = names.aliases.expand(ty, text, budget, names.generics)?;
        let n = ty.node;
        match n.kind() {
            K::PathType => {
                let path: Vec<_> = n
                    .children()
                    .filter(|c| c.kind() == K::PathSeg)
                    .filter_map(|s| s.child(K::Ident))
                    .collect();
                let first = path.first()?.text(text);

                let spelling = ty.spelling(text, budget)?;
                // A type parameter can shadow a local product or import.
                if partial_alias::shadows(names.generics, first, text) {
                    return Some(Self::Named(spelling, ""));
                }
                let plain =
                    || Self::Named(spelling.clone(), if path.len() == 1 { first } else { "" });
                let Some((module, exports)) = names.children else {
                    return Some(plain());
                };
                let imported = names
                    .imports
                    .get(first)
                    .filter(|_| path[0].span().start == n.span().start);
                let mut relative = imported.cloned().unwrap_or_else(|| vec![first]);
                relative.extend(path[1..].iter().map(|n| n.text(text)));
                if relative.len() < 2 {
                    return Some(plain());
                }
                let key: Vec<_> = relative.into_iter().map(str::to_owned).collect();
                let Some(leaves) = exports.lookup(module, &key) else {
                    return Some(plain());
                };
                Some(Self::Child(spelling, leaves))
            }
            K::TupleType => Some(Self::Tuple(
                n.children()
                    .filter(|c| !c.is_token())
                    .map(|t| Self::read(ty.child(t), text, names, budget, depth + 1))
                    .collect::<Option<_>>()?,
            )),
            K::ArrayType => {
                let element = n.children().find(|c| !c.is_token())?;
                let len = n
                    .child(K::Lit)?
                    .child(K::Int)?
                    .text(text)
                    .replace('_', "")
                    .parse()
                    .ok()?;
                Some(Self::Array(
                    Box::new(Self::read(
                        ty.child(element),
                        text,
                        names,
                        budget,
                        depth + 1,
                    )?),
                    len,
                ))
            }
            _ => None,
        }
    }

    // Bound work as well as output. Even a long chain of empty products
    // and zero-length arrays must have a finite expansion budget.
    fn leaves(
        &self,
        products: &Products<'_>,
        path: &str,
        depth: usize,
        remaining: &mut usize,
        out: &mut Vec<String>,
        public_only: bool,
    ) -> Option<()> {
        *remaining = remaining.checked_sub(1)?;
        if depth > 32 {
            return None;
        }
        let mut visit = |field: &Shape<'_>, suffix: String| {
            field.leaves(
                products,
                &format!("{path}{suffix}"),
                depth + 1,
                remaining,
                out,
                public_only,
            )
        };
        match self {
            Self::Named(_, name) => {
                if let Some(product) = products.get(name) {
                    if public_only
                        && (product.visibility != "pub"
                            || product.fields.iter().any(|f| f.visibility != "pub"))
                    {
                        return None;
                    }
                    for f in &product.fields {
                        visit(&f.ty, format!(".{}", f.name))?;
                    }
                } else {
                    out.push(path.to_string());
                }
            }
            Self::Child(_, leaves) => {
                *remaining = remaining.checked_sub(leaves.len())?;
                out.extend(leaves.iter().map(|suffix| format!("{path}{suffix}")));
            }
            Self::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    visit(t, format!(".{i}"))?;
                }
            }
            Self::Array(t, n) => {
                for i in 0..*n {
                    visit(t, format!("[{i}]"))?;
                }
            }
        }
        Some(())
    }

    fn render(&self, products: &Products<'_>, form: Form, place: &str) -> String {
        match self {
            Self::Child(t, _) => match form {
                // A re-export need only name the whole product. Select
                // the companion by its checked associated type.
                Form::Type => format!("std::partial::Partial<{t}>"),
                Form::Empty => format!("{t}::uninit()"),
                Form::Open => format!("{place}.open()"),
                Form::Finish => format!("{place}.finish()"),
            },
            Self::Named(t, key) => match (form, products.contains_key(key)) {
                (Form::Type, true) => format!("Partial{t}"),
                (Form::Type, false) => format!("std::partial::Slot<{t}>"),
                (Form::Empty, true) => format!("{t}::uninit()"),
                (Form::Empty, false) => "std::partial::Slot::Empty".into(),
                (Form::Open, true) => format!("{place}.open()"),
                (Form::Open, false) => format!("std::partial::Slot::Full({place})"),
                (Form::Finish, _) => format!("{place}.finish()"),
            },
            Self::Tuple(ts) => {
                let parts = ts
                    .iter()
                    .enumerate()
                    .map(|(i, t)| t.render(products, form, &format!("{place}.{i}")))
                    .collect::<Vec<_>>();
                let comma = if ts.len() == 1 { "," } else { "" };
                format!("({}{comma})", parts.join(", "))
            }
            Self::Array(t, n) if matches!(form, Form::Type) => {
                format!("[{}; {n}]", t.render(products, form, place))
            }
            Self::Array(t, n) => {
                let parts = (0..*n)
                    .map(|i| t.render(products, form, &format!("{place}[{i}]")))
                    .collect::<Vec<_>>();
                format!("[{}]", parts.join(", "))
            }
        }
    }
}

// Tags are used at selection. The equations also preserve the precise
// contents in both directions for callers with payload obligations.
fn contract(paths: &[String], partial: &str, tag: Option<&str>, whole: Option<&str>) -> String {
    let mut tests = vec![];
    for path in paths {
        if let Some(tag) = tag {
            tests.push(format!(
                "@(matches!({partial}{path}, std::partial::Slot::{tag}))"
            ));
        }
        if let Some(value) = whole {
            tests.push(format!(
                "@({partial}{path} === std::partial::Slot::Full({value}{path}))"
            ));
        }
    }
    if tests.is_empty() {
        return String::new();
    }
    let clause = if partial == "self" && whole.is_none() {
        "needs"
    } else {
        "gives"
    };
    format!("{clause}({})", tests.join(", "))
}

fn generate(products: &Products<'_>, name: &str, p: &Product<'_>, code: &mut String) -> Option<()> {
    let paths = paths(products, name)?;
    let vis = p.visibility;
    let generics = p.generics;
    let args = &p.args;
    let copy = if p.copy { "#[derive(Copy)]" } else { "" };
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
        let place = format!("self.{x}");
        fields.push(format!(
            "{visibility} {x}: {}",
            t.render(products, Form::Type, &place)
        ));
        empty.push(format!("{x}: {}", t.render(products, Form::Empty, &place)));
        opened.push(format!("{x}: {}", t.render(products, Form::Open, &place)));
        finished.push(format!("{x}: {}", t.render(products, Form::Finish, &place)));
    }
    writeln!(
        code,
        "
{copy}
{vis} struct Partial{name}{generics} {{ {} }}
impl{generics} std::partial::Partible for {name}{args} {{
    type Partial = Partial{name}{args};
}}
impl{generics} {name}{args} {{
    {vis} fn uninit() -> (p: Partial{name}{args})
        {}
    {{ Partial{name} {{ {} }} }}

    {convert} fn open(self) -> (p: Partial{name}{args})
        {}
    {{ Partial{name} {{ {} }} }}
}}
impl{generics} Partial{name}{args} {{
    {convert} fn finish(self) -> (w: {name}{args})
        {}
        {}
    {{ {name} {{ {} }} }}
}}",
        fields.join(", "),
        contract(&paths, "p", Some("Empty"), None),
        empty.join(", "),
        contract(&paths, "p", Some("Full(_)"), Some("self")),
        opened.join(", "),
        contract(&paths, "self", Some("Full(_)"), None),
        contract(&paths, "self", None, Some("w")),
        finished.join(", ")
    )
    .ok()?;
    Some(())
}

pub(super) fn companions(
    parsed: &Parsed,
    text: &str,
    module: &[String],
    publish: bool,
    exports: &mut CompanionPaths,
) -> Result<String, String> {
    if !parsed.diags.is_empty() {
        return Ok(String::new());
    }
    if publish
        && (!exports.local.is_empty() || !exports.external.is_empty())
        && text.contains("use")
    {
        // A facade need not have any derives of its own. Forward only the
        // public leaf paths of explicitly re-exported types. The generated
        // source never names a private module behind the facade.
        for (local, path) in crate::imports::explicit_paths(parsed.tree.root(), text, true) {
            let from: Vec<_> = path.into_iter().map(str::to_owned).collect();
            if let Some(leaves) = exports.lookup(module, &from).cloned() {
                let mut to = module.to_vec();
                to.push(local.to_owned());
                exports.local.insert(to, leaves);
            }
        }
    }
    if !text.contains("Partible") && !text.contains("Slot") && !text.contains("Partial") {
        return Ok(String::new());
    }
    let products = products_in(parsed.tree.root(), text, Some((module, exports)))?;
    let mut visible = vec![];
    let mut generated = String::new();
    crate::partial_aggregate::generate(parsed, text, &products, &mut generated);
    for (name, p) in &products {
        generate(&products, name, p, &mut generated)
            .ok_or_else(|| format!("the Partible companion of {name} is recursive or too large"))?;
        if publish {
            let mut fields = vec![];
            if Shape::Named(name.to_string(), name)
                .leaves(&products, "", 0, &mut 1024, &mut fields, true)
                .is_some()
            {
                let mut key = module.to_vec();
                key.push((*name).to_owned());
                visible.push((key, Arc::from(fields)));
            }
        }
    }
    exports.local.extend(visible);
    Ok(generated)
}

pub(super) fn paths(products: &Products<'_>, name: &str) -> Option<Vec<String>> {
    let mut paths = vec![];
    Shape::Named(name.to_string(), name).leaves(products, "", 0, &mut 1024, &mut paths, false)?;
    Some(paths)
}

pub(super) fn products<'a>(root: Node<'a>, text: &'a str) -> Result<Products<'a>, String> {
    products_in(root, text, None)
}

fn products_in<'a>(
    root: Node<'a>,
    text: &'a str,
    children: Children<'a, '_>,
) -> Result<Products<'a>, String> {
    let mut products = Products::new();
    if !text.contains("Partible") {
        return Ok(products);
    }
    let aliases = partial_alias::Names::read(root, text);
    let imports = crate::imports::explicit_paths(root, text, false);
    for item in root.children().filter(|i| derives_partible(*i, text)) {
        let names = Names {
            children,
            imports: &imports,
            aliases: &aliases,
            generics: item.child(K::Generics),
        };
        let unsupported = || {
            "Partible currently requires a struct with type parameters only and named fields of named types, tuples or fixed arrays".to_string()
        };
        if item.kind() != K::StructItem
            || item.children().any(|n| {
                !matches!(
                    n.kind(),
                    K::Bounds | K::Struct | K::Ident | K::FieldList | K::Vis | K::Generics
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
                    ty: Shape::read(Written::new(ty), text, &names, &mut 1024, 0)
                        .ok_or_else(unsupported)?,
                    visibility: visibility(n, text),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if fields.is_empty() {
            return Err(unsupported());
        }
        let mut bounds = vec![];
        let (generics, args) = if let Some(g) = item.child(K::Generics) {
            let mut args = Vec::new();
            for param in g.children().filter(|n| !n.is_token()) {
                if param.kind() != K::GenericParam {
                    return Err(unsupported());
                }
                let id = param.child(K::Ident).ok_or_else(unsupported)?;
                args.push(id.text(text));
                bounds.push(&text[id.span().end as usize..param.span().end as usize]);
            }
            (g.text(text), format!("<{}>", args.join(", ")))
        } else {
            ("", String::new())
        };
        products.insert(
            name,
            Product {
                generics,
                args,
                bounds,
                copy: item
                    .children()
                    .filter(|b| b.kind() == K::Bounds)
                    .flat_map(|b| b.children())
                    .any(|a| a.kind() == K::Bound && a.text(text) == "Copy"),
                visibility: visibility(item, text),
                fields,
            },
        );
    }
    Ok(products)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_derive_list_designates_a_companion() {
        let text = "trait Init: Partible {} #[derive(Partible)] struct Point { x: u32 }";
        let parsed = proverb_syntax::parse_module(text);
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        let root = parsed.tree.root();
        assert!(!derives_partible(root.child(K::TraitItem).unwrap(), text));
        assert!(derives_partible(root.child(K::StructItem).unwrap(), text));
    }
}
