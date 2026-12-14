//! Ordinary, private functions for the array and tuple cases of RFC 0075.
//! Generate one per shape and direction used in a file. The types of the
//! payloads are parameters or identifiers from local product declarations.
//! Selection checks the resolved types independently, including Slot identity.
use crate::partial::{self, Products};
use proverb_syntax::{Kind as K, Node, Parsed};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum PartialPlan {
    Same,
    Slot(Option<String>),
    Product(String, Vec<String>),
    Tuple(Vec<Self>),
    Array(Box<Self>, usize),
}

fn wrapper<'a>(n: Node<'a>, text: &'a str, name: &str) -> Option<Node<'a>> {
    if n.kind() != K::PathType {
        return None;
    }
    let seg = n.children().filter(|s| s.kind() == K::PathSeg).last()?;
    if seg.child(K::Ident)?.text(text) != name {
        return None;
    }
    let mut ts = seg
        .child(K::GenericArgs)?
        .children()
        .filter(|t| !t.is_token());
    let ty = ts.next()?;
    ts.next().is_none().then_some(ty)
}

fn length(n: Node<'_>, text: &str) -> Option<usize> {
    n.child(K::Lit)?
        .child(K::Int)?
        .text(text)
        .replace('_', "")
        .parse()
        .ok()
}

// Resolve local aliases only to choose an expansion. The types stage
// independently checks the actual identities and arguments of both sides.
struct Alias<'a> {
    params: Vec<&'a str>,
    body: Node<'a>,
}

struct Names<'a> {
    records: BTreeSet<&'a str>,
    aliases: BTreeMap<&'a str, Alias<'a>>,
}

// Substitute lazily. A nested alias binds its own parameters, while each
// argument still refers to the environment at the use, even with shadowing.
// A repeated parameter shares its argument rather than copying a type tree.
#[derive(Clone)]
struct Written<'a> {
    node: Node<'a>,
    bindings: Option<Rc<BTreeMap<&'a str, Self>>>,
}

impl<'a> Written<'a> {
    fn new(node: Node<'a>) -> Self {
        Self {
            node,
            bindings: None,
        }
    }

    fn child(&self, node: Node<'a>) -> Self {
        Self {
            node,
            bindings: self.bindings.clone(),
        }
    }

    fn same_spelling(&self, other: &Self, text: &str) -> bool {
        if self.node.text(text) != other.node.text(text) {
            return false;
        }
        // The two occurrences of [T; 2] in Raw<Slot<U>> and Raw<U>
        // have the same syntax but distinct bindings. Compare their
        // elements after substitution instead.
        (self.bindings.is_none() && other.bindings.is_none())
            || (self.node.kind() == K::PathType
                && self
                    .node
                    .children()
                    .all(|s| s.child(K::GenericArgs).is_none()))
    }
}

impl<'a> Names<'a> {
    fn read(root: Node<'a>, text: &'a str) -> Self {
        let aliases = root
            .children()
            .filter(|n| n.kind() == K::TypeItem)
            .filter_map(|n| {
                let name = n.child(K::Ident)?.text(text);
                let body = n
                    .children()
                    .find(|c| matches!(c.kind(), K::ArrayType | K::TupleType | K::PathType))?;
                let mut params = vec![];
                if let Some(g) = n.child(K::Generics) {
                    for param in g.children().filter(|n| !n.is_token()) {
                        if param.kind() != K::GenericParam {
                            return None;
                        }
                        params.push(param.child(K::Ident)?.text(text));
                    }
                }
                Some((name, Alias { params, body }))
            })
            .collect();
        Self {
            records: local_records(root, text),
            aliases,
        }
    }

    fn expand(&self, mut t: Written<'a>, text: &'a str, budget: &mut usize) -> Option<Written<'a>> {
        for _ in 0..=32 {
            let node = t.node;
            if node.kind() != K::PathType {
                return Some(t);
            }
            if let Some(arg) = t.bindings.as_ref().and_then(|b| b.get(node.text(text))) {
                t = arg.clone();
                continue;
            }
            let seg = node.child(K::PathSeg)?;
            if seg.span() != node.span() {
                return Some(t);
            }
            let Some(alias) = self.aliases.get(seg.child(K::Ident)?.text(text)) else {
                return Some(t);
            };
            *budget = budget.checked_sub(1 + alias.params.len())?;
            let mut args = seg
                .child(K::GenericArgs)
                .into_iter()
                .flat_map(|args| args.children())
                .filter(|arg| !arg.is_token());
            let mut bindings = BTreeMap::new();
            for &param in &alias.params {
                bindings.insert(param, t.child(args.next()?));
            }
            if args.next().is_some() {
                return None;
            }
            t = Written {
                node: alias.body,
                bindings: (!bindings.is_empty()).then(|| Rc::new(bindings)),
            };
        }
        None
    }
}

// A local record has a concrete snapshot shape. Keep it in the
// contract instead of asking a call site to reconstruct that shape from
// the abstract model of a generic payload. The record remains opaque.
fn local_records<'a>(root: Node<'a>, text: &'a str) -> BTreeSet<&'a str> {
    root.children()
        .filter(|n| n.kind() == K::StructItem)
        .filter(|n| {
            n.children().all(|c| {
                matches!(
                    c.kind(),
                    K::Bounds | K::Struct | K::Ident | K::FieldList | K::Vis
                )
            })
        })
        .filter_map(|n| n.child(K::Ident).map(|id| id.text(text)))
        .collect()
}

impl PartialPlan {
    // This only predicts which templates to provide. The type checker
    // selects a template only for the real standard conversion.
    fn syntax<'a>(
        a: Option<Written<'a>>,
        b: Written<'a>,
        text: &'a str,
        products: &Products<'_>,
        names: &Names<'a>,
        depth: u32,
        budget: &mut usize,
    ) -> Option<Self> {
        if depth > 32 {
            return None;
        }
        *budget = budget.checked_sub(1)?;
        let b = names.expand(b, text, budget)?;
        let slot = || Self::Slot(names.records.get(b.node.text(text)).map(|t| (*t).into()));
        let a = if let Some(a) = a {
            let a = names.expand(a, text, budget)?;
            if a.same_spelling(&b, text) {
                return Some(Self::Same);
            }
            if wrapper(a.node, text, "Slot").is_some() {
                return Some(slot());
            }
            if wrapper(a.node, text, "Partial").is_some() {
                None
            } else {
                Some(a)
            }
        } else {
            None
        };
        match b.node.kind() {
            K::TupleType => {
                let mut partial = a
                    .as_ref()
                    .map(|n| n.node.children().filter(|t| !t.is_token()));
                let mut fields = Vec::new();
                for child in b.node.children().filter(|t| !t.is_token()) {
                    let from = if let Some(it) = &mut partial {
                        Some(a.as_ref()?.child(it.next()?))
                    } else {
                        None
                    };
                    fields.push(Self::syntax(
                        from,
                        b.child(child),
                        text,
                        products,
                        names,
                        depth + 1,
                        budget,
                    )?);
                }
                if partial.is_some_and(|mut p| p.next().is_some()) {
                    return None;
                }
                Some(Self::Tuple(fields))
            }
            K::ArrayType => {
                let n = length(b.node, text)?;
                let child = if let Some(a) = a {
                    if a.node.kind() != K::ArrayType || length(a.node, text)? != n {
                        return None;
                    }
                    Some(a.child(a.node.children().find(|t| !t.is_token())?))
                } else {
                    None
                };
                let b = b.child(b.node.children().find(|t| !t.is_token())?);
                Some(Self::Array(
                    Box::new(Self::syntax(
                        child,
                        b,
                        text,
                        products,
                        names,
                        depth + 1,
                        budget,
                    )?),
                    n,
                ))
            }
            K::PathType if products.contains_key(b.node.text(text)) => {
                let name = b.node.text(text);
                Some(Self::Product(name.into(), partial::paths(products, name)?))
            }
            K::PathType if a.is_none() => Some(slot()),
            _ => None,
        }
    }

    pub fn request<'a>(written: Node<'a>, text: &'a str, root: Node<'a>) -> Option<Self> {
        let products = partial::products(root, text).ok()?;
        Self::plan(written, text, &products, &Names::read(root, text))
    }

    fn plan<'a>(
        written: Node<'a>,
        text: &'a str,
        products: &Products<'_>,
        names: &Names<'a>,
    ) -> Option<Self> {
        let mut ts = written.children().filter(|t| !t.is_token());
        let (a, b) = (ts.next()?, ts.next()?);
        if ts.next().is_some() {
            return None;
        }
        let p = Self::syntax(
            Some(Written::new(a)),
            Written::new(b),
            text,
            products,
            names,
            0,
            &mut 1024,
        )?;
        matches!(p, Self::Tuple(_) | Self::Array(..)).then_some(p)
    }

    // Bound expansion by the number of intermediate nodes as well as
    // leaves. A zero-length array still needs its element type.
    fn cost(&self) -> Option<usize> {
        match self {
            Self::Tuple(ts) => ts.iter().try_fold(1usize, |n, t| n.checked_add(t.cost()?)),
            Self::Array(t, n) => t.cost()?.checked_mul((*n).max(1))?.checked_add(1),
            Self::Product(_, leaves) => Some(leaves.len() + 1),
            _ => Some(1),
        }
    }

    fn types(&self, name: &mut String, params: &mut Vec<String>) -> (String, String) {
        match self {
            Self::Slot(Some(t)) => {
                write!(name, "r{}_{t}", t.len()).unwrap();
                (format!("std::partial::Slot<{t}>"), t.clone())
            }
            Self::Same | Self::Slot(None) => {
                let v = format!("T{}", params.len());
                params.push(format!("{v}: ?Discard"));
                if matches!(self, Self::Same) {
                    name.push('i');
                    (v.clone(), v)
                } else {
                    name.push('s');
                    (format!("std::partial::Slot<{v}>"), v)
                }
            }
            Self::Product(t, _) => {
                write!(name, "p{}_{t}", t.len()).unwrap();
                (format!("Partial{t}"), t.clone())
            }
            Self::Tuple(ts) => {
                name.push('t');
                let (a, b): (Vec<_>, Vec<_>) = ts.iter().map(|t| t.types(name, params)).unzip();
                name.push('e');
                (tuple(a), tuple(b))
            }
            Self::Array(t, n) => {
                write!(name, "a{n}_").unwrap();
                let (a, b) = t.types(name, params);
                (format!("[{a}; {n}]"), format!("[{b}; {n}]"))
            }
        }
    }

    fn expression(&self, path: &str, code: &mut Body) -> String {
        code.uses_input |= matches!(self, Self::Same | Self::Slot(_) | Self::Product(..));
        match self {
            Self::Same => {
                code.gives.push(format!("@(s{path} === w{path})"));
                format!("{}{path}", if code.opening { "w" } else { "s" })
            }
            Self::Product(_, leaves) => {
                for suffix in leaves {
                    code.slot(&format!("{path}{suffix}"));
                }
                if code.opening {
                    format!("w{path}.open()")
                } else {
                    format!("s{path}.finish()")
                }
            }
            Self::Slot(_) => {
                code.slot(path);
                if code.opening {
                    format!("std::partial::Slot::Full(w{path})")
                } else {
                    format!("s{path}.finish()")
                }
            }
            Self::Tuple(ts) => tuple(
                ts.iter()
                    .enumerate()
                    .map(|(i, t)| t.expression(&format!("{path}.{i}"), code))
                    .collect(),
            ),
            Self::Array(t, n) => {
                let values = (0..*n)
                    .map(|i| t.expression(&format!("{path}[{i}]"), code))
                    .collect::<Vec<_>>();
                format!("[{}]", values.join(", "))
            }
        }
    }
    pub fn function(&self, opening: bool) -> Option<(String, String)> {
        if self.cost()? > 1024 {
            return None;
        }
        let mut name = if opening {
            "__partial_open_"
        } else {
            "__partial_finish_"
        }
        .to_string();
        let mut params = vec![];
        let (a, b) = self.types(&mut name, &mut params);
        let mut body = Body {
            opening,
            uses_input: false,
            needs: vec![],
            gives: vec![],
        };
        let value = self.expression("", &mut body);
        let (from, to) = if opening {
            (format!("w: {b}"), format!("s: {a}"))
        } else {
            (format!("s: {a}"), format!("w: {b}"))
        };
        let params = if params.is_empty() {
            String::new()
        } else {
            format!("<{}>", params.join(", "))
        };
        // No projections occur when every path crosses a zero length array.
        let prefix = if body.uses_input { "" } else { "_" };
        let mut code = format!("fn {name}{params}({prefix}{from}) -> ({to})");
        for (clause, parts) in [("needs", body.needs), ("gives", body.gives)] {
            if !parts.is_empty() {
                write!(code, " {clause}({})", parts.join(", ")).unwrap();
            }
        }
        write!(code, " {{ {value} }}").unwrap();
        Some((name, code))
    }
}

fn tuple(ts: Vec<String>) -> String {
    let comma = if ts.len() == 1 { "," } else { "" };
    format!("({}{comma})", ts.join(", "))
}

struct Body {
    opening: bool,
    uses_input: bool,
    needs: Vec<String>,
    gives: Vec<String>,
}

impl Body {
    fn slot(&mut self, path: &str) {
        let tag = format!("@(matches!(s{path}, std::partial::Slot::Full(_)))");
        if self.opening {
            self.gives.push(tag);
        } else {
            self.needs.push(tag);
        }
        self.gives
            .push(format!("@(s{path} === std::partial::Slot::Full(w{path}))"));
    }
}

pub(super) fn generate(parsed: &Parsed, text: &str, products: &Products<'_>, out: &mut String) {
    if !(text.contains("Slot") || text.contains("Partial")) {
        return;
    }
    let mut functions = BTreeMap::new();
    let names = Names::read(parsed.tree.root(), text);
    for n in parsed.tree.all().filter(|n| n.kind() == K::CallExpr) {
        let Some(seg) = n
            .child(K::PathExpr)
            .and_then(|n| n.children().filter(|s| s.kind() == K::PathSeg).last())
        else {
            continue;
        };
        let opening = match seg.child(K::Ident).map(|id| id.text(text)) {
            Some("finish") => false,
            Some("open") => true,
            _ => continue,
        };
        if let Some(pair) = seg
            .child(K::GenericArgs)
            .and_then(|g| PartialPlan::plan(g, text, products, &names))
            && let Some((name, code)) = pair.function(opening)
        {
            functions.insert(name, code);
        }
    }
    for code in functions.values() {
        writeln!(out, "\n{code}").unwrap();
    }
}
