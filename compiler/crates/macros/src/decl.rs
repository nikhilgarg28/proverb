//! Declaration values (`macro.value.decl`): what a macro used on an item
//! reads of it. They are made from the item as written, before anything is
//! resolved, so what a macro generates from them depends on nothing else
//! (`macro.stage`).

use proverb_syntax::{Kind, Node, Span};

/// An item a macro is used on.
#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    /// `Struct`, `Enum`, ..
    pub kind: String,
    pub name: String,
    /// fields of a struct, variants of an enum, in declaration order
    pub parts: Vec<Part>,
    pub attrs: Vec<Attr>,
    /// `pub`, `pub(mod)` .., or empty
    pub vis: String,
    pub span: Span,
    /// a function's: its signature as written from its name to its body,
    /// its parameters as the arguments of a call, and its body
    pub sig: Option<Sig>,
    /// its type parameters, each name and where it is written
    pub generics: Vec<(String, Span)>,
    /// who it is, for a member placed by identity (`macro.value.identity`):
    /// its package, file and name, or empty where that is not known
    pub owner: String,
}

/// A function's signature (`macro.value.sig`), as written.
#[derive(Clone, Debug, PartialEq)]
pub struct Sig {
    /// what follows the name: generics, parameters, result, clauses
    pub rest: String,
    /// each parameter as an argument of a call, with its mode
    pub args: String,
    /// the body, a block; `None` for a function declared without one
    pub body: Option<Span>,
}

/// A field or a variant.
#[derive(Clone, Debug, PartialEq)]
pub struct Part {
    pub name: String,
    /// a field's type as written; empty for a variant
    pub ty: String,
    /// where the type is written
    pub ty_span: Span,
    pub attrs: Vec<Attr>,
    /// a variant's fields, named `"0"`, `"1"`, ..
    pub parts: Vec<Part>,
    /// a parameter's `&` or `&mut`, or empty
    pub mode: String,
    pub span: Span,
}

/// `#[attr(v)]` (`macro.attr`): the value as written, and the type it is
/// of, which is the head of what is written.
#[derive(Clone, Debug, PartialEq)]
pub struct Attr {
    pub ty: String,
    pub value: String,
    pub span: Span,
}

/// The declaration value of an item, if it is of a kind macros read.
pub fn of_item(item: Node, text: &str) -> Option<Decl> {
    let kind = match item.kind() {
        Kind::StructItem => "Struct",
        Kind::EnumItem => "Enum",
        Kind::FnItem => return function(item, text),
        _ => return None,
    };
    let name = item.child(Kind::Ident)?.text(text).to_string();
    let vis = item
        .child(Kind::Vis)
        .map_or(String::new(), |v| v.text(text).to_string());
    let mut parts = Vec::new();
    if let Some(list) = item.child(Kind::FieldList) {
        for f in list.children().filter(|c| c.kind() == Kind::Field) {
            parts.push(field(f, text)?);
        }
    }
    if let Some(list) = item.child(Kind::VariantList) {
        for v in list.children().filter(|c| c.kind() == Kind::Variant) {
            let mut fields = Vec::new();
            if let Some(t) = v.child(Kind::TupleType) {
                for (k, ty) in t.children().filter(|c| !c.is_token()).enumerate() {
                    fields.push(Part {
                        name: k.to_string(),
                        ty: ty.text(text).to_string(),
                        ty_span: ty.span(),
                        attrs: Vec::new(),
                        parts: Vec::new(),
                        mode: String::new(),
                        span: ty.span(),
                    });
                }
            }
            parts.push(Part {
                name: v.child(Kind::Ident)?.text(text).to_string(),
                ty: String::new(),
                ty_span: v.span(),
                attrs: attrs(v, text),
                parts: fields,
                mode: String::new(),
                span: v.span(),
            });
        }
    }
    Some(Decl {
        kind: kind.into(),
        name,
        parts,
        attrs: attrs(item, text),
        vis,
        span: item.span(),
        sig: None,
        generics: generics(item, text),
        owner: String::new(),
    })
}

/// The type parameters an item declares.
fn generics(item: Node, text: &str) -> Vec<(String, Span)> {
    item.child(Kind::Generics)
        .map(|g| {
            g.children()
                .filter(|c| c.kind() == Kind::GenericParam)
                .filter_map(|p| p.child(Kind::Ident))
                .map(|i| (i.text(text).to_string(), i.span()))
                .collect()
        })
        .unwrap_or_default()
}

/// A function's declaration value: its parameters are its parts.
fn function(item: Node, text: &str) -> Option<Decl> {
    let id = item.child(Kind::Ident)?;
    let vis = item
        .child(Kind::Vis)
        .map_or(String::new(), |v| v.text(text).to_string());
    let body = item.child(Kind::Block);
    let end = body.map_or(item.span().end, |b| b.span().start);
    let rest = text[id.span().end as usize..end as usize]
        .trim_end()
        .trim_end_matches(';');
    let mut parts = Vec::new();
    let mut args = Vec::new();
    if let Some(list) = item.child(Kind::Params) {
        for p in list.children().filter(|c| c.kind() == Kind::Param) {
            let name = p.child(Kind::Ident)?.text(text).to_string();
            let written = p
                .children()
                .skip_while(|c| c.kind() != Kind::Colon)
                .find(|c| !c.is_token())?;
            // the mode is the parameter's, and the type is the rest
            let (mode, ty) = match written.kind() {
                Kind::RefType => {
                    let inner = written.children().find(|c| !c.is_token())?;
                    let mode = if written.child(Kind::Mut).is_some() {
                        "&mut"
                    } else {
                        "&"
                    };
                    (mode, inner)
                }
                _ => ("", written),
            };
            args.push(if mode.is_empty() {
                name.clone()
            } else {
                format!("{mode} {name}")
            });
            parts.push(Part {
                name,
                ty: ty.text(text).to_string(),
                ty_span: ty.span(),
                attrs: attrs(p, text),
                parts: Vec::new(),
                mode: mode.into(),
                span: p.span(),
            });
        }
    }
    Some(Decl {
        kind: "Fn".into(),
        name: id.text(text).to_string(),
        parts,
        attrs: attrs(item, text),
        vis,
        span: item.span(),
        generics: generics(item, text),
        sig: Some(Sig {
            rest: rest.to_string(),
            args: args.join(", "),
            body: body.map(|b| b.span()),
        }),
        owner: String::new(),
    })
}

fn field(f: Node, text: &str) -> Option<Part> {
    let ty = f
        .children()
        .skip_while(|c| c.kind() != Kind::Colon)
        .find(|c| !c.is_token())?;
    Some(Part {
        name: f.child(Kind::Ident)?.text(text).to_string(),
        ty: ty.text(text).to_string(),
        ty_span: ty.span(),
        attrs: attrs(f, text),
        parts: Vec::new(),
        mode: String::new(),
        span: f.span(),
    })
}

/// The `#[attr(v)]` values on a node.
pub(crate) fn attrs(n: Node, text: &str) -> Vec<Attr> {
    let mut out = Vec::new();
    for a in n.children().filter(|c| c.kind() == Kind::Attr) {
        let toks: Vec<Node> = a.children().collect();
        let is_attr = toks
            .iter()
            .find(|t| t.kind() == Kind::Ident)
            .is_some_and(|t| t.text(text) == "attr");
        let (Some(open), Some(close)) = (
            toks.iter().position(|t| t.kind() == Kind::LParen),
            toks.iter().rposition(|t| t.kind() == Kind::RParen),
        ) else {
            continue;
        };
        if !is_attr || close <= open + 1 {
            continue;
        }
        let from = toks[open + 1].span().start as usize;
        let to = toks[close - 1].span().end as usize;
        let value = text[from..to].trim().to_string();
        let ty = value
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
            .next()
            .unwrap_or("")
            .to_string();
        out.push(Attr {
            ty,
            value,
            span: a.span(),
        });
    }
    out
}

/// The attributes of an item that name one of `macros`, in the order
/// written: each name and where the attribute is.
pub fn macro_attrs(item: Node, text: &str, macros: &dyn Fn(&str) -> bool) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    for a in item.children().filter(|c| c.kind() == Kind::Attr) {
        let Some(id) = a.children().find(|t| t.kind() == Kind::Ident) else {
            continue;
        };
        let name = id.text(text);
        if macros(name) {
            out.push((name.to_string(), a.span()));
        }
    }
    out
}

/// The entries of an item's `#[derive(..)]` list: each name as written,
/// where it is, and what to blank to remove it (with a comma beside it, or
/// the whole attribute for the last one).
pub fn derive_entries(item: Node, text: &str) -> Vec<(String, Span, Span)> {
    let mut out = Vec::new();
    for b in item.children().filter(|c| c.kind() == Kind::Bounds) {
        let toks: Vec<Node> = b.children().collect();
        if !toks
            .iter()
            .find(|t| t.kind() == Kind::Ident)
            .is_some_and(|t| t.text(text) == "derive")
        {
            continue;
        }
        let entries: Vec<usize> = (0..toks.len())
            .filter(|&i| toks[i].kind() == Kind::Bound)
            .collect();
        for &i in &entries {
            let e = toks[i];
            let remove = if entries.len() == 1 {
                b.span()
            } else if toks.get(i + 1).is_some_and(|t| t.kind() == Kind::Comma) {
                Span::new(e.span().start, toks[i + 1].span().end)
            } else if i > 0 && toks[i - 1].kind() == Kind::Comma {
                Span::new(toks[i - 1].span().start, e.span().end)
            } else {
                e.span()
            };
            out.push((e.text(text).trim().to_string(), e.span(), remove));
        }
    }
    out
}

/// A function of a type's inherent implementation: the type, the name
/// and where it is.
pub type Member = (String, String, Span);

/// The names declarations give, as a collision is judged
/// (`macro.collision`): items by name, and the functions of an inherent
/// implementation by its type and name. A name a use imported a
/// declaration under (`Pꞏd123`) is the declaration's own.
pub fn names_of(text: &str) -> (Vec<(String, Span)>, Vec<Member>) {
    let parsed = proverb_syntax::parse(text);
    let mut items = Vec::new();
    let mut members = Vec::new();
    let own = |t: &str| t.split('\u{A78F}').next().unwrap_or(t).to_string();
    for item in parsed.tree.root().children() {
        if item.kind() == Kind::ImplItem {
            // an implementation of a trait adds no names of its own
            if item.child(Kind::For).is_some() {
                continue;
            }
            let Some(ty) = item.child(Kind::PathType) else {
                continue;
            };
            let ty = own(ty.text(text).split('<').next().unwrap_or("").trim());
            if let Some(list) = item.child(Kind::ItemList) {
                for f in list.children().filter(|c| c.kind() == Kind::FnItem) {
                    if let Some(id) = f.child(Kind::Ident) {
                        members.push((ty.clone(), id.text(text).to_string(), id.span()));
                    }
                }
            }
        } else if let Some(n) = crate::names::item_name(item, text) {
            let at = item.child(Kind::Ident).map_or(item.span(), |i| i.span());
            items.push((own(n), at));
        }
    }
    (items, members)
}
