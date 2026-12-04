//! The `Literal` class (`macro.literal`): the types whose values a use
//! writes as literals and a macro places as literals, read from the
//! package as written, and the values of arguments of those types.

use std::collections::HashMap;

use proverb_syntax::{Kind, Node, Span};

use crate::code::Arg;

/// The integer types, which are members.
const INTS: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];

/// A struct or enum of the package that declares `Literal`.
#[derive(Clone, Debug)]
pub enum Declared {
    /// fields, each name and type as written
    Struct(Vec<(String, String)>),
    /// variants, each name and field types as written
    Enum(Vec<(String, Vec<String>)>),
}

/// The package's `Literal` types, by name, and those that also derive
/// `Default`.
#[derive(Clone, Debug, Default)]
pub struct Literals {
    pub types: HashMap<String, Declared>,
    pub default: std::collections::HashSet<String>,
}

/// Whether an item's `#[derive(..)]` lists `name`.
pub fn derives(item: Node, text: &str, name: &str) -> bool {
    crate::decl::derive_entries(item, text)
        .iter()
        .any(|(n, _, _)| n == name)
}

impl Literals {
    /// The types declared `Literal` in a file.
    pub fn read(&mut self, root: Node, text: &str) {
        for item in root.children() {
            if !derives(item, text, "Literal") {
                continue;
            }
            let Some(name) = item.child(Kind::Ident).map(|i| i.text(text).to_string()) else {
                continue;
            };
            let declared = match item.kind() {
                Kind::StructItem => {
                    let fields = crate::decl::of_item(item, text)
                        .map(|d| d.parts.into_iter().map(|p| (p.name, p.ty)).collect())
                        .unwrap_or_default();
                    Declared::Struct(fields)
                }
                Kind::EnumItem => {
                    let variants = crate::decl::of_item(item, text)
                        .map(|d| {
                            d.parts
                                .into_iter()
                                .map(|v| (v.name, v.parts.into_iter().map(|f| f.ty).collect()))
                                .collect()
                        })
                        .unwrap_or_default();
                    Declared::Enum(variants)
                }
                _ => continue,
            };
            if derives(item, text, "Default") {
                self.default.insert(name.clone());
            }
            self.types.insert(name, declared);
        }
    }

    /// The first part of a type, as written, that is not a member: `None`
    /// when the type is one.
    pub fn not_member(&self, ty: &str) -> Option<String> {
        let ty = ty.trim();
        if ty == "()" || ty == "bool" || ty == "str" || INTS.contains(&ty) {
            return None;
        }
        if let Some(inner) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            return split_top(inner).iter().find_map(|t| self.not_member(t));
        }
        if let Some((head, args)) = generic(ty) {
            if (head == "Option" || head == "ConstArray") && args.len() == 1 {
                return self.not_member(&args[0]);
            }
            return Some(ty.to_string());
        }
        if self.types.contains_key(ty) {
            None
        } else {
            Some(ty.to_string())
        }
    }

    /// The value of a type's `Default`, when it has one this compiler
    /// knows: a derived one, field by field.
    pub fn default_of(&self, ty: &str) -> Option<Arg> {
        let ty = ty.trim();
        if INTS.contains(&ty) {
            return Some(Arg::Int("0".into()));
        }
        match ty {
            "bool" => return Some(Arg::Bool(false)),
            "str" => return Some(Arg::Str(String::new())),
            "()" => return Some(Arg::Unit),
            _ => {}
        }
        if let Some((head, _)) = generic(ty) {
            return match head.as_str() {
                "Option" => Some(Arg::Variant("None".into(), Vec::new())),
                "ConstArray" => Some(Arg::Array(Vec::new())),
                _ => None,
            };
        }
        if !self.default.contains(ty) {
            return None;
        }
        match self.types.get(ty)? {
            Declared::Struct(fields) => {
                let mut out = Vec::new();
                for (n, t) in fields {
                    out.push((n.clone(), self.default_of(t)?));
                }
                Some(Arg::Fields(out))
            }
            Declared::Enum(_) => None,
        }
    }

    /// The value of an argument written as a literal of a type: what is
    /// wrong, and where, if it is not one.
    pub fn value(&self, ty: &str, arg: Node, text: &str) -> Result<Arg, (String, Span)> {
        let ty = ty.trim();
        let wrong = |what: &str| {
            Err((
                format!("expected a literal of type `{ty}`{what}"),
                arg.span(),
            ))
        };
        let toks: Vec<Node> = tokens(arg);
        if INTS.contains(&ty) {
            let (minus, t) = match toks.as_slice() {
                [t] => ("", *t),
                [m, t] if m.kind() == Kind::Minus => ("-", *t),
                _ => return wrong(""),
            };
            if t.kind() != Kind::Int {
                return wrong("");
            }
            return match crate::int_value(&format!("{minus}{}", t.text(text)), ty) {
                Some(n) => Ok(Arg::Int(n)),
                None => wrong(""),
            };
        }
        match ty {
            "bool" => {
                return match toks.as_slice() {
                    [t] if t.kind() == Kind::True => Ok(Arg::Bool(true)),
                    [t] if t.kind() == Kind::False => Ok(Arg::Bool(false)),
                    _ => wrong(""),
                };
            }
            "str" => {
                return match toks.as_slice() {
                    [t] if t.kind() == Kind::Str => Ok(Arg::Str(unquote(t.text(text)).ok_or((
                        "a string this compiler cannot read yet".to_string(),
                        arg.span(),
                    ))?)),
                    _ => wrong(""),
                };
            }
            "()" => return Ok(Arg::Unit),
            _ => {}
        }
        if let Some((head, args)) = generic(ty) {
            match (head.as_str(), args.as_slice(), arg.kind()) {
                ("ConstArray", [elem], Kind::ArrayExpr) => {
                    let mut out = Vec::new();
                    for e in arg.children().filter(|c| !c.is_token()) {
                        out.push(self.value(elem, e, text)?);
                    }
                    return Ok(Arg::Array(out));
                }
                ("Option", [_], Kind::PathExpr) if arg.text(text).trim() == "None" => {
                    return Ok(Arg::Variant("None".into(), Vec::new()));
                }
                ("Option", [inner], Kind::CallExpr) => {
                    let mut parts = arg.children().filter(|c| !c.is_token());
                    let (Some(callee), Some(list)) = (parts.next(), parts.next()) else {
                        return wrong("");
                    };
                    let xs: Vec<Node> = list.children().filter(|c| !c.is_token()).collect();
                    if callee.text(text).trim() != "Some" || xs.len() != 1 {
                        return wrong("");
                    }
                    return Ok(Arg::Variant(
                        "Some".into(),
                        vec![self.value(inner, xs[0], text)?],
                    ));
                }
                _ => return wrong(""),
            }
        }
        match self.types.get(ty) {
            Some(Declared::Struct(fields)) if arg.kind() == Kind::StructExpr => {
                let head = arg
                    .children()
                    .find(|c| !c.is_token())
                    .map(|h| h.text(text).trim().to_string());
                if head.as_deref() != Some(ty) {
                    return wrong("");
                }
                let mut given: HashMap<String, Node> = HashMap::new();
                for init in arg.children().filter(|c| c.kind() == Kind::FieldInit) {
                    let Some(n) = init.child(Kind::Ident) else {
                        return wrong("");
                    };
                    let Some(v) = init.children().filter(|c| !c.is_token()).last() else {
                        return wrong(": a field's value is written");
                    };
                    given.insert(n.text(text).to_string(), v);
                }
                let mut out = Vec::new();
                for (n, t) in fields {
                    let Some(v) = given.remove(n) else {
                        return Err((
                            format!("the field `{n}` of `{ty}` is not given"),
                            arg.span(),
                        ));
                    };
                    out.push((n.clone(), self.value(t, v, text)?));
                }
                if let Some(n) = given.keys().next() {
                    return Err((format!("`{ty}` has no field `{n}`"), arg.span()));
                }
                Ok(Arg::Fields(out))
            }
            Some(Declared::Enum(variants)) => {
                let (path, args): (Node, Vec<Node>) = match arg.kind() {
                    Kind::PathExpr => (arg, Vec::new()),
                    Kind::CallExpr => {
                        let mut parts = arg.children().filter(|c| !c.is_token());
                        let (Some(callee), Some(list)) = (parts.next(), parts.next()) else {
                            return wrong("");
                        };
                        (callee, list.children().filter(|c| !c.is_token()).collect())
                    }
                    _ => return wrong(""),
                };
                let segs: Vec<String> = path
                    .children()
                    .filter(|c| c.kind() == Kind::PathSeg)
                    .map(|s| s.text(text).trim().to_string())
                    .collect();
                let [e, v] = segs.as_slice() else {
                    return wrong("");
                };
                if e != ty {
                    return wrong("");
                }
                let Some((_, fields)) = variants.iter().find(|(n, _)| n == v) else {
                    return Err((format!("`{ty}` has no variant `{v}`"), arg.span()));
                };
                if fields.len() != args.len() {
                    return wrong("");
                }
                let mut out = Vec::new();
                for (t, a) in fields.iter().zip(args) {
                    out.push(self.value(t, a, text)?);
                }
                Ok(Arg::Variant(v.clone(), out))
            }
            _ => wrong(""),
        }
    }
}

/// The text of a string literal without escapes, or `None` with one.
fn unquote(t: &str) -> Option<String> {
    let inner = t.strip_prefix('"')?.strip_suffix('"')?;
    (!inner.contains('\\')).then(|| inner.to_string())
}

fn tokens(n: Node) -> Vec<Node> {
    let mut out = Vec::new();
    crate::def::walk(n, &mut |c: Node| {
        if c.is_token() {
            out.push(c);
        }
    });
    out
}

/// `Head<A, B>` as its head and its arguments, split at the top level.
fn generic(ty: &str) -> Option<(String, Vec<String>)> {
    let open = ty.find('<')?;
    let inner = ty[open + 1..].strip_suffix('>')?;
    Some((ty[..open].trim().to_string(), split_top(inner)))
}

/// A list split at its top-level commas.
fn split_top(t: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in t.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut cur).trim().to_string());
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}
