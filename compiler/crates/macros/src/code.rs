//! Macros whose body is ordinary code (`macro.fn.code`).
//!
//! Their code is checked and run as ordinary Proverb. Expansion builds the
//! *code package*: the package as written, less every item that uses a
//! macro or is one (the items that are ready), in which each macro with
//! ordinary code is a plain function. A template in its body is a call of a
//! function of the code package's `macros` declarations, `ꞏt<n>(id, ..)`,
//! with the values of its splices as arguments; `Var::new("x")` is
//! `ꞏvar(id)`. The declarations of `macros` are plain structs holding a
//! handle, so the code package needs nothing of the language that ordinary
//! code does not. A [`Runner`] checks the code package and evaluates a
//! macro's function for a use; the evaluator's host gives each template
//! call a [`Code`] value. What a use gets is then a template of its own,
//! read and expanded as the template of a macro written as one.

use crate::def::{self, Category, CodeMacro, Def};
use crate::{FileIn, is_macros_import};
use proverb_syntax::shown::GENERATED;
use proverb_syntax::{Diagnostic, Kind, Node, Span};
use std::collections::{BTreeMap, HashMap};

/// A value of code that evaluation made.
#[derive(Clone, Debug, PartialEq)]
pub enum Code {
    /// the use's argument for the parameter of this index
    Arg(usize),
    /// a variable `Var::new` made, by the index of its call
    Var(usize),
    /// a template, by its index, of a category, with a value for each splice
    Template {
        id: usize,
        category: Category,
        holes: Vec<Hole>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Hole {
    Code(Code),
    /// a constant, as the literal that builds it
    Lit(String),
}

/// An argument of a use, as the macro's function receives it.
#[derive(Clone, Debug)]
pub enum Arg {
    /// code: the parameter's index
    Code(usize),
    /// an integer of the parameter's type, in decimal
    Int(String),
    Bool(bool),
}

/// Why evaluating a use gave no code.
#[derive(Clone, Debug)]
pub struct Failure {
    pub message: String,
    pub label: String,
    pub notes: Vec<String>,
}

/// What checks the code package and runs macros' functions in it.
pub trait Runner {
    /// Whether this runner runs ordinary code at all.
    fn runs(&self) -> bool;
    /// Check the code package. Its diagnostics, each with the index of the
    /// package file it is in; empty when every stage accepts it.
    fn prepare(&mut self, package: &str, files: &[(String, String)]) -> Vec<(usize, Diagnostic)>;
    /// Run a macro's function with the arguments of a use.
    fn call(&mut self, function: &str, args: &[Arg]) -> Result<Code, Failure>;
}

/// The runner of a front end that does not run ordinary code: a macro
/// with ordinary code is reported where it is declared.
pub struct NoRunner;

impl Runner for NoRunner {
    fn runs(&self) -> bool {
        false
    }
    fn prepare(&mut self, _: &str, _: &[(String, String)]) -> Vec<(usize, Diagnostic)> {
        Vec::new()
    }
    fn call(&mut self, _: &str, _: &[Arg]) -> Result<Code, Failure> {
        Err(Failure {
            message: "ordinary code does not run here".into(),
            label: String::new(),
            notes: Vec::new(),
        })
    }
}

/// The name of the `macros` declarations' file in the code package.
pub const PRELUDE: &str = "\u{A78F}macros.prvb";

/// A template of a macro with ordinary code.
#[derive(Clone, Debug)]
pub struct CodeTemplate {
    /// the text between its splices; one more piece than splices
    pub pieces: Vec<String>,
    /// the template, in its file
    pub span: Span,
}

/// The code package, and how to read what is said about it.
pub struct CodePackage {
    /// for each file of the package, its text in the code package, then the
    /// files of `macros` declarations
    pub files: Vec<(String, String)>,
    /// for each file of the package, the edits that made its text: (start
    /// and end in the code text, start and end in the written text)
    edits: Vec<Vec<(u32, u32, u32, u32)>>,
    pub templates: Vec<CodeTemplate>,
    /// the name each `Var::new` gives
    pub vars: Vec<String>,
}

impl CodePackage {
    /// Where a span of a file of the code package is in the file as
    /// written; `None` for a file of `macros` declarations.
    pub fn written(&self, file: usize, span: Span) -> Option<Span> {
        let edits = self.edits.get(file)?;
        let map = |at: u32, end: bool| -> u32 {
            let mut delta: i64 = 0;
            for &(cs, ce, ws, we) in edits {
                if at < cs || (end && at == cs) {
                    break;
                }
                if at < ce || (!end && at == ce && ce == cs) {
                    return if end { we } else { ws };
                }
                delta = i64::from(we) - i64::from(ce);
            }
            (i64::from(at) + delta) as u32
        };
        Some(Span::new(map(span.start, false), map(span.end, true)))
    }
}

fn is_use(n: Node) -> bool {
    matches!(
        n.kind(),
        Kind::MacroCall | Kind::MacroType | Kind::MacroPat | Kind::MacroItem | Kind::TemplateExpr
    )
}

/// The code package of a package whose macros are `macros`.
pub fn package(
    package: &str,
    files: &[FileIn],
    macros: &HashMap<String, (Def, usize, Span)>,
) -> CodePackage {
    let mut out = CodePackage {
        files: Vec::new(),
        edits: Vec::new(),
        templates: Vec::new(),
        vars: Vec::new(),
    };
    let mut most = 0usize;
    // the directories, as modules, that need the `macros` declarations
    let mut dirs: BTreeMap<String, ()> = BTreeMap::new();
    // The items that are not ready: those that use a macro or are one, and
    // then, to a fixed point, those that name an item that is not ready.
    // Names are compared as written, so a local of the same name keeps an
    // item out too; that only leaves less for macros' code to call.
    let mut out_items: Vec<Vec<bool>> = Vec::new();
    let mut dropped: std::collections::HashSet<String> = Default::default();
    fn idents<'t>(item: Node<'t>, text: &'t str) -> Vec<&'t str> {
        let mut v = Vec::new();
        def::walk(item, &mut |n: Node<'t>| {
            if n.kind() == Kind::Ident {
                v.push(n.text(text));
            }
        });
        v.sort_unstable();
        v.dedup();
        v
    }
    // the identifiers of each item, for the fixed point
    let mut item_idents: Vec<Vec<Vec<&str>>> = Vec::new();
    for (i, f) in files.iter().enumerate() {
        let mut flags = Vec::new();
        let mut idents_here = Vec::new();
        // where the uses of macros start, in order
        let uses: Vec<u32> = f
            .parsed
            .tree
            .all()
            .filter(|n| is_use(*n))
            .map(|n| n.span().start)
            .collect();
        for item in f.parsed.tree.root().children() {
            let span = item.span();
            let is_code = item.kind() == Kind::MacroFnItem
                && macros
                    .values()
                    .any(|(d, file, _)| matches!(d, Def::Code(m) if *file == i && m.span == span));
            let out = !is_code
                && (item.kind() == Kind::MacroFnItem
                    || is_macros_import(item, f.text)
                    || item.has_error()
                    || {
                        let k = uses.partition_point(|&u| u < span.start);
                        uses.get(k).is_some_and(|&u| u < span.end)
                    });
            if out && let Some(n) = crate::names::item_name(item, f.text) {
                dropped.insert(n.to_string());
            }
            // only an item still in can be taken out by what it names
            idents_here.push(if out || is_code {
                Vec::new()
            } else {
                idents(item, f.text)
            });
            flags.push(out);
        }
        out_items.push(flags);
        item_idents.push(idents_here);
    }
    loop {
        let mut more = false;
        for (i, f) in files.iter().enumerate() {
            for (k, item) in f.parsed.tree.root().children().enumerate() {
                if out_items[i][k] || item.kind() == Kind::MacroFnItem {
                    continue;
                }
                let own = crate::names::item_name(item, f.text);
                if item_idents[i][k]
                    .iter()
                    .any(|x| dropped.contains(*x) && Some(*x) != own)
                {
                    out_items[i][k] = true;
                    if let Some(n) = own {
                        dropped.insert(n.to_string());
                    }
                    more = true;
                }
            }
        }
        if !more {
            break;
        }
    }
    for (i, f) in files.iter().enumerate() {
        let mut edits: Vec<(u32, u32, String)> = Vec::new();
        for (k, item) in f.parsed.tree.root().children().enumerate() {
            let span = item.span();
            let code = match item.kind() {
                Kind::MacroFnItem => macros.values().find_map(|(d, file, _)| match d {
                    Def::Code(m) if *file == i && m.span == span => Some(m),
                    _ => None,
                }),
                _ => None,
            };
            if let Some(m) = code {
                let dir = match f.path.rfind('/') {
                    Some(k) => f.path[..=k].to_string(),
                    None => String::new(),
                };
                dirs.insert(dir, ());
                rewrite(item, f.text, m, &mut out, &mut edits, &mut most);
            } else if out_items[i][k] {
                edits.push((span.start, span.end, crate::blank(item.text(f.text))));
            }
        }
        edits.sort_by_key(|e| e.0);
        let mut text = String::new();
        let mut map = Vec::new();
        let mut at = 0usize;
        for (s, e, t) in edits {
            text.push_str(&f.text[at..s as usize]);
            let cs = text.len() as u32;
            text.push_str(&t);
            map.push((cs, text.len() as u32, s, e));
            at = e as usize;
        }
        text.push_str(&f.text[at..]);
        out.files.push((f.path.to_string(), text));
        out.edits.push(map);
    }
    let prelude = prelude(most);
    for dir in dirs.keys() {
        out.files.push((format!("{dir}{PRELUDE}"), prelude.clone()));
    }
    let _ = package;
    out
}

/// A macro with ordinary code as a plain function of the code package.
fn rewrite(
    item: Node,
    text: &str,
    _m: &CodeMacro,
    out: &mut CodePackage,
    edits: &mut Vec<(u32, u32, String)>,
    most: &mut usize,
) {
    // `macro fn` is `fn`; the name stays
    if let Some(kw) = item.children().find(|c| c.kind() == Kind::Ident) {
        edits.push((
            kw.span().start,
            kw.span().end,
            " ".repeat((kw.span().end - kw.span().start) as usize),
        ));
    }
    let mut all = Vec::new();
    def::walk(item, &mut |n: Node| all.push(n));
    let mut skip_until = 0u32;
    for n in all {
        if n.index() < skip_until {
            continue;
        }
        if n.kind() == Kind::Template {
            skip_until = n.end_index();
            let all = n.text(text);
            let content = &all[1..all.len().saturating_sub(1)];
            let mut pieces = Vec::new();
            let mut args = Vec::new();
            let mut at = 0;
            for (s, e, inner) in def::splices(content) {
                pieces.push(content[at..s].to_string());
                args.push(inner);
                at = e;
            }
            pieces.push(content[at..].to_string());
            let id = out.templates.len();
            out.templates.push(CodeTemplate {
                pieces,
                span: n.span(),
            });
            *most = (*most).max(args.len());
            let mut call = format!("{GENERATED}t{}({id}u32", args.len());
            for a in &args {
                call.push_str(&format!(", ({a})"));
            }
            call.push(')');
            edits.push((n.span().start, n.span().end, call));
        } else if n.kind() == Kind::CallExpr
            && let Some(callee) = n.child(Kind::PathExpr)
        {
            let path: String = callee
                .text(text)
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            let args: Vec<Node> = n
                .child(Kind::Args)
                .map(|a| a.children().filter(|c| !c.is_token()).collect())
                .unwrap_or_default();
            if path == "Var::new"
                && let [a] = args.as_slice()
                && a.kind() == Kind::Lit
                && a.child(Kind::Str).is_some()
            {
                let t = a.text(text);
                let id = out.vars.len();
                out.vars.push(t[1..t.len() - 1].to_string());
                skip_until = n.end_index();
                edits.push((
                    n.span().start,
                    n.span().end,
                    format!("{GENERATED}var({id}u32)"),
                ));
            }
        }
    }
}

/// The `macros` declarations of the code package: each value a handle,
/// and a function for each number of splices up to `most`.
fn prelude(most: usize) -> String {
    let mut s = String::new();
    for t in ["Expr", "Pat", "Var"] {
        s.push_str(&format!(
            "#[derive(Copy)]\npub(mod) struct {t}<T> {{ {GENERATED}h: u64 }}\n"
        ));
    }
    for t in [
        "Type", "Prop", "Stmts", "Items", "Fields", "Inits", "Variants", "Arms", "Elems", "Params",
        "Args",
    ] {
        s.push_str(&format!(
            "#[derive(Copy)]\npub(mod) struct {t} {{ {GENERATED}h: u64 }}\n"
        ));
    }
    s.push_str(&format!(
        "pub(mod) fn {GENERATED}var<T>(id: u32) -> Var<T> {{ loop {{}} }}\n"
    ));
    for n in 0..=most {
        let generics: Vec<String> = (0..n).map(|k| format!(", A{k}")).collect();
        let params: Vec<String> = (0..n).map(|k| format!(", a{k}: A{k}")).collect();
        s.push_str(&format!(
            "pub(mod) fn {GENERATED}t{n}<C{}>(id: u32{}) -> C {{ loop {{}} }}\n",
            generics.concat(),
            params.concat()
        ));
    }
    s
}

/// A use's template from the code its evaluation gave: the text, with `$p`
/// for the use's argument of parameter `p` and `$ꞏv<k>` for a variable,
/// and the variables, each with the name it was made with.
pub fn flatten(
    code: &Code,
    m: &CodeMacro,
    package: &CodePackage,
) -> Result<(String, Vec<(String, String)>), String> {
    let mut text = String::new();
    let mut vars: Vec<(String, String)> = Vec::new();
    write(code, m, package, &mut text, &mut vars, true)?;
    Ok((text, vars))
}

fn write(
    code: &Code,
    m: &CodeMacro,
    package: &CodePackage,
    text: &mut String,
    vars: &mut Vec<(String, String)>,
    outer: bool,
) -> Result<(), String> {
    match code {
        Code::Arg(i) => {
            let p = m.params.get(*i).ok_or("an argument out of range")?;
            text.push('$');
            text.push_str(&p.name);
        }
        Code::Var(k) => {
            let v = format!("{GENERATED}v{k}");
            if !vars.iter().any(|(x, _)| *x == v) {
                let name = package.vars.get(*k).ok_or("a variable out of range")?;
                vars.push((v.clone(), name.clone()));
            }
            text.push('$');
            text.push_str(&v);
        }
        Code::Template {
            id,
            category,
            holes,
        } => {
            let t = package
                .templates
                .get(*id)
                .ok_or("a template out of range")?;
            if holes.len() + 1 != t.pieces.len() {
                return Err("a template with the wrong number of splices".into());
            }
            let wrap = !outer && *category == Category::Expr;
            if wrap {
                text.push('(');
            }
            for (k, piece) in t.pieces.iter().enumerate() {
                text.push_str(piece);
                match holes.get(k) {
                    Some(Hole::Code(c)) => write(c, m, package, text, vars, false)?,
                    Some(Hole::Lit(l)) => text.push_str(l),
                    None => {}
                }
            }
            if wrap {
                text.push(')');
            }
        }
    }
    Ok(())
}
