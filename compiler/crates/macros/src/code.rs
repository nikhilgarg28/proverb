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
    /// a variable placed by the name it is written with: the receiver
    /// (`self`), or one argument code may name (`Var::exposed`)
    Named(String),
    /// pieces of a fragment, one after another
    Seq(Vec<Code>),
    /// the body of the function a macro is used on (`macro.value.sig`)
    Body,
    /// the type of the use's argument of this index (`ꞏtypeof(a)`)
    TypeOf(usize),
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
    /// a name: an identifier where a name is expected, and a string
    /// literal where an expression is (`macro.template.splice`)
    Name(String),
    /// a field placed as a member, `e.$f`: that field of its own struct,
    /// named by its package, file and name (`macro.value.identity`)
    Member(String, String),
}

/// An argument of a use, as the macro's function receives it.
#[derive(Clone, Debug)]
pub enum Arg {
    /// code: the parameter's index
    Code(usize),
    /// an expression, which also gives its type and its source: the
    /// parameter's index, and the expression as written
    Expr(usize, String),
    /// an integer of the parameter's type, in decimal
    Int(String),
    Bool(bool),
    /// a string, its text
    Str(String),
    Unit,
    /// a value of a `Literal` struct: each field's
    Fields(Vec<(String, Arg)>),
    /// a value of a `Literal` enum: the variant and its fields
    Variant(String, Vec<Arg>),
    /// the arguments of a variadic parameter
    Array(Vec<Arg>),
    /// the item a macro is used on
    Decl(crate::decl::Decl),
}

/// What a use's evaluation stated must hold where the code it gave is
/// placed (`macro.require`): a type, as written, implements a trait.
#[derive(Clone, Debug, PartialEq)]
pub struct Requirement {
    /// the type as written, and where, when it is a part of the item
    pub ty: String,
    pub at: Option<Span>,
    /// the trait, as written in the macro
    pub tr: String,
    pub message: Option<String>,
    /// the use's argument whose type it is (`a.ty` of an `Expr` argument),
    /// checked where the use is, as `ꞏtypeof(a)`
    pub of_arg: Option<usize>,
}

/// What evaluating a use gave.
#[derive(Clone, Debug)]
pub struct Ran {
    pub code: Code,
    pub requires: Vec<Requirement>,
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
    fn prepare(&mut self, package: &str, code: &CodePackage) -> Vec<(usize, Diagnostic)>;
    /// Whether a macro's function may run at all: what it calls, however
    /// deep, is not `trusted` or foreign, takes or gives no permission and
    /// reads no mutable static (`macro.fn.code`).
    fn eligible(&mut self, function: &str) -> Result<(), Failure>;
    /// Run a macro's function with the arguments of a use. A macro with
    /// `generics` type parameters runs at types that are none of the
    /// program's: no type decides what a macro generates.
    fn call(&mut self, function: &str, generics: usize, args: &[Arg]) -> Result<Ran, Failure>;
}

/// The runner of a front end that does not run ordinary code: a macro
/// with ordinary code is reported where it is declared.
pub struct NoRunner;

impl Runner for NoRunner {
    fn runs(&self) -> bool {
        false
    }
    fn prepare(&mut self, _: &str, _: &CodePackage) -> Vec<(usize, Diagnostic)> {
        Vec::new()
    }
    fn eligible(&mut self, _: &str) -> Result<(), Failure> {
        Ok(())
    }
    fn call(&mut self, _: &str, _: usize, _: &[Arg]) -> Result<Ran, Failure> {
        Err(Failure {
            message: "ordinary code does not run here".into(),
            label: String::new(),
            notes: Vec::new(),
        })
    }
}

/// The name of the `macros` declarations' file in the code package.
pub const PRELUDE: &str = "\u{A78F}macros.prvb";

/// The parameter of a use's template that is the body of the function the
/// macro is used on.
pub const BODY: &str = "\u{A78F}body";

/// The function of the code package that runs a macro taking its function
/// by `&mut` on a copy, and gives the copy back.
pub fn mut_entry(name: &str) -> String {
    format!("{GENERATED}mut{name}")
}

/// A template of a macro with ordinary code.
#[derive(Clone, Debug)]
pub struct CodeTemplate {
    /// the text between its splices; one more piece than splices
    pub pieces: Vec<String>,
    /// the template, in its file
    pub span: Span,
}

/// The code package, and how to read what is said about it.
#[derive(Clone)]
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
    /// how many `for` loops were rewritten, for their names
    loops: usize,
    /// the trait each `require` names, as written
    pub traits: Vec<String>,
    /// what is wrong in the templates of macros with ordinary code that can
    /// be seen where they are written: (file, error)
    pub diags: Vec<(usize, Diagnostic)>,
    found: Vec<Diagnostic>,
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
    waiting: &std::collections::HashSet<String>,
) -> CodePackage {
    let mut out = CodePackage {
        files: Vec::new(),
        edits: Vec::new(),
        templates: Vec::new(),
        vars: Vec::new(),
        loops: 0,
        traits: Vec::new(),
        diags: Vec::new(),
        found: Vec::new(),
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
    /// The names an item refers to: the first segment of each path, less
    /// what the item binds itself (parameters, locals, type parameters).
    fn idents<'t>(item: Node<'t>, text: &'t str) -> Vec<&'t str> {
        let mut used = Vec::new();
        let mut bound = Vec::new();
        def::walk(item, &mut |n: Node<'t>| match n.kind() {
            Kind::PathExpr | Kind::PathType => {
                if let Some(id) = n.child(Kind::PathSeg).and_then(|s| s.child(Kind::Ident)) {
                    used.push(id.text(text));
                }
            }
            Kind::IdentPat | Kind::Param | Kind::GenericParam => {
                if let Some(id) = n.child(Kind::Ident) {
                    bound.push(id.text(text));
                }
            }
            _ => {}
        });
        used.retain(|u| !bound.contains(u));
        used.sort_unstable();
        used.dedup();
        used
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
                    || item.kind() == Kind::DeriveItem
                    || is_macros_import(item, f.text)
                    || item.has_error()
                    || crate::names::item_name(item, f.text).is_some_and(|n| waiting.contains(n))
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
    // Of the ready items, the code package keeps those macros' code
    // reaches: the items it names, and the items those name, to a fixed
    // point; an implementation is kept when it names a kept item. An error
    // in an item no macro needs then stops no macro.
    let mut reach: std::collections::HashSet<&str> = Default::default();
    let mut spliced: Vec<String> = Vec::new();
    let mut spliced_bound: Vec<String> = Vec::new();
    for (i, f) in files.iter().enumerate() {
        for item in f.parsed.tree.root().children() {
            let span = item.span();
            let is_code = item.kind() == Kind::MacroFnItem
                && macros
                    .values()
                    .any(|(d, file, _)| matches!(d, Def::Code(m) if *file == i && m.span == span));
            if is_code {
                reach.extend(idents(item, f.text));
                // and what the splices of its templates name, less what the
                // macro binds
                let mut bound = Vec::new();
                def::walk(item, &mut |n: Node| match n.kind() {
                    Kind::Template => {
                        let t = n.text(f.text);
                        for (_, _, inner) in def::splices(&t[1..t.len().saturating_sub(1)]) {
                            spliced.push(inner);
                        }
                    }
                    Kind::IdentPat | Kind::Param | Kind::GenericParam => {
                        if let Some(id) = n.child(Kind::Ident) {
                            bound.push(id.text(f.text).to_string());
                        }
                    }
                    _ => {}
                });
                spliced_bound.extend(bound);
            }
        }
    }
    let spliced_words: Vec<String> = spliced
        .iter()
        .flat_map(|inner| {
            let text = format!("fn {GENERATED}() {{ {inner} }}");
            let parsed = proverb_syntax::parse(&text);
            idents(parsed.tree.root(), &text)
                .into_iter()
                .map(str::to_string)
                .collect::<Vec<_>>()
        })
        .filter(|w| !spliced_bound.contains(w))
        .collect();
    reach.extend(spliced_words.iter().map(String::as_str));
    let mut keep: Vec<Vec<bool>> = out_items.iter().map(|v| vec![false; v.len()]).collect();
    loop {
        let mut more = false;
        for (i, f) in files.iter().enumerate() {
            for (k, item) in f.parsed.tree.root().children().enumerate() {
                if out_items[i][k] || keep[i][k] || item.kind() == Kind::MacroFnItem {
                    continue;
                }
                let hit = match crate::names::item_name(item, f.text) {
                    Some(n) => reach.contains(n),
                    // an implementation is kept for a type that is
                    None if item.kind() == Kind::ImplItem => {
                        let tys: Vec<Node> = item
                            .children()
                            .filter(|c| c.kind() == Kind::PathType)
                            .collect();
                        let self_ty = if item.child(Kind::For).is_some() {
                            tys.get(1)
                        } else {
                            tys.first()
                        };
                        // macro code holds no value of a primitive type
                        // that it calls a trait's method on
                        const PRIMITIVE: &[&str] = &[
                            "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
                            "i128", "isize", "bool", "char", "str", "f32", "f64",
                        ];
                        self_ty.is_some_and(|t| {
                            let name = t.text(f.text).split('<').next().unwrap_or("").trim();
                            reach.contains(name) && !PRIMITIVE.contains(&name)
                        })
                    }
                    None => item_idents[i][k].iter().any(|x| reach.contains(x)),
                };
                if hit {
                    keep[i][k] = true;
                    reach.extend(item_idents[i][k].iter().copied());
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
        let mut extra = String::new();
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
                // a macro that takes its function by `&mut` runs on a copy
                if m.subject.as_ref().is_some_and(|s| s.mutable) {
                    extra.push_str(&format!(
                        "\nfn {}(f: Fn) -> Fn {{ let mut g: Fn = f; {}(&mut g); g }}\n",
                        mut_entry(&m.name),
                        m.name
                    ));
                }
                for d in std::mem::take(&mut out.found) {
                    out.diags.push((i, d));
                }
            } else if out_items[i][k] || !keep[i][k] {
                edits.push((span.start, span.end, crate::blank(item.text(f.text))));
            } else {
                // attributes are what macros read, and mean nothing to the
                // code that runs them
                let mut attrs: Vec<(u32, u32)> = Vec::new();
                def::walk(item, &mut |n: Node| {
                    if n.kind() == Kind::Attr {
                        edits.push((n.span().start, n.span().end, crate::blank(n.text(f.text))));
                        attrs.push((n.span().start, n.span().end));
                    }
                });
                // nor do the classes a macro value's type derives that the
                // compiler derives (`Literal`), or whose derivation the
                // language does not build yet (`Default`)
                let mut gone: Vec<(u32, u32)> = Vec::new();
                for (n, _, remove) in crate::decl::derive_entries(item, f.text) {
                    let blanked = attrs
                        .iter()
                        .any(|&(a, z)| a <= remove.start && remove.end <= z);
                    if (n == "Literal" || n == "Default") && !blanked {
                        gone.push((remove.start, remove.end));
                    }
                }
                // two entries removed side by side share the comma between
                gone.sort();
                let mut merged: Vec<(u32, u32)> = Vec::new();
                for (a, z) in gone {
                    match merged.last_mut() {
                        Some(last) if a <= last.1 => last.1 = last.1.max(z),
                        _ => merged.push((a, z)),
                    }
                }
                for (a, z) in merged {
                    edits.push((a, z, crate::blank(&f.text[a as usize..z as usize])));
                }
            }
        }
        if !extra.is_empty() {
            let end = f.text.len() as u32;
            edits.push((end, end, std::mem::take(&mut extra)));
        }
        edits.sort_by_key(|e| (e.0, e.1));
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
    m: &CodeMacro,
    out: &mut CodePackage,
    edits: &mut Vec<(u32, u32, String)>,
    most: &mut usize,
) {
    // `macro fn` is `fn`; the name stays; a variadic parameter is a
    // `ConstArray`
    let space = |n: Node| " ".repeat((n.span().end - n.span().start) as usize);
    if let Some(kw) = item.children().find(|c| c.kind() == Kind::Ident) {
        edits.push((kw.span().start, kw.span().end, space(kw)));
    }
    if let Some(ps) = item.child(Kind::Params) {
        for p in ps.children() {
            if let Some(dots) = p.child(Kind::DotDot) {
                edits.push((dots.span().start, dots.span().end, space(dots)));
            }
        }
    }
    let mut all = Vec::new();
    def::walk(item, &mut |n: Node| all.push(n));
    // the locals declared as fragments, which `+=` appends to
    let fragment_types: Vec<(&str, &str)> = all
        .iter()
        .filter(|n| n.kind() == Kind::LetStmt)
        .filter_map(|l| {
            let ty = l
                .children()
                .skip_while(|c| c.kind() != Kind::Colon)
                .nth(1)?;
            let head = ty.text(text).split('<').next()?.trim();
            FRAGMENTS.contains(&head).then_some(())?;
            Some((
                l.child(Kind::IdentPat)?.child(Kind::Ident)?.text(text),
                head,
            ))
        })
        .collect();
    let fragments: Vec<&str> = fragment_types.iter().map(|(n, _)| *n).collect();
    // the fragment each template is, where what is written says so: the
    // type of the `let` it starts, or of the fragment `+=` appends it to
    let mut known: Vec<(u32, &str)> = Vec::new();
    for n in &all {
        if n.kind() == Kind::LetStmt
            && let Some(ty) = n.children().skip_while(|c| c.kind() != Kind::Colon).nth(1)
            && let Some(t) = n.children().find(|c| c.kind() == Kind::TemplateExpr)
        {
            let head = ty.text(text).split('<').next().unwrap_or("").trim();
            if let Some(h) = FRAGMENTS.iter().find(|f| **f == head) {
                known.push((t.span().start, h));
            }
        } else if n.kind() == Kind::AssignExpr
            && n.child(Kind::PlusEq).is_some()
            && let [lhs, rhs] = exprs(*n).as_slice()
            && rhs.kind() == Kind::TemplateExpr
            && let Some((_, h)) = fragment_types.iter().find(|(x, _)| *x == lhs.text(text))
        {
            known.push((rhs.span().start, h));
        }
    }
    fn exprs(n: Node) -> Vec<Node> {
        n.children()
            .filter(|c| !c.is_token() && !is_pattern(c.kind()) && c.kind() != Kind::Block)
            .collect()
    }
    // a declaration value is read, not written: a function taken by
    // `&mut` may have its body assigned and nothing else
    // (`macro.value.decl`, `macro.use.subject-mut`)
    if let Some(s) = &m.subject {
        for n in &all {
            if n.kind() != Kind::AssignExpr {
                continue;
            }
            let Some(lhs) = n.children().find(|c| !c.is_token()) else {
                continue;
            };
            if lhs.kind() != Kind::FieldExpr {
                continue;
            }
            let root = lhs.text(text).split('.').next().unwrap_or("").trim();
            let field = lhs.text(text).rsplit('.').next().unwrap_or("").trim();
            if root != s.name || (s.mutable && s.kind == "Fn" && field == "body") {
                continue;
            }
            out.found.push(
                Diagnostic::new(
                    crate::codes::MACRO_CODE,
                    format!("the {field} of a declaration cannot be assigned"),
                    lhs.span(),
                    "assigned here",
                )
                .note("a macro reads the declaration it is used on; it adds to it with `add_impl`, and a macro that takes a function by `&mut` may assign its body"),
            );
        }
    }
    // what is generated does not depend on a function's body
    // (`macro.stage`): its source and type are not read
    if let Some(s) = m.subject.as_ref().filter(|s| s.kind == "Fn") {
        for n in &all {
            if n.kind() != Kind::FieldExpr {
                continue;
            }
            let t: String = n
                .text(text)
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            if t == format!("{}.body.source", s.name) || t == format!("{}.body.ty", s.name) {
                out.found.push(
                    Diagnostic::new(
                        crate::codes::MACRO_CODE,
                        "a function's body cannot be read when deciding what is generated",
                        n.span(),
                        "read here",
                    )
                    .note("what a macro generates depends on the item as written apart from its body, and on the arguments of the use; the body is placed, not read"),
                );
            }
        }
    }
    let mut skip_until = 0u32;
    for n in all {
        if n.index() < skip_until {
            continue;
        }
        // `Any`, written, is the index the code package declares
        if n.kind() == Kind::PathType
            && n.text(text).trim() == "Any"
            && let Some(id) = n.child(Kind::PathSeg).and_then(|g| g.child(Kind::Ident))
        {
            edits.push((id.span().start, id.span().end, format!("{GENERATED}Any")));
            continue;
        }
        // `Expr` is `Expr<Any>`, and so for the other indexed values of
        // `macros` (`macro.value.any`): the parameter has no default in
        // the language yet, so the code package writes it
        if n.kind() == Kind::PathType
            && let [seg] = n
                .children()
                .filter(|c| c.kind() == Kind::PathSeg)
                .collect::<Vec<_>>()
                .as_slice()
            && seg.child(Kind::GenericArgs).is_none()
            && let Some(id) = seg.child(Kind::Ident)
            && INDEXED.contains(&id.text(text))
        {
            edits.push((id.span().end, id.span().end, format!("<{GENERATED}Any>")));
            continue;
        }
        // `TraitImpl<S, X>`: a trait is no type argument in the language,
        // so the code package keeps the subject's alone; and to macro code
        // it is an implementation like any other, `Impl<S>`, which
        // `add_impl` takes
        if n.kind() == Kind::PathSeg
            && let Some(id) = n.child(Kind::Ident)
            && id.text(text) == "TraitImpl"
            && let Some(args) = n.child(Kind::GenericArgs)
        {
            let parts: Vec<Node> = args.children().filter(|c| !c.is_token()).collect();
            if let [first, _, ..] = parts.as_slice() {
                edits.push((id.span().start, id.span().end, "Impl".into()));
                edits.push((first.span().end, args.span().end - 1, String::new()));
                skip_until = n.end_index();
                continue;
            }
        }
        if n.kind() == Kind::Template {
            skip_until = n.end_index();
            let all = n.text(text);
            let content = &all[1..all.len().saturating_sub(1)];
            // the subject's type parameter is the type of the subject value
            // the macro was given, which need not be the item of the use
            let subject_ty = m.subject.as_ref().and_then(|s| {
                let p = s.ty_param.as_ref()?;
                Some(crate::replace_word(
                    content,
                    p,
                    &format!("$({}.ty)", s.name),
                ))
            });
            let content = subject_ty.as_deref().unwrap_or(content);
            let mut pieces = Vec::new();
            let mut args = Vec::new();
            let mut at = 0;
            for (s, e, inner) in def::splices(content) {
                pieces.push(content[at..s].to_string());
                args.push(inner);
                at = e;
            }
            pieces.push(content[at..].to_string());
            if let Some((_, fragment)) = known.iter().find(|(at, _)| *at == n.span().start)
                && let Some(d) = check_fragment(fragment, &pieces, n.span())
            {
                out.found.push(d);
            }
            if let Some(name) = unshared(&pieces, &m.names) {
                out.found.push(
                    Diagnostic::new(
                        crate::codes::MACRO_CODE,
                        format!("`{name}` is not in scope in this template"),
                        n.span(),
                        format!("`{name}` used here"),
                    )
                    .note("a name a template declares is its own: another template does not see it, even where it is placed; a variable two templates share is a `Var`"),
                );
            }
            let id = out.templates.len();
            out.templates.push(CodeTemplate {
                pieces,
                span: n.span(),
            });
            *most = (*most).max(args.len());
            // each splice's value by `&`, so that a value placed twice is
            // not moved twice: a place as it is, anything else held first
            let mut lets = String::new();
            let mut call = format!("{GENERATED}t{}({id}u32", args.len());
            // a part of a function taken by `&mut` is read first: the core
            // has no `&` of a place through the `&mut` beside its assignment
            let through_mut = |a: &str| {
                m.subject.as_ref().is_some_and(|s| {
                    s.mutable && a.trim().split('.').next().map(str::trim) == Some(s.name.as_str())
                })
            };
            for (k, a) in args.iter().enumerate() {
                if is_place(a) && !through_mut(a) {
                    call.push_str(&format!(", &{a}"));
                } else {
                    let v = format!("{GENERATED}s{id}x{k}");
                    lets.push_str(&format!("let {v} = ({a}); "));
                    call.push_str(&format!(", &{v}"));
                }
            }
            call.push(')');
            let call = if lets.is_empty() {
                call
            } else {
                format!("{{ {lets}{call} }}")
            };
            edits.push((n.span().start, n.span().end, call));
        } else if n.kind() == Kind::ForExpr
            && let (Some(kw), Some(pat), Some(block)) = (
                n.child(Kind::For),
                n.children().find(|c| is_pattern(c.kind())),
                n.child(Kind::Block),
            )
            && let [over] = exprs(n).as_slice()
        {
            // `for p in xs { .. }` as a loop over indices of the array, and
            // `for i in a..b { .. }` as a loop over the integers
            let k = out.loops;
            out.loops += 1;
            let p = pat.text(text);
            let open = block.span().start + 1;
            let i = format!("{GENERATED}i{k}");
            let range = (over.kind() == Kind::RangeExpr)
                .then(|| exprs(*over))
                .filter(|ends| ends.len() == 2 && over.child(Kind::DotDot).is_some());
            if let Some(ends) = range {
                let e = format!("{GENERATED}e{k}");
                edits.push((
                    kw.span().start,
                    ends[0].span().start,
                    format!("{{ let mut {i} = ("),
                ));
                edits.push((
                    ends[0].span().end,
                    ends[1].span().start,
                    format!("); let {e} = ("),
                ));
                edits.push((
                    ends[1].span().end,
                    open,
                    format!("); while {i} < {e} {{ let {p} = {i}; {i} = {i} + 1; "),
                ));
            } else {
                // a place is read where it is, so that it can be looped over
                // again; anything else is held first
                let place = is_place(over.text(text));
                let a = if place {
                    over.text(text).to_string()
                } else {
                    format!("{GENERATED}a{k}")
                };
                edits.push((
                    kw.span().start,
                    over.span().start,
                    if place {
                        "{ ".to_string()
                    } else {
                        format!("{{ let {a} = (")
                    },
                ));
                let rest = format!(
                    "let mut {i} = 0usize; while {i} < {GENERATED}len(&{a}) {{ let {p} = {GENERATED}get(&{a}, {i}); {i} = {i} + 1usize; "
                );
                if place {
                    // the place itself stays written, then is passed over
                    edits.push((over.span().start, over.span().end, String::new()));
                    edits.push((over.span().end, open, rest));
                } else {
                    edits.push((over.span().end, open, format!("); {rest}")));
                }
            }
            edits.push((block.span().end, block.span().end, " }".into()));
        } else if n.kind() == Kind::AssignExpr
            && n.child(Kind::PlusEq).is_some()
            && let [lhs, rhs] = exprs(n).as_slice()
            && (rhs.kind() == Kind::TemplateExpr
                || (lhs.kind() == Kind::PathExpr && fragments.contains(&lhs.text(text))))
        {
            // a fragment grows by appending
            let l = lhs.text(text);
            edits.push((
                lhs.span().start,
                rhs.span().start,
                format!("{l} = {GENERATED}append({l}, ("),
            ));
            edits.push((rhs.span().end, rhs.span().end, "))".into()));
        } else if n.kind() == Kind::MethodCall
            && n.children()
                .filter(|c| c.kind() == Kind::Ident)
                .last()
                .is_some_and(|i| i.text(text) == "require")
            && let Some(recv) = n.children().find(|c| !c.is_token())
            && let Some(args) = n.child(Kind::Args)
            && let [tr, rest @ ..] = args
                .children()
                .filter(|c| !c.is_token())
                .collect::<Vec<_>>()
                .as_slice()
        {
            // `t.require(X)` and `t.require(X, m)`: the trait is no value,
            // so it is passed by its number
            let id = out.traits.len();
            out.traits.push(tr.text(text).trim().to_string());
            edits.push((
                n.span().start,
                recv.span().start,
                format!("{GENERATED}require(&"),
            ));
            let message = match rest {
                [m] => m.text(text).to_string(),
                _ => "\"\"".to_string(),
            };
            edits.push((
                recv.span().end,
                n.span().end,
                format!(", {id}u32, {message})"),
            ));
            skip_until = n.end_index();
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
            if path == "Var::receiver" && args.is_empty() {
                skip_until = n.end_index();
                edits.push((
                    n.span().start,
                    n.span().end,
                    format!("{GENERATED}named(\"self\")"),
                ));
            } else if path == "Var::exposed" && args.len() == 1 {
                // the name is a `str` of macro code; it reaches the host
                // as one
                skip_until = n.end_index();
                edits.push((
                    n.span().start,
                    args[0].span().start,
                    format!("{GENERATED}named("),
                ));
                edits.push((args[0].span().end, n.span().end, ")".into()));
            } else if path == "Var::new"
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

/// A name a template uses as a variable that it does not declare and that
/// is not declared where the macro is (`macro.template.hygiene`): read in
/// the first of the template's categories it parses as.
fn unshared(pieces: &[String], names: &crate::names::Names) -> Option<String> {
    let mut body = String::new();
    for (k, p) in pieces.iter().enumerate() {
        if k > 0 {
            body.push_str(&format!("{GENERATED}s{k}"));
        }
        body.push_str(p);
    }
    let wrappers = [
        (format!("fn {GENERATED}() {{ ("), ") }"),
        (format!("fn {GENERATED}() {{"), "}"),
        (String::new(), ""),
        (format!("impl {GENERATED} {{"), "}"),
        (format!("fn {GENERATED}() {{ match () {{"), "} }"),
    ];
    for (before, after) in wrappers {
        let text = format!("{before}{body}{after}");
        let parsed = proverb_syntax::parse(&text);
        if !parsed.diags.is_empty() {
            continue;
        }
        let mut bound: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut used: Vec<String> = Vec::new();
        def::walk(parsed.tree.root(), &mut |n: Node| match n.kind() {
            Kind::IdentPat | Kind::Param => {
                if let Some(id) = n.child(Kind::Ident) {
                    bound.insert(id.text(&text).to_string());
                }
            }
            Kind::PathExpr => {
                let segs: Vec<Node> = n.children().filter(|c| c.kind() == Kind::PathSeg).collect();
                if let [seg] = segs.as_slice()
                    && let Some(id) = seg.child(Kind::Ident)
                {
                    used.push(id.text(&text).to_string());
                }
            }
            _ => {}
        });
        const PRIMITIVE: &[&str] = &[
            "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
            "bool", "char", "str", "f32", "f64",
        ];
        return used.into_iter().find(|u| {
            u.chars()
                .next()
                .is_some_and(|c| c.is_lowercase() || c == '_')
                && u != "self"
                && !PRIMITIVE.contains(&u.as_str())
                && !u.starts_with(GENERATED)
                && !bound.contains(u)
                && names.path_of(u).is_none()
        });
    }
    None
}

/// A template of a fragment that does not parse as one, where it is
/// written; its splices are names for the check.
fn check_fragment(fragment: &str, pieces: &[String], span: Span) -> Option<Diagnostic> {
    let (noun, before, after) = match fragment {
        "Stmts" => ("a statement", "fn \u{A78F}() {", "}"),
        "Items" => ("a declaration", "", ""),
        "Fields" => ("a field", "struct \u{A78F} {", "}"),
        "Inits" => ("a field initializer", "fn \u{A78F}() { \u{A78F} {", "} }"),
        "Variants" => ("a variant", "enum \u{A78F} {", "}"),
        "Arms" => ("a match arm", "fn \u{A78F}() { match () {", "} }"),
        "Elems" => ("an element", "fn \u{A78F}() { [", "] }"),
        "Params" => ("a parameter", "fn \u{A78F}(", ") {}"),
        "Args" => ("an argument", "fn \u{A78F}() { \u{A78F}(", ") }"),
        "Generics" => ("a generic parameter", "fn \u{A78F}<", ">() {}"),
        _ => return None,
    };
    let mut body = String::new();
    for (k, p) in pieces.iter().enumerate() {
        if k > 0 {
            body.push_str(&format!("{GENERATED}s{k}"));
        }
        body.push_str(p);
    }
    let parsed = proverb_syntax::parse(&format!("{before}{body}{after}"));
    // declarations may also be the members of an implementation
    if fragment == "Items"
        && proverb_syntax::parse(&format!("impl {GENERATED} {{{body}}}"))
            .diags
            .is_empty()
    {
        return None;
    }
    let first = parsed.diags.first()?;
    Some(
        Diagnostic::new(
            crate::codes::BAD_TEMPLATE,
            format!("expected {noun} in this template"),
            span,
            format!("not {noun}"),
        )
        .note(format!(
            "a template is parsed as what the type expected of it names; here that is `{fragment}`, a sequence of which each is {noun}"
        ))
        .note(format!("reading it: {}", first.message)),
    )
}

/// Whether the text of a splice is a place: a name, maybe with fields.
fn is_place(t: &str) -> bool {
    let t = t.trim();
    !t.is_empty()
        && t.split('.').all(|p| {
            let p = p.trim();
            crate::names::is_identifier(p)
                || (!p.is_empty() && p.chars().all(|c| c.is_ascii_digit()))
        })
        && crate::names::is_identifier(t.split('.').next().unwrap_or("").trim())
}

/// The values of `macros` with an index that defaults to `Any`.
const INDEXED: &[&str] = &[
    "Expr", "Pat", "Var", "Struct", "Enum", "Field", "Variant", "Impl", "Decl",
];

/// The types of fragments: a repeated position of the grammar.
const FRAGMENTS: &[&str] = &[
    "Stmts", "Items", "Fields", "Inits", "Variants", "Arms", "Elems", "Params", "Args", "Generics",
];

fn is_pattern(k: Kind) -> bool {
    matches!(
        k,
        Kind::IdentPat
            | Kind::WildPat
            | Kind::TuplePat
            | Kind::StructPat
            | Kind::TupleStructPat
            | Kind::PathPat
            | Kind::LitPat
            | Kind::RefPat
    )
}

/// The names the `macros` library declares (`macro.value`), whether or
/// not the code package's prelude declares them yet.
pub const LIBRARY: &[&str] = &[
    "Decl",
    "Struct",
    "Enum",
    "Fn",
    "Field",
    "Variant",
    "Param",
    "Trait",
    "TraitImpl",
    "Impl",
    "Static",
    "Generics",
    "Sig",
    "Expr",
    "Pat",
    "Type",
    "Prop",
    "Var",
    "Error",
    "ConstArray",
    "Literal",
    "Stmts",
    "Items",
    "Fields",
    "Inits",
    "Variants",
    "Params",
    "Args",
    "Arms",
    "Elems",
    "Attrs",
];

/// The `macros` declarations of the code package: each value a handle,
/// and a function for each number of splices up to `most`.
fn prelude(most: usize) -> String {
    let mut s = String::new();
    // an expression gives its type (`macro.value.code`)
    s.push_str(&format!(
        "#[derive(Copy)]\npub(mod) struct Expr<T> {{ {GENERATED}h: u64, pub(mod) ty: Type, pub(mod) source: str }}\n"
    ));
    for t in ["Pat", "Var"] {
        s.push_str(&format!(
            "#[derive(Copy)]\npub(mod) struct {t}<T> {{ {GENERATED}h: u64 }}\n"
        ));
    }
    for t in [
        "Type", "Prop", "Stmts", "Items", "Fields", "Inits", "Variants", "Arms", "Elems", "Params",
        "Args", "Generics",
    ] {
        s.push_str(&format!(
            "#[derive(Copy)]\npub(mod) struct {t} {{ {GENERATED}h: u64 }}\n"
        ));
    }
    s.push_str(&format!(
        "pub(mod) fn {GENERATED}var<T>(id: u32) -> Var<T> {{ loop {{}} }}\n"
    ));
    // declaration values: plain structs whose fields macro code reads
    // a `str` of macro code is a value the evaluator holds: elaboration
    // makes this struct the core's type of `str`, and these functions its
    // literals, `+` and `==`
    s.push_str(&format!(
        "#[derive(Copy)]\npub(mod) struct {GENERATED}Str {{ {GENERATED}h: u64 }}\n\
         pub(mod) fn {GENERATED}strlit(file: u32, number: u32) -> str {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}concat(a: str, b: str) -> str {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}streq(a: str, b: str) -> bool {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}require(t: &Type, id: u32, message: str) {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}named<T>(name: str) -> Var<T> {{ loop {{}} }}\n\
         #[derive(Copy)]\npub(mod) struct Attrs {{ {GENERATED}h: u64 }}\n"
    ));
    s.push_str(
        "#[derive(Copy)] pub(mod) struct Field<S> { pub(mod) name: str, pub(mod) ty: Type, pub(mod) attrs: Attrs, pub(mod) \u{A78F}owner: str }\n\
         #[derive(Copy)] pub(mod) struct Variant<S> { pub(mod) name: str, pub(mod) fields: ConstArray<Field<S>>, pub(mod) attrs: Attrs, pub(mod) \u{A78F}of: str }\n\
         #[derive(Copy)] pub(mod) struct Binding { pub(mod) pat: Pat<\u{A78F}Any>, pub(mod) fields: ConstArray<Expr<\u{A78F}Any>> }\n\
         impl<S> Variant<S> { pub(mod) fn bind(&self) -> Binding { loop {} } }\n\
         #[derive(Copy)] pub(mod) struct Struct<S> { pub(mod) name: str, pub(mod) ty: Type, pub(mod) fields: ConstArray<Field<S>>, pub(mod) attrs: Attrs, pub(mod) generics: ConstArray<Type>, pub(mod) \u{A78F}h: u64 }\n\
         #[derive(Copy)] pub(mod) struct Enum<S> { pub(mod) name: str, pub(mod) ty: Type, pub(mod) variants: ConstArray<Variant<S>>, pub(mod) attrs: Attrs, pub(mod) generics: ConstArray<Type>, pub(mod) \u{A78F}h: u64 }\n\
         #[derive(Copy)] pub(mod) struct Param { pub(mod) name: str, pub(mod) ty: Type, pub(mod) attrs: Attrs }\n\
         #[derive(Copy)] pub(mod) struct Sig { pub(mod) \u{A78F}h: u64 }\n\
         impl Sig { pub(mod) fn named(&self, name: str) -> Sig { loop {} } pub(mod) fn args(&self) -> Args { loop {} } }\n\
         #[derive(Copy)] pub(mod) struct Fn { pub(mod) name: str, pub(mod) params: ConstArray<Param>, pub(mod) attrs: Attrs, pub(mod) generics: ConstArray<Type>, pub(mod) sig: Sig, pub(mod) body: Expr<\u{A78F}Any>, pub(mod) \u{A78F}h: u64 }\n\
         impl<S> Struct<S> { pub(mod) fn add_impl(&mut self, i: Impl<S>) { loop {} } }\n\
         impl<S> Enum<S> { pub(mod) fn add_impl(&mut self, i: Impl<S>) { loop {} } }\n",
    );
    s.push_str(
        "impl Attrs {\n\
         pub(mod) fn has<A>(&self) -> bool { loop {} }\n\
         pub(mod) fn get<A>(&self) -> A { loop {} }\n\
         }\n\
         impl<T> ConstArray<T> {\n\
         pub(mod) fn new() -> ConstArray<T> { loop {} }\n\
         pub(mod) fn concat(&self, other: ConstArray<T>) -> ConstArray<T> { loop {} }\n\
         pub(mod) fn len(&self) -> usize { loop {} }\n\
         pub(mod) fn is_empty(&self) -> bool { loop {} }\n\
         }\n",
    );
    for t in ["Impl<S>", "TraitImpl<S>", "Decl<S>"] {
        s.push_str(&format!(
            "#[derive(Copy)]\npub(mod) struct {t} {{ {GENERATED}h: u64 }}\n"
        ));
    }
    s.push_str(&format!(
        "#[derive(Copy)]\npub(mod) struct ConstArray<T> {{ {GENERATED}h: u64 }}\n\
         #[derive(Copy)] pub(mod) struct {GENERATED}Any {{}}\n\
         pub(mod) fn {GENERATED}len<T>(a: &ConstArray<T>) -> usize {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}get<T>(a: &ConstArray<T>, i: usize) -> T {{ loop {{}} }}\n\
         pub(mod) fn {GENERATED}append<F>(a: F, b: F) -> F {{ loop {{}} }}\n"
    ));
    for n in 0..=most {
        let generics: Vec<String> = (0..n).map(|k| format!(", A{k}")).collect();
        let params: Vec<String> = (0..n).map(|k| format!(", a{k}: &A{k}")).collect();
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
    params: &[String],
    package: &CodePackage,
    category: Category,
) -> Result<Flat, String> {
    // each variable is placed where a template declaring it reaches
    let mut declared = std::collections::HashSet::new();
    binders(code, package, &mut declared);
    scoped(code, package, &mut Vec::new(), &declared)?;
    let mut text = String::new();
    let mut vars: Vec<(String, String)> = Vec::new();
    let mut names = Vec::new();
    let mut members = Vec::new();
    write(
        code,
        params,
        package,
        &mut text,
        &mut vars,
        &mut names,
        &mut members,
        true,
    )?;
    Ok(Flat {
        text: place_names(&text, &names, category),
        vars,
        members,
    })
}

/// What `flatten` gives.
pub struct Flat {
    /// the template's text, with `$p` for the argument of parameter `p`,
    /// `$ꞏv<k>` for a variable and `member_mark` for each member placed
    pub text: String,
    /// the variables, each with the name it was made with
    pub vars: Vec<(String, String)>,
    /// each member placed: its name and its struct
    pub members: Vec<(String, String)>,
}

/// How a member placed by identity is written in a flattened template:
/// an identifier, its name and the member's index.
pub fn member_mark(name: &str, k: usize) -> String {
    format!("{name}{GENERATED}m{k}")
}

/// The text with each member's mark replaced by its name.
pub fn unmark(text: &str, members: &[(String, String)]) -> String {
    let mut t = text.to_string();
    for (k, (n, _)) in members.iter().enumerate().rev() {
        t = t.replace(&member_mark(n, k), n);
    }
    t
}

/// The variables a template declares: those placed where a variable is
/// declared (`let $v`, a parameter `$v: T`, `for $v`, `|$v|`).
fn declares(id: usize, holes: &[Hole], package: &CodePackage) -> Vec<usize> {
    let Some(t) = package.templates.get(id) else {
        return Vec::new();
    };
    holes
        .iter()
        .enumerate()
        .filter_map(|(k, h)| match h {
            Hole::Code(Code::Var(x))
                if matches!(
                    crate::place::position(&t.pieces, k),
                    crate::place::Position::Binder(_)
                ) =>
            {
                Some(*x)
            }
            _ => None,
        })
        .collect()
}

/// Every variable declared anywhere in the code.
fn binders(c: &Code, package: &CodePackage, out: &mut std::collections::HashSet<usize>) {
    match c {
        Code::Template { id, holes, .. } => {
            out.extend(declares(*id, holes, package));
            for h in holes {
                if let Hole::Code(c) = h {
                    binders(c, package, out);
                }
            }
        }
        Code::Seq(cs) => {
            for c in cs {
                binders(c, package, out);
            }
        }
        _ => {}
    }
}

/// Whether each variable is placed inside a template that declares it, or
/// after a statement that does in the same sequence (`macro.value.var`).
fn scoped(
    c: &Code,
    package: &CodePackage,
    scope: &mut Vec<usize>,
    declared: &std::collections::HashSet<usize>,
) -> Result<(), String> {
    let name = |x: usize| package.vars.get(x).cloned().unwrap_or_default();
    match c {
        Code::Var(x) if !scope.contains(x) => Err(if declared.contains(x) {
            format!(
                "`{}` is placed outside the template that declares it",
                name(*x)
            )
        } else {
            format!("`{}` is placed where it is not declared", name(*x))
        }),
        Code::Template { id, holes, .. } => {
            let own = declares(*id, holes, package);
            let mark = scope.len();
            scope.extend(own.iter().copied());
            for h in holes {
                match h {
                    Hole::Code(Code::Var(x)) if own.contains(x) => {}
                    Hole::Code(c) => scoped(c, package, scope, declared)?,
                    _ => {}
                }
            }
            scope.truncate(mark);
            Ok(())
        }
        Code::Seq(cs) => {
            let mark = scope.len();
            for c in cs {
                scoped(c, package, scope, declared)?;
                // a statement's declarations reach those after it
                if let Code::Template { id, holes, .. } = c {
                    scope.extend(declares(*id, holes, package));
                }
            }
            scope.truncate(mark);
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Each name placed in `text`, marked `ꞏn<k>ꞏ`, as an identifier where a
/// name is expected and as a string literal where an expression is: where
/// it alone is a path used as a value, and not called.
fn place_names(text: &str, names: &[String], category: Category) -> String {
    if names.is_empty() {
        return text.to_string();
    }
    // the marks, as identifiers the parser reads
    let mut marked = text.to_string();
    for k in 0..names.len() {
        marked = marked.replace(
            &format!("{GENERATED}n{k}{GENERATED}"),
            &format!("{GENERATED}n{k}x"),
        );
    }
    let (before, after) = match category {
        Category::Expr | Category::Prop => (format!("fn {GENERATED}() {{ ("), ") }"),
        Category::Type => (format!("type {GENERATED} = "), ";"),
        Category::Pat => (format!("fn {GENERATED}() {{ match () {{ "), " => () } }"),
        Category::Item => (String::new(), ""),
    };
    let wrapped = format!("{before}{marked}{after}");
    let parsed = proverb_syntax::parse(&wrapped);
    let mut values: Vec<usize> = Vec::new();
    let mut callees: Vec<u32> = Vec::new();
    for n in parsed.tree.all() {
        if n.kind() == Kind::CallExpr
            && let Some(c) = n.children().find(|c| !c.is_token())
        {
            callees.push(c.span().start);
        }
    }
    for n in parsed.tree.all() {
        if n.kind() == Kind::PathExpr && !callees.contains(&n.span().start) {
            let segs: Vec<Node> = n.children().filter(|c| c.kind() == Kind::PathSeg).collect();
            if let [seg] = segs.as_slice()
                && let Some(id) = seg.child(Kind::Ident)
                && let Some(k) = id
                    .text(&wrapped)
                    .strip_prefix(&format!("{GENERATED}n"))
                    .and_then(|r| r.strip_suffix('x'))
                    .and_then(|r| r.parse::<usize>().ok())
            {
                values.push(k);
            }
        }
    }
    let mut out = text.to_string();
    for (k, n) in names.iter().enumerate() {
        let with = if values.contains(&k) {
            format!("{n:?}")
        } else {
            n.clone()
        };
        out = out.replace(&format!("{GENERATED}n{k}{GENERATED}"), &with);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn write(
    code: &Code,
    m: &[String],
    package: &CodePackage,
    text: &mut String,
    vars: &mut Vec<(String, String)>,
    names: &mut Vec<String>,
    members: &mut Vec<(String, String)>,
    outer: bool,
) -> Result<(), String> {
    match code {
        Code::Arg(i) => {
            let p = m.get(*i).ok_or("an argument out of range")?;
            text.push('$');
            text.push_str(p);
        }
        Code::Seq(parts) => {
            for c in parts {
                write(c, m, package, text, vars, names, members, outer)?;
            }
        }
        Code::Named(name) => text.push_str(name),
        Code::Body => {
            text.push('$');
            text.push_str(BODY);
        }
        Code::TypeOf(i) => {
            let p = m.get(*i).ok_or("an argument out of range")?;
            text.push_str(proverb_syntax::TYPEOF);
            text.push_str("($");
            text.push_str(p);
            text.push(')');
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
                    Some(Hole::Code(c)) => write(c, m, package, text, vars, names, members, false)?,
                    Some(Hole::Lit(l)) => text.push_str(l),
                    Some(Hole::Name(n)) => {
                        text.push_str(&format!("{GENERATED}n{}{GENERATED}", names.len()));
                        names.push(n.clone());
                    }
                    Some(Hole::Member(n, owner)) => {
                        text.push_str(&member_mark(n, members.len()));
                        members.push((n.clone(), owner.clone()));
                    }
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

/// The declarations expansion added to a file: the items of `expanded`
/// that are not written in `written`, as text.
pub fn generated_items(written: &str, expanded: &str) -> String {
    let before = proverb_syntax::parse(written);
    let mut seen: std::collections::HashSet<&str> = before
        .tree
        .root()
        .children()
        .map(|i| i.text(written).trim())
        .collect();
    let after = proverb_syntax::parse(expanded);
    let mut out = String::new();
    for item in after.tree.root().children() {
        let t = item.text(expanded).trim();
        if t.is_empty() || item.has_error() || seen.contains(t) {
            continue;
        }
        // an item a use rewrote, such as one whose attribute it took, is
        // still the written one
        if crate::names::item_name(item, expanded).is_some_and(|n| {
            before
                .tree
                .root()
                .children()
                .any(|w| crate::names::item_name(w, written) == Some(n))
        }) {
            continue;
        }
        seen.insert(t);
        out.push_str(t);
        out.push('\n');
    }
    out
}
