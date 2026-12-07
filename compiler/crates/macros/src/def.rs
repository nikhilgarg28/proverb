//! What a `macro fn` declares, read and checked once where it is declared.
//!
//! This step of RFC 0016 runs a macro whose body is `let`s of variables
//! (`Var::new`, `Var::exposed`, `Var::receiver`) and of templates, ending in
//! a template or the name of one, and whose parameters are code
//! (`Expr<T>`, `Pat<T>`, `Type<T>`, `Prop`) or literals (`str`, `bool`, an
//! integer type). A splice places a parameter or a `let`. Anything else in a
//! macro is reported as needing what this compiler does not have yet.

use crate::codes;
use crate::names::{Names, is_identifier};
use proverb_syntax::shown::GENERATED;
use proverb_syntax::{Diagnostic, Kind, Node, Span};
use std::collections::{HashMap, HashSet};

/// What kind of code a template, a parameter or a result is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    Expr,
    Pat,
    Type,
    Prop,
    Item,
}

impl Category {
    pub fn noun(self) -> &'static str {
        match self {
            Category::Expr => "an expression",
            Category::Pat => "a pattern",
            Category::Type => "a type",
            Category::Prop => "a proposition",
            Category::Item => "a declaration",
        }
    }
}

/// The type of a literal parameter.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Lit {
    Str,
    Bool,
    Int(String),
    /// another type, as written: a member of `Literal` at a use, or the
    /// options (`macro.use.options`)
    Named(String),
}

#[derive(Clone, Debug)]
pub enum ParamKind {
    /// code of a category; for an expression, the type it is checked
    /// against, when the type is known where the macro is declared
    Code(Category, Option<Template>),
    Lit(Lit),
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub kind: ParamKind,
    /// for `Expr<T>`: `T`, as written, whether or not it is known
    pub ty: Option<Template>,
    /// `..p: ConstArray<K>`: the rest of the arguments, each of kind `K`
    pub variadic: bool,
}

/// A part of a template, in order.
#[derive(Clone, Debug)]
pub enum Seg {
    Text(String),
    /// a variable the template declares; each use gives it a new name
    Binder(String),
    /// a parameter or a `let` placed here
    Splice(String),
    /// a declaration named where the macro is declared, by its full path;
    /// a use imports it into its file under a name of its own
    Item(String),
    /// a field placed as a member: its name, and its struct by package,
    /// file and name (`macro.value.identity`)
    Member(String, String),
}

#[derive(Clone, Debug)]
pub struct Template {
    pub segs: Vec<Seg>,
    /// where it is written
    pub span: Span,
}

/// How a `let` in a macro's body makes its value.
#[derive(Clone, Debug)]
pub enum Init {
    /// `Var::new(n)`: a name or the parameter that gives it
    NewVar(Source),
    /// `Var::exposed(n)`
    Exposed(Source),
    /// `Var::receiver()`
    Receiver,
    Template(Template),
}

/// Where a name for a variable comes from.
#[derive(Clone, Debug)]
pub enum Source {
    Written(String),
    Param(String),
}

#[derive(Clone, Debug)]
pub struct Let {
    pub name: String,
    pub init: Init,
}

#[derive(Clone, Debug)]
pub enum Tail {
    Template(Template),
    Name(String),
}

#[derive(Clone, Debug)]
pub struct Macro {
    pub name: String,
    pub name_span: Span,
    pub generics: Vec<String>,
    /// the type the result is of: `R` of `Expr<R>`, `T` of `Pat<T>`
    pub result_ty: Option<Template>,
    pub result: Category,
    pub params: Vec<Param>,
    pub lets: Vec<Let>,
    pub tail: Tail,
}

/// The declaration types (`macro.value.decl`).
pub const DECLS: &[&str] = &[
    "Struct",
    "Enum",
    "Fn",
    "Trait",
    "Impl",
    "TraitImpl",
    "Static",
    "Decl",
];

/// The parameter of a macro used on an item, which is that item.
#[derive(Clone, Debug)]
pub struct Subject {
    pub name: String,
    /// `Struct`, `Enum`, ..
    pub kind: String,
    /// `S` of `Struct<S>`: in templates, the item's type
    pub ty_param: Option<String>,
    pub mutable: bool,
}

/// A macro whose body is ordinary code: it runs in the compile-time
/// evaluator, and what it gives is a template for the use.
#[derive(Clone)]
pub struct CodeMacro {
    pub name: String,
    pub name_span: Span,
    /// the item it is used on, for a macro used as an attribute
    pub subject: Option<Subject>,
    /// `X` of a result `TraitImpl<S, X>`: the trait it implements
    pub gives_trait: Option<String>,
    /// its type parameters, in order
    pub generics: Vec<String>,
    pub result_ty: Option<Template>,
    pub result: Category,
    pub params: Vec<Param>,
    /// where it is declared: the item
    pub span: Span,
    /// the names of its module, which its templates mean
    pub names: Names,
    /// what is said where it is declared when ordinary code cannot run
    pub not_yet: Vec<Diagnostic>,
}

/// A macro this compiler can run, or the reason it cannot. A macro it
/// cannot run has been reported where it is declared; its uses are not
/// reported again.
#[derive(Clone)]
pub enum Def {
    Runs(Macro),
    Code(Box<CodeMacro>),
    Reported,
}

/// What reading a declaration gives: the macro, or the errors in it.
pub struct Read {
    pub name: String,
    pub name_span: Span,
    pub def: Def,
    pub diags: Vec<Diagnostic>,
}

const INT_TYPES: &[&str] = &[
    "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize",
];

struct Reader<'a> {
    text: &'a str,
    name: String,
    generics: HashSet<String>,
    names: &'a Names,
    diags: Vec<Diagnostic>,
    /// how many diagnostics there were before the body was read
    before_body: Option<usize>,
    /// the subject parameter, of a macro used on an item
    subject: Option<Subject>,
    /// read as ordinary code even when its body is templates alone: a
    /// macro another macro's code calls
    force: bool,
}

pub fn read(node: Node, text: &str, names: &Names) -> Read {
    let name_tok = node
        .children()
        .skip_while(|c| c.kind() != Kind::Fn)
        .find(|c| c.kind() == Kind::Ident);
    let (name, name_span) = match name_tok {
        Some(t) => (t.text(text).to_string(), t.span()),
        None => (String::new(), node.span()),
    };
    let mut r = Reader {
        text,
        name: name.clone(),
        generics: HashSet::new(),
        names,
        diags: Vec::new(),
        before_body: None,
        subject: None,
        force: false,
    };
    let def = r.macro_fn(node, name_span);
    if (def.is_none() || !r.diags.is_empty())
        && let Some(code) = r.code_macro(node, name_span)
    {
        return Read {
            name,
            name_span,
            def: Def::Code(Box::new(code)),
            diags: Vec::new(),
        };
    }
    // what a macro needs that is not built yet is said once
    let mut said = false;
    r.diags.retain(|d| {
        let first = !(d.code == codes::NOT_YET && said);
        said |= d.code == codes::NOT_YET;
        first
    });
    Read {
        name,
        name_span,
        def: match def {
            Some(m) if r.diags.is_empty() => Def::Runs(m),
            _ => Def::Reported,
        },
        diags: r.diags,
    }
}

/// A macro read as ordinary code, though its body is templates alone: one
/// that another macro's code calls as a function (`macro.fn`).
pub fn read_code(node: Node, text: &str, names: &Names) -> Option<CodeMacro> {
    let name_span = node
        .children()
        .skip_while(|c| c.kind() != Kind::Fn)
        .find(|c| c.kind() == Kind::Ident)?
        .span();
    let mut r = Reader {
        text,
        name: name_span_text(node, text),
        generics: HashSet::new(),
        names,
        diags: Vec::new(),
        before_body: None,
        subject: None,
        force: true,
    };
    r.macro_fn(node, name_span)?;
    r.code_macro(node, name_span)
}

fn name_span_text(node: Node, text: &str) -> String {
    node.children()
        .skip_while(|c| c.kind() != Kind::Fn)
        .find(|c| c.kind() == Kind::Ident)
        .map_or(String::new(), |t| t.text(text).to_string())
}

fn not_yet(span: Span, name: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        codes::NOT_YET,
        format!("this compiler cannot run `{name}` yet: {what}"),
        span,
        "not yet built",
    )
    .note("RFC 0016 is being built in steps; see `proverb explain P0400` for the macros this compiler runs")
}

/// The first child that is a node, after the `:` of a parameter or a `let`.
fn type_after_colon(node: Node) -> Option<Node> {
    node.children()
        .skip_while(|c| c.kind() != Kind::Colon)
        .skip(1)
        .find(|c| !c.is_token())
}

/// `Name` or `Name<Arg>`: the name and the argument's node.
fn head<'t>(ty: Node<'t>, text: &str) -> Option<(String, Option<Node<'t>>)> {
    if ty.kind() != Kind::PathType {
        return None;
    }
    let segs: Vec<Node> = ty
        .children()
        .filter(|c| c.kind() == Kind::PathSeg)
        .collect();
    if segs.len() != 1 {
        return None;
    }
    let seg = segs[0];
    let name = seg.child(Kind::Ident)?.text(text).to_string();
    let arg = match seg.child(Kind::GenericArgs) {
        Some(args) => {
            let inner: Vec<Node> = args.children().filter(|c| !c.is_token()).collect();
            // `TraitImpl<S, X>` is read by its subject's type
            if inner.len() != 1 && !(name == "TraitImpl" && inner.len() == 2) {
                return None;
            }
            Some(inner[0])
        }
        None => None,
    };
    Some((name, arg))
}

impl Reader<'_> {
    fn macro_fn(&mut self, node: Node, name_span: Span) -> Option<Macro> {
        let name = self.name.clone();
        if let Some(g) = node.child(Kind::Generics) {
            for p in g.children().filter(|c| c.kind() == Kind::GenericParam) {
                if let Some(id) = p.child(Kind::Ident) {
                    self.generics.insert(id.text(self.text).to_string());
                }
            }
        }
        if node.child(Kind::WhereClause).is_some() {
            self.diags
                .push(not_yet(name_span, &name, "it has a `where` clause"));
        }
        let mut params = Vec::new();
        if let Some(ps) = node.child(Kind::Params) {
            for (i, p) in ps.children().filter(|c| !c.is_token()).enumerate() {
                // a first parameter of a declaration type is the subject
                if i == 0
                    && let Some(subject) = self.subject(p)
                {
                    self.subject = Some(subject);
                    continue;
                }
                if let Some(param) = self.param(p) {
                    params.push(param);
                }
            }
        }
        // options, of a named type, may follow the variadic parameter
        let options_last = params
            .last()
            .is_some_and(|p| matches!(p.kind, ParamKind::Lit(Lit::Named(_))));
        if let Some(k) = params.iter().position(|p| p.variadic)
            && k + 1 + usize::from(options_last) < params.len()
        {
            let at = node
                .child(Kind::Params)
                .and_then(|ps| ps.children().filter(|c| !c.is_token()).nth(k + 1))
                .map_or(name_span, |p| p.span());
            self.diags.push(
                Diagnostic::new(
                    codes::BAD_ARGUMENTS,
                    format!(
                        "`{}` is variadic: a variadic parameter is the last positional parameter",
                        params[k].name
                    ),
                    at,
                    "a parameter after the variadic one",
                )
                .note(
                    "the arguments a use gives after the others all go to the variadic parameter",
                ),
            );
            return None;
        }
        let result = self.result(node, name_span);
        let body = node.child(Kind::Block);
        let Some(body) = body else {
            self.diags.push(Diagnostic::new(
                codes::NOT_YET,
                format!("`{name}` has no body"),
                name_span,
                "a macro is declared with its body",
            ));
            return None;
        };
        self.before_body = Some(self.diags.len());
        let named = params
            .iter()
            .any(|p| matches!(p.kind, ParamKind::Lit(Lit::Named(_))));
        if self.subject.is_some() || result == Some(Category::Item) || named {
            // only ordinary code reads a declaration or gives one
            self.diags.push(not_yet(
                name_span,
                &name,
                "it takes or gives a declaration and its body is templates alone",
            ));
        }
        if let Some(p) = params.iter().find(|p| p.variadic) {
            // only ordinary code takes the arguments apart
            self.diags.push(not_yet(
                name_span,
                &name,
                &format!(
                    "it takes a variadic parameter `{}` and its body is templates alone",
                    p.name
                ),
            ));
        }
        let (lets, tail) = self.body(body, &params, result?)?;
        let result_ty = node
            .child(Kind::Ret)
            .and_then(|r| r.children().find(|c| !c.is_token()))
            .and_then(|ty| head(ty, self.text))
            .and_then(|(_, arg)| arg)
            .map(|arg| self.type_text(arg));
        let mut generics: Vec<String> = self.generics.iter().cloned().collect();
        generics.sort();
        Some(Macro {
            name,
            name_span,
            generics,
            result_ty,
            result: result?,
            params,
            lets,
            tail,
        })
    }

    /// A macro whose signature this step runs and whose body is ordinary
    /// code: what is wrong with its body is only that it is not templates.
    fn code_macro(&mut self, node: Node, name_span: Span) -> Option<CodeMacro> {
        let before = self.before_body?;
        // a template of ordinary code is read once its splices have values:
        // what reading it as a template alone found is not yet its error
        let after = &self.diags[before..];
        if before > 0
            || !(self.force || after.iter().any(|d| d.code == codes::NOT_YET))
            || after
                .iter()
                .any(|d| d.code != codes::NOT_YET && d.code != codes::BAD_TEMPLATE)
        {
            return None;
        }
        // read again, now that the body is known to be ordinary code
        let mut params = Vec::new();
        let ps = node.child(Kind::Params)?;
        for (i, p) in ps.children().filter(|c| !c.is_token()).enumerate() {
            if i == 0 && self.subject.is_some() {
                continue;
            }
            params.push(self.param(p)?);
        }
        let result = self.result(node, name_span)?;
        let result_ty = node
            .child(Kind::Ret)
            .and_then(|r| r.children().find(|c| !c.is_token()))
            .and_then(|ty| head(ty, self.text))
            .and_then(|(_, arg)| arg)
            .map(|arg| self.type_text(arg));
        let mut generics: Vec<String> = self.generics.iter().cloned().collect();
        generics.sort();
        // in the order they are declared, which is the order of the
        // function's type parameters
        if let Some(g) = node.child(Kind::Generics) {
            generics = g
                .children()
                .filter(|c| c.kind() == Kind::GenericParam)
                .filter_map(|p| p.child(Kind::Ident))
                .map(|id| id.text(self.text).to_string())
                .collect();
        }
        Some(CodeMacro {
            name: self.name.clone(),
            name_span,
            subject: self.subject.clone(),
            gives_trait: node
                .child(Kind::Ret)
                .and_then(|r| r.children().find(|c| !c.is_token()))
                .map(|ty| ty.text(self.text).to_string())
                .and_then(|t| {
                    let inner = t.trim().strip_prefix("TraitImpl")?.trim();
                    let inner = inner.strip_prefix('<')?.strip_suffix('>')?;
                    Some(inner.split_once(',')?.1.trim().to_string())
                }),
            generics,
            result_ty,
            result,
            params,
            span: node.span(),
            names: self.names.clone(),
            not_yet: std::mem::take(&mut self.diags),
        })
    }

    /// A parameter of a declaration type: the item a macro is used on.
    fn subject(&mut self, p: Node) -> Option<Subject> {
        let written = type_after_colon(p)?;
        // `&mut Fn`: the mode is the subject's, the type the rest
        let ty = if written.kind() == Kind::RefType {
            written.children().find(|c| !c.is_token())?
        } else {
            written
        };
        let (head, arg) = head(ty, self.text)?;
        let kind = DECLS.iter().find(|d| **d == head)?;
        let mutable = p.children().any(|c| c.kind() == Kind::Mut)
            || written.text(self.text).trim_start().starts_with("&mut");
        Some(Subject {
            name: p.child(Kind::Ident)?.text(self.text).to_string(),
            kind: kind.to_string(),
            ty_param: arg.map(|a| a.text(self.text).trim().to_string()),
            mutable,
        })
    }

    fn param(&mut self, p: Node) -> Option<Param> {
        let name = &self.name.clone();
        if p.kind() == Kind::SelfParam {
            self.diags.push(not_yet(p.span(), name, "it takes `self`"));
            return None;
        }
        let variadic = p.child(Kind::DotDot).is_some();
        let pname = p.child(Kind::Ident)?.text(self.text).to_string();
        let mut ty = type_after_colon(p)?;
        if variadic {
            // `..p: ConstArray<K>`: each argument is a `K`
            match head(ty, self.text) {
                Some((n, Some(elem))) if n == "ConstArray" => ty = elem,
                _ => {
                    self.diags.push(Diagnostic::new(
                        codes::BAD_ARGUMENTS,
                        format!("the variadic parameter `{pname}` must be a `ConstArray`"),
                        ty.span(),
                        "not a `ConstArray<..>`",
                    ));
                    return None;
                }
            }
        }
        let mut expr_ty = None;
        let kind = match head(ty, self.text) {
            Some((n, arg)) => match (n.as_str(), arg) {
                ("Expr", Some(arg)) => {
                    expr_ty = Some(self.type_text(arg));
                    let known = self.concrete(arg).then(|| self.type_text(arg));
                    ParamKind::Code(Category::Expr, known)
                }
                ("Expr", None) => ParamKind::Code(Category::Expr, None),
                ("Pat", _) => ParamKind::Code(Category::Pat, None),
                ("Type", _) => ParamKind::Code(Category::Type, None),
                ("Prop", None) => ParamKind::Code(Category::Prop, None),
                ("str", None) => ParamKind::Lit(Lit::Str),
                ("bool", None) => ParamKind::Lit(Lit::Bool),
                (int, None) if INT_TYPES.contains(&int) => ParamKind::Lit(Lit::Int(int.into())),
                // whether it is `Literal` is known from the package
                (n, _) if !crate::MACRO_TYPES.contains(&n) && !self.generics.contains(n) => {
                    ParamKind::Lit(Lit::Named(ty.text(self.text).trim().to_string()))
                }
                _ => {
                    self.diags.push(not_yet(
                        ty.span(),
                        name,
                        "it takes a parameter that is not code or a literal",
                    ));
                    return None;
                }
            },
            None => {
                self.diags.push(not_yet(
                    ty.span(),
                    name,
                    "it takes a parameter that is not code or a literal",
                ));
                return None;
            }
        };
        Some(Param {
            name: pname,
            kind,
            ty: expr_ty,
            variadic,
        })
    }

    /// Whether a type mentions none of the macro's generic parameters.
    fn concrete(&self, ty: Node) -> bool {
        let mut all = true;
        let mut visit = |n: Node| {
            if n.kind() == Kind::Ident && self.generics.contains(n.text(self.text)) {
                all = false;
            }
        };
        walk(ty, &mut visit);
        all
    }

    /// A type of the signature, written so that it means at a use what it
    /// means where the macro is declared.
    fn type_text(&mut self, ty: Node) -> Template {
        let start = ty.span().start;
        let mut edits: Vec<(u32, u32, String)> = Vec::new();
        let mut visit = |n: Node| {
            if n.kind() == Kind::PathType
                && let Some(seg) = n.child(Kind::PathSeg)
                && let Some(id) = seg.child(Kind::Ident)
                && let Some(path) = self.names.path_of(id.text(self.text))
            {
                edits.push((id.span().start, id.span().end, path));
            }
        };
        walk(ty, &mut visit);
        edits.sort_by_key(|e| e.0);
        let mut segs = Vec::new();
        let mut at = start;
        for (from, to, path) in edits {
            segs.push(Seg::Text(self.text[at as usize..from as usize].to_string()));
            segs.push(Seg::Item(path));
            at = to;
        }
        segs.push(Seg::Text(
            self.text[at as usize..ty.span().end as usize].to_string(),
        ));
        Template {
            segs,
            span: ty.span(),
        }
    }

    fn result(&mut self, node: Node, name_span: Span) -> Option<Category> {
        let name = self.name.clone();
        // a macro that takes its function by `&mut` gives its body
        // (`macro.use.subject-mut`)
        if node.child(Kind::Ret).is_none() && self.subject.as_ref().is_some_and(|s| s.mutable) {
            return Some(Category::Expr);
        }
        let Some(ret) = node.child(Kind::Ret) else {
            self.diags.push(
                Diagnostic::new(
                    codes::RESULT_UNNAMED,
                    format!("the result of `{name}` must name its type"),
                    name_span,
                    "no result is declared",
                )
                .help("declare what the macro gives, as in `-> Expr<u32>`"),
            );
            return None;
        };
        let ty = ret.children().find(|c| !c.is_token())?;
        match head(ty, self.text) {
            Some((n, arg)) => match (n.as_str(), arg) {
                ("Expr", Some(_)) => Some(Category::Expr),
                ("Expr", None) => {
                    self.diags.push(
                        Diagnostic::new(
                            codes::RESULT_UNNAMED,
                            format!("the result of `{name}` must name its type"),
                            ty.span(),
                            "`Expr` is `Expr<Any>`: an expression of a type the macro does not name",
                        )
                        .help("name the type of the expression, as in `Expr<u32>`, or a type parameter of the macro, as in `Expr<T>`"),
                    );
                    None
                }
                ("Pat", _) => Some(Category::Pat),
                ("Type", _) => Some(Category::Type),
                (d, _) if DECLS.contains(&d) || d == "Items" => Some(Category::Item),
                _ => {
                    self.diags
                        .push(not_yet(ty.span(), &name, "it gives a `Result`"));
                    None
                }
            },
            None => {
                self.diags
                    .push(not_yet(ty.span(), &name, "it gives a `Result`"));
                None
            }
        }
    }

    fn body(&mut self, body: Node, params: &[Param], result: Category) -> Option<(Vec<Let>, Tail)> {
        let name = self.name.clone();
        let stmts: Vec<Node> = body.children().filter(|c| !c.is_token()).collect();
        let mut lets: Vec<Let> = Vec::new();
        let mut known: HashMap<String, Option<Category>> = params
            .iter()
            .map(|p| {
                let c = match &p.kind {
                    ParamKind::Code(c, _) => Some(*c),
                    ParamKind::Lit(_) => None,
                };
                (p.name.clone(), c)
            })
            .collect();
        let Some((last, rest)) = stmts.split_last() else {
            self.diags
                .push(not_yet(body.span(), &name, "its body gives no template"));
            return None;
        };
        for s in rest {
            if s.kind() != Kind::LetStmt {
                self.diags.push(not_yet(
                    s.span(),
                    &name,
                    "its body has ordinary code other than `let`s of variables and templates",
                ));
                continue;
            }
            match self.let_stmt(*s, params, &known) {
                Some(l) => {
                    let cat = match &l.init {
                        Init::Template(_) => self.let_category(*s),
                        _ => None,
                    };
                    known.insert(l.name.clone(), cat);
                    lets.push(l);
                }
                None => {
                    // reported; its name is not reported again
                    if let Some(id) = s.child(Kind::IdentPat).and_then(|p| p.child(Kind::Ident)) {
                        known.insert(id.text(self.text).to_string(), None);
                    }
                }
            }
        }
        let tail = match (last.kind(), last.child(Kind::Semi)) {
            (Kind::ExprStmt, None) => {
                let e = last.children().find(|c| !c.is_token());
                match e.map(|e| (e.kind(), e)) {
                    Some((Kind::TemplateExpr, e)) => {
                        Tail::Template(self.template(e, result, &known)?)
                    }
                    Some((Kind::PathExpr, e)) if known.contains_key(e.text(self.text)) => {
                        Tail::Name(e.text(self.text).to_string())
                    }
                    _ => {
                        self.diags.push(not_yet(
                            last.span(),
                            &name,
                            "its body ends in ordinary code other than a template or the name of one",
                        ));
                        return None;
                    }
                }
            }
            _ => {
                self.diags.push(not_yet(
                    last.span(),
                    &name,
                    "its body has ordinary code other than `let`s of variables and templates",
                ));
                return None;
            }
        };
        Some((lets, tail))
    }

    /// The category a `let`'s type names.
    fn let_category(&self, s: Node) -> Option<Category> {
        let ty = type_after_colon(s)?;
        match head(ty, self.text)?.0.as_str() {
            "Expr" => Some(Category::Expr),
            "Pat" => Some(Category::Pat),
            "Type" => Some(Category::Type),
            "Prop" => Some(Category::Prop),
            _ => None,
        }
    }

    fn let_stmt(
        &mut self,
        s: Node,
        params: &[Param],
        known: &HashMap<String, Option<Category>>,
    ) -> Option<Let> {
        let name = self.name.clone();
        let pat = s.children().find(|c| c.kind() == Kind::IdentPat);
        let init = s
            .children()
            .skip_while(|c| c.kind() != Kind::Eq)
            .find(|c| !c.is_token());
        let (Some(pat), Some(init)) = (pat, init) else {
            self.diags
                .push(not_yet(s.span(), &name, "its body binds a pattern"));
            return None;
        };
        let lname = pat.child(Kind::Ident)?.text(self.text).to_string();
        let ty = type_after_colon(s);
        if init.kind() == Kind::TemplateExpr {
            let Some(cat) = ty.and_then(|_| self.let_category(s)) else {
                if ty.is_none() {
                    self.diags.push(
                        Diagnostic::new(
                            codes::TEMPLATE_UNTYPED,
                            format!("this template needs a type: write `let {lname}: Type`, or the type it is"),
                            init.span(),
                            "nothing says what this template is",
                        )
                        .fix(
                            "say what it is: `Expr<T>`, `Pat<T>`, `Type` or `Prop`",
                            Span::at(pat.span().end),
                            ": Type",
                        ),
                    );
                } else {
                    self.diags.push(not_yet(
                        s.span(),
                        &name,
                        "it builds a template that is not code",
                    ));
                }
                return None;
            };
            let t = self.template(init, cat, known)?;
            return Some(Let {
                name: lname,
                init: Init::Template(t),
            });
        }
        // `Var::new(n)`, `Var::exposed(n)`, `Var::receiver()`
        if init.kind() == Kind::CallExpr
            && let Some(callee) = init.child(Kind::PathExpr)
        {
            let path: String = callee
                .text(self.text)
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            let args: Vec<Node> = init
                .child(Kind::Args)
                .map(|a| a.children().filter(|c| !c.is_token()).collect())
                .unwrap_or_default();
            let source = |r: &mut Self, a: Option<&Node>| -> Option<Source> {
                let a = a?;
                match a.kind() {
                    Kind::Lit if a.child(Kind::Str).is_some() => {
                        let t = a.text(r.text);
                        Some(Source::Written(t[1..t.len() - 1].to_string()))
                    }
                    Kind::PathExpr
                        if params.iter().any(|p| {
                            p.name == a.text(r.text) && matches!(p.kind, ParamKind::Lit(Lit::Str))
                        }) =>
                    {
                        Some(Source::Param(a.text(r.text).to_string()))
                    }
                    _ => None,
                }
            };
            let made = match path.as_str() {
                "Var::new" if args.len() == 1 => source(self, args.first()).map(Init::NewVar),
                "Var::exposed" if args.len() == 1 => source(self, args.first()).map(Init::Exposed),
                "Var::receiver" if args.is_empty() => Some(Init::Receiver),
                _ => None,
            };
            if let Some(made) = made {
                if let Some(Source::Written(n)) = match &made {
                    Init::NewVar(s) | Init::Exposed(s) => Some(s),
                    _ => None,
                } && !is_identifier(n)
                {
                    self.diags.push(Diagnostic::new(
                        codes::BAD_ARGUMENTS,
                        format!("`{n}` is not a name"),
                        init.span(),
                        "a variable's name is an identifier",
                    ));
                    return None;
                }
                return Some(Let {
                    name: lname,
                    init: made,
                });
            }
        }
        self.diags.push(not_yet(
            init.span(),
            &name,
            "its body computes a value other than a variable or a template",
        ));
        None
    }

    /// A template of a category: its text, with each splice and each
    /// variable it declares marked, and each name it uses written so that it
    /// means what it means where the macro is declared.
    fn template(
        &mut self,
        node: Node,
        cat: Category,
        known: &HashMap<String, Option<Category>>,
    ) -> Option<Template> {
        let tok = node.child(Kind::Template).unwrap_or(node);
        let all = tok.text(self.text);
        let base = tok.span().start + 1;
        let content = &all[1..all.len().saturating_sub(1)];
        self.template_text(content, base, tok.span(), cat, known)
    }

    /// A template from its text, which starts at `base` of the file.
    fn template_text(
        &mut self,
        content: &str,
        base: u32,
        span: Span,
        cat: Category,
        known: &HashMap<String, Option<Category>>,
    ) -> Option<Template> {
        let name = self.name.clone();
        let tok_span = span;
        if content.contains("macro fn") {
            self.diags.push(Diagnostic::new(
                codes::BAD_TEMPLATE,
                "a template cannot declare a macro",
                tok_span,
                "a macro is declared only as an item of a module",
            ));
            return None;
        }
        // splices become names that cannot be written
        let mut subst = String::new();
        let mut splices: Vec<(String, String)> = Vec::new();
        let bytes = content.as_bytes();
        let mut i = 0;
        let mut ok = true;
        while i < bytes.len() {
            if bytes[i] != b'$' {
                let c = content[i..].chars().next().unwrap();
                subst.push(c);
                i += c.len_utf8();
                continue;
            }
            let at = base + i as u32;
            let (inner, next) = if bytes.get(i + 1) == Some(&b'(') {
                match proverb_syntax::lex::splice_end(bytes, i + 1) {
                    Ok(end) => (content[i + 2..end - 1].trim(), end),
                    Err(end) => (&content[i + 2..end], end),
                }
            } else {
                let len: usize = content[i + 1..]
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .map(char::len_utf8)
                    .sum();
                (&content[i + 1..i + 1 + len], i + 1 + len)
            };
            let span = Span::new(at, base + next as u32);
            if inner.is_empty() {
                self.diags.push(
                    Diagnostic::new(
                        codes::BAD_TEMPLATE,
                        "`$` in a template is followed by a name or by `( .. )`",
                        span,
                        "nothing to place",
                    )
                    .note("`$x` places the value of `x`; `$( e )` places the value of `e`"),
                );
                ok = false;
            } else if !is_identifier(inner) {
                self.diags.push(not_yet(
                    span,
                    &name,
                    "a splice computes a value; this step places only a parameter or a `let`",
                ));
                ok = false;
            } else if !known.contains_key(inner) {
                self.diags.push(Diagnostic::new(
                    codes::BAD_TEMPLATE,
                    format!(
                        "`{inner}` is not a parameter of `{name}` or a `let` before this template"
                    ),
                    span,
                    "nothing of this name to place",
                ));
                ok = false;
            }
            let placeholder = format!("{GENERATED}s{}", splices.len());
            subst.push_str(&placeholder);
            splices.push((placeholder, inner.to_string()));
            i = next;
        }
        if !ok {
            return None;
        }
        let (prefix, suffix) = match cat {
            Category::Expr | Category::Prop => (format!("fn {GENERATED}() {{ ("), ") }"),
            Category::Type => (format!("type {GENERATED} = "), ";"),
            Category::Pat => (format!("fn {GENERATED}() {{ match () {{ "), " => () } }"),
            Category::Item => (String::new(), ""),
        };
        let wrapped = format!("{prefix}{subst}{suffix}");
        let parsed = proverb_syntax::parse(&wrapped);
        if !parsed.diags.is_empty() {
            self.diags.push(
                Diagnostic::new(
                    codes::BAD_TEMPLATE,
                    format!("expected {} in this template", cat.noun()),
                    tok_span,
                    format!("not {}", cat.noun()),
                )
                .note(format!(
                    "a template is parsed as what the type expected of it names; here that is {}",
                    cat.noun()
                ))
                .note(format!("reading it: {}", parsed.diags[0].message)),
            );
            return None;
        }
        // the variables the template declares
        let tree = &parsed.tree;
        let mut binders: HashSet<String> = HashSet::new();
        let mut visit = |n: Node| {
            if n.kind() == Kind::IdentPat
                && let Some(id) = n.child(Kind::Ident)
            {
                let t = id.text(&wrapped);
                let first = t.chars().next().unwrap_or('A');
                if !t.starts_with(GENERATED) && (first.is_lowercase() || first == '_') {
                    binders.insert(t.to_string());
                }
            }
        };
        walk(tree.root(), &mut visit);
        // what to write for each name
        let offset = prefix.len() as u32;
        let end = (prefix.len() + subst.len()) as u32;
        let mut marks: Vec<(u32, u32, Seg)> = Vec::new();
        let mut visit = |n: Node| match n.kind() {
            Kind::IdentPat => {
                if let Some(id) = n.child(Kind::Ident)
                    && binders.contains(id.text(&wrapped))
                {
                    marks.push((
                        id.span().start,
                        id.span().end,
                        Seg::Binder(id.text(&wrapped).into()),
                    ));
                }
            }
            Kind::PathExpr | Kind::PathType => {
                let segs: Vec<Node> = n.children().filter(|c| c.kind() == Kind::PathSeg).collect();
                let Some(id) = segs.first().and_then(|s| s.child(Kind::Ident)) else {
                    return;
                };
                let t = id.text(&wrapped);
                if t.starts_with(GENERATED) {
                    return;
                }
                if segs.len() == 1 && n.kind() == Kind::PathExpr && binders.contains(t) {
                    marks.push((id.span().start, id.span().end, Seg::Binder(t.into())));
                } else if let Some(path) = self.names.path_of(t) {
                    marks.push((id.span().start, id.span().end, Seg::Item(path)));
                }
            }
            _ => {}
        };
        walk(tree.root(), &mut visit);
        marks.retain(|(s, e, _)| *s >= offset && *e <= end);
        marks.sort_by_key(|m| m.0);
        // the template, in parts
        let mut segs = Vec::new();
        let mut at = offset as usize;
        let mut text = String::new();
        let flush_text = |segs: &mut Vec<Seg>, text: &mut String, piece: &str| {
            // a placeholder in the text is a splice
            let mut rest = piece;
            while let Some(p) = rest.find(GENERATED) {
                let (before, after) = rest.split_at(p);
                text.push_str(before);
                let tail = &after[GENERATED.len_utf8()..];
                let digits: String = tail
                    .strip_prefix('s')
                    .unwrap_or("")
                    .chars()
                    .take_while(char::is_ascii_digit)
                    .collect();
                // a name the compiler writes, such as `ꞏtypeof`, is text
                if digits.is_empty() {
                    text.push(GENERATED);
                    rest = tail;
                    continue;
                }
                let index: usize = digits.parse().unwrap_or(0);
                if !text.is_empty() {
                    segs.push(Seg::Text(std::mem::take(text)));
                }
                segs.push(Seg::Splice(splices[index].1.clone()));
                rest = &after[GENERATED.len_utf8() + 1 + digits.len()..];
            }
            text.push_str(rest);
        };
        for (s, e, seg) in marks {
            flush_text(&mut segs, &mut text, &wrapped[at..s as usize]);
            if !text.is_empty() {
                segs.push(Seg::Text(std::mem::take(&mut text)));
            }
            segs.push(seg);
            at = e as usize;
        }
        flush_text(&mut segs, &mut text, &wrapped[at..end as usize]);
        if !text.is_empty() {
            segs.push(Seg::Text(text));
        }
        Some(Template {
            segs,
            span: tok_span,
        })
    }
}

/// Visit a node and everything inside it, in order.
pub fn walk<'t>(node: Node<'t>, visit: &mut impl FnMut(Node<'t>)) {
    visit(node);
    for c in node.children() {
        walk(c, visit);
    }
}

/// Read a template of a macro whose body is ordinary code, once its
/// evaluation has given the template's text: `$x` places the parameter or
/// variable `x`. `vars` are the variables it places, each with the name
/// `Var::new` gave it.
pub fn code_template(
    m: &CodeMacro,
    params: &[Param],
    text: &str,
    vars: &[(String, String)],
    members: &[(String, String)],
    span: Span,
) -> Result<Macro, Vec<Diagnostic>> {
    let mut r = Reader {
        text: "",
        name: m.name.clone(),
        generics: HashSet::new(),
        names: &m.names,
        diags: Vec::new(),
        before_body: None,
        subject: None,
        force: false,
    };
    let mut known: HashMap<String, Option<Category>> = params
        .iter()
        .map(|p| {
            let c = match &p.kind {
                ParamKind::Code(c, _) => Some(*c),
                ParamKind::Lit(_) => None,
            };
            (p.name.clone(), c)
        })
        .collect();
    for (v, _) in vars {
        known.insert(v.clone(), None);
    }
    let t = r
        .template_text(text, span.start, span, m.result, &known)
        .map(|t| with_members(t, members));
    match t {
        Some(t) if r.diags.is_empty() => Ok(Macro {
            name: m.name.clone(),
            name_span: m.name_span,
            generics: Vec::new(),
            result_ty: m.result_ty.clone(),
            result: m.result,
            params: params.to_vec(),
            lets: vars
                .iter()
                .map(|(v, n)| Let {
                    name: v.clone(),
                    init: Init::NewVar(Source::Written(n.clone())),
                })
                .collect(),
            tail: Tail::Template(t),
        }),
        _ => Err(r.diags),
    }
}

/// A template with each member's mark (`code::member_mark`) read as that
/// member.
fn with_members(t: Template, members: &[(String, String)]) -> Template {
    if members.is_empty() {
        return t;
    }
    let mut segs = Vec::new();
    for seg in t.segs {
        let Seg::Text(mut s) = seg else {
            segs.push(seg);
            continue;
        };
        loop {
            let found = members.iter().enumerate().find_map(|(k, (n, o))| {
                let mark = crate::code::member_mark(n, k);
                let mut from = 0;
                // the mark is a whole identifier
                while let Some(at) = s[from..].find(&mark).map(|a| a + from) {
                    let end = at + mark.len();
                    let ident = |c: char| c.is_alphanumeric() || c == '_';
                    let whole = !s[..at].chars().next_back().is_some_and(ident)
                        && !s[end..].chars().next().is_some_and(ident);
                    if whole {
                        return Some((at, end, n.clone(), o.clone()));
                    }
                    from = end;
                }
                None
            });
            let Some((at, end, n, o)) = found else {
                break;
            };
            let rest = s.split_off(end);
            s.truncate(at);
            if !s.is_empty() {
                segs.push(Seg::Text(std::mem::take(&mut s)));
            }
            segs.push(Seg::Member(n, o));
            s = rest;
        }
        if !s.is_empty() {
            segs.push(Seg::Text(s));
        }
    }
    Template { segs, span: t.span }
}

/// The splices of a template's text: where each starts and ends, and what
/// it places (`x` for `$x`, `e` for `$( e )`). A splice that is not closed
/// ends at the end of the text.
pub fn splices(content: &str) -> Vec<(usize, usize, String)> {
    let bytes = content.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'$' {
            i += 1;
            continue;
        }
        let (inner, next) = if bytes.get(i + 1) == Some(&b'(') {
            match proverb_syntax::lex::splice_end(bytes, i + 1) {
                Ok(end) => (content[i + 2..end - 1].trim(), end),
                Err(end) => (&content[i + 2..end], end),
            }
        } else {
            let len: usize = content[i + 1..]
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .map(char::len_utf8)
                .sum();
            (&content[i + 1..i + 1 + len], i + 1 + len)
        };
        out.push((i, next, inner.to_string()));
        i = next;
    }
    out
}
