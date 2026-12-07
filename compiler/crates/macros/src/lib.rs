//! The expansion of macro uses (RFC 0016), before names are resolved.
//!
//! A use of a macro means the code it generates, placed where the use is
//! (`macro.use.expansion`). This crate reads the `macro fn`s of a package,
//! runs each use, and gives each file as it reads once every use is
//! replaced by its code: the expanded text, its parse, and how it maps to
//! the text as written ([`proverb_syntax::Shown`]). The stages after it see
//! ordinary Proverb; their diagnostics are shown in the written text.
//!
//! Expansion is in rounds: code a macro generates may use macros, and those
//! uses are expanded in the next round, up to [`ROUNDS`] of them.
//!
//! What this step of the build does not have yet, and reports where a macro
//! is declared, is listed in `def`. A variable a template declares is given
//! a name no program can write, ending in [`GENERATED`] and a number; a name
//! a template uses that is declared in the macro's module or imported by its
//! file is written as a path from its package.

pub mod code;
pub mod codes;
pub mod decl;
pub mod def;
pub mod literal;
mod names;
pub mod place;

use def::{Category, Def, Init, Lit, Macro, ParamKind, Seg, Source, Tail, Template};
use proverb_syntax::shown::{GENERATED, Piece, Round};
use proverb_syntax::{Diagnostic, Kind, Node, Parsed, Shown, Span};
use std::collections::HashMap;

/// How many rounds of expansion a file may take.
pub const ROUNDS: usize = 32;

/// The names the compiler declares in the module `macros` (`macro.fn`).
pub const MACRO_TYPES: &[&str] = &[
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
    "Expr",
    "Pat",
    "Type",
    "Prop",
    "Var",
    "Error",
    "ConstArray",
    "Literal",
    "Any",
    "Signature",
    "Stmts",
    "Items",
    "Fields",
    "Inits",
    "Variants",
    "Arms",
    "Elems",
    "Params",
    "Args",
    "Generics",
    "Bounds",
];

/// One file of a package, as read and parsed.
pub struct FileIn<'a> {
    pub path: &'a str,
    pub text: &'a str,
    pub parsed: &'a Parsed,
}

/// A file whose text expansion changed.
pub struct FileOut {
    pub text: String,
    pub parsed: Parsed,
    pub shown: Shown,
    /// expansion's errors, in the expanded text
    pub diags: Vec<Diagnostic>,
    /// where uses that failed stood, in the expanded text: what is reported
    /// inside one follows from the error that made it fail
    pub failed: Vec<Span>,
    /// where a field is placed as a member by identity, in the expanded
    /// text, and its struct by package, file and name
    /// (`macro.value.identity`)
    pub members: Vec<(Span, String)>,
}

pub struct PackageOut {
    /// one for each file; `None` for a file expansion left as it was
    pub files: Vec<Option<FileOut>>,
    /// the names of the package's macros
    pub macros: Vec<String>,
}

fn has_macro_syntax(parsed: &Parsed, text: &str) -> bool {
    parsed.tree.all().any(|n| {
        matches!(
            n.kind(),
            Kind::MacroFnItem
                | Kind::MacroItem
                | Kind::MacroCall
                | Kind::MacroType
                | Kind::MacroPat
                | Kind::Template
                | Kind::Attr
                | Kind::DeriveItem
        )
    }) || parsed
        .tree
        .root()
        .children()
        .any(|i| is_macros_import(i, text) || literal::derives(i, text, "Literal"))
}

pub(crate) fn is_macros_import(item: Node, text: &str) -> bool {
    item.kind() == Kind::UseItem
        && item
            .children()
            .find(|c| c.kind() == Kind::Ident)
            .is_some_and(|c| c.text(text) == "macros")
}

/// Expand the uses of macros in the files of one package, reporting a
/// macro with ordinary code as not runnable.
pub fn expand_package(package: &str, files: &[FileIn]) -> PackageOut {
    expand_package_with(package, files, &mut code::NoRunner)
}

/// Expand the uses of macros in the files of one package; `runner` runs
/// the macros whose body is ordinary code.
pub fn expand_package_with(
    package: &str,
    files: &[FileIn],
    runner: &mut dyn code::Runner,
) -> PackageOut {
    let touched: Vec<bool> = files
        .iter()
        .map(|f| has_macro_syntax(f.parsed, f.text))
        .collect();
    if !touched.iter().any(|t| *t) {
        return PackageOut {
            files: files.iter().map(|_| None).collect(),
            macros: Vec::new(),
        };
    }
    // what each module declares
    let mut declared: HashMap<String, Vec<String>> = HashMap::new();
    for f in files {
        let module = names::module_path(package, f.path);
        let names = declared.entry(module).or_default();
        for item in f.parsed.tree.root().children() {
            if let Some(n) = names::item_name(item, f.text) {
                names.push(n.to_string());
            }
        }
    }
    // the macros, read where they are declared
    let mut diags: Vec<Vec<Diagnostic>> = files.iter().map(|_| Vec::new()).collect();
    let mut macros: HashMap<String, (Def, usize, Span)> = HashMap::new();
    let mut order = Vec::new();
    for (i, f) in files.iter().enumerate() {
        if !touched[i] {
            continue;
        }
        let module = names::module_path(package, f.path);
        let names = names::of_file(&module, &declared[&module], f.parsed, f.text);
        for item in f.parsed.tree.root().children() {
            if item.kind() != Kind::MacroFnItem {
                continue;
            }
            // the parser's errors in a macro, which expansion removes
            let span = item.span();
            diags[i].extend(
                f.parsed
                    .diags
                    .iter()
                    .filter(|d| {
                        span.start <= d.primary.span.start && d.primary.span.end <= span.end
                    })
                    .cloned(),
            );
            if item.has_error() {
                continue;
            }
            let read = def::read(item, f.text, &names);
            diags[i].extend(read.diags);
            if proverb_syntax::BANG_FORMS.contains(&read.name.as_str()) {
                diags[i].push(
                    Diagnostic::new(
                        codes::BANG_FORM_NAME,
                        format!("`{}!` is a form of the compiler, not a macro", read.name),
                        read.name_span,
                        "a macro cannot take this name",
                    )
                    .note("the bang forms of `builtin.syntax` are fixed syntax"),
                );
                continue;
            }
            if let Some((_, file, first)) = macros.get(&read.name) {
                let d = Diagnostic::new(
                    codes::DECLARED_TWICE,
                    format!("`{}` is declared twice", read.name),
                    read.name_span,
                    "a second macro of this name",
                );
                let d = if *file == i {
                    d.also(*first, "the first")
                } else {
                    let other = &files[*file];
                    d.related(
                        &proverb_syntax::Source::new(other.path, other.text),
                        *first,
                        "the first",
                    )
                }
                .note("the macros of a package share one set of names");
                diags[i].push(d);
                continue;
            }
            order.push(read.name.clone());
            macros.insert(read.name, (read.def, i, read.name_span));
        }
        if f.text.contains(GENERATED) {
            let at = f.text.find(GENERATED).unwrap() as u32;
            diags[i].push(Diagnostic::new(
                codes::RESERVED_CHARACTER,
                "the character U+A78F, LATIN LETTER SINOLOGICAL DOT, is kept for names macros generate",
                Span::new(at, at + GENERATED.len_utf8() as u32),
                "not allowed in a file that uses macros",
            ));
        }
    }
    // a macro another macro's code calls as a function is ordinary code
    // too, though its body is templates alone (`macro.fn`)
    let mut tried: std::collections::HashSet<String> = Default::default();
    loop {
        let mut called: std::collections::HashSet<String> = Default::default();
        for (d, file, _) in macros.values() {
            let Def::Code(m) = d else {
                continue;
            };
            let text = &files[*file].text[m.span.start as usize..m.span.end as usize];
            let mut word = String::new();
            for c in text.chars() {
                if c.is_alphanumeric() || c == '_' {
                    word.push(c);
                    continue;
                }
                if c == '(' && !word.is_empty() {
                    called.insert(word.clone());
                }
                word.clear();
            }
        }
        let convert: Vec<String> = macros
            .iter()
            .filter(|(n, (d, _, _))| {
                matches!(d, Def::Runs(_)) && called.contains(*n) && !tried.contains(*n)
            })
            .map(|(n, _)| n.clone())
            .collect();
        if convert.is_empty() {
            break;
        }
        for n in convert {
            tried.insert(n.clone());
            let (_, file, at) = macros[&n];
            let f = &files[file];
            let Some(item) = f.parsed.tree.root().children().find(|c| {
                c.kind() == Kind::MacroFnItem
                    && c.span().start <= at.start
                    && at.end <= c.span().end
            }) else {
                continue;
            };
            let module = names::module_path(package, f.path);
            let names = names::of_file(&module, &declared[&module], f.parsed, f.text);
            if let Some(cm) = def::read_code(item, f.text, &names)
                && let Some(entry) = macros.get_mut(&n)
            {
                entry.0 = Def::Code(Box::new(cm));
            }
        }
    }
    // the attributes of parts (`macro.attr`): of a declared type, one of a
    // type on a part, and no macro on a field or a variant
    for (i, f) in files.iter().enumerate() {
        if !touched[i] {
            continue;
        }
        let module = names::module_path(package, f.path);
        let names = names::of_file(&module, &declared[&module], f.parsed, f.text);
        for n in f.parsed.tree.all() {
            if !matches!(
                n.kind(),
                Kind::Field | Kind::Variant | Kind::StructItem | Kind::EnumItem | Kind::FnItem
            ) {
                continue;
            }
            let part = n
                .child(Kind::Ident)
                .map_or(String::new(), |id| id.text(f.text).to_string());
            let mut seen: Vec<String> = Vec::new();
            for a in decl::attrs(n, f.text) {
                let head = a.ty.rsplit("::").next().unwrap_or(&a.ty).to_string();
                if names.path_of(&head).is_none() && !declared[&module].contains(&head) {
                    diags[i].push(
                        Diagnostic::new(
                            codes::ATTR,
                            format!("`{head}` is not declared"),
                            a.span,
                            "the type of this attribute",
                        )
                        .note("an attribute's value is a constant of a declared struct or enum"),
                    );
                } else if seen.contains(&head) {
                    diags[i].push(
                        Diagnostic::new(
                            codes::ATTR,
                            format!("`{part}` already has a `{head}`"),
                            a.span,
                            "a second value of the type",
                        )
                        .note("a part carries at most one value of a type"),
                    );
                } else {
                    seen.push(head);
                }
            }
            if matches!(n.kind(), Kind::Field | Kind::Variant) {
                for a in n.children().filter(|c| c.kind() == Kind::Attr) {
                    let Some(id) = a.children().find(|t| t.kind() == Kind::Ident) else {
                        continue;
                    };
                    if macros.contains_key(id.text(f.text)) {
                        diags[i].push(
                            Diagnostic::new(
                                codes::ATTR,
                                format!("`{}` is a macro, and an attribute on a field is #[attr(..)]", id.text(f.text)),
                                a.span(),
                                "a macro is used on an item",
                            )
                            .note("`#[attr(v)]` attaches a value to a field, variant or parameter, which macros read; it has no other effect"),
                        );
                    }
                }
            }
        }
    }
    // what each module declares as written, for collisions
    // (`macro.collision`)
    let mut written: HashMap<String, Written> = HashMap::new();
    for f in files {
        let module = names::module_path(package, f.path);
        let (items, members) = decl::names_of(f.text);
        let w = written.entry(module).or_default();
        w.items.extend(items.into_iter().map(|(n, _)| n));
        w.members
            .extend(members.into_iter().map(|(t, n, _)| (t, n)));
    }
    // the derive macros of the package's traits (`macro.derive`)
    let mut traits: std::collections::HashSet<String> = Default::default();
    for f in files {
        for item in f.parsed.tree.root().children() {
            if item.kind() == Kind::TraitItem
                && let Some(n) = names::item_name(item, f.text)
            {
                traits.insert(n.to_string());
            }
        }
    }
    // the types declared `Literal` (`macro.literal`), and what is wrong
    // with them
    let mut literals = literal::Literals::default();
    for f in files {
        literals.read(f.parsed.tree.root(), f.text);
    }
    for (i, f) in files.iter().enumerate() {
        for item in f.parsed.tree.root().children() {
            if !literal::derives(item, f.text, "Literal") {
                continue;
            }
            let Some(d) = decl::of_item(item, f.text) else {
                continue;
            };
            let parts: Vec<&decl::Part> = if d.kind == "Enum" {
                d.parts.iter().flat_map(|v| &v.parts).collect()
            } else {
                d.parts.iter().collect()
            };
            for p in parts {
                if let Some(t) = literals.not_member(&p.ty) {
                    diags[i].push(
                        Diagnostic::new(
                            codes::LITERAL,
                            format!("`{t}` is not `Literal`, so `{}` cannot be", d.name),
                            p.ty_span,
                            "not a member of `Literal`",
                        )
                        .note("`Literal` holds `bool`, the integer types, `str`, `()`, tuples, `Option` and `ConstArray` of members, and structs and enums that declare it with members as fields"),
                    );
                }
            }
        }
    }
    // a parameter given as a literal is of a `Literal` type
    for (def, file, _) in macros.values_mut() {
        let Def::Code(m) = def else {
            continue;
        };
        let bad = m.params.iter().find_map(|p| match &p.kind {
            ParamKind::Lit(Lit::Named(t)) => literals
                .not_member(t)
                .map(|n| (p.name.clone(), t.clone(), n)),
            _ => None,
        });
        if let Some((p, whole, t)) = bad {
            // a struct of the package is meant as options or a literal; any
            // other type is not a parameter type at all
            let message = if names::is_identifier(whole.trim()) {
                format!("`{t}` is not `Literal`, so `{}` cannot take `{p}`", m.name)
            } else {
                format!(
                    "a macro parameter cannot have type `{whole}`: it is neither code nor `Literal`"
                )
            };
            diags[*file].push(
                Diagnostic::new(codes::LITERAL, message, m.name_span, "this macro")
                .note("a macro's parameter after its subject is code, a `Literal` type, or a `ConstArray` of either; its options are a `Literal` struct"),
            );
            *def = Def::Reported;
        }
    }
    let mut derives: HashMap<String, (String, Span)> = HashMap::new();
    let mut derive_file: HashMap<String, usize> = HashMap::new();
    for (i, f) in files.iter().enumerate() {
        for item in f.parsed.tree.root().children() {
            if item.kind() != Kind::DeriveItem || item.has_error() {
                continue;
            }
            let Some(tr) = item.children().find(|c| c.kind() == Kind::PathType) else {
                continue;
            };
            let Some(m) = item.children().filter(|c| c.kind() == Kind::Ident).nth(1) else {
                continue;
            };
            let (tr_name, m_name) = (
                tr.text(f.text).trim().to_string(),
                m.text(f.text).to_string(),
            );
            let mut error = |msg: String, at: Span, label: &str| {
                diags[i].push(Diagnostic::new(codes::DERIVE, msg, at, label.to_string()));
            };
            if !traits.contains(&tr_name) {
                error(
                    format!(
                        "`derive {tr_name}` is written in the package that declares `{tr_name}`"
                    ),
                    tr.span(),
                    "not a trait of this package",
                );
                continue;
            }
            if let Some((other, at)) = derives.get(&tr_name) {
                let d = Diagnostic::new(
                    codes::DERIVE,
                    format!(
                        "`{tr_name}` already has a derive macro, `{other}`; `{m_name}` is a second"
                    ),
                    item.span(),
                    "a second derive macro",
                )
                .note("a trait has at most one derive macro");
                let d = if derive_file.get(&tr_name) == Some(&i) {
                    d.also(*at, "the first")
                } else {
                    d
                };
                diags[i].push(d);
                continue;
            }
            match macros.get(&m_name) {
                Some((Def::Code(cm), _, _)) => {
                    if cm.subject.is_none() || cm.gives_trait.as_deref() != Some(tr_name.as_str()) {
                        let s = cm.subject.as_ref().and_then(|s| s.ty_param.clone());
                        error(
                            format!(
                                "`{m_name}` does not give TraitImpl<{}, {tr_name}>",
                                s.unwrap_or_else(|| "S".into())
                            ),
                            m.span(),
                            "the derive macro of a trait implements it for the item",
                        );
                        continue;
                    }
                }
                // reported where it is declared: derives of the trait go
                // with no more said
                Some((Def::Reported, _, _)) => {}
                _ => {
                    error(
                        format!("`{m_name}` is not a macro of this package that runs on an item"),
                        m.span(),
                        "not a derive macro",
                    );
                    continue;
                }
            }
            derive_file.insert(tr_name.clone(), i);
            derives.insert(tr_name, (m_name, item.span()));
        }
    }
    // macros with ordinary code: the code package, checked once the
    // macros whose code needs names other macros generate have waited for
    // them (`macro.ready`)
    let mut package_code: Option<code::CodePackage> = None;
    let mut ready = false;
    let mut blocked: Option<String> = None;
    // the declarations macros generated, as files beside the package's
    let mut extra: Vec<(String, String, Parsed)> = Vec::new();
    if macros.values().any(|(d, _, _)| matches!(d, Def::Code(_))) {
        if runner.runs() {
            // each macro that waits, and the names it needs
            let mut waiting: HashMap<String, Vec<String>> = HashMap::new();
            // the other items whose code names what is not declared, which
            // wait with the macros that call them, and the names they need
            let mut helpers: HashMap<String, Vec<String>> = HashMap::new();
            let mut tried_extra: Option<Vec<String>> = None;
            let mut tries = 0;
            let (pkg, found) = loop {
                tries += 1;
                let mut trial = macros.clone();
                for n in waiting.keys() {
                    if let Some((d, _, _)) = trial.get_mut(n) {
                        *d = Def::Reported;
                    }
                }
                // a file with what the macros of its uses generated after
                // it, in its scope as expansion will put them
                let all: Vec<FileIn> = files
                    .iter()
                    .enumerate()
                    .map(|(i, f)| match extra.iter().find(|(p, _, _)| *p == f.path) {
                        Some((_, text, parsed)) if i < files.len() => FileIn {
                            path: f.path,
                            text,
                            parsed,
                        },
                        _ => FileIn {
                            path: f.path,
                            text: f.text,
                            parsed: f.parsed,
                        },
                    })
                    .collect();
                let held: std::collections::HashSet<String> = helpers.keys().cloned().collect();
                let pkg = code::package(package, &all, &trial, &held);
                let found: Vec<(usize, Diagnostic)> = runner
                    .prepare(package, &pkg)
                    .into_iter()
                    .map(|(fi, d)| (fi, macro_code_rule(d)))
                    .collect();
                // a macro whose code names what is not declared waits, and
                // so does an item that does, with the macros that call it
                let mut more = false;
                for (fi, d) in &found {
                    let Some(name) = missing_name(d) else {
                        continue;
                    };
                    // what a waiting item needs, a macro calling it needs
                    let needed = helpers
                        .get(&name)
                        .cloned()
                        .unwrap_or_else(|| vec![name.clone()]);
                    let Some(span) = pkg.written(*fi, d.primary.span) else {
                        continue;
                    };
                    let mut in_macro = false;
                    for (n, (def, file, _)) in &trial {
                        if let Def::Code(m) = def
                            && *file == *fi
                            && m.span.start <= span.start
                            && span.end <= m.span.end
                        {
                            let needs = waiting.entry(n.clone()).or_default();
                            for x in &needed {
                                if !needs.contains(x) {
                                    needs.push(x.clone());
                                }
                            }
                            in_macro = true;
                            more = true;
                        }
                    }
                    if !in_macro && *fi < files.len() {
                        let f = &files[*fi];
                        for item in f.parsed.tree.root().children() {
                            let s = item.span();
                            if s.start <= span.start
                                && span.end <= s.end
                                && let Some(owner) = names::item_name(item, f.text)
                            {
                                let needs = helpers.entry(owner.to_string()).or_default();
                                if !needs.contains(&name) {
                                    needs.push(name.clone());
                                    more = true;
                                }
                            }
                        }
                    }
                }
                if more {
                    continue;
                }
                if waiting.is_empty() || tries > ROUNDS {
                    break (pkg, found);
                }
                // the others run, and what they generate is declared for
                // the next try of those that wait
                let mut generated = Vec::new();
                for (i, f) in files.iter().enumerate() {
                    if !touched[i] {
                        continue;
                    }
                    let defs: Vec<&Macro> = Vec::new();
                    let ctx = CodeCtx {
                        package: &pkg,
                        runner: &mut *runner,
                        ready: found.is_empty(),
                        blocked: None,
                    };
                    let out = expand_file(
                        package,
                        f,
                        &trial,
                        &defs,
                        Vec::new(),
                        Some(ctx),
                        (&derives, &traits, &literals),
                        written.get(&names::module_path(package, f.path)),
                    );
                    let made = code::generated_items(f.text, &out.text);
                    if !made.is_empty() {
                        generated.push((f.path.to_string(), format!("{}\n{made}", f.text)));
                    }
                }
                let texts: Vec<String> = generated.iter().map(|(_, t)| t.clone()).collect();
                if tried_extra.as_ref() == Some(&texts) {
                    // nothing new: those that wait cannot run
                    break (pkg, found);
                }
                tried_extra = Some(texts);
                helpers.clear();
                extra = generated
                    .into_iter()
                    .map(|(p, t)| {
                        let parsed = proverb_syntax::parse(&t);
                        (p, t, parsed)
                    })
                    .collect();
                waiting.clear();
            };
            for (n, needs) in &waiting {
                if let Some((def, file, _)) = macros.get_mut(n) {
                    if let Def::Code(m) = def {
                        // a name of the `macros` library this compiler does
                        // not declare yet is a gap, not a wait
                        let unbuilt: Vec<&String> = needs
                            .iter()
                            .filter(|x| code::LIBRARY.contains(&x.as_str()))
                            .collect();
                        if let Some(x) = unbuilt.first() {
                            diags[*file].push(not_built(
                                m.name_span,
                                n,
                                &format!("its code uses `{x}` of the `macros` library"),
                            ));
                            *def = Def::Reported;
                            continue;
                        }
                        diags[*file].push(
                            Diagnostic::new(
                                codes::NOT_READY,
                                format!("`{n}` cannot run: it needs {}", needs.join(", ")),
                                m.name_span,
                                "its code names what no macro that can run generates",
                            )
                            .note("a macro's code may use a name another macro generates, once a macro that can run generates it"),
                        );
                    }
                    *def = Def::Reported;
                }
            }
            for (fi, d) in &pkg.diags {
                if *fi < diags.len() {
                    diags[*fi].push(d.clone());
                }
            }
            ready = found.is_empty();
            // what stops macro code that is not in a macro: reported as
            // written by the stages after expansion, and named at uses
            blocked = found.iter().find_map(|(fi, d)| {
                if *fi >= files.len() {
                    return Some(format!("{} (in what a macro generated)", d.message));
                }
                let span = pkg.written(*fi, d.primary.span)?;
                if span.start as usize > files[*fi].text.len() {
                    return Some(format!("{} (in what a macro generated)", d.message));
                }
                let inside = macros.values().any(|(def, file, _)| {
                    matches!(def, Def::Code(m) if *file == *fi
                        && m.span.start <= span.start && span.end <= m.span.end)
                });
                (!inside).then(|| {
                    let line = files[*fi].text[..span.start as usize]
                        .lines()
                        .count()
                        .max(1);
                    format!("{} ({}:{line})", d.message, files[*fi].path)
                })
            });
            for (fi, mut d) in found {
                // only what is said inside a macro: the rest of the
                // package is checked, and reported, as written
                if fi >= files.len() {
                    continue;
                }
                let Some(span) = pkg.written(fi, d.primary.span) else {
                    continue;
                };
                let inside = macros.values().any(|(def, file, _)| {
                    matches!(def, Def::Code(m) if *file == fi
                        && m.span.start <= span.start && span.end <= m.span.end)
                });
                if inside {
                    d.primary.span = span;
                    for l in &mut d.secondary {
                        l.span = pkg.written(fi, l.span).unwrap_or(span);
                    }
                    diags[fi].push(d);
                }
            }
            if ready {
                for (def, file, _) in macros.values_mut() {
                    let Def::Code(m) = def else { continue };
                    if let Err(f) = runner.eligible(&m.name) {
                        let mut d =
                            Diagnostic::new(codes::INELIGIBLE, f.message, m.name_span, f.label);
                        for n in f.notes {
                            d = d.note(n);
                        }
                        diags[*file].push(d);
                        *def = Def::Reported;
                    }
                }
            }
            package_code = Some(pkg);
        } else {
            for (def, file, _) in macros.values_mut() {
                if let Def::Code(m) = def {
                    diags[*file].extend(std::mem::take(&mut m.not_yet));
                    *def = Def::Reported;
                }
            }
        }
    }
    let mut out = Vec::new();
    for (i, f) in files.iter().enumerate() {
        if !touched[i] {
            out.push(None);
            continue;
        }
        let defs: Vec<&Macro> = order
            .iter()
            .filter_map(|n| match macros.get(n) {
                Some((Def::Runs(m), file, _)) if *file == i => Some(m),
                _ => None,
            })
            .collect();
        let code = package_code.as_ref().map(|p| CodeCtx {
            package: p,
            runner: &mut *runner,
            ready,
            blocked: blocked.clone(),
        });
        out.push(Some(expand_file(
            package,
            f,
            &macros,
            &defs,
            std::mem::take(&mut diags[i]),
            code,
            (&derives, &traits, &literals),
            written.get(&names::module_path(package, f.path)),
        )));
    }
    PackageOut {
        files: out,
        macros: order,
    }
}

/// What a use of a macro is placed as.
fn position(kind: Kind) -> Category {
    match kind {
        Kind::MacroCall | Kind::TemplateExpr => Category::Expr,
        Kind::MacroType => Category::Type,
        Kind::MacroPat => Category::Pat,
        _ => Category::Item,
    }
}

/// Text that stands where a use failed. It parses in the use's position and
/// names nothing, so the stages after expansion have nothing to report in
/// it.
fn failed_text(p: Category) -> String {
    match p {
        Category::Expr | Category::Type | Category::Prop => format!("{GENERATED}failed"),
        Category::Pat => "_".to_string(),
        Category::Item => String::new(),
    }
}

/// Text of the same length with nothing in it but its line breaks.
pub(crate) fn blank(text: &str) -> String {
    text.chars()
        .flat_map(|c| {
            let n = if c == '\n' { 0 } else { c.len_utf8() };
            std::iter::repeat_n(' ', n).chain((c == '\n').then_some('\n'))
        })
        .collect()
}

/// What replaces a part of the text in a round.
struct Edit {
    span: Span,
    text: String,
    /// copies of the text before, inside `text`: (start in `text`, from)
    copies: Vec<(usize, Span)>,
    /// the macro whose code it is; `None` for text blanked or for a failure
    by: Option<String>,
    failed: bool,
    blanked: bool,
    /// declarations its code names, to be imported into the file
    items: Vec<String>,
    /// parts of `text` that come from a template: (from, to, the template)
    marks: Vec<(usize, usize, Span)>,
    /// parts of the code shown elsewhere with a note of their own: (start
    /// and end in `text`, where it is shown, the note)
    notes: Vec<(usize, usize, Span, String)>,
    /// for a use checked as a call: the function, and the arguments in the
    /// order of its parameters, by their nodes, each an expression
    call: Option<(String, Vec<u32>)>,
    /// members placed by identity: (start, end in `text`, their struct)
    members: Vec<(usize, usize, String)>,
}

/// What runs the macros with ordinary code, for one file.
struct CodeCtx<'a> {
    package: &'a code::CodePackage,
    runner: &'a mut dyn code::Runner,
    /// whether every stage accepts the code package
    ready: bool,
    /// the first error in code macros need that is not in a macro
    blocked: Option<String>,
}

/// The names a module declares: its items, and the functions of each
/// type's inherent implementations.
#[derive(Default)]
struct Written {
    items: std::collections::HashSet<String>,
    members: std::collections::HashSet<(String, String)>,
}

struct State<'a> {
    macros: &'a HashMap<String, (Def, usize, Span)>,
    /// what the module of the file declares as written
    written: &'a Written,
    /// what the uses of this file generated so far
    generated: Written,
    /// what the last use evaluated required (`macro.require`)
    requires: Vec<code::Requirement>,
    /// the checks of those requirements: where each is in the code, where
    /// it is shown, and what is said
    marks: Vec<(usize, usize, Span, String)>,
    code: Option<CodeCtx<'a>>,
    /// the template each macro with ordinary code gave, by its text: uses
    /// whose evaluation gives the same code share one reading of it
    made: HashMap<(String, String), Macro>,
    /// how many uses have been expanded in the file: each gives the
    /// variables of its templates names of their own
    uses: usize,
    /// each macro's summary, from its definition check
    summaries: HashMap<String, Option<Vec<(String, bool)>>>,
    /// the package's `Literal` types
    literals: &'a literal::Literals,
    /// the package and path of the file, which name its declarations
    file: String,
}

#[allow(clippy::too_many_arguments)]
fn expand_file<'a>(
    package: &str,
    f: &FileIn,
    macros: &'a HashMap<String, (Def, usize, Span)>,
    defs: &[&Macro],
    mut diags: Vec<Diagnostic>,
    code: Option<CodeCtx<'a>>,
    (derives, traits, literals): (
        &HashMap<String, (String, Span)>,
        &std::collections::HashSet<String>,
        &'a literal::Literals,
    ),
    written: Option<&'a Written>,
) -> FileOut {
    static EMPTY: std::sync::OnceLock<Written> = std::sync::OnceLock::new();
    let mut state = State {
        macros,
        written: written.unwrap_or_else(|| EMPTY.get_or_init(Written::default)),
        generated: Written::default(),
        requires: Vec::new(),
        marks: Vec::new(),
        code,
        made: HashMap::new(),
        uses: 0,
        summaries: HashMap::new(),
        literals,
        file: format!("{package}/{}", f.path),
    };
    let mut text = f.text.to_string();
    let mut parsed = f.parsed.clone();
    let mut rounds: Vec<Round> = Vec::new();
    let mut failed: Vec<Span> = Vec::new();
    // members placed by identity, in the text so far
    let mut members: Vec<(Span, String)> = Vec::new();
    let mut imported: std::collections::HashSet<String> = Default::default();
    for round_no in 0..=ROUNDS {
        let mut import_from: Vec<Span> = Vec::new();
        let mut edits: Vec<Edit> = Vec::new();
        for n in parsed.tree.root().children() {
            if round_no == 0
                && (n.kind() == Kind::MacroFnItem
                    || n.kind() == Kind::DeriveItem
                    || is_macros_import(n, &text))
            {
                if n.kind() == Kind::UseItem {
                    check_import(n, &text, &mut diags);
                }
                edits.push(Edit {
                    span: n.span(),
                    text: blank(n.text(&text)),
                    copies: vec![(0, n.span())],
                    by: None,
                    failed: false,
                    blanked: true,
                    items: Vec::new(),
                    members: Vec::new(),
                    marks: Vec::new(),
                    notes: Vec::new(),
                    call: None,
                });
            }
        }
        // each macro's template, to be checked where it is declared
        if round_no == 0 {
            for m in defs {
                let (text, marks, _) = definition(m);
                edits.push(Edit {
                    span: Span::at(f.text.len() as u32),
                    text,
                    copies: Vec::new(),
                    by: Some(format!("@{}", m.name)),
                    failed: false,
                    blanked: false,
                    items: Vec::new(),
                    members: Vec::new(),
                    marks,
                    notes: Vec::new(),
                    call: None,
                });
            }
        }
        let uses: Vec<Node> = {
            let mut v = Vec::new();
            let mut skip_until = 0u32;
            for n in parsed.tree.all() {
                if n.index() < skip_until {
                    continue;
                }
                match n.kind() {
                    Kind::MacroFnItem if round_no == 0 => skip_until = n.end_index(),
                    Kind::MacroCall
                    | Kind::MacroType
                    | Kind::MacroPat
                    | Kind::MacroItem
                    | Kind::TemplateExpr => {
                        v.push(n);
                        skip_until = n.end_index();
                    }
                    _ => {}
                }
            }
            v
        };
        // macros used as attributes, one attribute of an item a round, once
        // the uses inside the item are expanded
        // a macro reported where it is declared is not run, and its use
        // goes with no more said
        let is_attribute_macro = |n: &str| {
            matches!(state.macros.get(n), Some((Def::Code(m), _, _)) if m.subject.is_some())
                || matches!(state.macros.get(n), Some((Def::Reported, _, _)))
        };
        for item in parsed.tree.root().children() {
            if item.kind() == Kind::MacroFnItem {
                continue;
            }
            let attrs = decl::macro_attrs(item, &text, &is_attribute_macro);
            // a macro attribute, else a derived trait with a derive macro;
            // what goes is the attribute, or the trait's entry in the list
            let mut first = attrs.first().map(|(n, a)| (n.clone(), *a, *a));
            let mut derived = None;
            if first.is_none() {
                for (tr, at, remove) in decl::derive_entries(item, &text) {
                    if let Some((m, _)) = derives.get(&tr) {
                        first = Some((m.clone(), at, remove));
                        derived = Some(tr);
                        break;
                    }
                    if traits.contains(&tr) {
                        diags.push(
                            Diagnostic::new(
                                codes::DERIVE,
                                format!("`{tr}` cannot be derived: it has no derive macro"),
                                at,
                                "no macro derives it",
                            )
                            .help(format!(
                                "write `derive {tr} using m;` beside the trait, with a macro `m` that gives `TraitImpl<S, {tr}>`"
                            )),
                        );
                        first = Some((String::new(), at, remove));
                        break;
                    }
                }
            }
            // `Literal` is the compiler's to derive: it is checked above
            // and means nothing past expansion
            if first.is_none()
                && let Some((_, _, remove)) = decl::derive_entries(item, &text)
                    .into_iter()
                    .find(|(n, _, _)| n == "Literal")
            {
                edits.push(Edit {
                    span: remove,
                    text: blank(&text[remove.start as usize..remove.end as usize]),
                    copies: vec![(0, remove)],
                    by: None,
                    failed: false,
                    blanked: true,
                    items: Vec::new(),
                    members: Vec::new(),
                    marks: Vec::new(),
                    notes: Vec::new(),
                    call: None,
                });
                continue;
            }
            let Some((name, attr, remove)) = first else {
                continue;
            };
            let (name, attr) = (&name, &attr);
            let span = item.span();
            if uses
                .iter()
                .any(|u| span.start <= u.span().start && u.span().end <= span.end)
            {
                continue;
            }
            match state.expand_attribute(item, name, *attr, remove, derived.as_deref(), &text) {
                Ok(e) => edits.push(e),
                Err(d) => {
                    // a use that fails has no effect but its error
                    if let Some(d) = d {
                        diags.push(d);
                    }
                    edits.push(Edit {
                        span: remove,
                        text: blank(&text[remove.start as usize..remove.end as usize]),
                        copies: vec![(0, remove)],
                        by: None,
                        failed: false,
                        blanked: true,
                        items: Vec::new(),
                        members: Vec::new(),
                        marks: Vec::new(),
                        notes: Vec::new(),
                        call: None,
                    });
                }
            }
        }
        if uses.is_empty() && edits.is_empty() {
            break;
        }
        for u in uses {
            let pos = position(u.kind());
            let span = u.span();
            let fail = |diags: &mut Vec<Diagnostic>, d: Option<Diagnostic>| {
                if let Some(d) = d {
                    diags.push(d);
                }
                Edit {
                    span,
                    text: failed_text(pos),
                    copies: Vec::new(),
                    by: None,
                    failed: true,
                    blanked: false,
                    items: Vec::new(),
                    members: Vec::new(),
                    marks: Vec::new(),
                    notes: Vec::new(),
                    call: None,
                }
            };
            if u.kind() == Kind::TemplateExpr {
                let d = Diagnostic::new(
                    codes::BAD_TEMPLATE,
                    "a template is written only in a macro",
                    span,
                    "not in the body of a `macro fn`",
                )
                .note("code between backticks is a template: code a macro generates");
                edits.push(fail(&mut diags, Some(d)));
                continue;
            }
            if round_no == ROUNDS {
                let d = Diagnostic::new(
                    codes::TOO_DEEP,
                    format!("macros generate uses of macros more than {ROUNDS} levels deep"),
                    span,
                    "still a use after that many expansions",
                )
                .note("a macro whose code uses the macro itself never stops expanding");
                edits.push(fail(&mut diags, Some(d)));
                continue;
            }
            // the parser's errors in the use stand for it
            if u.has_error()
                || parsed
                    .diags
                    .iter()
                    .any(|d| span.start <= d.primary.span.start && d.primary.span.start < span.end)
            {
                edits.push(fail(&mut diags, None));
                continue;
            }
            match state.expand_use(u, &text, pos) {
                Ok(e) => edits.push(e),
                Err(d) => edits.push(fail(&mut diags, d)),
            }
        }
        // the declarations the code names, imported once into the file
        let mut imports = String::new();
        let mut first_use: Option<(Span, Option<String>)> = None;
        for e in &edits {
            for path in &e.items {
                if imported.insert(path.clone()) {
                    let name = path.rsplit("::").next().unwrap_or(path);
                    imports.push_str(&format!(
                        "\nuse {path} as {name}{GENERATED}d{};",
                        alias_number(path)
                    ));
                    first_use.get_or_insert((e.span, e.by.clone()));
                }
            }
        }
        if let Some((span, by)) = first_use {
            let end = text.len() as u32;
            edits.push(Edit {
                span: Span::at(end),
                text: imports,
                copies: Vec::new(),
                by,
                failed: false,
                blanked: false,
                items: Vec::new(),
                members: Vec::new(),
                marks: Vec::new(),
                notes: Vec::new(),
                call: None,
            });
            // shown at the use that needed it
            import_from.push(span);
        }
        edits.sort_by_key(|e| (e.span.start, e.span.end));
        // the round's text and its pieces
        let mut out = String::with_capacity(text.len() * 2);
        let mut pieces = Vec::new();
        let mut fresh: Vec<(Span, String)> = Vec::new();
        let mut at = 0usize;
        let copy = |out: &mut String, pieces: &mut Vec<Piece>, from: usize, to: usize| {
            if to > from {
                let start = out.len() as u32;
                out.push_str(&text[from..to]);
                pieces.push(Piece {
                    at: Span::new(start, out.len() as u32),
                    from: Span::new(from as u32, to as u32),
                    exact: true,
                    generated_by: None,
                });
            }
        };
        let mut starts: Vec<usize> = Vec::with_capacity(edits.len());
        for e in &edits {
            copy(&mut out, &mut pieces, at, e.span.start as usize);
            let start = out.len();
            starts.push(start);
            out.push_str(&e.text);
            let here = Span::new(start as u32, out.len() as u32);
            if e.blanked {
                pieces.push(Piece {
                    at: here,
                    from: e.span,
                    exact: true,
                    generated_by: None,
                });
            } else if let Some(name) = e.by.as_deref().filter(|b| b.starts_with('@')) {
                // a definition check: shown at the macro, and its templates
                // where they are written
                let m = defs
                    .iter()
                    .find(|m| m.name == name[1..])
                    .expect("its macro");
                pieces.push(Piece {
                    at: here,
                    from: m.name_span,
                    exact: false,
                    generated_by: e.by.clone(),
                });
                for (a, b, from) in &e.marks {
                    pieces.push(Piece {
                        at: Span::new((start + a) as u32, (start + b) as u32),
                        from: *from,
                        exact: false,
                        generated_by: e.by.clone(),
                    });
                }
            } else if e.span.start as usize == text.len()
                && e.span.end == e.span.start
                && !import_from.is_empty()
            {
                let from = import_from.pop().unwrap();
                pieces.push(Piece {
                    at: here,
                    from,
                    exact: false,
                    generated_by: e.by.clone(),
                });
            } else {
                pieces.push(Piece {
                    at: here,
                    from: e.span,
                    exact: false,
                    generated_by: e.by.clone(),
                });
                for (offset, from) in &e.copies {
                    let s = (start + offset) as u32;
                    pieces.push(Piece {
                        at: Span::new(s, s + (from.end - from.start)),
                        from: *from,
                        exact: true,
                        generated_by: None,
                    });
                }
                for (a, z, from, note) in &e.notes {
                    pieces.push(Piece {
                        at: Span::new((start + a) as u32, (start + z) as u32),
                        from: *from,
                        exact: false,
                        generated_by: Some(note.clone()),
                    });
                }
            }
            if e.failed {
                failed.push(here);
            }
            fresh.extend(e.members.iter().map(|(a, z, owner)| {
                (
                    Span::new((start + a) as u32, (start + z) as u32),
                    owner.clone(),
                )
            }));
            at = e.span.end as usize;
        }
        copy(&mut out, &mut pieces, at, text.len());
        let round = Round { pieces };
        for d in &mut diags {
            forward(&round, d);
        }
        for (s, _) in &mut members {
            *s = round.forward(*s);
        }
        members.append(&mut fresh);
        for s in &mut failed {
            if !edits
                .iter()
                .any(|e| e.failed && round.forward(e.span) == *s)
            {
                *s = round.forward(*s);
            }
        }
        // the new tree: the old one with each replaced node's elements
        // replaced by those of its code, parsed alone; the whole file again
        // only if some code does not parse alone
        let spliced = splice_round(&parsed, &edits, &starts, &round, text.len() as u32);
        // when asked (the tests ask), the splice is held to a parse of the
        // whole text; no build pays for it otherwise
        if let Some(p) = &spliced
            && verify_splices()
        {
            let whole = proverb_syntax::parse(&out);
            assert_eq!(
                p.tree.dump(&out),
                whole.tree.dump(&out),
                "a spliced tree differs from the parse of its text"
            );
        }
        parsed = spliced.unwrap_or_else(|| proverb_syntax::parse(&out));
        rounds.push(round);
        text = out;
    }
    FileOut {
        text,
        parsed,
        shown: Shown {
            text: f.text.to_string(),
            rounds,
        },
        diags,
        failed,
        members,
    }
}

/// Whether to compare each spliced tree with a parse of its text:
/// `PROVERB_VERIFY_SPLICES` set, as the tests of this crate set it.
fn verify_splices() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("PROVERB_VERIFY_SPLICES").is_some())
}

/// The parse of the text a round made, from the parse of the text before:
/// each node an edit replaced is replaced by the parse of its new code, and
/// everything else moves. `None` when some code does not parse on its own.
fn splice_round(
    parsed: &Parsed,
    edits: &[Edit],
    starts: &[usize],
    round: &Round,
    old_len: u32,
) -> Option<Parsed> {
    use proverb_syntax::tree::Splice;
    let n = parsed.tree.len() as u32;
    // the nodes edits replace, by their spans
    // in the order of the tree, which is the order of their starts
    let mut nodes: Vec<(u32, u32, u32, u32, Kind)> = Vec::new();
    let mut skip_until = 0u32;
    for node in parsed.tree.all() {
        if node.index() < skip_until {
            continue;
        }
        if matches!(
            node.kind(),
            Kind::MacroFnItem
                | Kind::MacroItem
                | Kind::MacroCall
                | Kind::MacroType
                | Kind::MacroPat
                | Kind::TemplateExpr
                | Kind::UseItem
        ) {
            let s = node.span();
            nodes.push((s.start, s.end, node.index(), node.end_index(), node.kind()));
            if node.kind() != Kind::UseItem {
                skip_until = node.end_index();
            }
        }
    }
    // every piece of code of the round, parsed at once: each in a wrapper
    // of its own that reads it as what its position is
    let mut batch = String::new();
    // for each edit: where its code is in the batch, or that it adds
    // declarations (parsed alone), or that it removes a node
    enum Code {
        Remove,
        Call,
        At(u32, u32),
        Items,
    }
    let mut codes = Vec::with_capacity(edits.len());
    for (k, e) in edits.iter().enumerate() {
        if e.span.start == old_len && e.span.end == old_len {
            codes.push(Code::Items);
            continue;
        }
        let (_, _, kind) = find_node(&nodes, e.span)?;
        if e.call.is_some() {
            codes.push(Code::Call);
            continue;
        }
        if e.blanked || e.text.is_empty() {
            codes.push(Code::Remove);
            continue;
        }
        let (prefix, suffix) = match position(kind) {
            Category::Type => (format!("type {GENERATED}{k} = "), ";\n"),
            Category::Pat => (
                format!("fn {GENERATED}{k}() {{ match () {{ "),
                " => () } }\n",
            ),
            Category::Expr | Category::Prop => (format!("fn {GENERATED}{k}() {{ "), " }\n"),
            Category::Item => return None,
        };
        batch.push_str(&prefix);
        let at = batch.len() as u32;
        batch.push_str(&e.text);
        codes.push(Code::At(at, batch.len() as u32));
        batch.push_str(suffix);
    }
    let parsed_batch = proverb_syntax::parse(&batch);
    if !parsed_batch.diags.is_empty() {
        return None;
    }
    // the node that is exactly each piece of code: found walking the batch
    // once, as the pieces are in its order
    struct Walk(u32);
    impl Walk {
        fn next(&mut self, tree: &proverb_syntax::Tree, a: u32, b: u32) -> Option<u32> {
            while (self.0 as usize) < tree.len() {
                let x = tree.node(self.0);
                self.0 += 1;
                if !x.is_token()
                    && x.span().start == a
                    && x.span().end == b
                    && !matches!(x.kind(), Kind::ExprStmt | Kind::Block)
                {
                    return Some(x.index());
                }
            }
            None
        }
    }
    let mut exact = Walk(0);
    let find = |span: Span| find_node(&nodes, span);
    let mut splices = Vec::with_capacity(edits.len());
    for ((e, &start), code) in edits.iter().zip(starts).zip(codes) {
        let at = start as u32;
        let len = e.text.len() as u32;
        match code {
            Code::Items => {
                let p = proverb_syntax::parse(&e.text);
                if !p.diags.is_empty() {
                    return None;
                }
                splices.push(Splice {
                    from: n,
                    to: n,
                    span: e.span,
                    at,
                    len,
                    elems: p.tree.items(0),
                });
            }
            Code::Call => {
                let (from, to, _) = find(e.span)?;
                let (name, args) = e.call.as_ref().expect("a call");
                let elems = parsed.tree.call_part(name, args);
                splices.push(Splice {
                    from,
                    to,
                    span: e.span,
                    at,
                    len,
                    elems,
                });
            }
            Code::Remove => {
                let (from, to, _) = find(e.span)?;
                splices.push(Splice {
                    from,
                    to,
                    span: e.span,
                    at,
                    len,
                    elems: Vec::new(),
                });
            }
            Code::At(a, b) => {
                let (from, to, _) = find(e.span)?;
                let node = exact.next(&parsed_batch.tree, a, b)?;
                let elems = parsed_batch.tree.part(node, a);
                splices.push(Splice {
                    from,
                    to,
                    span: e.span,
                    at,
                    len,
                    elems,
                });
            }
        }
    }
    let tree = parsed.tree.splice(&splices);
    let mut diags = parsed.diags.clone();
    for d in &mut diags {
        forward(round, d);
    }
    let comments = parsed.comments.iter().map(|c| round.forward(*c)).collect();
    Some(Parsed {
        tree,
        diags,
        comments,
    })
}

fn find_node(nodes: &[(u32, u32, u32, u32, Kind)], span: Span) -> Option<(u32, u32, Kind)> {
    let i = nodes.partition_point(|n| n.0 < span.start);
    nodes[i..]
        .iter()
        .take_while(|n| n.0 == span.start)
        .find(|n| n.1 == span.end)
        .map(|n| (n.2, n.3, n.4))
}

/// Carry a diagnostic's spans into the text a round made.
fn forward(round: &Round, d: &mut Diagnostic) {
    d.primary.span = round.forward(d.primary.span);
    for l in &mut d.secondary {
        l.span = round.forward(l.span);
    }
    for h in &mut d.help {
        for e in &mut h.edits {
            e.span = round.forward(e.span);
        }
    }
}

fn check_import(item: Node, text: &str, diags: &mut Vec<Diagnostic>) {
    let mut names: Vec<Node> = Vec::new();
    for c in item.children() {
        match c.kind() {
            Kind::ImportList => {
                names.extend(c.children().filter(|t| t.kind() == Kind::Ident));
            }
            Kind::Ident => names.push(c),
            _ => {}
        }
    }
    // the first is `macros` itself; with no list, the last is what is
    // imported
    let list = item.child(Kind::ImportList).is_some();
    let imported: Vec<Node> = if list {
        names.into_iter().skip(1).collect()
    } else {
        names.into_iter().skip(1).take(1).collect()
    };
    for n in imported {
        let t = n.text(text);
        if !MACRO_TYPES.contains(&t) {
            diags.push(Diagnostic::new(
                codes::NOT_IN_MACROS,
                format!("the module `macros` declares no `{t}`"),
                n.span(),
                "not found in the module",
            ));
        }
    }
}

/// A value a macro's body works with at a use.
#[derive(Clone)]
enum Value {
    /// an argument of the use: its text and where it is
    Arg {
        name: String,
        kind: ParamKind,
        span: Span,
        text: String,
    },
    /// a literal argument, as placed
    Lit { text: String, span: Span },
    /// a variable, by the name it is written with
    Var(String),
    /// generated code
    Code(Built),
}

#[derive(Clone, Default)]
struct Built {
    text: String,
    /// copies of the use's arguments: (start in `text`, from)
    copies: Vec<(usize, Span)>,
    /// the declarations it names by their paths, to be imported
    items: Vec<String>,
    /// members placed by identity: (start, end in `text`, their struct)
    members: Vec<(usize, usize, String)>,
}

impl Built {
    fn push(&mut self, s: &str) {
        self.text.push_str(s);
    }
    fn copy(&mut self, s: &str, from: Span) {
        self.copies.push((self.text.len(), from));
        self.text.push_str(s);
    }
    fn append(&mut self, b: &Built) {
        let base = self.text.len();
        self.copies
            .extend(b.copies.iter().map(|(o, s)| (base + o, *s)));
        self.members.extend(
            b.members
                .iter()
                .map(|(a, z, o)| (base + a, base + z, o.clone())),
        );
        self.text.push_str(&b.text);
        self.items.extend(b.items.iter().cloned());
    }
}

impl State<'_> {
    #[allow(clippy::result_large_err)]
    fn expand_use(
        &mut self,
        u: Node,
        text: &str,
        pos: Category,
    ) -> Result<Edit, Option<Diagnostic>> {
        let span = u.span();
        let name_tok = u.child(Kind::Ident).expect("a use starts with a name");
        let name = name_tok.text(text);
        let Some((def, _, _)) = self.macros.get(name) else {
            return Err(Some(
                Diagnostic::new(
                    codes::NO_SUCH_MACRO,
                    format!("no macro named `{name}` is declared in this package"),
                    name_tok.span(),
                    "not a macro",
                )
                .note(format!("`{name}!` is not one of the compiler's bang forms either"))
                .note("a macro is used in the package that declares it; uses from other packages are not built yet"),
            ));
        };
        let (result, params) = match def {
            Def::Runs(m) => (m.result, &m.params),
            Def::Code(m) => (m.result, &m.params),
            // reported where it is declared
            Def::Reported => return Err(None),
        };
        if result != pos {
            return Err(Some(
                Diagnostic::new(
                    codes::WRONG_POSITION,
                    format!(
                        "`{name}` gives {} and is used as {}",
                        result.noun(),
                        pos.noun()
                    ),
                    span,
                    format!("{} belongs here", pos.noun()),
                )
                .note(format!("the result of `{name}` is {}", result.noun())),
            ));
        }
        let args: Vec<Node> = u
            .child(Kind::MacroArgs)
            .map(|a| {
                a.children()
                    .filter(|c| c.kind() == Kind::MacroArg)
                    .collect()
            })
            .unwrap_or_default();
        // `key = value` at the top level is always an option
        let has_options = self.options_of(params).is_some();
        let given_options = args
            .iter()
            .filter(|a| option_parts(**a, text).is_some())
            .count();
        for a in &args {
            let toks = tokens(*a);
            if !has_options
                && toks.len() >= 2
                && toks[0].kind() == Kind::Ident
                && toks[1].kind() == Kind::Eq
            {
                let key = toks[0].text(text);
                return Err(Some(
                    Diagnostic::new(
                        codes::BAD_ARGUMENTS,
                        format!("`{name}` has no option `{key}`"),
                        a.span(),
                        "`name = value` in the arguments of a use is an option",
                    )
                    .fix(
                        "an assignment passed as an expression is written in braces",
                        a.span(),
                        format!("{{ {}; }}", a.text(text)),
                    ),
                ));
            }
        }
        let variadic = params.iter().any(|p| p.variadic);
        // the options are given by name, so they count apart
        let (given, wanted) = (
            args.len() - given_options,
            params.len() - usize::from(has_options),
        );
        if (variadic && given + 1 < wanted) || (!variadic && given != wanted) {
            let n = wanted - usize::from(variadic);
            return Err(Some(Diagnostic::new(
                codes::BAD_ARGUMENTS,
                format!(
                    "`{name}` takes {n} argument{}, and {} {} given",
                    if n == 1 { "" } else { "s" },
                    given,
                    if given == 1 { "is" } else { "are" }
                ),
                span,
                format!("{n} expected"),
            )));
        }
        // a macro with ordinary code runs, and gives a template for the use
        let ran;
        let m = match def {
            Def::Runs(m) => m,
            Def::Code(cm) => {
                ran = self.run_code(cm, None, &args, text, span)?;
                &ran
            }
            Def::Reported => return Err(None),
        };
        let cheap = matches!(def, Def::Runs(_));
        // the cheap path: the use is checked as a call of the template's
        // definition check, with the arguments in the order the template
        // places them; elaboration places each argument's code where the
        // template places it. An argument that names anything may touch the
        // caller's places, so it must be placed exactly once, evaluated
        // whenever the template is.
        let summary = if cheap {
            self.summaries
                .entry(name.to_string())
                .or_insert_with(|| definition(m).2)
                .clone()
        } else {
            None
        };
        if let Some(placed) = summary {
            let names_something = |a: &Node| {
                tokens(*a)
                    .iter()
                    .any(|t| matches!(t.kind(), Kind::Ident | Kind::SelfLower | Kind::SelfUpper))
            };
            let literals_ok = m.params.iter().zip(&args).all(|(p, a)| match &p.kind {
                ParamKind::Lit(l) => literal(l, *a, text).is_some(),
                _ => true,
            });
            let fits = literals_ok
                && m.params.iter().zip(&args).all(|(p, a)| {
                    let at: Vec<&(String, bool)> =
                        placed.iter().filter(|(b, _)| *b == p.name).collect();
                    !names_something(a) || (at.len() == 1 && at[0].1)
                });
            if fits {
                // each argument as the expression the parser read it as,
                // when it read one
                let mut call_args = Vec::new();
                for (base, _) in &placed {
                    let i = m
                        .params
                        .iter()
                        .position(|p| p.name == *base)
                        .expect("a parameter");
                    let kids: Vec<Node> = args[i].children().collect();
                    match kids.as_slice() {
                        [e] if !e.is_token() && e.span() == args[i].span() => {
                            call_args.push(e.index())
                        }
                        _ => {}
                    }
                }
                let call = (call_args.len() == placed.len())
                    .then(|| (format!("{}{DEFINITION}", m.name), call_args));
                let mut b = Built::default();
                b.push(&format!("({}{DEFINITION}(", m.name));
                for (j, (base, _)) in placed.iter().enumerate() {
                    if j > 0 {
                        b.push(", ");
                    }
                    let i = m
                        .params
                        .iter()
                        .position(|p| p.name == *base)
                        .expect("a parameter");
                    b.push("(");
                    b.copy(args[i].text(text), args[i].span());
                    b.push(")");
                }
                b.push("))");
                return Ok(Edit {
                    span,
                    text: b.text,
                    copies: b.copies,
                    by: Some(name.to_string()),
                    failed: false,
                    blanked: false,
                    items: Vec::new(),
                    members: Vec::new(),
                    marks: Vec::new(),
                    notes: Vec::new(),
                    call,
                });
            }
        }
        // the values of the parameters
        let mut env: HashMap<String, Value> = HashMap::new();
        for (p, a) in m.params.iter().zip(&args) {
            let atext = a.text(text).to_string();
            let value = match &p.kind {
                ParamKind::Lit(l) => Value::Lit {
                    text: literal(l, *a, text).ok_or_else(|| {
                        Some(
                            Diagnostic::new(
                                codes::BAD_ARGUMENTS,
                                format!(
                                    "the argument for `{}` must be a literal {}",
                                    p.name,
                                    match l {
                                        Lit::Str => "string".to_string(),
                                        Lit::Bool => "`true` or `false`".to_string(),
                                        Lit::Int(t) | Lit::Named(t) => format!("of type `{t}`"),
                                    }
                                ),
                                a.span(),
                                "not a literal of the parameter's type",
                            )
                            .note("other constant expressions need the compile-time evaluator, which is not built yet"),
                        )
                    })?,
                    span: a.span(),
                },
                kind => Value::Arg {
                    name: p.name.clone(),
                    kind: kind.clone(),
                    span: a.span(),
                    text: atext,
                },
            };
            env.insert(p.name.clone(), value);
        }
        self.uses += 1;
        let n = self.uses;
        for l in &m.lets {
            let v = match &l.init {
                Init::NewVar(s) => {
                    let base = self.var_name(s, &env).ok_or(None)?;
                    let base = if names::is_identifier(&base) {
                        base
                    } else {
                        "v".into()
                    };
                    Value::Var(format!("{base}{GENERATED}{n}"))
                }
                Init::Exposed(s) => {
                    let base = self.var_name(s, &env).ok_or(None)?;
                    if !names::is_identifier(&base) {
                        let at = match s {
                            Source::Param(p) => match env.get(p) {
                                Some(Value::Lit { span, .. }) => *span,
                                _ => span,
                            },
                            Source::Written(_) => span,
                        };
                        return Err(Some(Diagnostic::new(
                            codes::BAD_ARGUMENTS,
                            format!("`{base}` is not a name"),
                            at,
                            "a variable's name is an identifier",
                        )));
                    }
                    Value::Var(base)
                }
                Init::Receiver => Value::Var("self".into()),
                Init::Template(t) => Value::Code(instantiate(t, &env, n)),
            };
            env.insert(l.name.clone(), v);
        }
        let body = match &m.tail {
            Tail::Template(t) => instantiate(t, &env, n),
            Tail::Name(x) => match env.get(x) {
                Some(Value::Code(b)) => b.clone(),
                Some(v) => {
                    let mut b = Built::default();
                    place(&mut b, v, n, 0);
                    b
                }
                None => Built::default(),
            },
        };
        let mut b = Built::default();
        // each requirement on an argument's type, checked here, where the
        // argument's names are in scope: a call that needs the trait of
        // `ꞏtypeof(a)`, which evaluates nothing
        let requires = std::mem::take(&mut self.requires);
        let mut notes = Vec::new();
        let checked = pos == Category::Expr && requires.iter().any(|r| r.of_arg.is_some());
        if checked {
            b.push("{ ");
        }
        for (k, r) in requires.iter().enumerate() {
            let (Some(i), true) = (r.of_arg, pos == Category::Expr) else {
                continue;
            };
            let Some(p) = m.params.get(i) else {
                continue;
            };
            let Some(v @ Value::Arg { text: atext, .. }) = env.get(&p.name) else {
                continue;
            };
            let atext = atext.trim().to_string();
            let needs = format!("{GENERATED}needs{n}x{k}");
            b.push(&format!("fn {needs}<T: "));
            match self.code_names(name).and_then(|names| names.path_of(&r.tr)) {
                Some(path) => self::item(&mut b, &path),
                None => b.push(&r.tr),
            }
            b.push(">() {} ");
            let from = b.text.len();
            b.push(&format!("{needs}<{}(", proverb_syntax::TYPEOF));
            place(&mut b, v, n, usize::MAX - k);
            b.push(")>()");
            let to = b.text.len();
            b.push("; ");
            let mut label = format!(
                "`{name}` requires the type of `{atext}` to implement `{}`",
                r.tr
            );
            if let Some(msg) = &r.message {
                label.push_str(&format!(": {msg}"));
            }
            notes.push((from, to, span, format!("!{label}")));
        }
        if pos == Category::Expr {
            b.push("(");
            b.append(&body);
            b.push(")");
        } else {
            b.append(&body);
        }
        if checked {
            b.push(" }");
        }
        Ok(Edit {
            span,
            text: b.text,
            copies: b.copies,
            by: Some(name.to_string()),
            failed: false,
            blanked: false,
            items: b.items,
            members: b.members,
            marks: Vec::new(),
            notes,
            call: None,
        })
    }

    /// A macro used as an attribute of an item (`macro.use.attribute`): the
    /// item without that attribute, then the declarations the macro gives.
    #[allow(clippy::result_large_err)]
    fn expand_attribute(
        &mut self,
        item: Node,
        name: &str,
        attr: Span,
        remove: Span,
        derived: Option<&str>,
        text: &str,
    ) -> Result<Edit, Option<Diagnostic>> {
        let Some((Def::Code(m), _, _)) = self.macros.get(name) else {
            return Err(None);
        };
        let subject = m.subject.as_ref().expect("a macro used on an item");
        let Some(mut d) = decl::of_item(item, text) else {
            return Err(Some(
                Diagnostic::new(
                    codes::WRONG_POSITION,
                    format!("`{name}` is used on an item it cannot read"),
                    attr,
                    "not on a struct or an enum",
                )
                .note("this step reads structs and enums"),
            ));
        };
        d.owner = format!("{}::{}", self.file, d.name);
        if subject.kind != d.kind
            && subject.kind != "Decl"
            && let Some(tr) = derived
        {
            return Err(Some(
                Diagnostic::new(
                    codes::DERIVE,
                    format!(
                        "`{tr}` is derived for {} `{}`: its derive macro `{name}` takes {} `{}`",
                        article(&subject.kind),
                        subject.kind.to_lowercase(),
                        article(&d.kind),
                        d.kind.to_lowercase()
                    ),
                    attr,
                    format!("on {} `{}`", article(&d.kind), d.kind.to_lowercase()),
                )
                .also(m.name_span, "the derive macro"),
            ));
        }
        if subject.kind != d.kind && subject.kind != "Decl" {
            return Err(Some(
                Diagnostic::new(
                    codes::WRONG_POSITION,
                    format!(
                        "`{name}` is used on {} `{}`, and takes {} `{}`",
                        article(&d.kind),
                        d.kind,
                        article(&subject.kind),
                        subject.kind
                    ),
                    attr,
                    format!("on {} `{}`", article(&d.kind), d.kind),
                )
                .also(m.name_span, "the macro"),
            ));
        }
        // the arguments written in the attribute, read where they are
        let call = attribute_call(item, attr, text);
        let parsed_call = call.as_ref().map(|c| proverb_syntax::parse(c));
        let arg_nodes: Vec<Node> = parsed_call
            .as_ref()
            .and_then(|p| {
                p.tree
                    .all()
                    .find(|n| n.kind() == Kind::CallExpr)
                    .and_then(|c| c.child(Kind::Args))
            })
            .map(|a| a.children().filter(|c| !c.is_token()).collect())
            .unwrap_or_default();
        if !m.params.is_empty() && call.is_none() {
            return Err(Some(not_built(
                attr,
                name,
                "its arguments are written where this compiler cannot read them",
            )));
        }
        if m.params
            .iter()
            .any(|p| p.variadic && matches!(p.kind, ParamKind::Code(..)))
        {
            return Err(Some(not_built(
                attr,
                name,
                "it is used as an attribute and takes a variadic parameter of code",
            )));
        }
        let args_text = call.as_deref().unwrap_or(text);
        let body = d.sig.as_ref().and_then(|s| s.body);
        if d.sig.is_some() && body.is_none() {
            return Err(Some(Diagnostic::new(
                codes::WRONG_POSITION,
                format!("`{name}` is used on a function with no body"),
                attr,
                "on a function declared without a body",
            )));
        }
        let mutable = subject.mutable;
        let subject_generics: Vec<String> = d.generics.iter().map(|(g, _)| g.clone()).collect();
        let made = self.run_code(m, Some(d), &arg_nodes, args_text, attr)?;
        self.uses += 1;
        let n = self.uses;
        let mut generated = Built::default();
        let mut env: HashMap<String, Value> = HashMap::new();
        // each code argument written in the attribute, placed as a use's is
        let options = self.options_of(&m.params).is_some();
        let positional: Vec<&Node> = arg_nodes
            .iter()
            .filter(|a| !(options && option_parts(**a, args_text).is_some()))
            .collect();
        for (p, a) in m.params.iter().zip(positional) {
            if let ParamKind::Code(cat, _) = &p.kind {
                env.insert(
                    p.name.clone(),
                    Value::Arg {
                        name: p.name.clone(),
                        kind: ParamKind::Code(*cat, None),
                        span: a.span(),
                        text: a.text(args_text).to_string(),
                    },
                );
            }
        }
        if let Some(b) = body {
            env.insert(
                code::BODY.into(),
                Value::Arg {
                    name: code::BODY.into(),
                    kind: ParamKind::Code(Category::Expr, None),
                    span: b,
                    text: text[b.start as usize..b.end as usize].to_string(),
                },
            );
        }
        for l in &made.lets {
            if let Init::NewVar(Source::Written(base)) = &l.init {
                env.insert(l.name.clone(), Value::Var(format!("{base}{GENERATED}{n}")));
            }
        }
        if let Tail::Template(t) = &made.tail {
            generated.append(&instantiate(t, &env, n));
        }
        // each requirement, checked where the code is placed: a call that
        // needs the trait of a value of the type, shown at the type
        let mut checks = Built::default();
        // under the bounds the generated implementation writes, and no
        // others (`macro.require`): those of its head, or else the item's
        // parameters alone
        let bounds = impl_generics(&generated.text).unwrap_or_else(|| subject_generics.join(", "));
        let bounds = if bounds.trim().is_empty() {
            String::new()
        } else {
            format!("<{bounds}>")
        };
        for (k, r) in std::mem::take(&mut self.requires).into_iter().enumerate() {
            // an attribute's use has no expression arguments
            if r.of_arg.is_some() {
                continue;
            }
            let needs = format!("{GENERATED}needs{n}x{k}");
            checks.push(&format!("\nfn {needs}<T: "));
            match m.names.path_of(&r.tr) {
                Some(path) => self::item(&mut checks, &path),
                None => checks.push(&r.tr),
            }
            checks.push(&format!(
                ">(x: &T) {{}}\nfn {GENERATED}check{n}x{k}{bounds}(x: &"
            ));
            match r.at {
                Some(at) => checks.copy(&r.ty, at),
                None => checks.push(&r.ty),
            }
            checks.push(") { ");
            let from = checks.text.len();
            checks.push(&format!("{needs}(&x)"));
            let to = checks.text.len();
            checks.push(" }\n");
            let mut label = format!("`{}` requires `{}: {}`", m.name, r.ty, r.tr);
            if let Some(msg) = &r.message {
                label.push_str(&format!(": {msg}"));
            }
            self.marks
                .push((from, to, r.at.unwrap_or(attr), format!("!{label}")));
        }
        // a name generated is not declared, nor generated, already
        let (items, members) = decl::names_of(&generated.text);
        let mut seen: Written = Written::default();
        for (n, _) in &items {
            let why = if self.written.items.contains(n) {
                Some("is already declared")
            } else if self.generated.items.contains(n) || !seen.items.insert(n.clone()) {
                Some("is generated twice")
            } else {
                None
            };
            if let Some(why) = why {
                return Err(Some(collision(n, why, attr, name, m.name_span)));
            }
        }
        for (t, n, _) in &members {
            let key = (t.clone(), n.clone());
            let why = if self.written.members.contains(&key) {
                Some("is already declared")
            } else if self.generated.members.contains(&key) || !seen.members.insert(key) {
                Some("is generated twice")
            } else {
                None
            };
            if let Some(why) = why {
                return Err(Some(collision(n, why, attr, name, m.name_span)));
            }
        }
        self.generated.items.extend(seen.items);
        self.generated.members.extend(seen.members);
        let span = item.span();
        let mut b = Built::default();
        b.copy(
            &text[span.start as usize..remove.start as usize],
            Span::new(span.start, remove.start),
        );
        b.push(&blank(&text[remove.start as usize..remove.end as usize]));
        match body {
            // a function taken by `&mut` keeps all but its body, which is
            // what the macro gave (`macro.use.subject-mut`)
            Some(at) if mutable => {
                b.copy(
                    &text[remove.end as usize..at.start as usize],
                    Span::new(remove.end, at.start),
                );
                b.push("{ ");
                b.append(&generated);
                b.push(" }");
                b.copy(
                    &text[at.end as usize..span.end as usize],
                    Span::new(at.end, span.end),
                );
                b.push("\n");
            }
            _ => {
                b.copy(
                    &text[remove.end as usize..span.end as usize],
                    Span::new(remove.end, span.end),
                );
                b.push("\n");
                b.append(&generated);
            }
        }
        let base = b.text.len();
        b.append(&checks);
        let notes = std::mem::take(&mut self.marks)
            .into_iter()
            .map(|(a, z, from, label)| (base + a, base + z, from, label))
            .collect();
        Ok(Edit {
            span,
            text: b.text,
            copies: b.copies,
            by: Some(name.to_string()),
            failed: false,
            blanked: false,
            items: b.items,
            members: b.members,
            marks: Vec::new(),
            call: None,
            notes,
        })
    }

    /// Evaluate a macro with ordinary code for a use: the template it
    /// gives, read as the template of a macro written as one.
    #[allow(clippy::result_large_err)]
    fn run_code(
        &mut self,
        m: &def::CodeMacro,
        subject: Option<decl::Decl>,
        args: &[Node],
        text: &str,
        span: Span,
    ) -> Result<Macro, Option<Diagnostic>> {
        // the options, given by name after the others (`macro.use.options`)
        let options = self.options_of(&m.params);
        let (named, args): (Vec<Node>, Vec<Node>) = args
            .iter()
            .partition(|a| options.is_some() && option_parts(**a, text).is_some());
        let args = args.as_slice();
        let positional = m.params.len() - usize::from(options.is_some());
        if options.is_some()
            && args.len() > positional
            && !m.params[..positional].iter().any(|p| p.variadic)
        {
            return Err(Some(
                Diagnostic::new(
                    codes::BAD_ARGUMENTS,
                    format!("the options of `{}` are given by name", m.name),
                    args[positional].span(),
                    "given by position",
                )
                .note("options are written `key = value`, after the other arguments"),
            ));
        }
        let options_value = match options {
            Some(o) => Some(self.options_value(m, o, &named, text, span)?),
            None => None,
        };
        let Some(code) = &mut self.code else {
            return Err(None);
        };
        if !code.ready {
            // the errors in macros are reported where they are written; an
            // error elsewhere in the code macros need is named here
            return Err(code.blocked.as_ref().map(|why| {
                Diagnostic::new(
                    codes::EVALUATION,
                    format!("`{}` cannot run: the code it needs has an error", m.name),
                    span,
                    "not evaluated",
                )
                .note(format!("the error: {why}"))
            }));
        }
        // each parameter's arguments: a variadic one takes those the others
        // leave; the use's template has a parameter for each argument
        let rest = (args.len() + 1).saturating_sub(positional);
        let mut values = Vec::new();
        let mut params: Vec<def::Param> = Vec::new();
        // a function's body is placed as an argument of the use is
        let function = subject.as_ref().is_some_and(|d| d.sig.is_some());
        let subject_name = subject.as_ref().map(|d| d.name.clone());
        if function {
            params.push(def::Param {
                name: code::BODY.into(),
                kind: ParamKind::Code(Category::Expr, None),
                ty: None,
                variadic: false,
            });
        }
        if let Some(d) = subject {
            values.push(code::Arg::Decl(d));
        }
        let mut at = 0;
        for p in &m.params[..positional] {
            let take = if p.variadic { rest } else { 1 };
            let mut one = Vec::new();
            for (k, a) in args[at..at + take].iter().enumerate() {
                let i = at + k;
                one.push(match &p.kind {
                    ParamKind::Code(Category::Expr, _) => {
                        code::Arg::Expr(i, a.text(text).trim().to_string())
                    }
                    ParamKind::Code(..) => code::Arg::Code(i),
                    ParamKind::Lit(Lit::Named(t)) => self
                        .literals
                        .value(t, expression_of(*a), text)
                        .map_err(|(why, at)| {
                            Some(Diagnostic::new(
                                codes::BAD_ARGUMENTS,
                                why,
                                at,
                                "not a literal of the parameter's type",
                            ))
                        })?,
                    ParamKind::Lit(l) => {
                        let lit = literal(l, *a, text).and_then(|t| match l {
                            Lit::Bool => Some(code::Arg::Bool(t == "true")),
                            Lit::Int(ty) => int_value(&t, ty).map(code::Arg::Int),
                            Lit::Named(_) => None,
                            Lit::Str => t
                                .strip_prefix('"')
                                .and_then(|t| t.strip_suffix('"'))
                                .map(|t| code::Arg::Str(t.to_string())),
                        });
                        lit.ok_or_else(|| {
                            Some(Diagnostic::new(
                                codes::BAD_ARGUMENTS,
                                format!(
                                    "the argument for `{}` must be a literal of its type",
                                    p.name
                                ),
                                a.span(),
                                "not a literal of the parameter's type",
                            ))
                        })?
                    }
                });
                let mut q = p.clone();
                q.variadic = false;
                if p.variadic {
                    q.name = format!("{}{GENERATED}{k}", p.name);
                }
                params.push(q);
            }
            at += take;
            values.push(if p.variadic {
                code::Arg::Array(one)
            } else {
                one.pop().expect("one argument")
            });
        }
        if let (Some(o), Some(v)) = (options, options_value) {
            params.push(o.clone());
            values.push(v);
        }
        let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let mutable = m.subject.as_ref().is_some_and(|s| s.mutable);
        let entry = if mutable {
            code::mut_entry(&m.name)
        } else {
            m.name.clone()
        };
        let code::Ran {
            code: made,
            requires,
        } = code
            .runner
            .call(&entry, m.generics.len(), &values)
            .map_err(|f| {
                let mut d = Diagnostic::new(codes::EVALUATION, f.message, span, f.label)
                    .also(m.name_span, "the macro");
                for n in f.notes {
                    d = d.note(n);
                }
                Some(d)
            })?;
        // what a macro gives for a function it takes by `&mut` is the
        // function's body
        let category = if mutable { Category::Expr } else { m.result };
        let flat = code::flatten(&made, &names, code.package, category).map_err(|why| {
            // a variable placed where it is not declared is the macro's
            // fault; anything else, this compiler's
            let message = if why.contains(" is placed ") {
                format!("`{}`: {why}", m.name)
            } else {
                format!(
                    "evaluating `{}` gave code this compiler cannot place: {why}",
                    m.name
                )
            };
            Some(Diagnostic::new(codes::EVALUATION, message, span, "here"))
        })?;
        let code::Flat {
            text: body,
            vars,
            members,
        } = flat;
        let at = match &made {
            &code::Code::Template { id, .. } => code.package.templates[id].span,
            _ => m.name_span,
        };
        // a body mentions its function's parameters, so it is placed only
        // in its function (`macro.value.sig`)
        if function && !mutable && body.contains(&format!("${}", code::BODY)) {
            let of = subject_name.unwrap_or_default();
            return Err(Some(
                Diagnostic::new(
                    codes::EVALUATION,
                    format!("the body of `{of}` is placed outside `{of}`"),
                    span,
                    "used here",
                )
                .also(m.name_span, "the macro")
                .note("a function's body mentions its parameters, so a macro places it only as the body of the same function, taking the function by `&mut`"),
            ));
        }
        self.requires = requires;
        // uses whose code is the same text with members of other structs
        // differ
        let owners: Vec<&str> = members.iter().map(|(_, o)| o.as_str()).collect();
        let key = (m.name.clone(), format!("{body}\n{}", owners.join("\n")));
        if let Some(t) = self.made.get(&key) {
            return Ok(t.clone());
        }
        let shaped;
        let m = if mutable {
            shaped = def::CodeMacro {
                result: Category::Expr,
                result_ty: None,
                ..m.clone()
            };
            &shaped
        } else {
            m
        };
        let t = def::code_template(m, &params, &body, &vars, &members, at).map_err(|mut ds| {
            let mut d = ds.remove(0);
            d = d.also(span, "the use evaluated");
            Some(d)
        })?;
        self.made.insert(key, t.clone());
        Ok(t)
    }

    /// The names where a macro with ordinary code is declared.
    fn code_names(&self, name: &str) -> Option<&names::Names> {
        match self.macros.get(name) {
            Some((Def::Code(m), _, _)) => Some(&m.names),
            _ => None,
        }
    }

    /// A macro's options parameter: its last, of a `Literal` struct type.
    fn options_of<'m>(&self, params: &'m [def::Param]) -> Option<&'m def::Param> {
        let p = params.last()?;
        match &p.kind {
            ParamKind::Lit(Lit::Named(t))
                if matches!(
                    self.literals.types.get(t.trim()),
                    Some(literal::Declared::Struct(_))
                ) =>
            {
                Some(p)
            }
            _ => None,
        }
    }

    /// The options a use gives, each field given or its default.
    #[allow(clippy::result_large_err)]
    fn options_value(
        &self,
        m: &def::CodeMacro,
        o: &def::Param,
        given: &[Node],
        text: &str,
        span: Span,
    ) -> Result<code::Arg, Option<Diagnostic>> {
        let ParamKind::Lit(Lit::Named(ty)) = &o.kind else {
            return Err(None);
        };
        let ty = ty.trim();
        let Some(literal::Declared::Struct(fields)) = self.literals.types.get(ty) else {
            return Err(None);
        };
        let bad = |why: String, at: Span, label: &str| {
            Some(Diagnostic::new(
                codes::BAD_ARGUMENTS,
                why,
                at,
                label.to_string(),
            ))
        };
        let mut by_key: HashMap<String, Node> = HashMap::new();
        for g in given {
            let Some((key, value)) = option_parts(*g, text) else {
                continue;
            };
            if !fields.iter().any(|(n, _)| *n == key) {
                return Err(bad(
                    format!("`{ty}` has no field `{key}`"),
                    g.span(),
                    "not an option of the macro",
                ));
            }
            if by_key.insert(key.clone(), value).is_some() {
                return Err(bad(
                    format!("the option `{key}` is given twice"),
                    g.span(),
                    "given again",
                ));
            }
        }
        let mut out = Vec::new();
        for (n, t) in fields {
            let v = match by_key.get(n) {
                Some(v) => self
                    .literals
                    .value(t, *v, text)
                    .map_err(|(why, at)| bad(why, at, "not a literal of the option's type"))?,
                None if self.literals.default.contains(ty) => {
                    self.literals.default_of(t).ok_or_else(|| {
                        bad(
                            format!(
                                "the option `{n}` of `{}` has no default this compiler knows",
                                m.name
                            ),
                            span,
                            "not given",
                        )
                    })?
                }
                None => {
                    return Err(Some(
                        Diagnostic::new(
                            codes::BAD_ARGUMENTS,
                            format!("the option `{n}` of `{}` must be given", m.name),
                            span,
                            "not given",
                        )
                        .note(format!(
                            "`{ty}` has no `Default`, so each of its fields is given"
                        )),
                    ));
                }
            };
            out.push((n.clone(), v));
        }
        Ok(code::Arg::Fields(out))
    }

    fn var_name(&self, s: &Source, env: &HashMap<String, Value>) -> Option<String> {
        match s {
            Source::Written(t) => Some(t.clone()),
            Source::Param(p) => match env.get(p) {
                Some(Value::Lit { text, .. }) => Some(text.trim_matches('"').to_string()),
                _ => None,
            },
        }
    }
}

/// A template with its splices placed and its variables named for use `n`.
fn instantiate(t: &Template, env: &HashMap<String, Value>, n: usize) -> Built {
    let mut b = Built::default();
    for (k, seg) in t.segs.iter().enumerate() {
        match seg {
            Seg::Text(s) => b.push(s),
            Seg::Binder(x) => b.push(&format!("{x}{GENERATED}{n}")),
            Seg::Item(path) => item(&mut b, path),
            Seg::Member(name, owner) => {
                let start = b.text.len();
                b.push(name);
                b.members.push((start, b.text.len(), owner.clone()));
            }
            Seg::Splice(x) => {
                if let Some(v) = env.get(x) {
                    place(&mut b, v, n, k);
                }
            }
        }
    }
    b
}

/// A declaration named where a macro is declared: a use names it through
/// an import of its own, `use path as name\u{A78F}d;`, which neither a local
/// nor a declaration where the macro is used can hide.
fn item(b: &mut Built, path: &str) {
    let name = path.rsplit("::").next().unwrap_or(path);
    b.push(&format!("{name}{GENERATED}d{}", alias_number(path)));
    b.items.push(path.to_string());
}

/// A number that tells apart the imports of two declarations of one name.
fn alias_number(path: &str) -> u64 {
    // FNV-1a: stable across runs and platforms
    let mut h: u64 = 0xcbf29ce484222325;
    for b in path.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h % 1_000_000
}

/// The suffix of the function that checks a macro's template where the
/// macro is declared. Elaboration leaves such a function out: what it
/// checks is the template's names and types; each use's code is checked by
/// the core checker where it is placed.
pub const DEFINITION: &str = "\u{A78F}def";

/// Whether a function is the check of a macro's template.
pub fn is_definition(name: &str) -> bool {
    name.ends_with(DEFINITION)
}

/// A template written as code to check where the macro is declared: each
/// placement of an argument is a value of the parameter's type, of its own,
/// and each variable is a local. Names are written as in the template, and
/// mean what they mean in the macro's module.
struct Definition<'m> {
    m: &'m Macro,
    out: String,
    /// parameters made for placements: (name, type)
    params: Vec<(String, String)>,
    generics: Vec<String>,
    /// the parts of `out` from each template: (from, to, the template)
    marks: Vec<(usize, usize, Span)>,
    lets: HashMap<String, &'m def::Let>,
    var: usize,
    /// whether a string parameter is placed: the core holds no strings yet
    lit_placed: bool,
    /// the parameters placed
    placed: std::collections::HashSet<String>,
}

impl Definition<'_> {
    fn template(&mut self, t: &Template) {
        let start = self.out.len();
        for seg in &t.segs {
            match seg {
                Seg::Text(s) => self.out.push_str(s),
                Seg::Binder(x) => self.out.push_str(x),
                Seg::Item(path) => self.out.push_str(path.rsplit("::").next().unwrap_or(path)),
                Seg::Member(name, _) => self.out.push_str(name),
                Seg::Splice(x) => self.splice(x),
            }
        }
        self.marks.push((start, self.out.len(), t.span));
    }

    fn fresh_generic(&mut self) -> String {
        let g = format!("A{GENERATED}{}", self.generics.len());
        self.generics.push(g.clone());
        g
    }

    fn type_of(&mut self, t: &Template) -> String {
        let mut d = Definition {
            m: self.m,
            out: String::new(),
            params: Vec::new(),
            generics: Vec::new(),
            marks: Vec::new(),
            lets: HashMap::new(),
            var: 0,
            lit_placed: false,
            placed: Default::default(),
        };
        d.template(t);
        d.out
    }

    fn splice(&mut self, x: &str) {
        if let Some(p) = self.m.params.iter().find(|p| p.name == x) {
            self.placed.insert(p.name.clone());
            // a `str` is unsized: it is not a value a parameter or a local
            // of the core holds, so such a use goes to expansion
            if matches!(p.kind, ParamKind::Lit(Lit::Str)) {
                self.lit_placed = true;
            }

            let text = match &p.kind {
                ParamKind::Code(Category::Expr, _) => {
                    let ty = match &p.ty {
                        Some(t) => self.type_of(t),
                        None => self.fresh_generic(),
                    };
                    let name = format!("{}{GENERATED}p{}", p.name, self.params.len());
                    self.params.push((name.clone(), ty));
                    format!("({name})")
                }
                ParamKind::Code(Category::Type, _) => self.fresh_generic(),
                ParamKind::Code(Category::Pat, _) => "_".to_string(),
                ParamKind::Code(_, _) => "true".to_string(),
                ParamKind::Lit(Lit::Str) => "\"\"".to_string(),
                ParamKind::Lit(l) => {
                    // a literal is a value of its type, given at the use
                    let ty = match l {
                        Lit::Bool => "bool".to_string(),
                        Lit::Int(t) | Lit::Named(t) => t.clone(),
                        Lit::Str => "str".to_string(),
                    };
                    let name = format!("{}{GENERATED}p{}", p.name, self.params.len());
                    self.params.push((name.clone(), ty));
                    format!("({name})")
                }
            };
            self.out.push_str(&text);
            return;
        }
        let Some(l) = self.lets.get(x).copied() else {
            return;
        };
        match &l.init {
            Init::NewVar(Source::Written(n)) => self.out.push_str(&format!("{n}{GENERATED}v")),
            Init::NewVar(Source::Param(_)) | Init::Exposed(Source::Param(_)) => {
                self.var += 1;
                self.out
                    .push_str(&format!("{}{GENERATED}v{}", l.name, self.var));
            }
            Init::Exposed(Source::Written(n)) => self.out.push_str(n),
            Init::Receiver => self.out.push_str("self"),
            Init::Template(t) => self.template(t),
        }
    }
}

/// What a template's summary says: each placement's parameter, and whether
/// it is evaluated exactly once whenever the template is; `None` when uses
/// are checked by expansion.
type Summary = Option<Vec<(String, bool)>>;

/// The function that checks a macro's template where it is declared, and
/// the parts of it that come from each template.
fn definition(m: &Macro) -> (String, Vec<(usize, usize, Span)>, Summary) {
    let mut d = Definition {
        m,
        out: String::new(),
        params: Vec::new(),
        generics: m.generics.clone(),
        marks: Vec::new(),
        lets: m.lets.iter().map(|l| (l.name.clone(), l)).collect(),
        var: 0,
        lit_placed: false,
        placed: Default::default(),
    };
    match &m.tail {
        Tail::Template(t) => d.template(t),
        Tail::Name(x) => d.splice(x),
    }
    let code = std::mem::take(&mut d.out);
    let marks = std::mem::take(&mut d.marks);
    let result = m.result_ty.as_ref().map(|t| d.type_of(t));
    let v = format!("v{GENERATED}");
    // where the template's code goes: the body, or the type of a parameter
    let (ret, before, after) = match m.result {
        Category::Expr => (
            format!(" -> {}", result.unwrap_or_else(|| "()".into())),
            " { (".to_string(),
            ") }".to_string(),
        ),
        Category::Pat => {
            let t = result.unwrap_or_else(|| d.fresh_generic());
            d.params.push((v.clone(), t));
            (
                String::new(),
                format!(" {{ match {v} {{ "),
                " => {}, _ => {} } }".to_string(),
            )
        }
        _ => (String::new(), String::new(), String::new()),
    };
    let generics = if d.generics.is_empty() {
        String::new()
    } else {
        format!("<{}>", d.generics.join(", "))
    };
    let mut text = format!("\nfn {}{DEFINITION}{generics}(", m.name);
    let params: Vec<String> = d.params.iter().map(|(n, t)| format!("{n}: {t}")).collect();
    text.push_str(&params.join(", "));
    let at;
    if m.result == Category::Type {
        if !params.is_empty() {
            text.push_str(", ");
        }
        text.push_str(&format!("{v}: "));
        at = text.len();
        text.push_str(&code);
        text.push_str(") {}");
    } else {
        text.push(')');
        text.push_str(&ret);
        text.push_str(&before);
        at = text.len();
        text.push_str(&code);
        text.push_str(&after);
    }
    let marks = marks
        .into_iter()
        .map(|(a, b, s)| (a + at, b + at, s))
        .collect();
    let exposed = m.lets.iter().any(|l| matches!(l.init, Init::Exposed(_)));
    let code_only = m.params.iter().all(|p| {
        matches!(
            p.kind,
            ParamKind::Code(Category::Expr, _) | ParamKind::Lit(_)
        )
    });
    let cheap = (m.result == Category::Expr && !d.lit_placed && !exposed && code_only)
        .then(|| placements(&text, &d.params))
        .flatten();
    (text, marks, cheap)
}

/// What the summary of a template says, from its definition check: for each
/// placement in order, its parameter and whether it is evaluated exactly
/// once whenever the template is (not under a branch, a loop, a closure or
/// the right of `&&` or `||`). `None` when the template can leave the code
/// it is placed in (`return`, `?`, `break` or `continue` of a loop it does
/// not declare): such a use is checked by expansion.
fn placements(text: &str, params: &[(String, String)]) -> Option<Vec<(String, bool)>> {
    let parsed = proverb_syntax::parse(text);
    if !parsed.diags.is_empty() {
        return None;
    }
    let mut once: HashMap<String, bool> = HashMap::new();
    let mut exits = false;
    fn walk(
        n: Node,
        text: &str,
        cond: bool,
        loops: usize,
        once: &mut HashMap<String, bool>,
        exits: &mut bool,
    ) {
        match n.kind() {
            Kind::ReturnExpr | Kind::TryExpr => *exits = true,
            Kind::BreakExpr | Kind::ContinueExpr if loops == 0 => *exits = true,
            Kind::PathExpr => {
                let t = n.text(text);
                if t.contains(GENERATED) {
                    once.insert(t.to_string(), !cond);
                }
            }
            _ => {}
        }
        let kids: Vec<Node> = n.children().filter(|c| !c.is_token()).collect();
        let is_loop = matches!(n.kind(), Kind::WhileExpr | Kind::LoopExpr | Kind::ForExpr);
        let toks: Vec<&str> = n
            .children()
            .filter(|c| c.is_token())
            .map(|c| c.text(text))
            .collect();
        let lazy_op = n.kind() == Kind::BinExpr && toks.iter().any(|t| *t == "&" || *t == "|");
        for (i, c) in kids.iter().enumerate() {
            // what of a node is evaluated once whenever the node is
            let first = i == 0;
            let c_cond = cond
                || match n.kind() {
                    Kind::IfExpr | Kind::MatchExpr => !first,
                    Kind::ForExpr => c.kind() == Kind::Block,
                    Kind::WhileExpr | Kind::LoopExpr | Kind::ClosureExpr => true,
                    Kind::BinExpr => lazy_op && !first,
                    _ => false,
                };
            walk(*c, text, c_cond, loops + usize::from(is_loop), once, exits);
        }
    }
    let f = parsed
        .tree
        .root()
        .children()
        .find(|c| c.kind() == Kind::FnItem)?;
    let body = f.child(Kind::Block)?;
    walk(body, text, false, 0, &mut once, &mut exits);
    if exits {
        return None;
    }
    params
        .iter()
        .map(|(p, _)| {
            let base = p.split(GENERATED).next().unwrap_or(p).to_string();
            Some((base, *once.get(p)?))
        })
        .collect()
}

/// Place a value in a template.
fn place(b: &mut Built, v: &Value, n: usize, k: usize) {
    match v {
        Value::Arg {
            name,
            kind,
            span,
            text,
        } => match kind {
            ParamKind::Code(Category::Expr, Some(ty)) if !text_is_place(text) => {
                // an expression of a known type is checked against it where
                // it is written, and evaluated where it is placed
                let tmp = format!("{name}{GENERATED}a{n}x{k}");
                b.push(&format!("{{ let {tmp}: "));
                let t = instantiate(ty, &HashMap::new(), n);
                b.append(&t);
                b.push(" = (");
                b.copy(text, *span);
                b.push(&format!("); {tmp} }}"));
            }
            ParamKind::Code(Category::Expr, _) | ParamKind::Code(Category::Prop, _) => {
                b.push("(");
                b.copy(text, *span);
                b.push(")");
            }
            _ => b.copy(text, *span),
        },
        Value::Lit { text, span } => b.copy(text, *span),
        Value::Var(name) => b.push(name),
        Value::Code(c) => b.append(c),
    }
}

/// Whether the text of an argument is a place: a name, maybe followed by
/// fields.
fn text_is_place(text: &str) -> bool {
    let t = text.trim();
    !t.is_empty()
        && t.split('.').enumerate().all(|(i, part)| {
            let p = part.trim();
            names::is_identifier(p)
                || (i == 0 && p == "self")
                || (i > 0 && !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()))
        })
}

/// The tokens of a node, in order.
fn tokens(n: Node) -> Vec<Node> {
    let mut out = Vec::new();
    def::walk(n, &mut |x: Node| {
        if x.is_token() {
            out.push(x);
        }
    });
    out
}

fn collision(n: &str, why: &str, at: Span, name: &str, macro_at: Span) -> Diagnostic {
    Diagnostic::new(
        codes::COLLISION,
        format!("`{n}` {why}"),
        at,
        format!("`{name}` generates `{n}` here"),
    )
    .also(macro_at, "the macro")
    .note("a name a macro generates is not one written in the program or generated by another use, in the same scope; the use adds nothing")
}

fn article(kind: &str) -> &'static str {
    if kind.starts_with(['A', 'E', 'I', 'O', 'U']) {
        "an"
    } else {
        "a"
    }
}

fn not_built(span: Span, name: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        codes::NOT_YET,
        format!("this compiler cannot run `{name}` yet: {what}"),
        span,
        "not yet built",
    )
}

/// The name a diagnostic says is not declared, if it says so.
fn missing_name(d: &Diagnostic) -> Option<String> {
    if d.code.0 != 100 {
        return None;
    }
    let rest = d.message.strip_prefix("nothing named `")?;
    Some(rest.split('`').next()?.to_string())
}

/// `text` with each whole word `word` replaced by `by`.
pub(crate) fn replace_word(text: &str, word: &str, by: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    while let Some(i) = rest.find(word) {
        let before = rest[..i].chars().next_back();
        let after = rest[i + word.len()..].chars().next();
        out.push_str(&rest[..i]);
        if before.is_some_and(ident) || after.is_some_and(ident) || before == Some('$') {
            out.push_str(word);
        } else {
            out.push_str(by);
        }
        rest = &rest[i + word.len()..];
    }
    out.push_str(rest);
    out
}

/// The decimal value of an integer literal of type `ty`, as `literal`
/// gives it.
pub(crate) fn int_value(t: &str, ty: &str) -> Option<String> {
    let t = t.strip_suffix(ty).unwrap_or(t).replace('_', "");
    let (minus, t) = match t.strip_prefix('-') {
        Some(rest) => (true, rest.to_string()),
        None => (false, t),
    };
    let n = if let Some(h) = t.strip_prefix("0x") {
        u128::from_str_radix(h, 16).ok()?
    } else if let Some(o) = t.strip_prefix("0o") {
        u128::from_str_radix(o, 8).ok()?
    } else if let Some(b) = t.strip_prefix("0b") {
        u128::from_str_radix(b, 2).ok()?
    } else {
        t.parse().ok()?
    };
    Some(if minus {
        format!("-{n}")
    } else {
        n.to_string()
    })
}

/// The parameters of the first generic implementation in generated code,
/// as written between its `impl<` and `>`.
fn impl_generics(text: &str) -> Option<String> {
    let at = text.find("impl<")? + "impl<".len();
    let mut depth = 1;
    for (i, c) in text[at..].char_indices() {
        match c {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(text[at..at + i].trim().trim_end_matches(',').to_string());
                }
            }
            _ => {}
        }
    }
    None
}

/// A diagnostic of macro code as the rule of macro values it breaks says
/// it, where it breaks one: a type is not compared (`macro.stage`).
fn macro_code_rule(mut d: Diagnostic) -> Diagnostic {
    // a value indexed by `Any` is written without its index: `Expr` is
    // `Expr<Any>` (`macro.value.any`)
    let any = format!("<{GENERATED}Any>");
    let clean = |t: &str| t.replace(&any, "").replace("<>", "");
    d.message = clean(&d.message);
    d.primary.text = clean(&d.primary.text);
    for l in &mut d.secondary {
        l.text = clean(&l.text);
    }
    // code is read only by its source and type (`macro.value.code`)
    if d.code.to_string() == "P0203"
        && let Some(rest) = d.message.strip_prefix('`')
        && let Some((ty, field)) = rest.split_once("` has no field `")
        && let Some(head) = ["Expr", "Pat", "Type", "Prop"]
            .into_iter()
            .find(|h| ty == *h || ty.starts_with(&format!("{h}<")))
    {
        let field = field.trim_end_matches('`');
        return Diagnostic::new(
            codes::MACRO_CODE,
            format!("`{head}` has no field `{field}`"),
            d.primary.span,
            "read here",
        )
        .note("nothing about the structure of code can be read: an expression gives its `source` and `ty`, a pattern its `source`");
    }
    if d.code.to_string() == "P0206" && d.message.contains("for `Type`") {
        return Diagnostic::new(
            codes::MACRO_CODE,
            "a type cannot be inspected when deciding what is generated",
            d.primary.span,
            "compared here",
        )
        .note("what a macro generates depends on the declaration as written and the arguments of the use, not on what a type is; a requirement on a type is stated with `require`");
    }
    d
}

/// The arguments of an attribute `#[name(args)]` as a call that parses,
/// each argument where it is written: the file's text with all else
/// blank. `None` when there is no room before the arguments for the call.
fn attribute_call(item: Node, attr: Span, text: &str) -> Option<String> {
    let a = item
        .children()
        .find(|c| c.kind() == Kind::Attr && c.span() == attr)?;
    let toks: Vec<Node> = a.children().collect();
    let open = toks.iter().position(|t| t.kind() == Kind::LParen)?;
    let close = toks.iter().rposition(|t| t.kind() == Kind::RParen)?;
    let (from, to) = (
        toks[open].span().end as usize,
        toks[close].span().start as usize,
    );
    const BEFORE: &str = "fn a(){b(";
    const AFTER: &str = ");}";
    if from < BEFORE.len() || to + AFTER.len() > text.len() {
        return None;
    }
    let mut out: Vec<u8> = text
        .bytes()
        .map(|b| if b == b'\n' { b'\n' } else { b' ' })
        .collect();
    out[from - BEFORE.len()..from].copy_from_slice(BEFORE.as_bytes());
    out[from..to].copy_from_slice(&text.as_bytes()[from..to]);
    out[to..to + AFTER.len()].copy_from_slice(AFTER.as_bytes());
    String::from_utf8(out).ok()
}

/// An argument as the expression it is: a use's argument wraps it.
fn expression_of(a: Node) -> Node {
    let kids: Vec<Node> = a.children().filter(|c| !c.is_token()).collect();
    match kids.as_slice() {
        [e] if a.kind() == Kind::MacroArg => *e,
        _ => a,
    }
}

/// `key = value` written at the top level of an argument: the key and
/// the value.
fn option_parts<'t>(a: Node<'t>, text: &str) -> Option<(String, Node<'t>)> {
    let e = expression_of(a);
    if e.kind() != Kind::AssignExpr {
        return None;
    }
    let parts: Vec<Node> = e.children().filter(|c| !c.is_token()).collect();
    let [lhs, rhs] = parts.as_slice() else {
        return None;
    };
    let key = lhs.text(text).trim();
    names::is_identifier(key).then(|| (key.to_string(), *rhs))
}

/// The text a literal argument is placed as, if it is a literal of the
/// type. An integer without a suffix is given the type's.
fn literal(l: &Lit, arg: Node, text: &str) -> Option<String> {
    let toks = tokens(arg);
    match (l, toks.as_slice()) {
        (Lit::Str, [t]) if t.kind() == Kind::Str && t.text(text).starts_with('"') => {
            Some(t.text(text).to_string())
        }
        (Lit::Bool, [t]) if matches!(t.kind(), Kind::True | Kind::False) => {
            Some(t.text(text).to_string())
        }
        (Lit::Int(ty), toks) => {
            let (minus, t) = match toks {
                [t] => ("", t),
                [m, t] if m.kind() == Kind::Minus => ("-", t),
                _ => return None,
            };
            if t.kind() != Kind::Int {
                return None;
            }
            let digits = t.text(text);
            let suffix = digits.trim_start_matches(|c: char| {
                c.is_ascii_digit() || c == '_' || c == 'x' || c == 'o' || c == 'b'
            });
            if suffix.is_empty() {
                Some(format!("{minus}{digits}{ty}"))
            } else if suffix == ty {
                Some(format!("{minus}{digits}"))
            } else {
                None
            }
        }
        _ => None,
    }
}
