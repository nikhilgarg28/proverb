//! Source output for the checked, allocation-free subset of RFC 0248.
//! Physical syntax orders declarations and comments. Operations and types
//! always come from the declaration passed to elaboration.
mod body;
mod constants;
mod environment;
pub use environment::adapters;
mod host;
mod imports;
mod trivia;

use constants::Constants;
use imports::Imports;
use trivia::Trivia;

use proverb_resolve::{FileId, Resolved, organization::Rows, package::File};
use proverb_source_print::{Documentation, leaf};
use proverb_syntax::{Kind, Node, Span, parse_module};
use proverb_typed::{DeclKind, IntTy, Mode, NodeId, Ty, TyId, TypedDecl};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;

#[derive(serde::Serialize)]
pub struct Note {
    pub file: PathBuf,
    pub line: usize,
    pub reason: String,
}

#[derive(Default)]
pub struct Output {
    pub files: BTreeMap<PathBuf, String>,
    pub notes: Vec<Note>,
}

fn name(s: &str) -> Result<&str> {
    if s.is_empty()
        || s.starts_with(|c: char| c.is_ascii_digit())
        || !s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        || matches!(s, "core" | "std" | "Some" | "None" | "Option")
    {
        return Err(format!("unsupported Rust identifier `{s}`"));
    }
    const RESERVED: &[&str] = &[
        "_", "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
        "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
        "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
        "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do",
        "final", "gen", "macro", "override", "priv", "try", "typeof", "unsized", "virtual",
        "yield",
    ];
    if RESERVED.contains(&s) {
        return Err(format!(
            "Rust 2024 reserves `{s}`. Rename it before printing Rust"
        ));
    }
    Ok(s)
}

fn integer(i: IntTy) -> &'static str {
    use IntTy::*;
    match i {
        U8 => "u8",
        U16 => "u16",
        U32 => "u32",
        U64 => "u64",
        U128 => "u128",
        Usize => "usize",
        I8 => "i8",
        I16 => "i16",
        I32 => "i32",
        I64 => "i64",
        I128 => "i128",
        Isize => "isize",
    }
}

fn sigil(mode: Mode) -> &'static str {
    match mode {
        Mode::Shr => "&",
        Mode::Mut => "&mut ",
        Mode::Val => "",
    }
}

// Keep helper modules out of the root's type namespace, including
// inline modules and local names introduced by imports.
pub fn helper_name(resolved: &Resolved, base: &str) -> String {
    let world = &resolved.world;
    let root = world.module(world.packages[world.root_package().0 as usize].root);
    let mut taken = BTreeSet::new();
    for &id in &root.files {
        let f = world.file(id);
        for item in f
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| n.kind() == Kind::UseItem)
        {
            taken.extend(
                item.subtree()
                    .filter(|n| n.kind() == Kind::Ident)
                    .map(|n| n.text(&f.text)),
            );
        }
    }
    let mut candidate = base.to_owned();
    while root.names.contains_key(&candidate)
        || root.children.contains_key(&candidate)
        || taken.contains(candidate.as_str())
    {
        candidate.push('_');
    }
    candidate
}

struct Names<'a> {
    items: BTreeSet<&'a str>,
    erased: BTreeSet<&'a str>,
    testing: String,
}

struct Item<'s, 't> {
    decl: &'s TypedDecl,
    file: &'s File,
    names: &'s Names<'s>,
    records: &'s host::Records<'s>,
    imports: &'s Imports,
    constants: &'s Constants,
    comments: &'s mut Trivia<'t>,
}

impl Item<'_, '_> {
    fn span(&self, node: NodeId) -> Span {
        written(self.file, self.file.parsed.tree.node(node.0).span())
    }
    fn written(&self, node: NodeId) -> &str {
        let s = self.span(node);
        &self.comments.text[s.start as usize..s.end as usize]
    }
    fn note(&mut self, node: NodeId, reason: &str) {
        self.comments.note(self.span(node).start, reason)
    }

    fn reference(&self, path: &str) -> Result<String> {
        if !self.names.items.contains(path) {
            return Err(format!("reference to `{path}`"));
        }
        let (module, id) = path
            .rsplit_once("::")
            .ok_or_else(|| format!("unqualified item {path}"))?;
        if self
            .decl
            .path_of(self.decl.path)
            .rsplit_once("::")
            .map(|(m, _)| m)
            == Some(module)
            && !matches!(&self.decl.kind, DeclKind::Fn(f) if f.locals.iter().any(|l| l.name == id))
        {
            return Ok(name(id)?.to_string());
        }
        let mut out = String::from("crate");
        for part in path.split("::").skip(1) {
            out.push_str("::");
            out.push_str(name(part)?);
        }
        Ok(out)
    }

    fn option(&self, id: TyId) -> bool {
        matches!(self.decl.ty(id),Ty::Adt{path,args,indices} if
            matches!(self.decl.path_of(*path),"std::option::Option"|"foundation::option::Option") &&
            args.len()==1 && indices.is_empty())
    }

    fn ty(&self, id: TyId) -> Result<String> {
        let d = self.decl;
        Ok(match d.ty(id) {
            Ty::Int(i) => integer(*i).into(),
            Ty::Bool => "bool".into(),
            Ty::Slice(t) if matches!(d.ty(*t), Ty::Int(_)) => format!("[{}]", self.ty(*t)?),
            Ty::Tuple(ts) if ts.is_empty() => "()".into(),
            Ty::Tuple(ts) if ts.len() > 1 => format!(
                "({})",
                ts.iter()
                    .map(|t| self.ty(*t))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ")
            ),
            Ty::Adt { args, .. } if self.option(id) => format!("Option<{}>", self.ty(args[0])?),
            Ty::Adt {
                path,
                args,
                indices,
            } if args.is_empty() && indices.is_empty() => self.reference(d.path_of(*path))?,
            _ => return Err(
                "only integers, booleans, slices, plain C records, unit and Option are supported"
                    .into(),
            ),
        })
    }

    fn print(&mut self, visibility: &str, test: bool) -> Result<String> {
        let d = self.decl;
        let id = name(leaf(d.path_of(d.path)))?;
        let node = self.file.parsed.tree.node(d.node.0);
        let mut out = String::new();
        let foreign = node
            .parent()
            .and_then(|n| n.parent())
            .is_some_and(|n| n.kind() == Kind::ForeignBlock);
        match &d.kind {
            DeclKind::Struct(s)
                if foreign
                    && s.foreign_object
                    && s.fields.is_empty()
                    && s.type_params.is_empty()
                    && s.indices.is_empty() =>
            {
                self.note(d.node, "foreign object borrowed from the C host");
                out += &format!(
                    "#[allow(non_camel_case_types)]\npub(crate) struct {id}(pub(crate) *mut core::ffi::c_void);"
                );
            }
            DeclKind::Fn(f) if foreign && visibility.is_empty() => return self.import(f, node),
            _ if foreign => return Err(format!("unsupported C import `{id}`")),
            DeclKind::Struct(s)
                if ((s.c_abi && s.copy) || (visibility.is_empty() && !s.c_abi))
                    && !s.linear
                    && !s.tuple
                    && !s.drops
                    && !s.logical
                    && s.type_params.is_empty()
                    && s.indices.is_empty() =>
            {
                if s.copy {
                    out += "#[derive(Clone, Copy)]\n";
                }
                if s.c_abi {
                    out += "#[repr(C)]\n";
                }
                out += &format!("{visibility} struct {id} {{\n");
                let mut fields = node
                    .child(Kind::FieldList)
                    .into_iter()
                    .flat_map(Node::children)
                    .filter(|n| n.kind() == Kind::Field);
                for field in &s.fields {
                    let Some(n) = fields.next() else {
                        return Err("cannot locate a record field".into());
                    };
                    let span = written(self.file, n.span());
                    self.comments.before(span.start, &mut out);
                    let start = out.len();
                    let vis = if field.public { "pub " } else { "" };
                    out += &format!("{vis}{}: {},", name(&field.name)?, self.ty(field.ty)?);
                    self.comments.finish(span.end, &mut out, start);
                }
                out += "}";
            }
            DeclKind::Fn(f) if f.attrs.erased || f.attrs.erase => {
                self.note(d.node, "erased function")
            }
            DeclKind::LogicFn(_) | DeclKind::Prop(_) => self.note(d.node, "logical declaration"),
            DeclKind::Fn(f) => {
                if f.attrs.const_fn {
                    return Err("const fn is not supported yet".into());
                }
                if test && !matches!(d.ty(f.ret), Ty::Tuple(parts) if parts.is_empty()) {
                    return Err("only unit tests returning () are supported".into());
                }
                if f.attrs.trusted
                    || !f.type_params.is_empty()
                    || !f.generic.is_empty()
                    || !f.ret_mode.is_val()
                    || !f.ret_places.is_empty()
                    || !f.logical_results.is_empty()
                    || !f.opaque.is_empty()
                    || !f.wheres.is_empty()
                    || !d.drops.is_empty()
                    || !d.undropped.is_empty()
                {
                    return Err("trusted, generic, linear or borrowed-result function".into());
                }
                let exported = visibility == "pub" && f.attrs.c_abi;
                let host_only = f
                    .params
                    .iter()
                    .any(|p| host::object(d, p.ty, self.records).is_some());
                if f.needs.iter().any(|n| match d.ty(n.ty) {
                    _ if n.after.is_none() && host::shared_root(d, n.mode, n.ty) => false,
                    Ty::Proof(_) => exported,
                    Ty::Adt { path, .. } if test => !matches!(
                        d.path_of(*path),
                        "std::perm::Abort" | "foundation::perm::Abort"
                    ),
                    _ => true,
                }) || f.gives.iter().any(|g| !matches!(d.ty(g.ty), Ty::Proof(_)))
                {
                    return Err("unsupported proof or permission across this boundary".into());
                }
                let docs = Documentation::of(node, &self.file.text, None);
                for goal in docs.needs {
                    out += &format!(
                        "/// Needs `{}`.\n",
                        goal.split_whitespace().collect::<Vec<_>>().join(" ")
                    );
                }
                for goal in docs.gives {
                    out += &format!(
                        "/// Gives `{}`.\n",
                        goal.split_whitespace().collect::<Vec<_>>().join(" ")
                    );
                }
                if test {
                    out += "#[cfg(test)]\n#[test]\n";
                }
                if exported && host_only {
                    self.note(d.node, "C only: requires a foreign object");
                    out += "pub(crate) ";
                } else if exported {
                    out += "pub ";
                    self.note(d.node, "safe Rust entry");
                } else if visibility == "pub" {
                    self.note(
                        d.node,
                        if f.needs.is_empty() {
                            "internal Proverb interface"
                        } else {
                            "internal function requires proof"
                        },
                    );
                    out += "pub(crate) ";
                } else if visibility == "pub(crate)" {
                    out += "pub(crate) ";
                }
                let mut loans = vec![Mode::Val; f.locals.len()];
                let mut params = Vec::new();
                for p in &f.params {
                    // Loans of scalar places need explicit dereferences in Rust.
                    if !p.mode.is_val()
                        && !matches!(d.ty(p.ty), Ty::Slice(_))
                        && host::object(d, p.ty, self.records).is_none()
                    {
                        return Err("a non-slice reference".into());
                    }
                    loans[p.local.0 as usize] = p.mode;
                    let local = &f.locals[p.local.0 as usize];
                    let binding = if local.mutable && p.mode.is_val() {
                        "mut "
                    } else {
                        ""
                    };
                    params.push(format!(
                        "{binding}{}: {}{}",
                        name(&local.name)?,
                        sigil(p.mode),
                        self.ty(p.ty)?
                    ));
                }
                let block = f.body.as_ref().ok_or("function without a body")?;
                let mut body = body::Body {
                    item: self,
                    fun: f,
                    loans,
                    used: vec![false; f.locals.len()],
                    test,
                };
                let printed = body.block(block)?;
                for (param, text) in f.params.iter().zip(&mut params) {
                    let index = param.local.0 as usize;
                    if !body.used[index] && !f.locals[index].name.starts_with('_') {
                        // Only this binding lost its uses. Keep its public
                        // spelling and let rustc check all other bindings.
                        text.insert_str(0, "#[expect(unused_variables)] ");
                    }
                }
                out += &format!("fn {id}({})", params.join(", "));
                let ret = self.ty(f.ret)?;
                if ret != "()" {
                    out += &format!(" -> {ret}");
                }
                out.push(' ');
                out += &printed;
            }
            _ => return Err("only functions and plain Copy C records can be printed".into()),
        }
        Ok(out)
    }
}

fn written(file: &File, span: Span) -> Span {
    file.text.map().map_or(span, |map| map.shown(span))
}

type Declarations<'d> = BTreeMap<u32, (&'d TypedDecl, &'d File)>;

fn module(
    list: Node<'_>,
    path: &mut Vec<String>,
    decls: &mut Declarations<'_>,
    names: &Names<'_>,
    records: &host::Records<'_>,
    comments: &mut Trivia<'_>,
    out: &mut String,
) -> Result<()> {
    let imports = Imports::collect(list, comments.text, path, &names.erased)?;
    let constants = Constants::collect(list, comments.text)?;
    for node in list.children().filter(|n| !n.is_token()) {
        let span = node.span();
        let erased = decls.get(&span.end).is_some_and(|(d, _)| match &d.kind {
            DeclKind::LogicFn(_) | DeclKind::Prop(_) => true,
            DeclKind::Fn(f) => f.attrs.erased || f.attrs.erase,
            _ => false,
        });
        comments.leading(span.start, out, erased);
        let mut test = false;
        for a in node.children().filter(|n| n.kind() == Kind::Attr) {
            let text = a.text(comments.text);
            match (node.kind(), text) {
                (Kind::StructItem, "#[derive(Copy)]") => {}
                (Kind::FnItem, "#[test]") => test = true,
                _ => return Err(format!("attribute `{text}`")),
            }
        }
        let vis = node
            .child(Kind::Vis)
            .map(|n| n.text(comments.text))
            .unwrap_or("");
        if !matches!(vis, "" | "pub" | "pub(crate)") {
            return Err(format!("visibility {vis}"));
        }
        match node.kind() {
            Kind::ModItem => {
                let n = node
                    .children()
                    .filter(|n| n.kind() == Kind::Ident)
                    .last()
                    .ok_or("module without a name")?;
                out.push_str(&format!("{vis} mod {}", name(n.text(comments.text))?));
                if let Some(body) = node.child(Kind::ItemList) {
                    out.push_str(" {\n");
                    path.push(n.text(comments.text).to_owned());
                    module(body, path, decls, names, records, comments, out)?;
                    path.pop();
                    comments.before(span.end, out);
                    out.push_str("}\n");
                } else {
                    out.push_str(";\n");
                }
            }
            Kind::ForeignBlock => {
                let header = node
                    .child(Kind::Str)
                    .ok_or("C import without a header")?
                    .text(comments.text);
                comments.note(
                    span.start,
                    format!(
                        "checked C header {header}, implementation required from the final host"
                    ),
                );
                out.push_str(&format!(
                    "// C imports from {}\n",
                    header.split_whitespace().collect::<Vec<_>>().join(" ")
                ));
                let body = node.child(Kind::ItemList).ok_or("empty C import")?;
                module(body, path, decls, names, records, comments, out)?;
                comments.before(span.end, out);
            }
            Kind::UseItem if vis.is_empty() && host::permission_use(node, comments.text) => {
                comments.note(span.start, "shared permission import erased");
                comments.erased(span.end, out);
            }
            Kind::UseItem if vis.is_empty() && imports.filtered.contains_key(&span.start) => {
                comments.note(span.start, "logical import erased");
                let kept = &imports.filtered[&span.start];
                if kept.is_empty() {
                    comments.erased(span.end, out);
                } else {
                    let start = out.len();
                    out.push_str(kept);
                    comments.finish(span.end, out, start);
                }
            }
            Kind::UseItem | Kind::ConstItem if vis.is_empty() => {
                out.push_str(node.text(comments.text));
                // The original tree already includes comments inside the item.
                comments.spans =
                    &comments.spans[comments.spans.partition_point(|s| s.end <= span.end)..];
                comments.finish(span.end, out, out.len());
            }
            Kind::FnItem | Kind::StructItem | Kind::PropItem => {
                let (decl, file) = decls.remove(&span.end).ok_or_else(|| {
                    format!(
                        "no checked declaration for `{}`",
                        node.text(comments.text).lines().next().unwrap_or("")
                    )
                })?;
                if test == names.items.contains(decl.path_of(decl.path)) {
                    return Err(format!(
                        "test selection differs for `{}`",
                        decl.path_of(decl.path)
                    ));
                }
                let mut item = Item {
                    decl,
                    file,
                    names,
                    records,
                    imports: &imports,
                    constants: &constants,
                    comments,
                };
                let value = item
                    .print(vis, test)
                    .map_err(|e| format!("in `{}`: {e}", decl.path_of(decl.path)))?;
                let start = out.len();
                out.push_str(&value);
                comments.finish(span.end, out, start);
                out.push('\n');
            }
            _ => {
                return Err(format!(
                    "unsupported declaration `{}`",
                    node.text(comments.text).lines().next().unwrap_or("")
                ));
            }
        }
    }
    Ok(())
}

/// Join the rows for inline modules at their physical source positions.
/// Every declaration must pair with a checked tree, in both directions.
pub fn emit(
    resolved: &Resolved,
    source: &Rows,
    trees: &[TypedDecl],
    tests: &BTreeSet<String>,
    package: &Path,
    root: &Path,
) -> Result<Output> {
    let mut output = Output::default();
    let mut files = BTreeMap::new();
    let world = &resolved.world;
    for file in source.iter() {
        files
            .entry(&file.path)
            .or_insert((file, Declarations::new()));
    }
    let mut names = Names {
        items: BTreeSet::new(),
        erased: BTreeSet::new(),
        testing: helper_name(resolved, "testing"),
    };
    let mut records = BTreeMap::new();
    for d in trees {
        if matches!(d.kind, DeclKind::Struct(_)) {
            records.insert(d.path_of(d.path), d);
        }
        let f = world.file(FileId(d.file));
        let node = f.parsed.tree.node(d.node.0);
        let end = written(f, node.span()).end;
        let (_, decls) = files
            .get_mut(&f.path)
            .ok_or("unrecognized file in typed output")?;
        if decls.insert(end, (d, f)).is_some() {
            return Err(format!(
                "multiple declarations at the same position in {}",
                f.path
            ));
        }
        // Calling a test as a helper could let a marked assertion
        // unwind through another function. Only the harness may call it.
        let path = d.path_of(d.path);
        let erased = matches!(&d.kind, DeclKind::LogicFn(_) | DeclKind::Prop(_))
            || matches!(&d.kind, DeclKind::Fn(f) if f.attrs.erased || f.attrs.erase);
        if erased && let Some((_, local)) = path.split_once("::") {
            names.erased.insert(local);
        }
        if !tests.contains(path) {
            names.items.insert(path);
        }
    }
    for (path, (file, mut decls)) in files {
        let relative = file
            .module
            .physical_path
            .strip_prefix(package)
            .unwrap_or(&file.module.physical_path);
        if relative
            .components()
            .any(|c| !matches!(c, std::path::Component::Normal(_)))
            || relative.extension().and_then(|s| s.to_str()) != Some("prvb")
        {
            return Err(format!("unsupported module path {path}"));
        }
        let source = file
            .text
            .physical()
            .ok_or_else(|| format!("source unavailable for {path}"))?;
        let original = parse_module(source);
        let mut out = String::new();
        if relative == root {
            out.push_str("#![no_std]\n#![allow(dead_code)]\n");
        }
        let mut comments = Trivia {
            text: source,
            path: relative,
            spans: &original.comments,
            notes: &mut output.notes,
        };
        module(
            original.tree.root(),
            &mut file.module.logical_path.clone(),
            &mut decls,
            &names,
            &records,
            &mut comments,
            &mut out,
        )
        .map_err(|e| format!("{}: {e}", relative.display()))?;
        comments.before(u32::MAX, &mut out);
        if relative == root && !tests.is_empty() {
            out.push_str(&include_str!("testing.rs.in").replacen(
                "mod testing",
                &format!("mod {}", names.testing),
                1,
            ));
        }
        if !decls.is_empty() {
            return Err(format!("unmatched generated declarations in {path}"));
        }
        if output
            .files
            .insert(relative.with_extension("rs"), out)
            .is_some()
        {
            return Err(format!("duplicate file {path}"));
        }
    }
    Ok(output)
}
