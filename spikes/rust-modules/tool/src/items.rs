//! Declarations: modules, types, traits, implementations and signatures.

use std::collections::BTreeMap;

use proverb_resolve::FileId;
use proverb_syntax::{Kind, Node};
use proverb_typed::{
    DeclKind, EnumDecl, ExprKind, FieldDecl, FnDecl, ImplDecl, Mode, StructDecl, TraitDecl,
    TyParam, TypedDecl,
};

use crate::code::{Code, literal};
use crate::names::{StdTrait, ident, std_trait};
use crate::types::{Cx, Uses, sigil, unmarked};
use crate::world::{R, World};

/// One module of the program as a file. The others describe Rust code, or are
/// files of their own.
pub fn module(world: &World, name: &str) -> R<String> {
    let mut modules: BTreeMap<&str, Vec<&TypedDecl>> = BTreeMap::new();
    for d in &world.decls {
        modules.entry(&d.module).or_default().push(d);
    }
    // a member is printed with its trait or implementation
    let mut members: Vec<&str> = Vec::new();
    for d in &world.decls {
        if let DeclKind::Trait(TraitDecl { members: m, .. })
        | DeclKind::Impl(ImplDecl { members: m, .. }) = &d.kind
        {
            members.extend(m.iter().map(|(_, path)| d.path_of(*path)));
        }
    }
    if !modules.contains_key(name) {
        return Err(format!("no module `{name}` among {:?}", modules.keys()));
    }
    let mut out = String::new();
    for (path, mut decls) in modules {
        if path != name {
            continue;
        }
        decls.sort_by_key(|d| (d.file, d.node.0));
        let mut uses = Uses::default();
        for d in &decls {
            if !matches!(d.kind, DeclKind::Impl(_)) {
                uses.reserve(d.path_of(d.path).rsplit("::").next().unwrap_or_default());
            }
        }
        let mut body = String::new();
        for d in decls {
            let name = d.path_of(d.path);
            // printed where the closure stands
            let of = match &d.kind {
                DeclKind::Impl(i) => match d.ty(i.self_ty) {
                    proverb_typed::Ty::Adt { path, .. } => d.path_of(*path),
                    _ => "",
                },
                _ => name,
            };
            if of.contains("::ProverbCallback") {
                continue;
            }
            if matches!(d.kind, DeclKind::Fn(_)) && members.contains(&name) {
                continue;
            }
            let item = item(&mut Cx {
                world,
                decl: d,
                uses: &mut uses,
            })
            .map_err(|e| {
                if e.contains("line ") {
                    e
                } else {
                    format!("line {}: {e}", world.line(d, d.node.0))
                }
            })?;
            if let Some(item) = item {
                body.push_str(&source(world, d).comments_above());
                body.push_str(&item);
                body.push('\n');
            }
        }
        let text = format!("{}\n{body}", uses.lines());
        out.push_str(&text);
    }
    Ok(out)
}

fn item(cx: &mut Cx<'_>) -> R<Option<String>> {
    let decl = cx.decl;
    match &decl.kind {
        DeclKind::LogicFn(_) | DeclKind::Prop { .. } | DeclKind::Perm(_) => Ok(None),
        DeclKind::Fn(f) if f.attrs.erased || f.attrs.erase => Ok(None),
        DeclKind::Fn(f) if f.body.is_none() => Err("an imported function".into()),
        DeclKind::Fn(f) => function(cx, f, &[], &[], "").map(Some),
        DeclKind::Static {
            ty,
            mutable: false,
            init,
        } => {
            let ty = cx.ty(*ty)?;
            let name = own_name(cx);
            let ExprKind::Lit(init) = &init.kind else {
                return Err("a computed static".into());
            };
            let init = literal(init)?;
            Ok(Some(format!(
                "{}static {name}: {ty} = {init};\n",
                visibility(cx)
            )))
        }
        DeclKind::Static { .. } => Err("a mutable static".into()),
        DeclKind::Struct(s) if s.logical || s.phantom => Ok(None),
        DeclKind::Struct(s) => structure(cx, s).map(Some),
        DeclKind::Enum(e) if e.logical || e.phantom => Ok(None),
        DeclKind::Enum(e) => enumeration(cx, e).map(Some),
        DeclKind::Trait(t) => interface(cx, t).map(Some),
        DeclKind::Impl(i) => implementation(cx, i),
    }
}

fn own_name(cx: &Cx<'_>) -> String {
    ident(
        cx.decl
            .path_of(cx.decl.path)
            .rsplit("::")
            .next()
            .unwrap_or_default(),
    )
}

fn visibility(cx: &Cx<'_>) -> String {
    let source = source(cx.world, cx.decl);
    match source.node.child(Kind::Vis).map(|v| v.text(source.text)) {
        None => String::new(),
        Some("pub(pkg)") => "pub(crate) ".into(),
        Some("pub(mod)") => String::new(),
        Some(vis) => format!("{vis} "),
    }
}

/// `#[derive(..)]` and `#[must_use]`, from what the type was declared as.
fn attributes(copy: bool, linear: bool) -> &'static str {
    match (copy, linear) {
        (true, _) => "#[derive(Clone, Copy)]\n",
        (_, true) => "#[must_use]\n",
        _ => "",
    }
}

/// A field that only proofs read is left out. A parameter that only such
/// fields mention would have to be left out of every use of the type too.
fn fields(cx: &mut Cx<'_>, fields: &[FieldDecl], all_public: bool) -> R<Vec<String>> {
    let mut out = Vec::new();
    for f in fields {
        if cx.world.ghost(cx.decl, f.ty) {
            continue;
        }
        let vis = if f.public && !all_public { "pub " } else { "" };
        let name = if positional(&f.name) {
            String::new()
        } else {
            format!("{}: ", ident(&f.name))
        };
        out.push(format!("{vis}{name}{}", cx.ty(f.ty)?));
    }
    Ok(out)
}

pub fn positional(field: &str) -> bool {
    field.starts_with(|c: char| c.is_ascii_digit())
}

fn structure(cx: &mut Cx<'_>, s: &StructDecl) -> R<String> {
    let head = format!(
        "{}{}struct {}{}",
        attributes(s.copy, s.linear),
        visibility(cx),
        own_name(cx),
        cx.generics(&s.type_params, &[], &cx.lives(&s.indices))?
    );
    let fields = fields(cx, &s.fields, false)?;
    Ok(if s.tuple {
        format!("{head}({});\n", fields.join(", "))
    } else {
        format!("{head} {{ {} }}\n", fields.join(", "))
    })
}

fn enumeration(cx: &mut Cx<'_>, e: &EnumDecl) -> R<String> {
    if e.union {
        return Err("a `union`".into());
    }
    let mut variants = Vec::new();
    for (name, parts) in &e.variants {
        let named = parts.iter().any(|f| !positional(&f.name));
        let parts = fields(cx, parts, true)?;
        variants.push(match (parts.is_empty(), named) {
            (true, _) => name.clone(),
            (_, true) => format!("{name} {{ {} }}", parts.join(", ")),
            _ => format!("{name}({})", parts.join(", ")),
        });
    }
    Ok(format!(
        "{}{}enum {}{} {{ {} }}\n",
        attributes(e.copy, e.linear),
        visibility(cx),
        own_name(cx),
        cx.generics(&e.type_params, &[], &[])?,
        variants.join(", ")
    ))
}

fn member<'w>(cx: &Cx<'w>, path: &str) -> Option<(&'w TypedDecl, &'w FnDecl)> {
    let d = cx.world.fn_decl(path)?;
    match &d.kind {
        DeclKind::Fn(f) if !f.attrs.erased && !f.attrs.erase => Some((d, f)),
        _ => None,
    }
}

fn members(
    cx: &mut Cx<'_>,
    list: &[(String, proverb_typed::PathId)],
    keep: Option<&[&str]>,
    outer: &[TyParam],
    lives: &[String],
    vis: bool,
) -> R<String> {
    let mut out = String::new();
    for (name, path) in list {
        let path = cx.path(*path).to_string();
        let Some((d, f)) = member(cx, &path) else {
            continue;
        };
        if keep.is_some_and(|keep| !keep.contains(&name.as_str())) {
            continue;
        }
        let mut cx = Cx {
            world: cx.world,
            decl: d,
            uses: &mut *cx.uses,
        };
        out.push_str(&source(cx.world, d).comments_above());
        let vis = if vis { visibility(&cx) } else { String::new() };
        out.push_str(&function(&mut cx, f, outer, lives, &vis)?);
        out.push('\n');
    }
    Ok(out)
}

fn interface(cx: &mut Cx<'_>, t: &TraitDecl) -> R<String> {
    if !t.indices.is_empty() {
        return Err("a trait with logical parameters".into());
    }
    let mut supers = Vec::new();
    for s in &t.supertraits {
        supers.extend(cx.trait_ref(s)?);
    }
    // Proverb has no unsized `Self`; Rust asks once a member has a body
    if t.members
        .iter()
        .any(|(_, m)| member(cx, cx.path(*m)).is_some_and(|(_, f)| f.body.is_some()))
    {
        supers.push("Sized".into());
    }
    let supers = if supers.is_empty() {
        String::new()
    } else {
        format!(": {}", supers.join(" + "))
    };
    let mut types = String::new();
    for name in &t.assocs {
        let mut bounds = Vec::new();
        if let Some(a) = t.assoc_decls.iter().find(|a| a.name == *name) {
            if !a.indices.is_empty() {
                return Err("an associated type with logical parameters".into());
            }
            if a.copy {
                bounds.push("Copy".to_string());
            }
            for b in &a.bounds {
                bounds.extend(cx.trait_ref(b)?);
            }
        }
        let bounds = if bounds.is_empty() {
            String::new()
        } else {
            format!(": {}", bounds.join(" + "))
        };
        types.push_str(&format!("type {name}{bounds};\n"));
    }
    let head = format!(
        "{}trait {}{}",
        visibility(cx),
        own_name(cx),
        cx.generics(&t.type_params, &[], &[])?
    );
    let members = members(cx, &t.members, None, &t.type_params, &[], false)?;
    Ok(format!("{head}{supers} {{\n{types}{members}}}\n"))
}

fn implementation(cx: &mut Cx<'_>, i: &ImplDecl) -> R<Option<String>> {
    if cx.world.ghost(cx.decl, i.self_ty) {
        return Ok(None);
    }
    let Some(head) = cx.impl_head(i)? else {
        return Ok(None);
    };
    let keep = i
        .r#trait
        .as_ref()
        .and_then(|t| match std_trait(cx.path(t.r#trait)) {
            Some(StdTrait::Rust(_, keep)) => Some(keep),
            _ => None,
        });
    let mut types = String::new();
    for (name, ty) in &i.assoc_tys {
        if keep.is_none_or(|keep| keep.contains(&name.as_str())) {
            types.push_str(&format!("type {name} = {};\n", cx.ty(*ty)?));
        }
    }
    let members = members(cx, &i.members, keep, &i.type_params, &cx.lives(&i.indices), i.r#trait.is_none())?;
    // an inherent block with nothing but lemmas
    if i.r#trait.is_none() && members.is_empty() {
        return Ok(None);
    }
    Ok(Some(format!("{head} {{\n{types}{members}}}\n")))
}

fn function(
    cx: &mut Cx<'_>,
    f: &FnDecl,
    outer: &[TyParam],
    outer_lives: &[String],
    vis: &str,
) -> R<String> {
    let source = source(cx.world, cx.decl);
    let docs = source.contract(!source.comments_above().is_empty());
    let mut code = Code::new(cx, f);
    let borrowed = f.params.iter().filter(|p| p.mode != Mode::Val).count();
    let takes_self = f
        .params
        .first()
        .is_some_and(|p| f.locals[p.local.0 as usize].name == "self");
    let mut lives = code.cx.fn_lives(f.generic.iter().map(|(l, _)| *l), &f.locals);
    let named = !lives.is_empty();
    // which argument the result is part of: Rust can tell from one
    let lifetime = (f.ret_mode != Mode::Val || !f.ret_places.is_empty())
        && (borrowed > 1 || named)
        && !takes_self;
    if lifetime {
        if lives.iter().any(|l| l == "'a") {
            return Err("a lifetime `a` beside a result that is a place".into());
        }
        lives.insert(0, "'a".into());
    }
    lives.retain(|l| !outer_lives.contains(l));
    let life = |mode: Mode| match (mode, lifetime) {
        (Mode::Shr, true) => "&'a ",
        (Mode::Mut, true) => "&'a mut ",
        _ => sigil(mode),
    };
    let mut params = Vec::new();
    for p in &f.params {
        if code.cx.world.ghost(code.cx.decl, p.ty) {
            continue;
        }
        let local = &f.locals[p.local.0 as usize];
        let mutable = if local.mutable && p.mode == Mode::Val {
            "mut "
        } else {
            ""
        };
        params.push(if local.name == "self" {
            format!("{mutable}{}self", life(p.mode))
        } else {
            format!(
                "{mutable}{}: {}{}",
                ident(&local.name),
                life(p.mode),
                code.cx.ty(p.ty)?
            )
        });
    }
    let ret = if !f.ret_places.is_empty() {
        return Err("a result of several places".into());
    } else if code.cx.world.ghost(code.cx.decl, f.ret) {
        String::new()
    } else {
        match code.cx.ty(f.ret)? {
            unit if unit == "()" => String::new(),
            ty => format!(" -> {}{ty}", life(f.ret_mode)),
        }
    };
    let generics = code.cx.generics(&f.type_params, outer, &lives)?;
    let name = unmarked(code.cx.decl.path_of(code.cx.decl.path));
    let name = ident(name.rsplit("::").next().unwrap_or_default());
    let vis = if outer.is_empty() && vis.is_empty() && !takes_self {
        visibility(code.cx)
    } else {
        vis.to_string()
    };
    // Rust drops what a function holds when a panic passes through it, and
    // Proverb has no unwinding (`overview.aborts`)
    let held = f.locals.iter().any(|l| {
        let (world, decl) = (code.cx.world, code.cx.decl);
        !world.ghost(decl, l.ty) && world.linear(decl, l.ty)
    });
    let body = match &f.body {
        Some(body) if held => format!("{{\n{GUARD}{}", &code.body(body)?[1..]),
        Some(body) => code.body(body)?,
        None => ";".into(),
    };
    Ok(format!(
        "{docs}{}{vis}fn {name}{generics}({}){ret} {body}\n",
        if source.is_test() { "#[test]\n" } else { "" },
        params.join(", ")
    ))
}

/// Ends the program if a panic leaves the function, but not if the function
/// runs because of one that was there before.
const GUARD: &str = "struct NoUnwind(bool);
impl Drop for NoUnwind {
fn drop(&mut self) {
if !self.0 && std::thread::panicking() { std::process::abort() }
}
}
let _no_unwind = NoUnwind(std::thread::panicking());
";

/// Where a declaration was written.
pub struct Source<'w> {
    pub text: &'w str,
    pub node: Node<'w>,
    pub comments: &'w [proverb_syntax::Span],
}

pub fn source<'w>(world: &'w World, d: &TypedDecl) -> Source<'w> {
    let file = world.resolved.world.file(FileId(d.file));
    Source {
        text: &file.text,
        node: file.parsed.tree.node(d.node.0),
        comments: &file.parsed.comments,
    }
}

impl Source<'_> {
    /// The comments between the item and what stands before it. The ones
    /// that touch it document it.
    fn comments_above(&self) -> String {
        let mut at = self.node.span().start as usize;
        let mut lines = Vec::new();
        let mut touches = true;
        let above = self.comments.partition_point(|c| c.end as usize <= at);
        for c in self.comments[..above].iter().rev() {
            let (start, end) = (c.start as usize, c.end as usize);
            let gap = &self.text[end..at];
            let line = self.text[..start].rfind('\n').map_or(0, |n| n + 1);
            if !gap.trim().is_empty() || !self.text[line..start].trim().is_empty() {
                break;
            }
            if touches && gap.matches('\n').count() > 1 {
                touches = false;
                lines.push(String::new());
            }
            let comment = &self.text[start..end];
            if let Some(attribute) = comment.strip_prefix("// rust: ") {
                lines.push(attribute.into());
            } else if !comment.starts_with("//~") {
                let doc = touches && !comment.starts_with("///");
                lines.push(format!("{}{comment}", if doc { "/" } else { "" }));
            }
            at = start;
        }
        lines.reverse();
        lines.iter().map(|l| format!("{l}\n")).collect()
    }

    /// The attribute itself is gone once the configuration is selected.
    fn is_test(&self) -> bool {
        let whole = self.node.text(self.text);
        let above = &self.text[..self.node.span().start as usize];
        whole.starts_with("#[test]") || above.trim_end().ends_with("#[test]")
    }

    /// The contract, as documentation. Its propositions stay as written.
    fn contract(&self, above: bool) -> String {
        let mut sections = Vec::new();
        let result = self
            .node
            .child(Kind::Ret)
            .and_then(|r| r.child(Kind::NamedRet))
            .and_then(|r| r.text(self.text).trim_start_matches('(').split(':').next())
            .map(|r| format!(", for the result `{}`", r.trim()));
        for (kind, title) in [
            (Kind::Needs, "Needs".to_string()),
            (Kind::Gives, format!("Gives{}", result.unwrap_or_default())),
        ] {
            let Some(clause) = self.node.child(kind) else {
                continue;
            };
            let mut lines = format!("/// {title}:\n");
            for entry in clause.children().filter(|c| !c.is_token()) {
                let text = entry
                    .text(self.text)
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ");
                let proof = text.split_once("@(").and_then(|(_, p)| p.strip_suffix(')'));
                lines.push_str(&format!("/// - `{}`\n", proof.unwrap_or(&text).trim()));
            }
            sections.push(lines);
        }
        let start = if above && !sections.is_empty() {
            "///\n"
        } else {
            ""
        };
        format!("{start}{}", sections.join("///\n"))
    }
}
