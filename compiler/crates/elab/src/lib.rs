//! Elaboration: a checked surface program to the core of chapter 13.
//!
//! This covers the first slice of the compiler plan, plain programs: `u32`,
//! `bool` and `()`; structs and enums of them; functions whose parameters
//! are taken by value, `&` or `&mut`; methods; `let`, assignment to a local,
//! `if`, `match` on an enum by value, `loop`, `while`, `break`, `continue`,
//! `return`; arithmetic, comparisons and `assert`. Everything it does not
//! cover yet is reported where it is written, as P0300, and the function
//! that holds it is left out of the core program. What `ELABORATION.md`
//! says is the reference.
//!
//! The core program is then checked by the core checker. A program the
//! front end accepts and the core checker rejects is reported as P0301:
//! the front end does not yet check ownership, so the core is where a use
//! after a move is found.

pub mod codes;
mod lower;

use proverb_core::{EnumDecl, Linkage, Program, StructDecl};
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Source};
use proverb_types::ty::FastMap;
use proverb_types::{AdtKind, Checked, FnId, Kind};

type HashMap<K, V> = FastMap<K, V>;

/// What elaboration made of the packages.
pub struct Elaborated {
    pub program: Program,
    /// the constructs not elaborated yet, with their files
    pub diags: Vec<(FileId, Diagnostic)>,
}

impl Elaborated {
    pub fn render(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (file, d) in &self.diags {
            let f = resolved.world.file(*file);
            out.push_str(&proverb_syntax::render_text(
                &Source::new(&f.path, &f.text),
                d,
            ));
            out.push('\n');
        }
        out
    }
}

/// The names of the program's declarations in the core: a declaration of
/// the root module of the first package by its name, any other by its
/// module's path and its name, `a::b::name`. A method is its type's name
/// and its own, `Type::name`.
pub(crate) struct Names {
    items: HashMap<ItemId, String>,
    fns: HashMap<FnId, String>,
}

/// The core name of a declaration; `modules` holds each module's path,
/// written once.
fn item_name(resolved: &Resolved, modules: &[String], id: ItemId) -> String {
    let w = &resolved.world;
    let item = w.item(id);
    let first_root = w.packages.first().map(|p| p.root);
    let name = if Some(item.module) == first_root {
        item.name.clone()
    } else {
        format!("{}::{}", modules[item.module.0 as usize], item.name)
    };
    // File-private helpers can share a spelling. Keep the resolved
    // declaration identity after module and file scopes have been erased.
    let competing = w
        .module(item.module)
        .names
        .get(&item.name)
        .is_some_and(|ids| {
            ids.iter()
                .any(|other| *other != id && w.item(*other).kind == item.kind)
        });
    if competing {
        format!("{name}#{}", id.0)
    } else {
        name
    }
}

/// Source lookup visibility and foreign publication are distinct. Only
/// unrestricted pub extern declarations publish a foreign name.
pub(crate) fn linkage(
    decl: proverb_syntax::Node<'_>,
    vis: proverb_resolve::Vis,
    name: &str,
) -> Linkage {
    if decl.child(proverb_syntax::Kind::Extern).is_none() {
        Linkage::Internal
    } else if vis == proverb_resolve::Vis::Public {
        Linkage::Export(name.into())
    } else {
        Linkage::C
    }
}

/// Elaborate every function whose body was checked, against the types
/// `checked` kept, on `threads` threads (0: as many as the machine has).
/// `checked` must come from `check_with_locals`.
pub fn elaborate(resolved: &Resolved, checked: &Checked, threads: usize) -> Elaborated {
    let sigs = &checked.sigs;
    let mut diags = Vec::new();
    let mut names = Names {
        items: HashMap::default(),
        fns: HashMap::default(),
    };
    let modules: Vec<String> = resolved.world.modules.iter().map(|m| m.shown()).collect();
    // the standard library is declared, and translated only where it is
    // written (`mod.std.pending`)
    let in_std = |file: FileId| resolved.world.in_std(resolved.world.file(file).module);
    let mut adts: Vec<(&ItemId, &proverb_types::AdtSig)> = sigs.adts.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    for (id, adt) in &adts {
        if in_std(adt.file) {
            continue;
        }
        names
            .items
            .insert(**id, item_name(resolved, &modules, **id));
    }
    let item_of_fn: HashMap<FnId, ItemId> = sigs.fn_of_item.iter().map(|(i, f)| (*f, *i)).collect();
    for (i, f) in sigs.fns.iter().enumerate() {
        if in_std(f.file) {
            continue;
        }
        let name = match f.owner {
            Some(o) => match sigs.interner.global_kind(sigs.impls[o.0 as usize].self_ty) {
                Kind::Adt(id, _) => format!("{}::{}", item_name(resolved, &modules, id), f.name),
                Kind::Int(t) => format!("{}::{}", t.name(), f.name),
                Kind::Bool => format!("bool::{}", f.name),
                _ => format!("?::{}", f.name),
            },
            None => item_of_fn.get(&FnId(i as u32)).map_or_else(
                || {
                    format!(
                        "{}::{}#{}",
                        resolved.world.file(f.file).path,
                        f.name,
                        f.node
                    )
                },
                |item| item_name(resolved, &modules, *item),
            ),
        };
        names.fns.insert(FnId(i as u32), name);
    }

    let mut program = Program {
        target: Some(checked.sigs.target),
        scopes: Vec::new(),
        statics: Vec::new(),
        type_exports: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        perms: Vec::new(),
        fns: Vec::new(),
    };
    for (id, adt) in adts {
        if in_std(adt.file) {
            continue;
        }
        let lw = lower::Types {
            sigs,
            names: &names,
            local: None,
        };
        let at = resolved.world.item(*id).name_span;
        if !adt.generics.is_empty() {
            diags.push((
                adt.file,
                codes::not_yet(
                    at,
                    "a generic type",
                    "a struct or enum with generic parameters",
                ),
            ));
            continue;
        }
        let name = names.items[id].clone();
        let item = resolved.world.item(*id);
        let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
        let linkage = linkage(decl, item.vis, &item.name);
        // a type is plain when it needs nothing done at the end of its
        // life: not linear, no `Drop`, and every part plain
        let drops =
            sigs.impls_of.get(id).into_iter().flatten().any(
                |i| matches!(&sigs.impls[i.0 as usize].interface, Some((_, n)) if n == "Drop"),
            );
        match adt.kind {
            AdtKind::Struct => {
                let mut fields = Vec::new();
                let mut ok = true;
                for f in adt.fields.iter().filter(|f| f.logical) {
                    diags.push((
                        adt.file,
                        codes::not_yet(
                            f.span,
                            "this logical field",
                            "proof or permission fields in a source struct",
                        ),
                    ));
                    ok = false;
                }
                for f in adt.fields.iter().filter(|f| !f.logical) {
                    match lw.core_ty(f.ty) {
                        Some(t) => fields.push((f.name.clone(), t)),
                        None => {
                            diags.push((
                                adt.file,
                                codes::not_yet(
                                    f.span,
                                    "this field's type",
                                    "a field of a type the core cannot hold yet",
                                ),
                            ));
                            ok = false;
                        }
                    }
                }
                if ok {
                    let plain = !adt.not_discard
                        && !drops
                        && adt.fields.iter().all(|f| f.logical || lw.plain(f.ty));
                    program.structs.push(StructDecl {
                        linear: adt.not_discard,
                        invariants: Vec::new(),
                        linkage,
                        name,
                        fields,
                        copy: adt.copy,
                        plain,
                    });
                }
            }
            AdtKind::Enum => {
                let mut variants = Vec::new();
                let mut ok = true;
                for v in &adt.variants {
                    let mut payload = Vec::new();
                    for t in &v.payload {
                        match lw.core_ty(*t) {
                            Some(c) => payload.push(c),
                            None => {
                                diags.push((
                                    adt.file,
                                    codes::not_yet(
                                        v.span,
                                        "this variant's payload",
                                        "a payload of a type the core cannot hold yet",
                                    ),
                                ));
                                ok = false;
                            }
                        }
                    }
                    variants.push((v.name.clone(), payload));
                }
                if ok {
                    let plain = !adt.not_discard
                        && !drops
                        && adt
                            .variants
                            .iter()
                            .all(|v| v.payload.iter().all(|t| lw.plain(*t)));
                    program.enums.push(EnumDecl {
                        linkage,
                        name,
                        variants,
                        copy: adt.copy,
                        plain,
                    });
                }
            }
            AdtKind::Union => {
                diags.push((adt.file, codes::not_yet(at, "a union", "a union")));
            }
        }
    }

    // what has no core form yet is reported, so that a program is never
    // taken to be checked in the core with a part of it left out unsaid
    for (i, item) in resolved
        .world
        .items
        .iter()
        .enumerate()
        .filter(|(_, it)| !in_std(it.file))
    {
        if let Some(ty) = sigs.foreign_aliases.get(&ItemId(i as u32)) {
            let lw = lower::Types {
                sigs,
                names: &names,
                local: None,
            };
            match lw.core_ty(*ty) {
                Some(target) => {
                    if item.vis == proverb_resolve::Vis::Public {
                        program.type_exports.push((item.name.clone(), target));
                    }
                    continue;
                }
                None => {
                    diags.push((
                        item.file,
                        codes::not_yet(
                            item.name_span,
                            "alias target",
                            "an extern alias target outside the core fragment",
                        ),
                    ));
                    continue;
                }
            }
        }
        let what = match item.kind {
            proverb_resolve::ItemKind::Const => "a constant",
            proverb_resolve::ItemKind::Static => "a static",
            proverb_resolve::ItemKind::Interface => "a trait",
            proverb_resolve::ItemKind::Prop => "a proposition",
            proverb_resolve::ItemKind::Perm => "a permission",
            proverb_resolve::ItemKind::Type => "a type alias",
            _ => continue,
        };
        diags.push((
            item.file,
            codes::not_yet(item.name_span, "declared here", what),
        ));
    }
    // each function on its own, on whichever thread takes it
    let lowered = proverb_resolve::in_parallel(sigs.fns.len(), threads, |i| {
        let f = &sigs.fns[i];
        if in_std(f.file) {
            return None;
        }
        let interface = f
            .owner
            .and_then(|o| sigs.impls[o.0 as usize].interface.as_ref());
        let left_out = if f.logic {
            Some("a logic fn")
        } else if interface.is_some() {
            Some("a method of an implementation of a trait")
        } else {
            None
        };
        if let Some(what) = left_out {
            return Some(Err(Box::new(codes::not_yet(
                f.name_span,
                "declared here",
                what,
            ))));
        }
        let Some(body) = checked.bodies.get(i).and_then(|b| b.as_ref()) else {
            return Some(Err(Box::new(codes::not_yet(
                f.name_span,
                "declared here",
                "a function whose body is not checked",
            ))));
        };
        Some(lower::function(
            resolved,
            checked,
            &names,
            FnId(i as u32),
            f,
            body,
        ))
    });
    for (f, r) in sigs.fns.iter().zip(lowered) {
        match r {
            Some(Ok(decl)) => program.fns.push(decl),
            Some(Err(d)) => diags.push((f.file, *d)),
            None => {}
        }
    }
    diags.sort_by_key(|(f, d)| (f.0, d.primary.span.start));
    Elaborated { program, diags }
}

/// Whether the core checker accepts the program, as a diagnostic if not:
/// where in the source it is cannot be said yet, so it is reported at the
/// function the checker names, or at the start of the first file.
pub fn check_core(resolved: &Resolved, elaborated: &Elaborated) -> Option<(FileId, Diagnostic)> {
    let err = proverb_core::check_program(&elaborated.program).err()?;
    // the checker's messages start with the function's name
    let at = resolved.world.items.iter().find(|it| {
        err.starts_with(&format!("{}:", it.name)) || err.contains(&format!("`{}`", it.name))
    });
    let (file, span) = match at {
        Some(it) => (it.file, it.name_span),
        None => (FileId(0), proverb_syntax::Span::at(0)),
    };
    Some((file, codes::core_rejected(span, &err)))
}
