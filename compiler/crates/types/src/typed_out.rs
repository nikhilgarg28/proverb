//! The typed tree of a checked declaration (`proverb-typed`), for
//! elaboration and for the Lean elaboration model.
//!
//! A tree is made from what checking found: the signatures, the body's
//! types and calls, and the syntax tree. Nothing here decides a type; it
//! writes down, as nodes, what checking decided, and every step the source
//! leaves implicit: each read of a place is a move or a copy, a primitive
//! operator is a call of its trait member, `&&` and `||` are `if`s.
//!
//! A declaration that uses a form this stage does not cover yet gets no
//! tree: [`emit_fn`] answers [`Unsupported`] with the node and what it is,
//! and the caller reports it. So a type this stage does not know never
//! reaches elaboration.
//!
//! The tables of a tree are filled in the order of a fixed walk of the
//! declaration, so its bytes depend on the declaration and the signatures
//! alone, never on the number of threads.

use crate::check::{Body, CallImpl, ConstValue};
use crate::items::{FnId, FnSig, GenericKind, Mode, Sigs};
use crate::ty::{HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOGICAL, Kind, Std, Ty, View};
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Resolved};
use proverb_syntax::{Kind as K, Node};
use proverb_typed as t;
use std::collections::{HashMap, HashSet};

mod logic;

/// A form this stage does not put in a tree yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// the syntax node, in the declaration's file
    pub node: u32,
    /// what it is, in source terms
    pub what: String,
}

type R<T> = Result<T, Unsupported>;

/// An operand of a comparison: written, or bound to a local before.
#[derive(Clone, Copy)]
enum Operand<'a> {
    Node(Node<'a>),
    Temp {
        local: t::LocalId,
        ty: Ty,
        ty_id: t::TyId,
        at: Node<'a>,
    },
}

fn unsupported_at<T>(node: u32, what: impl Into<String>) -> R<T> {
    Err(Unsupported {
        node,
        what: what.into(),
    })
}

fn unsupported<T>(node: Node<'_>, what: impl Into<String>) -> R<T> {
    Err(Unsupported {
        node: node.index(),
        what: what.into(),
    })
}

/// The canonical path of an item: its module's path, then its name.
pub fn item_path(resolved: &Resolved, id: ItemId) -> String {
    let world = &resolved.world;
    let item = world.item(id);
    let mut path = world.module(item.module).path.join("::");
    path.push_str("::");
    path.push_str(&item.name);
    path
}

/// The canonical path of a function: a free function by its item, a
/// method by its owner's path, a trait member by its trait's, a member of
/// a trait implementation by the implementation's.
pub fn fn_path(resolved: &Resolved, sigs: &Sigs, id: FnId) -> String {
    let f = &sigs.fns[id.0 as usize];
    if let Some(item) = sigs
        .fn_of_item
        .iter()
        .find(|(_, g)| **g == id)
        .map(|(item, _)| *item)
        .filter(|item| {
            matches!(
                resolved.world.item(*item).kind,
                ItemKind::Fn | ItemKind::Macro
            )
        })
        && f.owner.is_none()
        && f.trait_owner.is_none()
    {
        return item_path(resolved, item);
    }
    if let Some(trait_id) = f.trait_owner
        && f.owner.is_none()
    {
        return format!("{}::{}", item_path(resolved, trait_id), f.name);
    }
    if let Some(owner) = f.owner {
        return format!("{}::{}", impl_path(resolved, sigs, owner), f.name);
    }
    // A function declared in a block: its identity tells it apart.
    let file = &resolved.world.file(f.file);
    let module = resolved.world.module(file.module).path.join("::");
    format!(
        "{module}::{}#{}",
        f.name,
        sigs.identities.mark(f.file, f.node)
    )
}

/// An implementation block: inherent ones are named by their type, trait
/// implementations by their module and their identity's mark.
pub fn impl_path(resolved: &Resolved, sigs: &Sigs, id: crate::items::ImplId) -> String {
    let imp = &sigs.impls[id.0 as usize];
    let file = resolved.world.file(imp.home().0);
    let module = resolved.world.module(file.module).path.join("::");
    if imp.interface.is_none()
        && let Kind::Adt(adt, _) = sigs.interner.global_kind(imp.self_ty)
    {
        return item_path(resolved, adt);
    }
    // a generated implementation is known by its subject, macro and
    // template together (`Identities::generated`), since one template
    // declares one for each subject
    let mark = match imp.generated.and_then(|g| g.identity) {
        Some(identity) => identity[..4].iter().map(|b| format!("{b:02x}")).collect(),
        None => sigs.identities.module_mark(imp.file, imp.node),
    };
    format!("{module}::impl#{mark}")
}

/// The typed tree of a runtime function with a checked body, or of one
/// with no body (a required trait member) when `body` is empty.
pub fn emit_fn(resolved: &Resolved, sigs: &Sigs, body: &Body, id: FnId) -> R<t::TypedDecl> {
    let f = &sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
    e.equalities = &f.equalities;
    let path = e.path(fn_path(resolved, sigs, id));
    let kind = e.fn_decl(decl, f)?;
    let kind = if f.logic && !f.permission_step {
        t::DeclKind::LogicFn(kind)
    } else {
        t::DeclKind::Fn(kind)
    };
    Ok(e.finish(path, f.file, f.node, kind))
}

/// The typed tree of a method a use of a declaring macro generated
/// (`macro.fn.tier`): its template's, typed with the macro's body, where
/// the template was checked, with the subject for the macro's type
/// parameter.
fn emit_generated(resolved: &Resolved, checked: &crate::Checked, id: FnId) -> R<t::TypedDecl> {
    let sigs = &checked.sigs;
    let f = &sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    let Some(g) = f.generated else {
        return unsupported(decl, "a generated method with no use");
    };
    let m = &sigs.fns[g.r#macro.0 as usize];
    let Some(body) = checked
        .bodies
        .get(g.r#macro.0 as usize)
        .and_then(|b| b.as_ref())
    else {
        return unsupported(decl, "a generated method whose macro was not checked");
    };
    // what the run placed at each splice of the template: a field of the
    // subject, or its type (`macro.value.decl`)
    let placed: Vec<(u32, crate::declaring::Placed)> = checked
        .declaring
        .as_ref()
        .and_then(|d| d.runs.iter().find(|r| r.use_index == g.use_index))
        .map(|run| {
            let macro_decl = resolved.world.file(m.file).parsed.tree.node(m.node);
            let mut templates = Vec::new();
            if let Some(block) = macro_decl.child(K::Block) {
                templates_in(block, &mut templates);
            }
            templates
                .get(run.template as usize)
                .map(|t| {
                    own_parts(*t)
                        .0
                        .iter()
                        .map(|s| s.index())
                        .zip(run.parts.iter().copied())
                        .collect()
                })
                .unwrap_or_default()
        })
        .unwrap_or_default();
    let fields = &sigs.adts[&g.subject].fields;
    let field_of = |p: crate::declaring::Placed| match p {
        crate::declaring::Placed::FieldType(k) | crate::declaring::Placed::Field(k) => {
            fields.get(k as usize)
        }
    };
    // the types only the run knows: each a type parameter the macro's body
    // was checked with, standing here for the field's type
    let view = crate::ty::View {
        global: &sigs.interner,
        local: &body.local,
    };
    let mut opaque: HashMap<u32, Ty> = HashMap::new();
    for &(node, p) in &placed {
        if let (Some(&(_, ty)), Some(field)) =
            (body.spliced.iter().find(|(n, _)| *n == node), field_of(p))
            && let Kind::Param(i) = view.kind(ty)
        {
            opaque.insert(i, field.ty);
        }
    }
    let mut generics = m.generics.clone();
    let mut extended = Vec::new();
    if let Some(&most) = opaque.keys().max() {
        for i in generics.len() as u32..=most {
            let mut g = m
                .generics
                .first()
                .cloned()
                .unwrap_or_else(|| crate::items::Generic {
                    decl: u32::MAX,
                    name: String::new(),
                    kind: GenericKind::Type,
                    opaque_index: None,
                    maybe_linear: true,
                    copy: false,
                    logical: false,
                    bound_nodes: Vec::new(),
                    default: None,
                    in_contract: false,
                    closed: false,
                });
            g.decl = u32::MAX;
            g.name = format!("$placed#{i}");
            g.bound_nodes = Vec::new();
            extended.push(i);
            generics.push(g);
        }
    }
    let mut e = Emit::new(resolved, sigs, body, &generics, f.file);
    for &(node, p) in &placed {
        if let (crate::declaring::Placed::Field(_), Some(field)) = (p, field_of(p)) {
            e.spliced_fields.insert(node, field.name.clone());
        }
    }
    let path = e.path(fn_path(resolved, sigs, id));
    let kind = t::DeclKind::Fn(e.fn_decl(decl, f)?);
    // each placed type as the typed program writes it
    let mut placed_tys = Vec::new();
    for i in &extended {
        if let Some(&ty) = opaque.get(i) {
            placed_tys.push((format!("$placed#{i}"), e.ty(decl, ty)?));
        }
    }
    let mut d = e.finish(path, f.file, f.node, kind);
    for (name, tid) in placed_tys {
        let concrete = d.tys[tid.0 as usize].clone();
        for ty in &mut d.tys {
            if matches!(ty, t::Ty::Param(p) if *p == name) {
                *ty = concrete.clone();
            }
        }
    }
    // the subject for the macro's type parameter
    if let Some(name) = crate::declaring::subject_param(sigs, m)
        .and_then(|i| m.generics.get(i))
        .map(|g| g.name.clone())
    {
        let subject = t::PathId(d.paths.len() as u32);
        d.paths.push(item_path(resolved, g.subject));
        for ty in &mut d.tys {
            if matches!(ty, t::Ty::Param(p) if *p == name) {
                *ty = t::Ty::Adt {
                    path: subject,
                    args: Vec::new(),
                    indices: Vec::new(),
                };
            }
        }
    }
    Ok(d)
}

/// The typed tree of a trait declaration. Its type parameters are the
/// trait's own, without `Self`; a bound on `Self` is a supertrait.
pub fn emit_trait(resolved: &Resolved, sigs: &Sigs, id: ItemId) -> R<t::TypedDecl> {
    let tr = &sigs.traits[&id];
    let decl = resolved.world.file(tr.file).parsed.tree.node(tr.node);
    let empty = Body::default();
    let mut scope = vec![crate::items::Generic {
        decl: u32::MAX,
        name: "Self".into(),
        kind: GenericKind::Type,
        opaque_index: None,
        maybe_linear: true,
        copy: false,
        logical: false,
        bound_nodes: Vec::new(),
        default: None,
        in_contract: false,
        closed: false,
    }];
    scope.extend(tr.generics.iter().cloned());
    let mut e = Emit::new(resolved, sigs, &empty, &scope, tr.file);
    e.equalities = &tr.equalities;
    let path = e.path(item_path(resolved, id));
    // its opaque indices: locals, which its bounds name
    let indices = e.opaque_indices(decl, &tr.generics)?;
    let mut supertraits = Vec::new();
    let mut own = Vec::new();
    for b in &tr.bounds {
        match e.view.kind(b.receiver) {
            Kind::Param(0) => supertraits.push(e.trait_ref(decl, b)?),
            _ => own.push(b.clone()),
        }
    }
    let (mut type_params, wheres) = e.type_params(decl, &scope, &own, false)?;
    type_params.remove(0);
    let mut assoc_decls = Vec::new();
    for a in &tr.associated {
        if a.logical {
            return unsupported(decl, "a logical associated type");
        }
        // a plain one is its name alone
        if a.indices.is_empty() && !a.copy && a.discard && a.bounds.is_empty() {
            continue;
        }
        let member = e.node(a.node);
        let mut indices = Vec::new();
        for index in &a.indices {
            indices.push((index.name.clone(), e.ty(member, index.ty)?));
        }
        let mut bounds = Vec::new();
        for b in &a.bounds {
            bounds.push(e.trait_ref(member, b)?);
        }
        assoc_decls.push(t::AssocDecl {
            name: a.name.clone(),
            indices,
            copy: a.copy,
            maybe_linear: !a.discard,
            bounds,
        });
    }
    let assocs = tr.associated.iter().map(|a| a.name.clone()).collect();
    let mut members = Vec::new();
    for &m in &tr.methods {
        let name = sigs.fns[m.0 as usize].name.clone();
        members.push((name, e.path(fn_path(resolved, sigs, m))));
    }
    let locals = std::mem::take(&mut e.locals);
    let kind = t::DeclKind::Trait(t::TraitDecl {
        type_params,
        indices,
        locals,
        wheres,
        supertraits,
        assocs,
        members,
        assoc_decls,
    });
    Ok(e.finish(path, tr.file, tr.node, kind))
}

/// The typed tree of an `impl` block: inherent or of a trait.
///
/// `associated` holds, for each associated type of the implementation,
/// what checking found in the logical code of its value.
pub fn emit_impl(
    resolved: &Resolved,
    sigs: &Sigs,
    associated: &[Option<Body>],
    id: crate::items::ImplId,
) -> R<t::TypedDecl> {
    let imp = &sigs.impls[id.0 as usize];
    let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
    // what meets each `where` bound of the implemented trait, its types
    // read through the view
    let mut store = crate::ty::Types::new(&sigs.interner);
    let evidence = crate::founded::where_evidence(sigs, &mut store, id);
    let empty = Body {
        local: store.into_local(),
        ..Body::default()
    };
    let mut e = Emit::new(resolved, sigs, &empty, &imp.generics, imp.file);
    e.equalities = &imp.equalities;
    let path = e.path(impl_path(resolved, sigs, id));
    // its opaque indices: locals, which its types name
    let indices = e.opaque_indices(decl, &imp.generics)?;
    let (type_params, wheres) = e.type_params(decl, &imp.generics, &imp.bounds, false)?;
    let r#trait = match &imp.interface {
        None => None,
        Some((Def::Item(interface), _)) => {
            let Some(arguments) = imp.interface_args.clone() else {
                return unsupported(decl, "an implementation of a trait with logical arguments");
            };
            Some(e.trait_ref_at(
                decl,
                &crate::items::TraitApplication {
                    interface: *interface,
                    receiver: imp.self_ty,
                    arguments,
                },
                &imp.interface_indices,
            )?)
        }
        Some(_) => {
            return unsupported(
                decl,
                "an implementation of a trait this stage does not know",
            );
        }
    };
    let self_ty = e.ty(decl, imp.self_ty)?;
    let mut assoc_tys = Vec::new();
    let mut assoc_values = Vec::new();
    for (k, a) in imp.associated.iter().enumerate() {
        let Some(value) = a.value else {
            return unsupported(decl, "an associated type with no definition");
        };
        if a.logical {
            return unsupported(decl, "a logical associated type");
        }
        if !a.indexed {
            assoc_tys.push((a.name.clone(), e.ty(decl, value)?));
            continue;
        }
        // its indices are the locals of its value, which may name them
        let member = e.node(a.node);
        let Some(written) = member
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))
        else {
            return unsupported(member, "an associated type with no definition");
        };
        let body = associated.get(k).and_then(|b| b.as_ref()).unwrap_or(&empty);
        let outer = std::mem::replace(&mut e.body, body);
        let outer_locals = std::mem::take(&mut e.locals);
        let outer_index = std::mem::take(&mut e.local_index);
        let mut indices = Vec::new();
        let mut emitted = Ok(());
        for index in &a.indices {
            match e.ty(member, index.ty) {
                Ok(ty) => {
                    let token = e.node(index.decl);
                    indices.push(e.declare(token, &index.name, ty, false));
                }
                Err(err) => {
                    emitted = Err(err);
                    break;
                }
            }
        }
        let value = emitted.and_then(|()| e.written_ty(written, value));
        e.body = outer;
        let locals = std::mem::replace(&mut e.locals, outer_locals);
        e.local_index = outer_index;
        assoc_values.push(t::AssocValue {
            name: a.name.clone(),
            indices,
            locals,
            value: value?,
        });
    }
    let mut members = Vec::new();
    for &m in &imp.methods {
        let name = sigs.fns[m.0 as usize].name.clone();
        members.push((name, e.path(fn_path(resolved, sigs, m))));
    }
    let mut where_impls = Vec::new();
    for found in &evidence {
        let Some(found) = found else {
            return unsupported(
                decl,
                "an implementation whose trait's `where` bounds are not met",
            );
        };
        where_impls.push(e.impl_ref(decl, found)?);
    }
    let locals = std::mem::take(&mut e.locals);
    let kind = t::DeclKind::Impl(t::ImplDecl {
        type_params,
        indices,
        locals,
        wheres,
        where_impls,
        r#trait,
        self_ty,
        assoc_tys,
        members,
        assoc_values,
    });
    Ok(e.finish(path, imp.file, imp.node, kind))
}

struct Emit<'a> {
    resolved: &'a Resolved,
    sigs: &'a Sigs,
    body: &'a Body,
    /// the generic parameters in scope
    generics: &'a [crate::items::Generic],
    /// their names in the typed program (`unique_names`)
    names: Vec<String>,
    /// The name of each type parameter a trait value pattern opens, the
    /// parameters after `generics`, in order (`gen.any.destructure`): its
    /// name in the pattern, with `$k` added when an earlier parameter has
    /// that name.
    opened: Vec<String>,
    file: FileId,
    text: &'a str,
    view: View<'a>,
    paths: Vec<String>,
    path_index: HashMap<String, u32>,
    tys: Vec<t::Ty>,
    ty_index: HashMap<t::Ty, u32>,
    terms: Vec<t::Expr>,
    locals: Vec<t::LocalDecl>,
    /// by the token that declares the local
    local_index: HashMap<u32, t::LocalId>,
    /// whether a pattern emitted since this was last cleared binds a part
    /// that is not `Copy` by value: one that moves out of what it matches
    moves: bool,
    /// inside logical code: expressions are terms and propositions
    logic: bool,
    /// The call of `f(..) # (..)` being emitted, with what is written for
    /// each entry of its `needs`.
    givens: Option<(u32, Vec<Option<Node<'a>>>)>,
    /// The `# (..)` names of a `let` around a loop, by the loop's node
    /// (`ops.loop.gives`).
    loop_binds: Option<(u32, Node<'a>)>,
    /// the `gives` of each loop around, innermost first, for its `break`s'
    /// entries by name (`ops.loop.gives`)
    loop_gives_nodes: Vec<Option<Node<'a>>>,
    /// the tail `v # (p)` of the `else` block being emitted, with the
    /// loop's `gives`, and the entries it passes once emitted
    exit_tail: Option<(u32, Option<Node<'a>>)>,
    /// In an accessor's body, the expressions whose place it yields: each
    /// is emitted as the place, not read (`fn.accessor`).
    yields: HashSet<u32>,
    exit_entries: Vec<t::Entry>,
    /// the bindings `Tr<N = U>` of the declaration's bounds
    equalities: &'a [crate::items::Equality],
    /// which form of a macro is emitted, if one is
    form: Form,
    /// In a macro's or a code-building function's own code: the parameter
    /// that stands for each of its type parameters, by position
    /// (`macro.fn.code`)
    type_locals: HashMap<u32, t::LocalId>,
    /// the types that code names as type arguments of functions that build
    /// code, each numbered as `Macro::shape_path` numbers it
    shapes: Vec<Ty>,
    /// in a method a derive generated, the field of the subject each
    /// `.$f` names, by the splice's node (`macro.value.decl`)
    spliced_fields: HashMap<u32, String>,
}

/// What of a macro an [`Emit`] is emitting (`macro.fn`).
enum Form {
    /// not a macro
    Plain,
    /// The macro's own code, to run: each type parameter is `()`, since
    /// no value of such a type exists while it runs, and each template is
    /// a call of the function that stands for it.
    Run {
        path: String,
        /// the macro's templates, by node, in the order written
        templates: Vec<u32>,
        /// each body of a filler, by node, with its path: in the macro's
        /// code it is a call of the function that stands for it
        bodies: HashMap<u32, String>,
    },
    /// One template, as code: each of its splices, by node, is a
    /// parameter that stands for what the splice places, and each of its
    /// fillers, by node, is its part and the paths of its bodies.
    Template {
        holes: HashMap<u32, t::LocalId>,
        fills: HashMap<u32, (u32, Vec<String>)>,
    },
}

fn mode(m: Mode) -> t::Mode {
    match m {
        Mode::Val => t::Mode::Val,
        Mode::Shr => t::Mode::Shr,
        Mode::Mut => t::Mode::Mut,
    }
}

fn int_ty(i: crate::ty::IntTy) -> t::IntTy {
    use crate::ty::IntTy as I;
    match i {
        I::I8 => t::IntTy::I8,
        I::I16 => t::IntTy::I16,
        I::I32 => t::IntTy::I32,
        I::I64 => t::IntTy::I64,
        I::I128 => t::IntTy::I128,
        I::Isize => t::IntTy::Isize,
        I::U8 => t::IntTy::U8,
        I::U16 => t::IntTy::U16,
        I::U32 => t::IntTy::U32,
        I::U64 => t::IntTy::U64,
        I::U128 => t::IntTy::U128,
        I::Usize => t::IntTy::Usize,
    }
}

/// The primitive operation a binary operator on primitive operands is
/// (`ops.split`).
fn prim_op(op: &str) -> Option<t::PrimOp> {
    use t::PrimOp as P;
    Some(match op {
        "+" => P::Add,
        "-" => P::Sub,
        "*" => P::Mul,
        "/" => P::Div,
        "%" => P::Rem,
        "&" => P::BitAnd,
        "|" => P::BitOr,
        "^" => P::BitXor,
        "<<" => P::Shl,
        ">>" => P::Shr,
        "==" => P::Eq,
        "!=" => P::Ne,
        "<" => P::Lt,
        "<=" => P::Le,
        ">" => P::Gt,
        ">=" => P::Ge,
        _ => return None,
    })
}

fn compound_operator(op: &str) -> Option<&'static str> {
    Some(match op {
        "+=" => "+",
        "-=" => "-",
        "*=" => "*",
        "/=" => "/",
        "%=" => "%",
        "&=" => "&",
        "|=" => "|",
        "^=" => "^",
        "<<=" => "<<",
        ">>=" => ">>",
        _ => return None,
    })
}

/// The name of each generic parameter, with `$k` added when an earlier
/// one has that name: a binder of a parameter's `Some` may share a written
/// parameter's (`gen.some.param`).
fn unique_names(generics: &[crate::items::Generic]) -> Vec<String> {
    let mut names: Vec<String> = Vec::with_capacity(generics.len());
    for g in generics {
        let mut name = g.name.clone();
        let mut k = 0;
        while names.contains(&name) {
            k += 1;
            name = format!("{}${k}", g.name);
        }
        names.push(name);
    }
    names
}

impl<'a> Emit<'a> {
    fn new(
        resolved: &'a Resolved,
        sigs: &'a Sigs,
        body: &'a Body,
        generics: &'a [crate::items::Generic],
        file: FileId,
    ) -> Self {
        let names = unique_names(generics);
        let mut opened: Vec<String> = Vec::with_capacity(body.opened.len());
        for o in &body.opened {
            let taken = |n: &str| names.iter().any(|g| g == n) || opened.iter().any(|m| m == n);
            let mut name = o.name.clone();
            let mut k = 0;
            while taken(&name) {
                k += 1;
                name = format!("{}${k}", o.name);
            }
            opened.push(name);
        }
        Emit {
            resolved,
            sigs,
            body,
            generics,
            names,
            opened,
            file,
            text: &resolved.world.file(file).text,
            view: View {
                global: &sigs.interner,
                local: &body.local,
            },
            paths: Vec::new(),
            path_index: HashMap::new(),
            tys: Vec::new(),
            ty_index: HashMap::new(),
            terms: Vec::new(),
            locals: Vec::new(),
            local_index: HashMap::new(),
            moves: false,
            logic: false,
            givens: None,
            loop_binds: None,
            loop_gives_nodes: Vec::new(),
            exit_tail: None,
            yields: HashSet::default(),
            exit_entries: Vec::new(),
            equalities: &[],
            form: Form::Plain,
            type_locals: HashMap::new(),
            shapes: Vec::new(),
            spliced_fields: HashMap::new(),
        }
    }

    fn finish(self, path: t::PathId, file: FileId, node: u32, kind: t::DeclKind) -> t::TypedDecl {
        let decl = self.resolved.world.file(file).parsed.tree.node(node);
        let lang = self.lang_item(decl);
        t::TypedDecl {
            lang,
            path,
            paths: self.paths,
            file: file.0,
            node: t::NodeId(node),
            tys: self.tys,
            terms: self.terms,
            kind,
            placed: Vec::new(),
        }
    }

    // ---- tables ------------------------------------------------------

    fn path(&mut self, p: String) -> t::PathId {
        if let Some(&i) = self.path_index.get(&p) {
            return t::PathId(i);
        }
        let i = self.paths.len() as u32;
        self.path_index.insert(p.clone(), i);
        self.paths.push(p);
        t::PathId(i)
    }

    fn intern(&mut self, ty: t::Ty) -> t::TyId {
        if let Some(&i) = self.ty_index.get(&ty) {
            return t::TyId(i);
        }
        let i = self.tys.len() as u32;
        self.ty_index.insert(ty.clone(), i);
        self.tys.push(ty);
        t::TyId(i)
    }

    fn ty(&mut self, at: Node<'_>, ty: Ty) -> R<t::TyId> {
        self.ty_in(at, ty, None)
    }

    /// A type of a declaration's signature, with its parameters replaced
    /// by `args`.
    fn ty_with(&mut self, at: Node<'_>, ty: Ty, args: &[t::TyId]) -> R<t::TyId> {
        self.ty_in(at, ty, Some(args))
    }

    fn ty_list_in(
        &mut self,
        at: Node<'_>,
        tys: &[Ty],
        args: Option<&[t::TyId]>,
    ) -> R<Vec<t::TyId>> {
        tys.iter().map(|ty| self.ty_in(at, *ty, args)).collect()
    }

    /// The type of an index typed by the opaque logical type `item`
    /// (`types.logical.opaque`): `Lifetime`, `AllocId`.
    fn opaque_ty(&mut self, at: Node<'_>, item: ItemId) -> R<t::TyId> {
        if self
            .sigs
            .adts
            .get(&item)
            .is_none_or(|a| !a.generics.is_empty())
        {
            return unsupported(at, "an opaque index type with parameters");
        }
        let path = self.path(item_path(self.resolved, item));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: Vec::new(),
            indices: Vec::new(),
        }))
    }

    /// The index term the typer's argument `part` of an opaque logical
    /// parameter stands for: a logical parameter in scope.
    fn index_arg(&mut self, at: Node<'_>, part: Ty) -> R<t::TermId> {
        let term = self.index_expr(at, part)?;
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(term);
        Ok(id)
    }

    fn index_expr(&mut self, at: Node<'_>, part: Ty) -> R<t::Expr> {
        let Kind::Param(i) = self.view.kind(part) else {
            return unsupported(at, "an index that is not a parameter in scope");
        };
        let Some(g) = self.generics.get(i as usize) else {
            return unsupported(at, "a type parameter out of place");
        };
        let Some(&local) = self.local_index.get(&g.decl) else {
            return unsupported(at, "an index parameter out of place");
        };
        let ty = self.locals[local.0 as usize].ty;
        Ok(t::Expr {
            node: t::NodeId(g.decl),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Local(local),
        })
    }

    fn ty_in(&mut self, at: Node<'_>, ty: Ty, args: Option<&[t::TyId]>) -> R<t::TyId> {
        let out = match self.view.kind(ty) {
            Kind::Int(i) => t::Ty::Int(int_ty(i)),
            Kind::Float(w) => t::Ty::Float { width: w as u32 },
            Kind::Bool => t::Ty::Bool,
            Kind::Char => t::Ty::Char,
            Kind::Str => t::Ty::Str,
            Kind::Never => t::Ty::Never,
            Kind::Nat => t::Ty::Nat,
            Kind::LogicInt => t::Ty::IntLogic,
            Kind::Prop => t::Ty::Prop,
            Kind::Proof => {
                return unsupported(at, "a proof type, whose proposition is not typed yet");
            }
            Kind::Arrow(a, b) => t::Ty::Arrow {
                param: self.ty_in(at, a, args)?,
                ret: self.ty_in(at, b, args)?,
            },
            Kind::Lent(..) => {
                return unsupported(at, "a lent parameter outside a function pointer");
            }
            // an opaque type is the type its function hides, at the
            // call's arguments: Core sees it (`gen.some.compile`)
            Kind::Opaque(f, k, l) => {
                let Some(&hidden) = self
                    .sigs
                    .hidden
                    .get(&f)
                    .and_then(|types| types.get(k as usize))
                else {
                    return unsupported(at, "an opaque type whose hidden type is not known here");
                };
                let parts = self.view.list(l).to_vec();
                let lowered = self.ty_list_in(at, &parts, args)?;
                return self.ty_in(at, hidden, Some(&lowered));
            }
            Kind::Some(..) => return unsupported(at, "a `Some` type out of place"),
            Kind::FnPtr(_, _, true) => {
                return unsupported(at, "an `extern fn` pointer type");
            }
            Kind::FnPtr(l, r, false) => {
                let parts = self.view.list(l).to_vec();
                let mut modes = Vec::with_capacity(parts.len());
                let mut params = Vec::with_capacity(parts.len());
                for p in parts {
                    let (m, p) = match self.view.kind(p) {
                        Kind::Lent(p, true) => (t::Mode::Mut, p),
                        Kind::Lent(p, false) => (t::Mode::Shr, p),
                        _ => (t::Mode::Val, p),
                    };
                    modes.push(m);
                    params.push(self.ty_in(at, p, args)?);
                }
                t::Ty::FnPtr {
                    modes,
                    params,
                    ret: self.ty_in(at, r, args)?,
                }
            }
            Kind::Tuple(l) => {
                let parts = self.view.list(l).to_vec();
                t::Ty::Tuple(self.ty_list_in(at, &parts, args)?)
            }
            Kind::Array(elem, Some(n)) => t::Ty::Array {
                elem: self.ty_in(at, elem, args)?,
                len: t::LenKey::Lit(n),
            },
            Kind::Array(..) => return unsupported(at, "an array whose length is a parameter"),
            Kind::Slice(elem) => t::Ty::Slice(self.ty_in(at, elem, args)?),
            // code is opaque in the core: nothing that runs looks at the
            // type arguments of a type that stands for code, so they are
            // `()` wherever one is written, in a macro's own code and in
            // the fields of the declarations it reads (`f.ty`). The data a
            // macro reads (`Struct`, `Field`, `ConstArray`) keeps its own.
            Kind::Adt(item, l) if self.phantom_code(item) => {
                let unit = self.intern(t::Ty::Tuple(Vec::new()));
                t::Ty::Adt {
                    path: self.path(item_path(self.resolved, item)),
                    args: vec![unit; self.view.list(l).len()],
                    indices: Vec::new(),
                }
            }
            Kind::Adt(item, l) => {
                let parts = self.view.list(l).to_vec();
                // an opaque logical parameter's argument is an index term,
                // outside type identity (`types.logical.opaque`)
                let opaque: Vec<bool> = match self.sigs.adts.get(&item) {
                    Some(adt) if adt.generics.len() == parts.len() => adt
                        .generics
                        .iter()
                        .map(|g| g.kind == GenericKind::Logical && g.opaque_index.is_some())
                        .collect(),
                    _ => vec![false; parts.len()],
                };
                let (mut types, mut indices) = (Vec::new(), Vec::new());
                for (part, opaque) in parts.into_iter().zip(opaque) {
                    if opaque {
                        if args.is_some() {
                            return unsupported(at, "an index argument of a signature's type");
                        }
                        indices.push(self.index_arg(at, part)?);
                    } else {
                        types.push(self.ty_in(at, part, args)?);
                    }
                }
                t::Ty::Adt {
                    path: self.path(item_path(self.resolved, item)),
                    args: types,
                    indices,
                }
            }
            Kind::Std(Std::Ptr, l) => {
                let target = self.view.list(l)[0];
                t::Ty::Ptr(self.ty_in(at, target, args)?)
            }
            Kind::Std(Std::Snap, l) => {
                let of = self.view.list(l)[0];
                t::Ty::Snap(self.ty_in(at, of, args)?)
            }
            Kind::Param(i) if args.is_some() => {
                return args
                    .unwrap()
                    .get(i as usize)
                    .copied()
                    .ok_or_else(|| Unsupported {
                        node: at.index(),
                        what: "a type parameter out of place".into(),
                    });
            }
            // a `let`'s opaque type is the type it hides: Core sees it
            // (`gen.some.compile`), in a macro's own code too, where what a
            // `require` gives hides `Any` (`macro.require`)
            Kind::Param(i)
                if i as usize >= self.generics.len()
                    && let Some(&(_, hidden)) =
                        self.body.let_hidden.iter().find(|(p, _)| *p == i) =>
            {
                return self.ty_in(at, hidden, args);
            }
            // what a compile-time call's `Some` result hides is the
            // callee's hidden type at the call's arguments: the code that
            // runs has it (`gen.some.compile`)
            Kind::Param(i)
                if matches!(self.form, Form::Run { .. })
                    && let Some(&(_, node, k)) =
                        self.body.call_opened.iter().find(|(p, _, _)| *p == i) =>
            {
                let Some(call) = self.body.calls.get(&node) else {
                    return unsupported(at, "an opaque type of a call this stage did not resolve");
                };
                let Some(&hidden) = self
                    .sigs
                    .hidden
                    .get(&call.function)
                    .and_then(|types| types.get(k as usize))
                else {
                    return unsupported(at, "an opaque type whose hidden type is not known here");
                };
                let lowered = self.ty_list_in(at, &call.arguments.clone(), args)?;
                return self.ty_in(at, hidden, Some(&lowered));
            }
            Kind::Param(_) if matches!(self.form, Form::Run { .. }) => t::Ty::Tuple(Vec::new()),
            Kind::Param(i) if i as usize >= self.generics.len() => {
                let Some(name) = self
                    .body
                    .opened
                    .iter()
                    .position(|o| o.index == i)
                    .and_then(|j| self.opened.get(j))
                else {
                    return unsupported(at, "a type parameter out of place");
                };
                t::Ty::Param(name.clone())
            }
            Kind::Param(i) => {
                let Some(g) = self.generics.get(i as usize) else {
                    return unsupported(at, "a type parameter out of place");
                };
                if g.kind != GenericKind::Type {
                    return unsupported(at, "a type that depends on a logical parameter");
                }
                t::Ty::Param(self.names[i as usize].clone())
            }
            Kind::Std(s @ (Std::Abort | Std::Heap | Std::Globals), _) => t::Ty::Adt {
                path: self.path(format!("std::perm::{}", s.name())),
                args: Vec::new(),
                indices: Vec::new(),
            },
            // `Alive(k)` (`life.types`): its index, the lifetime key
            Kind::Std(Std::Alive, l) => {
                let key = self.view.list(l)[0];
                let index = self.index_arg(at, key)?;
                t::Ty::Adt {
                    path: self.path("std::lifetime::Alive".to_string()),
                    args: Vec::new(),
                    indices: vec![index],
                }
            }
            // `Deed<C>(..)` where the checker infers the type: only
            // parameters are index terms of its types, so it carries none.
            // Elaboration takes a permission's Core type from the binding
            // that introduced it, and refuses to lower this one.
            Kind::Std(Std::Deed, l) => {
                let charter = self.view.list(l)[0];
                t::Ty::Adt {
                    path: self.path("std::perm::Deed".to_string()),
                    args: vec![self.ty_in(at, charter, args)?],
                    indices: Vec::new(),
                }
            }
            // `<T as Trait<..>>::Name`: the receiver first, then the trait's
            // arguments
            Kind::Associated(item, member, l) => {
                let parts = self.view.list(l).to_vec();
                let trait_file = self.resolved.world.item(item).file;
                let file = self.resolved.world.file(trait_file);
                let name = file.parsed.tree.node(member).text(&file.text).to_string();
                t::Ty::Assoc {
                    r#trait: self.path(item_path(self.resolved, item)),
                    name,
                    args: self.ty_list_in(at, &parts, args)?,
                    indices: Vec::new(),
                }
            }
            Kind::ScopedIndex(..) | Kind::LocalIndex(..) => {
                return unsupported(at, "a type indexed by a logical value");
            }
            Kind::Any(l, body) => {
                let hidden = self.view.list(l).to_vec();
                let mut binders = Vec::with_capacity(hidden.len());
                for h in hidden {
                    binders.push(self.any_binder(at, h, args)?);
                }
                t::Ty::Any {
                    binders,
                    body: self.ty_in(at, body, args)?,
                }
            }
            Kind::BoundVar(depth, index) => t::Ty::Bound { depth, index },
            Kind::Hidden(..) | Kind::HiddenValue(_) | Kind::Trait(..) | Kind::Equal(..) => {
                return unsupported(at, "a part of a trait value type out of place");
            }
            Kind::Var(_) => return unsupported(at, "a type inference could not settle"),
            Kind::Unknown => return unsupported(at, "a type this stage does not check yet"),
            Kind::Error => return unsupported(at, "a type with an error"),
        };
        Ok(self.intern(out))
    }

    /// A type binder of a trait value type: its traits, with the
    /// associated types its bound fixes as their bindings.
    fn any_binder(&mut self, at: Node<'_>, h: Ty, args: Option<&[t::TyId]>) -> R<t::AnyBinder> {
        let Kind::Hidden(entries, flags) = self.view.kind(h) else {
            return unsupported(at, "a trait value type with a logical binder");
        };
        if flags & HIDDEN_LOGICAL != 0 {
            return unsupported(at, "a trait value type whose hidden type is logical");
        }
        let mut bounds: Vec<(ItemId, t::TraitRef)> = Vec::new();
        for e in self.view.list(entries).to_vec() {
            match self.view.kind(e) {
                Kind::Trait(item, l) => {
                    // a trait value's binders carry no index terms in Core
                    // yet (`core.any.type`)
                    let logical = self.sigs.traits.get(&item).is_some_and(|tr| {
                        tr.generics.iter().any(|g| g.kind == GenericKind::Logical)
                    });
                    if logical {
                        return unsupported(
                            at,
                            "a trait value type whose bound has a logical argument",
                        );
                    }
                    let parts = self.view.list(l).to_vec();
                    let r = t::TraitRef {
                        r#trait: self.path(item_path(self.resolved, item)),
                        args: self.ty_list_in(at, &parts, args)?,
                        indices: Vec::new(),
                        bindings: Vec::new(),
                    };
                    bounds.push((item, r));
                }
                Kind::Equal(projection, value) => {
                    let Kind::Associated(item, member, _) = self.view.kind(projection) else {
                        return unsupported(
                            at,
                            "an equality on a type that is not an associated type",
                        );
                    };
                    let file = self
                        .resolved
                        .world
                        .file(self.resolved.world.item(item).file);
                    let name = file.parsed.tree.node(member).text(&file.text).to_string();
                    let value = self.ty_in(at, value, args)?;
                    let Some((_, r)) = bounds.iter_mut().find(|(i, _)| *i == item) else {
                        return unsupported(at, "an equality on a trait the bound does not name");
                    };
                    r.bindings.push((name, value));
                }
                _ => return unsupported(at, "a part of a trait value type out of place"),
            }
        }
        Ok(t::AnyBinder {
            bounds: bounds.into_iter().map(|(_, r)| r).collect(),
            maybe_linear: flags & HIDDEN_LINEAR != 0,
            copy: flags & HIDDEN_COPY != 0,
        })
    }

    fn ty_list(&mut self, at: Node<'_>, tys: &[Ty]) -> R<Vec<t::TyId>> {
        tys.iter().map(|ty| self.ty(at, *ty)).collect()
    }

    fn bool(&mut self) -> t::TyId {
        self.intern(t::Ty::Bool)
    }

    /// The type checking found for an expression.
    fn expr_ty(&mut self, n: Node<'a>) -> R<t::TyId> {
        match self.body.exprs.get(&n.index()) {
            // a proof whose proposition checking does not track, as a
            // `match` that proves one thing in every arm: the proposition
            // is the one expected where it stands, which elaboration knows
            Some(&ty) if self.view.kind(ty) == Kind::Proof => Ok(self.proof_from_callee(n)),
            Some(&ty) => self.ty(n, ty),
            None => unsupported(n, "an expression this stage did not type"),
        }
    }

    /// Whether `item` is a type of `std::macros` that stands for code and
    /// holds nothing: `Expr`, `Type`, `Items`, `Fields`, `Impl`.
    fn phantom_code(&self, item: ItemId) -> bool {
        const PHANTOM: [&str; 5] = [
            "macros.expr",
            "macros.type",
            "macros.items",
            "macros.fields",
            "macros.impl",
        ];
        PHANTOM
            .iter()
            .any(|name| self.resolved.world.lang_item(name) == Some(item))
    }

    fn is_copy(&self, ty: Ty) -> bool {
        match self.view.kind(ty) {
            Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Never => true,
            Kind::Std(Std::Ptr, _) | Kind::FnPtr(..) => true,
            Kind::Tuple(l) => self.view.list(l).iter().all(|t| self.is_copy(*t)),
            Kind::Array(elem, _) => self.is_copy(elem),
            Kind::Adt(item, _) => self.sigs.adts.get(&item).is_some_and(|a| a.copy),
            // a type a pattern opened (after the declaration's own
            // generics) is not `Copy`: a binder's `Copy` bound is not built
            Kind::Param(i) => self.generics.get(i as usize).is_some_and(|g| g.copy),
            _ => false,
        }
    }

    // ---- the declaration ---------------------------------------------

    /// The node `index` of the declaration's file.
    fn node(&self, index: u32) -> Node<'a> {
        self.resolved.world.file(self.file).parsed.tree.node(index)
    }

    fn declare(&mut self, token: Node<'_>, name: &str, ty: t::TyId, mutable: bool) -> t::LocalId {
        let id = t::LocalId(self.locals.len() as u32);
        self.locals.push(t::LocalDecl {
            name: name.to_string(),
            ty,
            mutable,
            node: t::NodeId(token.index()),
        });
        self.local_index.insert(token.index(), id);
        id
    }

    fn fn_decl(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<t::FnDecl> {
        if !f.record_needs.is_empty() || !f.record_gives.is_empty() {
            return unsupported(decl, "a deed record in `needs` or `gives`");
        }
        // a macro's own code has its signature as written, and no type
        // parameters: each is `()` while it runs
        let run = matches!(self.form, Form::Run { .. });
        let own = |i: usize, ty: Ty| match &f.written {
            Some(w) if run => w.0[i],
            _ => ty,
        };
        let tree = &self.resolved.world.file(self.file).parsed.tree;
        // the logical parameters, `<p: Prop>`, `<k: Lifetime>`: locals at
        // their types, which the signature's types and terms name
        let mut generic = Vec::new();
        for (g, lt) in f.generics.iter().zip(&f.logical_tys) {
            if g.kind != GenericKind::Logical {
                continue;
            }
            if g.default.is_some() {
                return unsupported(decl, "a logical parameter with a default");
            }
            let ty = match (lt, g.opaque_index) {
                (_, Some(item)) => self.opaque_ty(decl, item)?,
                (Some(lt), None) => self.ty(decl, *lt)?,
                (None, None) => {
                    return unsupported(decl, "a declaration with a logical index parameter");
                }
            };
            let local = self.declare(tree.node(g.decl), &g.name, ty, false);
            generic.push((local, None));
        }
        let (type_params, wheres) = if run {
            (Vec::new(), Vec::new())
        } else {
            self.type_params(decl, &f.generics, &f.bounds, true)?
        };
        let mut params = if run {
            self.type_value_params(decl, f)?
        } else {
            Vec::new()
        };
        if let Some((m, token)) = f.receiver {
            let Some(self_ty) = f.written_receiver.or(f.self_ty) else {
                return unsupported(decl, "a method with no type for `self`");
            };
            let token = tree.node(token);
            let ty = self.ty(token, self_ty)?;
            let local = self.declare(token, "self", ty, false);
            params.push(t::Param {
                local,
                mode: mode(m),
                ty,
            });
        }
        let written: Vec<Node<'a>> = decl
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::Param)
            .collect();
        if written.len() != f.params.len() {
            return unsupported(decl, "a parameter list this stage did not read");
        }
        for (i, (p, syntax)) in f.params.iter().zip(written).enumerate() {
            let token = tree.node(p.decl);
            let ty = match syntax
                .children()
                .find(|c| crate::items::is_type_node(c.kind()))
            {
                Some(written) => self.written_ty(written, own(i, p.ty))?,
                None => self.ty(token, own(i, p.ty))?,
            };
            let local = self.declare(token, &p.name, ty, p.mutable);
            params.push(t::Param {
                local,
                mode: mode(p.mode),
                ty,
            });
        }
        // an accessor's body yields a place: its tails and returns are
        // places, not reads
        let ret_mode = mode(f.ret_mode);
        if ret_mode != t::Mode::Val
            && let Some(block) = decl.child(K::Block)
        {
            yielded(block, &mut self.yields);
            returned(block, &mut self.yields);
        }
        // a written result type: a proof type takes its proposition from it
        let written_ret = decl
            .child(K::Ret)
            .and_then(|r| r.children().find(|c| crate::items::is_type_node(c.kind())));
        // the result, each named part as written and in scope in the parts
        // after it (`-> (at: Asset<C>, deed: Deed<C>(at, s))`)
        let own_ret = if run { f.own_ret() } else { f.ret };
        let (ret, result, result_parts) = self.result(decl, own_ret, written_ret)?;
        let needs = self.needs(decl, f)?;
        let gives = self.gives(decl, f)?;
        // `#[decreases(e)]`: the measure, logical code over the parameters
        // (`logic.fn.total`)
        let decreases = match decl.children().find_map(proverb_syntax::decreases_measure) {
            Some(m) => {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(m);
                self.logic = was;
                Some(e?)
            }
            None => None,
        };
        let body = match decl.child(K::Block).filter(|b| !crate::check::elided(*b)) {
            Some(block) if !f.logic || f.permission_step => Some(self.block(block)?),
            // a logic fn's body is logical code: a term, or a proof
            Some(block) => {
                let was = std::mem::replace(&mut self.logic, true);
                let body = self.block(block);
                self.logic = was;
                Some(body?)
            }
            None => None,
        };
        Ok(t::FnDecl {
            type_params,
            wheres,
            generic,
            params,
            needs,
            ret,
            ret_mode,
            result,
            result_parts,
            gives,
            decreases,
            attrs: t::FnAttrs {
                lang: self.lang_item(decl),
                trusted: decl.child(K::TrustedNote).is_some(),
                // a logic fn with a permission in its signature is an
                // erased action (`logic.fn.kinds`)
                erased: f.logic && f.permission_step,
                ..t::FnAttrs::default()
            },
            unwritten: self
                .body
                .unwritten
                .iter()
                .filter_map(|n| self.local_index.get(n).copied())
                .collect(),
            locals: std::mem::take(&mut self.locals),
            body,
        })
    }

    /// `#[attr(Lang { item: "name" })]` on a declaration of the standard
    /// library: the language item it is (RFC 0018).
    fn lang_item(&self, decl: Node<'_>) -> Option<String> {
        let world = &self.resolved.world;
        if !world.in_std(world.file(self.file).module) {
            return None;
        }
        proverb_resolve::lang_attr(decl, self.text)
    }

    /// The entries of `needs`, each a local: a proof of a proposition, or
    /// a root permission.
    fn needs(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<Vec<t::Need>> {
        let mut out = Vec::new();
        for entry in crate::items::contract_entries(decl, K::Needs) {
            let (local, mode, ty) = self.contract_entry(entry, f)?;
            out.push(t::Need {
                local,
                mode,
                ty,
                after: None,
            });
        }
        Ok(out)
    }

    fn gives(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<Vec<t::Give>> {
        let mut out = Vec::new();
        for entry in crate::items::contract_entries(decl, K::Gives) {
            let (local, mode, ty) = self.contract_entry(entry, f)?;
            if mode != t::Mode::Val {
                return unsupported(entry, "a borrowed entry in `gives`");
            }
            out.push(t::Give { local, ty });
        }
        Ok(out)
    }

    /// The named result, `-> (r: T)`, or its named parts, `-> (q: u32,
    /// rem: u32)`: locals the `gives` entries may use.
    fn result(
        &mut self,
        decl: Node<'a>,
        ret: Ty,
        written: Option<Node<'a>>,
    ) -> R<(t::TyId, Option<t::LocalId>, Vec<t::LocalId>)> {
        let Some(named) = decl.child(K::Ret).and_then(|r| r.child(K::NamedRet)) else {
            let ret = match written {
                Some(w) => self.written_ty(w, ret)?,
                None => self.ty(decl, ret)?,
            };
            return Ok((ret, None, Vec::new()));
        };
        let params: Vec<(Node<'a>, Option<Node<'a>>)> = named
            .children()
            .filter(|c| c.kind() == K::Param)
            .filter_map(|p| {
                let ty = p.children().find(|c| crate::items::is_type_node(c.kind()));
                p.child(K::Ident).map(|name| (name, ty))
            })
            .collect();
        let part = |e: &mut Self, at: Node<'a>, w: Option<Node<'a>>, ty: Ty| match w {
            Some(w) => e.written_ty(w, ty),
            None => e.ty(at, ty),
        };
        if let [(name, w)] = params[..] {
            let ty = part(self, decl, w, ret)?;
            let local = self.declare(name, name.text(self.text), ty, false);
            return Ok((ty, Some(local), Vec::new()));
        }
        let parts = match self.view.kind(ret) {
            Kind::Tuple(l) if self.view.list(l).len() == params.len() => self.view.list(l).to_vec(),
            _ => {
                // the result's own type says first why it is not emitted
                self.ty(decl, ret)?;
                return unsupported(named, "a result with names for parts it does not have");
            }
        };
        let mut tys = Vec::new();
        let mut locals = Vec::new();
        for ((name, w), ty) in params.into_iter().zip(parts) {
            let ty = part(self, decl, w, ty)?;
            tys.push(ty);
            locals.push(self.declare(name, name.text(self.text), ty, false));
        }
        Ok((self.intern(t::Ty::Tuple(tys)), None, locals))
    }

    /// One entry of `needs` or `gives`: its local, mode and type.
    fn contract_entry(
        &mut self,
        entry: Node<'a>,
        f: &'a FnSig,
    ) -> R<(t::LocalId, t::Mode, t::TyId)> {
        if entry.child(K::If).is_some() {
            return unsupported(entry, "a conditional entry");
        }
        let Some(written) = entry
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))
        else {
            return unsupported(entry, "an entry with no type");
        };
        let (mode, ty) = match written.kind() {
            K::ProofType => (t::Mode::Val, self.proof_ty(written)?),
            _ => self.permission_ty(written, f, entry, None)?,
        };
        let (token, name) = match entry.child(K::Ident) {
            Some(name) => (name, name.text(self.text)),
            None => (entry, "_"),
        };
        Ok((self.declare(token, name, ty, false), mode, ty))
    }

    /// The permission of contract entry `entry` of `f`: the type the
    /// signature gives it, with `f`'s parameters replaced by `args` at a
    /// call. Reported at `at`.
    fn permission_ty(
        &mut self,
        at: Node<'_>,
        f: &FnSig,
        entry: Node<'a>,
        args: Option<&[t::TyId]>,
    ) -> R<(t::Mode, t::TyId)> {
        let Some(e) = f.contract_tys.iter().find(|e| e.node == entry.index()) else {
            return unsupported(at, "a permission this stage did not type");
        };
        if matches!(self.view.kind(e.ty), Kind::Unknown | Kind::Error) {
            return unsupported(at, "a permission this stage did not type");
        }
        // at a call, its type there, with the projections known there
        // replaced by their values (`gen.assoc`)
        let at_call = args.and_then(|_| {
            let call = self.body.calls.get(&at.index())?;
            call.contract.iter().find(|(node, _)| *node == e.node)
        });
        let ty = match at_call {
            Some(&(_, ty)) => self.ty(at, ty)?,
            None => self.ty_in(at, e.ty, args)?,
        };
        if args.is_some() {
            // at a call, an index term is the callee's
            return Ok((mode(e.mode), ty));
        }
        let written = entry
            .child(K::RefType)
            .and_then(|r| r.children().find(|c| crate::items::is_type_node(c.kind())))
            .or_else(|| entry.child(K::PathType));
        let ty = match written {
            Some(w) => self.with_indices(w, ty)?,
            None => ty,
        };
        Ok((mode(e.mode), ty))
    }

    /// The opaque logical parameters (`k: Lifetime`) among `generics`, each
    /// declared a local at its type.
    fn opaque_indices(
        &mut self,
        decl: Node<'_>,
        generics: &[crate::items::Generic],
    ) -> R<Vec<t::LogicalParam>> {
        let mut out = Vec::new();
        for g in generics {
            let (GenericKind::Logical, Some(item)) = (g.kind, g.opaque_index) else {
                continue;
            };
            if g.default.is_some() {
                return unsupported(decl, "a logical parameter with a default");
            }
            let ty = self.opaque_ty(decl, item)?;
            let token = self.resolved.world.file(self.file).parsed.tree.node(g.decl);
            self.declare(token, &g.name, ty, false);
            out.push(t::LogicalParam {
                name: g.name.clone(),
                ty,
                default: None,
                opaque: true,
            });
        }
        Ok(out)
    }

    /// The type parameters in scope, each with the bounds whose receiver
    /// it is, in declaration order.
    fn type_params(
        &mut self,
        decl: Node<'_>,
        generics: &[crate::items::Generic],
        bounds: &[crate::items::TraitApplication],
        logical_ok: bool,
    ) -> R<(Vec<t::TyParam>, Vec<t::WhereBound>)> {
        let mut type_params = Vec::new();
        let mut wheres = Vec::new();
        // a generic's position among the type parameters
        let mut position = Vec::new();
        let names = unique_names(generics);
        for (g, name) in generics.iter().zip(names) {
            // a logical parameter is not a type parameter: a function's
            // are locals, an opaque index (`k: Lifetime`) is an index of
            // any declaration (`types.logical.opaque`)
            if g.kind == GenericKind::Logical && (logical_ok || g.opaque_index.is_some()) {
                position.push(None);
                continue;
            }
            position.push(Some(type_params.len()));
            if g.kind != GenericKind::Type {
                return unsupported(decl, "a declaration with a logical or const parameter");
            }
            let default = match self.sigs.defaults.get(&(self.file, g.decl)) {
                Some(&ty) => Some(self.ty(decl, ty)?),
                None => None,
            };
            type_params.push(t::TyParam {
                name,
                bounds: Vec::new(),
                default,
                maybe_linear: g.maybe_linear,
                copy: g.copy,
                closed: g.closed,
            });
        }
        for b in bounds {
            let Kind::Param(i) = self.view.kind(b.receiver) else {
                let ty = self.ty(decl, b.receiver)?;
                let bound = self.trait_ref(decl, b)?;
                wheres.push(t::WhereBound { ty, bound });
                continue;
            };
            let r = self.trait_ref(decl, b)?;
            let Some(tp) = position
                .get(i as usize)
                .copied()
                .flatten()
                .and_then(|p| type_params.get_mut(p))
            else {
                return unsupported(decl, "a bound on a parameter out of place");
            };
            tp.bounds.push(r);
        }
        Ok((type_params, wheres))
    }

    fn trait_ref(&mut self, at: Node<'_>, b: &crate::items::TraitApplication) -> R<t::TraitRef> {
        self.trait_ref_at(at, b, &[])
    }

    /// The typed bound `b`. Its arguments at the trait's opaque index
    /// parameters (`types.logical.opaque`) are its index terms: in place
    /// in `b`'s arguments when they hold every position, else `indices`
    /// (an implementation's head, whose arguments omit them).
    fn trait_ref_at(
        &mut self,
        at: Node<'_>,
        b: &crate::items::TraitApplication,
        indices: &[Ty],
    ) -> R<t::TraitRef> {
        let r#trait = self.path(item_path(self.resolved, b.interface));
        let generics = self
            .sigs
            .traits
            .get(&b.interface)
            .map_or(&[][..], |tr| &tr.generics[..]);
        let logical = generics
            .iter()
            .filter(|g| g.kind == GenericKind::Logical)
            .count();
        let (mut args, mut terms) = (Vec::new(), Vec::new());
        if logical > 0 && b.arguments.len() == generics.len() {
            for (g, &a) in generics.iter().zip(&b.arguments) {
                match (g.kind, g.opaque_index) {
                    (GenericKind::Logical, Some(_)) => terms.push(self.index_arg(at, a)?),
                    (GenericKind::Logical, None) => {
                        return unsupported(at, "a bound with a logical argument");
                    }
                    _ => args.push(self.ty(at, a)?),
                }
            }
        } else {
            args = self.ty_list(at, &b.arguments)?;
            if indices.len() != logical {
                return unsupported(at, "a bound with a logical argument");
            }
            for (g, &a) in generics
                .iter()
                .filter(|g| g.kind == GenericKind::Logical)
                .zip(indices)
            {
                if g.opaque_index.is_none() {
                    return unsupported(at, "a bound with a logical argument");
                }
                terms.push(self.index_arg(at, a)?);
            }
        }
        // the bindings written on this bound: equalities whose projection
        // is a member of its trait at its receiver and arguments
        let mut bindings = Vec::new();
        for q in self.equalities {
            let Kind::Associated(item, member, l) = self.view.kind(q.projection) else {
                continue;
            };
            let parts = self.view.list(l);
            if item != b.interface
                || parts.first() != Some(&b.receiver)
                || parts[1..] != b.arguments[..]
            {
                continue;
            }
            let file = self
                .resolved
                .world
                .file(self.resolved.world.item(item).file);
            let name = file.parsed.tree.node(member).text(&file.text).to_string();
            if bindings.iter().any(|(n, _)| *n == name) {
                continue;
            }
            bindings.push((name, self.ty(at, q.value)?));
        }
        Ok(t::TraitRef {
            r#trait,
            args,
            indices: terms,
            bindings,
        })
    }

    fn impl_ref(&mut self, at: Node<'_>, c: &CallImpl) -> R<t::ImplRef> {
        Ok(match c {
            CallImpl::Bound(_) if matches!(self.form, Form::Run { .. }) => {
                return unsupported(
                    at,
                    "code of a macro that uses a bound of the macro's type parameter",
                );
            }
            CallImpl::Bound(b) => {
                let r = self.trait_ref(at, b)?;
                let receiver = self.ty(at, b.receiver)?;
                t::ImplRef::Bound(r, receiver)
            }
            CallImpl::Impl { id, args, nested } => {
                // an opaque index parameter's argument is a term
                let generics = &self.sigs.impls[id.0 as usize].generics;
                let (mut types, mut indices) = (Vec::new(), Vec::new());
                for (i, &a) in args.iter().enumerate() {
                    match generics.get(i) {
                        Some(g) if g.kind == GenericKind::Logical && g.opaque_index.is_some() => {
                            indices.push(self.index_arg(at, a)?);
                        }
                        _ => types.push(self.ty(at, a)?),
                    }
                }
                t::ImplRef::Impl {
                    path: self.path(impl_path(self.resolved, self.sigs, *id)),
                    args: types,
                    indices,
                    impls: nested
                        .iter()
                        .map(|c| self.impl_ref(at, c))
                        .collect::<R<Vec<_>>>()?,
                }
            }
        })
    }

    /// The function a call at `n` calls, with every argument checking
    /// found for it.
    fn callee(&mut self, n: Node<'_>) -> R<(&'a FnSig, t::Callee)> {
        let (sig, mut callee) = self.any_callee(n)?;
        if sig.logic && !sig.permission_step {
            return unsupported(n, "a call of a logic function");
        }
        // in a macro's own code, a `require` call is a call of the function
        // that stands for it, with no body: what runs the code records the
        // field it was given (`macro.require`)
        if let Some(j) = self
            .body
            .requires
            .iter()
            .position(|(c, _, _)| *c == n.index())
        {
            let Form::Run { path, .. } = &self.form else {
                return unsupported(n, "a requirement outside the code of a macro");
            };
            let item = t::Macro::require_path(path, j);
            callee = t::Callee {
                item: self.path(item),
                types: Vec::new(),
                logical: Vec::new(),
                impls: Vec::new(),
            };
        }
        Ok((sig, callee))
    }

    /// Whether the call at `n` is of a logic function.
    /// The call is of a logic fn that is a term or a proof: not of a
    /// permission step, which is called as a step, with its `needs` and
    /// `gives` (`fn.erase`).
    fn calls_logic_fn(&self, n: Node<'_>) -> bool {
        self.body.calls.get(&n.index()).is_some_and(|c| {
            let sig = &self.sigs.fns[c.function.0 as usize];
            sig.logic && !sig.permission_step
        })
    }

    /// The function a call calls, a logic function included.
    fn any_callee(&mut self, n: Node<'_>) -> R<(&'a FnSig, t::Callee)> {
        let body = self.body;
        let Some(call) = body.calls.get(&n.index()) else {
            return unsupported(n, "a call this stage did not resolve to a function");
        };
        let sig = &self.sigs.fns[call.function.0 as usize];
        if !sig.record_needs.is_empty() || !sig.record_gives.is_empty() {
            return unsupported(n, "a call of a function with `needs` or `gives`");
        }
        let Some(found) = &call.impls else {
            return unsupported(n, "a call whose implementations this stage did not find");
        };
        let item = self.path(fn_path(self.resolved, self.sigs, call.function));
        // a type argument per type parameter; a logical parameter's
        // argument is a hole at its type, which elaboration infers from
        // the arguments' types
        let logical_at = |i: usize| {
            sig.generics
                .get(i)
                .is_some_and(|g| g.kind == GenericKind::Logical)
        };
        if sig.generics.iter().any(|g| g.kind == GenericKind::Const)
            || (call.arguments.len() != sig.generics.len()
                && sig.generics.iter().any(|g| g.kind != GenericKind::Type))
        {
            return unsupported(n, "a call of a function with a const parameter");
        }
        let mut types = Vec::new();
        let mut all = Vec::new();
        for (i, &a) in call.arguments.iter().enumerate() {
            if logical_at(i) {
                all.push(self.intern(t::Ty::Prop));
            } else {
                let ty = self.ty(n, a)?;
                types.push(ty);
                all.push(ty);
            }
        }
        let mut logical = Vec::new();
        for (i, g) in sig.generics.iter().enumerate() {
            if g.kind != GenericKind::Logical {
                continue;
            }
            // an opaque index: the parameter in scope the call's types fix
            // it to, else a hole at its type
            if let Some(opaque) = g.opaque_index {
                let ty = self.opaque_ty(n, opaque)?;
                let known = match call.arguments.get(i) {
                    Some(&a) => self.index_expr(n, a).ok(),
                    None => None,
                };
                logical.push(known.unwrap_or(t::Expr {
                    node: t::NodeId(n.index()),
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Hole,
                }));
                continue;
            }
            let Some(Some(lt)) = sig.logical_tys.get(i) else {
                return unsupported(n, "a call of a function with a logical index parameter");
            };
            let ty = self.ty_with(n, *lt, &all)?;
            logical.push(t::Expr {
                node: t::NodeId(n.index()),
                ty,
                role: if self.tys[ty.0 as usize] == t::Ty::Prop {
                    t::Role::Prop
                } else {
                    t::Role::Term
                },
                kind: t::ExprKind::Hole,
            });
        }
        let impls = found
            .iter()
            .map(|c| self.impl_ref(n, c))
            .collect::<R<Vec<_>>>()?;
        Ok((
            sig,
            t::Callee {
                item,
                types,
                logical,
                impls,
            },
        ))
    }

    /// What a call passes for each entry of the callee's `needs`
    /// (`fn.contract`): a hole for a proposition, a permission at its
    /// exact type.
    fn call_needs(&mut self, n: Node<'a>, sig: &'a FnSig, types: &[t::TyId]) -> R<Vec<t::Entry>> {
        let file = self.resolved.world.file(sig.file);
        let callee_decl = file.parsed.tree.node(sig.node);
        let mut out = Vec::new();
        let givens = match self.givens.take() {
            Some((at, slots)) if at == n.index() => slots,
            other => {
                self.givens = other;
                Vec::new()
            }
        };
        for (i, entry) in crate::items::contract_entries(callee_decl, K::Needs).enumerate() {
            if let Some(&Some(given)) = givens.get(i) {
                if entry.child(K::ProofType).is_none() {
                    return unsupported(given, "a permission passed with `#`");
                }
                out.push(match given.kind() {
                    K::Hole => t::Entry::Hole,
                    _ => t::Entry::Given(Box::new(self.expr(given)?)),
                });
                continue;
            }
            if entry.child(K::If).is_some() {
                return unsupported(n, "a call of a function with a conditional entry");
            }
            let Some(written) = entry
                .children()
                .find(|c| crate::items::is_type_node(c.kind()))
            else {
                return unsupported(n, "a call of a function with an entry with no type");
            };
            out.push(match written.kind() {
                K::ProofType => t::Entry::Hole,
                _ => {
                    let (mode, ty) = self.permission_ty(n, sig, entry, Some(types))?;
                    t::Entry::Perm { ty, mode }
                }
            });
        }
        Ok(out)
    }

    /// An argument passed in mode `m`: by value, a move or a copy; by `&`
    /// or `&mut`, a borrow of the place written, with or without the `&`.
    /// A borrowed value that is not a place is borrowed where it stands.
    fn argument(&mut self, a: Node<'a>, m: Mode) -> R<t::Expr> {
        if m == Mode::Val {
            return self.value(a);
        }
        let inner = if a.kind() == K::RefExpr {
            a.children()
                .find(|c| !c.is_token())
                .ok_or_else(|| Unsupported {
                    node: a.index(),
                    what: "a borrow of nothing".into(),
                })?
        } else {
            a
        };
        let place = if self.place_expr(inner) {
            self.expr(inner)?
        } else {
            self.value(inner)?
        };
        let ty = place.ty;
        Ok(self.node_expr(
            a,
            ty,
            t::ExprKind::Borrow {
                mode: mode(m),
                place: Box::new(place),
            },
        ))
    }

    /// The modes of a callee's arguments: `self` first when it is passed
    /// as one.
    fn modes(sig: &FnSig) -> Vec<Mode> {
        sig.receiver
            .map(|(m, _)| m)
            .into_iter()
            .chain(sig.params.iter().map(|p| p.mode))
            .collect()
    }

    // ---- statements and blocks ---------------------------------------

    fn block(&mut self, n: Node<'a>) -> R<t::Block> {
        // a block that gives a proof has the type of its tail, which names
        // the proposition
        let proof = self
            .body
            .exprs
            .get(&n.index())
            .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof);
        let ty = if proof { None } else { Some(self.expr_ty(n)?) };
        let mut stmts = Vec::new();
        let mut tail = None;
        let parts: Vec<Node<'a>> = n.children().filter(|c| !c.is_token()).collect();
        for (i, s) in parts.iter().enumerate() {
            let last = i + 1 == parts.len();
            match s.kind() {
                K::LetStmt => stmts.push(self.let_stmt(*s)?),
                K::ExprStmt => {
                    let Some(inner) = s.children().find(|c| !c.is_token()) else {
                        continue;
                    };
                    let semi = s.children().any(|c| c.kind() == K::Semi);
                    if last && !semi {
                        tail = Some(Box::new(self.value(inner)?));
                    } else {
                        stmts.push(t::Stmt::Expr(self.expr(inner)?));
                    }
                }
                k if is_expr(k) && last => tail = Some(Box::new(self.value(*s)?)),
                k if is_expr(k) => stmts.push(t::Stmt::Expr(self.expr(*s)?)),
                K::RewriteStmt => stmts.push(self.rewrite_stmt(*s)?),
                _ => return unsupported(*s, "this statement"),
            }
        }
        let ty = match (ty, &tail) {
            (Some(ty), _) => ty,
            (None, Some(tail)) => tail.ty,
            (None, None) => return unsupported(n, "a proof block with no final expression"),
        };
        // a `bool` block whose tail is coerced to a proposition is one
        // (`types.logical.bool`)
        let ty = if tail
            .as_ref()
            .is_some_and(|t| self.tys[t.ty.0 as usize] == t::Ty::Prop)
            && self.tys[ty.0 as usize] == t::Ty::Bool
        {
            self.intern(t::Ty::Prop)
        } else {
            ty
        };
        Ok(t::Block {
            node: t::NodeId(n.index()),
            ty,
            stmts,
            tail,
        })
    }

    /// `rewrite t => u using p;` (`logic.rewrite`): its parts are logical.
    fn rewrite_stmt(&mut self, s: Node<'a>) -> R<t::Stmt> {
        // the parts as type checking read them
        let parts = crate::check::exprs(s);
        let [from, to, ref proof @ ..] = parts[..] else {
            return unsupported(s, "a rewrite with a side missing");
        };
        let was = std::mem::replace(&mut self.logic, true);
        let out = (|| {
            Ok(t::Stmt::Rewrite {
                from: Box::new(self.term(from)?),
                to: Box::new(self.term(to)?),
                proof: match proof.first() {
                    Some(&p) => Some(Box::new(self.term(p)?)),
                    None => None,
                },
            })
        })();
        self.logic = was;
        out
    }

    fn let_stmt(&mut self, s: Node<'a>) -> R<t::Stmt> {
        let pattern = s
            .children()
            .find(|c| is_pattern(c.kind()))
            .ok_or_else(|| Unsupported {
                node: s.index(),
                what: "a `let` without a pattern".into(),
            })?;
        // `let p = e else { .. }` (`ops.match.let-else`)
        let els = match s.child(K::Else) {
            Some(_) => {
                let Some(b) = s
                    .children()
                    .skip_while(|c| c.kind() != K::Else)
                    .find(|c| c.kind() == K::Block)
                else {
                    return unsupported(s, "`let .. else` with no block");
                };
                Some(b)
            }
            None => None,
        };
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| !c.is_token());
        // `let r # (e) = loop gives(..) { .. };` names the loop's entries
        if let (Some(e), Some(list)) = (init, s.child(K::PermBinds))
            && matches!(e.kind(), K::LoopExpr | K::WhileExpr | K::ForExpr)
        {
            self.loop_binds = Some((e.index(), list));
        }
        let init = match init {
            // `let p = &e`: `e`'s place, which `p` binds in `&` mode
            // (`values.alias`, `ops.pat.modes`)
            Some(e) if e.kind() == K::RefExpr => Some(self.scrutinee(e, false)?),
            Some(e) => Some(self.value(e)?),
            None => None,
        };
        // a proof local takes its type, with its proposition, from its
        // initializer
        let proof = init
            .as_ref()
            .filter(|e| matches!(self.tys[e.ty.0 as usize], t::Ty::Proof(_)))
            .map(|e| e.ty);
        let pat = match proof {
            Some(ty) => self.proof_pattern(pattern, ty)?,
            None => self.pattern(pattern)?,
        };
        let els = match els {
            Some(b) => Some(self.block(b)?),
            None => None,
        };
        // `h: let p = e else { .. };` (`ops.match.named.let`)
        let name = match (s.child(K::Ident), &init) {
            (Some(h), Some(e)) => {
                let prop = {
                    let m = self.model_of(e)?;
                    self.arm_prop(t::NodeId(s.index()), m, &pat, None)?
                };
                Some(self.proof_local(h, prop))
            }
            _ => None,
        };
        Ok(t::Stmt::Let {
            pat,
            init,
            els,
            name,
        })
    }

    // ---- patterns ----------------------------------------------------

    fn pattern(&mut self, p: Node<'a>) -> R<t::Pat> {
        if p.kind() == K::ParenPat {
            return match p.children().find(|c| is_pattern(c.kind())) {
                Some(inner) => self.pattern(inner),
                None => unsupported(p, "empty brackets in a pattern"),
            };
        }
        let ty = match self.body.pats.get(&p.index()) {
            Some(&ty) => ty,
            None => return unsupported(p, "a pattern this stage did not type"),
        };
        let pat_ty = self.ty(p, ty)?;
        let subs = |p: Node<'a>| -> Vec<Node<'a>> {
            p.children()
                .filter(|c| is_pattern(c.kind()) || c.kind() == K::RestPat)
                .collect()
        };
        let kind = match p.kind() {
            K::WildPat => t::PatKind::Wild,
            K::IdentPat => {
                let name = p.child(K::Ident).ok_or_else(|| Unsupported {
                    node: p.index(),
                    what: "a binding with no name".into(),
                })?;
                match self.def_at(name) {
                    Some(Def::Variant(..)) => t::PatKind::Variant {
                        variant: name.text(self.text).to_string(),
                        fields: Vec::new(),
                    },
                    Some(Def::Item(id)) => t::PatKind::Lit(self.constant(p, id)?),
                    _ => self.binding(name, pat_ty)?,
                }
            }
            K::OrPat => {
                let alts = p
                    .children()
                    .filter(|c| is_pattern(c.kind()))
                    .map(|a| self.pattern(a))
                    .collect::<R<Vec<_>>>()?;
                t::PatKind::Or(alts)
            }
            // `x @ p` (`ops.pat.bind`)
            K::BindPat => {
                let parts: Vec<Node<'a>> = p.children().filter(|c| is_pattern(c.kind())).collect();
                let name = parts.first().and_then(|n| n.child(K::Ident));
                let (Some(name), Some(&sub)) = (name, parts.get(1)) else {
                    return unsupported(p, "a binding with no pattern after `@`");
                };
                if !matches!(self.def_at(name), None | Some(Def::Local(_))) {
                    return unsupported(p, "a proof named after its constructor");
                }
                let t::PatKind::Bind { local, mode, .. } = self.binding(name, pat_ty)? else {
                    return unsupported(p, "a binding this stage did not type");
                };
                t::PatKind::Bind {
                    local,
                    mode,
                    sub: Some(Box::new(self.pattern(sub)?)),
                }
            }
            K::RangePat => {
                let ends: Vec<Node<'a>> = p.children().filter(|c| is_pattern(c.kind())).collect();
                let inclusive = p.child(K::DotDotEq).is_some();
                let starts_open = p.children().next().is_some_and(|c| c.is_token());
                let (lo, hi) = match (starts_open, ends.as_slice()) {
                    (true, [hi]) => (None, Some(*hi)),
                    (false, [lo]) => (Some(*lo), None),
                    (false, [lo, hi]) => (Some(*lo), Some(*hi)),
                    _ => return unsupported(p, "a range with no ends"),
                };
                t::PatKind::Range {
                    lo: lo.map(|e| self.range_end(e)).transpose()?,
                    hi: hi.map(|e| self.range_end(e)).transpose()?,
                    inclusive,
                }
            }
            K::SlicePat => self.slice_pattern(p, pat_ty, &subs(p))?,
            K::LitPat => {
                let negated = p.child(K::Minus).is_some();
                let tok =
                    p.children()
                        .find(|c| c.kind() != K::Minus)
                        .ok_or_else(|| Unsupported {
                            node: p.index(),
                            what: "an empty literal".into(),
                        })?;
                t::PatKind::Lit(self.lit_token(p, tok, negated)?)
            }
            K::TuplePat => {
                let Kind::Tuple(l) = self.view.kind(ty) else {
                    return unsupported(p, "a tuple pattern of a value that is not a tuple");
                };
                let arity = self.view.list(l).len();
                t::PatKind::Tuple(self.with_rest(p, &subs(p), arity)?)
            }
            // `Any::<S..>(p)`: a trait value taken apart
            K::TupleStructPat if matches!(self.view.kind(ty), Kind::Any(..)) => {
                let [sub] = subs(p)[..] else {
                    return unsupported(p, "a trait value pattern with other than one part");
                };
                let params = self
                    .body
                    .opened
                    .iter()
                    .zip(&self.opened)
                    .filter(|(o, _)| o.pattern == p.index())
                    .map(|(_, name)| name.clone())
                    .collect();
                t::PatKind::Any {
                    params,
                    sub: Box::new(self.pattern(sub)?),
                }
            }
            K::TupleStructPat
                if matches!(self.variant_def(p), Some(Def::Item(id))
                    if self.sigs.adts.get(&id).is_some_and(|a| a.tuple)) =>
            {
                // `Name(p, ..)`: a struct pattern by position
                let Kind::Adt(id, _) = self.view.kind(ty) else {
                    return unsupported(p, "a struct pattern of a value that is not a struct");
                };
                let arity = self.sigs.adts[&id].fields.len();
                let parts = self.with_rest(p, &subs(p), arity)?;
                t::PatKind::Struct {
                    fields: parts
                        .into_iter()
                        .enumerate()
                        .map(|(i, part)| (i.to_string(), part))
                        .collect(),
                    rest: false,
                }
            }
            K::TupleStructPat | K::PathPat => {
                let (name, arity) = self.variant_of(p, ty)?;
                let fields = if p.kind() == K::PathPat {
                    Vec::new()
                } else {
                    self.with_rest(p, &subs(p), arity)?
                };
                t::PatKind::Variant {
                    variant: name,
                    fields,
                }
            }
            K::StructPat => {
                if !matches!(self.view.kind(ty), Kind::Adt(..)) {
                    return unsupported(p, "a struct pattern of a value that is not a struct");
                }
                let mut fields = Vec::new();
                for f in p.children().filter(|c| c.kind() == K::FieldPat) {
                    let name = f.child(K::Ident).ok_or_else(|| Unsupported {
                        node: f.index(),
                        what: "a field with no name".into(),
                    })?;
                    let sub = match f.children().find(|c| is_pattern(c.kind())) {
                        Some(sub) => self.pattern(sub)?,
                        None => {
                            // `name` alone binds the field to `name`
                            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                                return unsupported(f, "a binding this stage did not type");
                            };
                            let ty = self.ty(f, local.ty)?;
                            t::Pat {
                                node: t::NodeId(f.index()),
                                ty,
                                kind: self.binding(name, ty)?,
                            }
                        }
                    };
                    fields.push((name.text(self.text).to_string(), sub));
                }
                t::PatKind::Struct {
                    fields,
                    rest: p.children().any(|c| c.kind() == K::RestPat),
                }
            }
            _ => return unsupported(p, "this pattern"),
        };
        Ok(t::Pat {
            node: t::NodeId(p.index()),
            ty: pat_ty,
            kind,
        })
    }

    /// A pattern binding a proof of type `ty`: a name or `_`.
    fn proof_pattern(&mut self, p: Node<'a>, ty: t::TyId) -> R<t::Pat> {
        let kind = match p.kind() {
            K::WildPat => t::PatKind::Wild,
            K::IdentPat => match p.child(K::Ident) {
                Some(name) if p.children().filter(|c| !c.is_token()).count() == 0 => {
                    self.binding(name, ty)?
                }
                _ => return unsupported(p, "this pattern for a proof"),
            },
            _ => return unsupported(p, "this pattern for a proof"),
        };
        Ok(t::Pat {
            node: t::NodeId(p.index()),
            ty,
            kind,
        })
    }

    /// A binding of a local, held as checking found.
    fn binding(&mut self, name: Node<'a>, ty: t::TyId) -> R<t::PatKind> {
        // a later alternative's name is the first's local (`ops.pat.or`)
        if let Some(Def::Local(l)) = self.def_at(name)
            && l.decl != name.index()
        {
            let (Some(&id), Some(local)) = (
                self.local_index.get(&l.decl),
                self.body.locals.get(&l.decl).copied(),
            ) else {
                return unsupported(name, "a binding this stage did not type");
            };
            return Ok(t::PatKind::Bind {
                local: id,
                mode: match local.mode {
                    Mode::Val => t::BindMode::ByValue,
                    Mode::Shr => t::BindMode::ByRef,
                    Mode::Mut => t::BindMode::ByRefMut,
                },
                sub: None,
            });
        }
        let Some(local) = self.body.locals.get(&name.index()).copied() else {
            return unsupported(name, "a binding this stage did not type");
        };
        if local.mode == Mode::Val && !self.is_copy(local.ty) {
            self.moves = true;
        }
        let id = self.declare(name, name.text(self.text), ty, local.mutable);
        Ok(t::PatKind::Bind {
            local: id,
            mode: match local.mode {
                Mode::Val => t::BindMode::ByValue,
                Mode::Shr => t::BindMode::ByRef,
                Mode::Mut => t::BindMode::ByRefMut,
            },
            sub: None,
        })
    }

    /// The value of a constant a pattern names (`ops.pat.const`).
    fn constant(&mut self, at: Node<'a>, id: ItemId) -> R<t::Lit> {
        let reader = crate::items::Reader::new(self.resolved);
        Ok(match crate::check::const_value(&reader, id) {
            Some(ConstValue::Int(v)) => t::Lit::Int(v.to_string()),
            Some(ConstValue::Char(c)) => t::Lit::Char(c as u32),
            Some(ConstValue::Bool(b)) => t::Lit::Bool(b),
            None => return unsupported(at, "a constant whose value is not a literal"),
        })
    }

    /// An end of a range pattern: a literal or a constant.
    fn range_end(&mut self, e: Node<'a>) -> R<t::Lit> {
        match e.kind() {
            K::LitPat => {
                let negated = e.child(K::Minus).is_some();
                let Some(tok) = e.children().find(|c| c.kind() != K::Minus) else {
                    return unsupported(e, "an empty literal");
                };
                self.lit_token(e, tok, negated)
            }
            K::IdentPat | K::PathPat => {
                let name = e
                    .children()
                    .filter(|c| matches!(c.kind(), K::Ident | K::PathSeg))
                    .last();
                let tok = match name {
                    Some(n) if n.kind() == K::PathSeg => {
                        n.children().filter(|c| c.kind() == K::Ident).last()
                    }
                    other => other,
                };
                match tok.and_then(|t| self.def_at(t)) {
                    Some(Def::Item(id)) => self.constant(e, id),
                    _ => unsupported(e, "a range end that is not a constant"),
                }
            }
            _ => unsupported(e, "a range end that is not a literal or a constant"),
        }
    }

    /// `[p, .., q]` (`ops.pat.slice`): the parts before `..`, what `..`
    /// stands for (bound by `rest @ ..`, else a wildcard), the parts after.
    fn slice_pattern(&mut self, p: Node<'a>, ty: t::TyId, subs: &[Node<'a>]) -> R<t::PatKind> {
        let (elem, len) = match self.tys[ty.0 as usize].clone() {
            t::Ty::Array { elem, len } => (elem, Some(len)),
            t::Ty::Slice(elem) => (elem, None),
            _ => {
                return unsupported(
                    p,
                    "a slice pattern of a value that is not an array or slice",
                );
            }
        };
        let is_rest = |s: &Node<'_>| {
            s.kind() == K::RestPat
                || (s.kind() == K::BindPat && s.children().any(|c| c.kind() == K::RestPat))
        };
        let at = subs.iter().position(is_rest);
        let (before, after) = match at {
            Some(i) => (&subs[..i], &subs[i + 1..]),
            None => (subs, &subs[..0]),
        };
        let prefix = before
            .iter()
            .map(|s| self.pattern(*s))
            .collect::<R<Vec<_>>>()?;
        let suffix = after
            .iter()
            .map(|s| self.pattern(*s))
            .collect::<R<Vec<_>>>()?;
        let rest = match at.map(|i| subs[i]) {
            None => None,
            Some(r) => {
                let name = r
                    .children()
                    .find(|c| c.kind() == K::IdentPat)
                    .and_then(|n| n.child(K::Ident));
                let rest_ty = match (&name, len) {
                    (Some(n), _) => match self.body.locals.get(&n.index()).copied() {
                        Some(local) => self.ty(*n, local.ty)?,
                        None => return unsupported(r, "a binding this stage did not type"),
                    },
                    (None, Some(t::LenKey::Lit(len))) => {
                        let written = (prefix.len() + suffix.len()) as u64;
                        self.intern(t::Ty::Array {
                            elem,
                            len: t::LenKey::Lit(len.saturating_sub(written)),
                        })
                    }
                    (None, Some(t::LenKey::Param(_))) => {
                        return unsupported(r, "`..` in an array of a length that is a parameter");
                    }
                    (None, None) => self.intern(t::Ty::Slice(elem)),
                };
                let kind = match name {
                    Some(n) => self.binding(n, rest_ty)?,
                    None => t::PatKind::Wild,
                };
                Some(Box::new(t::Pat {
                    node: t::NodeId(r.index()),
                    ty: rest_ty,
                    kind,
                }))
            }
        };
        Ok(t::PatKind::Slice {
            prefix,
            rest,
            suffix,
        })
    }

    /// The parts of a tuple or variant pattern of `arity` parts, with `..`
    /// written out as wildcards.
    fn with_rest(&mut self, p: Node<'a>, subs: &[Node<'a>], arity: usize) -> R<Vec<t::Pat>> {
        let rest = subs.iter().position(|s| s.kind() == K::RestPat);
        let written = subs.len() - usize::from(rest.is_some());
        if written > arity || (rest.is_none() && written != arity) {
            return unsupported(p, "a pattern with a different number of parts");
        }
        let mut out = Vec::with_capacity(arity);
        for (i, s) in subs.iter().enumerate() {
            if Some(i) == rest {
                for _ in 0..arity - written {
                    let ty = self.part_ty(p, out.len())?;
                    out.push(t::Pat {
                        node: t::NodeId(s.index()),
                        ty,
                        kind: t::PatKind::Wild,
                    });
                }
            } else {
                out.push(self.pattern(*s)?);
            }
        }
        Ok(out)
    }

    /// The type of the `i`th part of what tuple or variant pattern `p`
    /// takes apart.
    fn part_ty(&mut self, p: Node<'a>, i: usize) -> R<t::TyId> {
        let ty = self.body.pats[&p.index()];
        match self.view.kind(ty) {
            Kind::Tuple(l) => {
                let part = self.view.list(l)[i];
                self.ty(p, part)
            }
            Kind::Adt(id, l) if self.sigs.adts[&id].tuple => {
                let args = self.view.list(l).to_vec();
                let args = self.ty_list(p, &args)?;
                let field = self.sigs.adts[&id].fields[i].ty;
                self.ty_with(p, field, &args)
            }
            Kind::Adt(id, l) => {
                let Some(Def::Variant(_, v)) = self.variant_def(p) else {
                    return unsupported(p, "a pattern of a variant this stage did not find");
                };
                let args = self.view.list(l).to_vec();
                let args = self.ty_list(p, &args)?;
                let payload = self.sigs.adts[&id].variants[v as usize].payload[i];
                self.ty_with(p, payload, &args)
            }
            _ => unsupported(p, "a pattern of a value that is not a tuple or enum"),
        }
    }

    /// The variant a variant pattern names, and how many values it holds.
    fn variant_of(&mut self, p: Node<'a>, ty: Ty) -> R<(String, usize)> {
        let (Some(Def::Variant(id, v)), Kind::Adt(of, _)) =
            (self.variant_def(p), self.view.kind(ty))
        else {
            return unsupported(p, "a pattern of a variant this stage did not find");
        };
        if id != of {
            return unsupported(p, "a pattern of a variant of another type");
        }
        let variant = &self.sigs.adts[&id].variants[v as usize];
        Ok((variant.name.clone(), variant.payload.len()))
    }

    /// What the last name of a path pattern or path expression is.
    fn variant_def(&self, p: Node<'_>) -> Option<Def> {
        let last = p
            .children()
            .take_while(|c| !matches!(c.kind(), K::LParen | K::LBrace))
            .filter(|c| {
                matches!(
                    c.kind(),
                    K::Ident | K::SelfUpper | K::SelfLower | K::PathSeg
                )
            })
            .last()?;
        let tok = if last.kind() == K::PathSeg {
            last.children()
                .filter(|c| matches!(c.kind(), K::Ident | K::SelfUpper | K::SelfLower))
                .last()?
        } else {
            last
        };
        self.def_at(tok)
    }

    /// What resolution found the name at this token to be.
    fn def_at(&self, tok: Node<'_>) -> Option<Def> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        uses.binary_search_by_key(&tok.index(), |u| u.at)
            .ok()
            .map(|i| uses[i].def)
    }

    // ---- expressions -------------------------------------------------

    /// An expression read for its value: a place is read by a move or a
    /// copy.
    fn value(&mut self, n: Node<'a>) -> R<t::Expr> {
        // `v # (p)` ending a loop's `else` block: `v`, and the loop's
        // entries (`ops.loop.gives`)
        if let Some((at, gives)) = self.exit_tail
            && at == n.index()
        {
            self.exit_tail = None;
            self.exit_entries = self.exit_entries(n, gives)?;
            let Some(v) = n.children().find(|c| !c.is_token()) else {
                return unsupported(n, "`#` with no value");
            };
            return self.value(v);
        }
        let e = self.expr(n)?;
        // a proof is not moved or copied, nor a proposition: each is a term;
        // nor is the place an accessor yields
        if self.yields.contains(&n.index())
            || !self.place_expr(n)
            || matches!(e.role, t::Role::Proof | t::Role::Prop)
        {
            return Ok(e);
        }
        let ty = self.body.exprs.get(&n.index()).copied();
        let copy = ty.is_some_and(|ty| self.is_copy(ty));
        Ok(t::Expr {
            node: e.node,
            ty: e.ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Use {
                mode: if copy {
                    t::UseMode::Copy
                } else {
                    t::UseMode::Move
                },
                place: Box::new(e),
            },
        })
    }

    /// Whether the expression names a place.
    fn place_expr(&self, n: Node<'_>) -> bool {
        match n.kind() {
            K::PathExpr => matches!(self.def_of_path(n), Some(Def::Local(_))),
            K::FieldExpr | K::IndexExpr => n
                .children()
                .find(|c| !c.is_token())
                .is_some_and(|base| self.place_expr(base)),
            K::ParenExpr => n
                .children()
                .find(|c| !c.is_token())
                .is_some_and(|inner| self.place_expr(inner)),
            _ => false,
        }
    }

    fn def_of_path(&self, n: Node<'_>) -> Option<Def> {
        let segs: Vec<Node<'_>> = n.children().filter(|c| c.kind() == K::PathSeg).collect();
        if segs.len() != 1 {
            return None;
        }
        let tok = segs[0]
            .children()
            .find(|c| matches!(c.kind(), K::Ident | K::SelfLower))?;
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        uses.binary_search_by_key(&tok.index(), |u| u.at)
            .ok()
            .map(|i| uses[i].def)
    }

    fn node_expr(&mut self, n: Node<'_>, ty: t::TyId, kind: t::ExprKind) -> t::Expr {
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Runtime,
            kind,
        }
    }

    /// A template in a macro's own code: a call of the function that
    /// stands for it, with the value each of its splices places
    /// (`macro.template`).
    fn template_made(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Form::Run {
            path, templates, ..
        } = &self.form
        else {
            return unsupported(n, "a template inside the code of a template");
        };
        let Some(k) = templates.iter().position(|t| *t == n.index()) else {
            return unsupported(n, "a template this stage did not number");
        };
        let item = t::Macro::template_path(path, k);
        if first_code(n).is_none() {
            return unsupported(n, "an empty template");
        }
        let ty = self.expr_ty(n)?;
        // what the template's own splices and fillers place: of all the
        // declarations of a template of declarations
        let mut call = self.made_call(n, item, n, ty)?;
        // the template's types are those of the code that makes it
        if let t::ExprKind::Call { args, .. } = &mut call.kind {
            let mut types = self.own_type_values(n)?;
            types.append(args);
            *args = types;
        }
        Ok(call)
    }

    /// A call of the function that stands, in the macro's code, for the
    /// template or filler body `code`: its arguments are what each of its
    /// own splices places, and then what each of its own fillers does.
    fn made_call(&mut self, n: Node<'a>, item: String, code: Node<'a>, ty: t::TyId) -> R<t::Expr> {
        let item = self.path(item);
        let (splices, fills) = own_parts(code);
        let mut args = splices
            .into_iter()
            .map(|s| match first_code(s) {
                Some(code) => self.value(code),
                None => unsupported(s, "an empty splice"),
            })
            .collect::<R<Vec<_>>>()?;
        for fill in fills {
            args.push(self.fill_made(fill)?);
        }
        Ok(self.node_expr(
            n,
            ty,
            t::ExprKind::Call {
                callee: t::Callee {
                    item,
                    types: Vec::new(),
                    logical: Vec::new(),
                    impls: Vec::new(),
                },
                args,
                needs: Vec::new(),
            },
        ))
    }

    /// `Type<()>`, what stands for a type in the code that runs.
    fn type_value_ty(&mut self, at: Node<'_>) -> R<t::TyId> {
        let Some(item) = self.resolved.world.lang_item("macros.type") else {
            return unsupported(at, "a type argument with no `Type` type in the library");
        };
        let path = self.path(item_path(self.resolved, item));
        let unit = self.intern(t::Ty::Tuple(Vec::new()));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: vec![unit],
            indices: Vec::new(),
        }))
    }

    /// In a macro's own code, a parameter that stands for each type
    /// parameter of `f`, in order, before its others: what a run yields
    /// records the types (`macro.fn.code`).
    fn type_value_params(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<Vec<t::Param>> {
        let tree = &self.resolved.world.file(self.file).parsed.tree;
        let ty = self.type_value_ty(decl)?;
        let mut params = Vec::new();
        for (i, g) in f.generics.iter().enumerate() {
            if g.kind != GenericKind::Type {
                continue;
            }
            let local = self.declare(tree.node(g.decl), &g.name, ty, false);
            self.type_locals.insert(i as u32, local);
            params.push(t::Param {
                local,
                mode: t::Mode::Val,
                ty,
            });
        }
        Ok(params)
    }

    /// The values that stand for this code's own type parameters, in
    /// order.
    fn own_type_values(&mut self, at: Node<'a>) -> R<Vec<t::Expr>> {
        let mut own: Vec<(u32, t::LocalId)> =
            self.type_locals.iter().map(|(i, l)| (*i, *l)).collect();
        own.sort_unstable_by_key(|(i, _)| *i);
        let ty = self.type_value_ty(at)?;
        Ok(own
            .into_iter()
            .map(|(_, local)| {
                let place = self.node_expr(at, ty, t::ExprKind::Local(local));
                self.node_expr(
                    at,
                    ty,
                    t::ExprKind::Use {
                        mode: t::UseMode::Copy,
                        place: Box::new(place),
                    },
                )
            })
            .collect())
    }

    /// A call, in a macro's own code, of a function that builds code with
    /// type parameters: it has no type arguments while it runs, and takes a
    /// value that stands for each before its arguments. A type parameter
    /// of this code is the value that stands for it; another type is a
    /// shape of this code's, given those values.
    fn with_type_values(
        &mut self,
        n: Node<'a>,
        sig: &'a FnSig,
        mut callee: t::Callee,
        args: Vec<t::Expr>,
    ) -> R<(t::Callee, Vec<t::Expr>)> {
        // what the compiler supplies takes no values for types: it reads
        // the values it is given (`macro.value.array`)
        if !matches!(self.form, Form::Run { .. })
            || !sig.compile_time
            || !sig.generics.iter().any(|g| g.kind == GenericKind::Type)
            || supplied(self.resolved, sig)
        {
            return Ok((callee, args));
        }
        if sig
            .generics
            .iter()
            .any(|g| g.kind == GenericKind::Type && !g.bound_nodes.is_empty())
        {
            return unsupported(
                n,
                "a call of a function that builds code whose type parameters have bounds",
            );
        }
        let Some(call) = self.body.calls.get(&n.index()) else {
            return unsupported(n, "a call this stage did not resolve to a function");
        };
        let ty = self.type_value_ty(n)?;
        let mut values = Vec::new();
        for (g, arg) in sig.generics.iter().zip(call.arguments.clone()) {
            if g.kind != GenericKind::Type {
                continue;
            }
            let value = match self.view.kind(arg) {
                Kind::Param(i) if self.type_locals.contains_key(&i) => {
                    let local = self.type_locals[&i];
                    let place = self.node_expr(n, ty, t::ExprKind::Local(local));
                    self.node_expr(
                        n,
                        ty,
                        t::ExprKind::Use {
                            mode: t::UseMode::Copy,
                            place: Box::new(place),
                        },
                    )
                }
                _ => {
                    let k = match self.shapes.iter().position(|s| *s == arg) {
                        Some(k) => k,
                        None => {
                            self.shapes.push(arg);
                            self.shapes.len() - 1
                        }
                    };
                    let item = t::Macro::shape_path(&self.run_path(), k);
                    let item = self.path(item);
                    let given = self.own_type_values(n)?;
                    self.node_expr(
                        n,
                        ty,
                        t::ExprKind::Call {
                            callee: t::Callee {
                                item,
                                types: Vec::new(),
                                logical: Vec::new(),
                                impls: Vec::new(),
                            },
                            args: given,
                            needs: Vec::new(),
                        },
                    )
                }
            };
            values.push(value);
        }
        callee.types.clear();
        callee.impls.clear();
        values.extend(args);
        Ok((callee, values))
    }

    /// Each splice that is `piece`'s own, a parameter of the code it is
    /// in that stands for what it places.
    fn holes(&mut self, piece: Node<'a>, holes: &mut HashMap<u32, t::LocalId>) -> R<Vec<t::Param>> {
        own_parts(piece)
            .0
            .into_iter()
            .map(|splice| {
                let ty = self.expr_ty(splice)?;
                let name = first_code(splice)
                    .map_or("", |c| c.text(self.text))
                    .to_string();
                let local = self.declare(splice, &name, ty, false);
                holes.insert(splice.index(), local);
                Ok(t::Param {
                    local,
                    mode: t::Mode::Val,
                    ty,
                })
            })
            .collect()
    }

    /// The parameters of the function that stands, in the macro's code,
    /// for the template or filler body `piece`: what each of its own
    /// splices places, then the code each of its own fillers makes.
    fn made_params(&mut self, piece: Node<'a>) -> R<Vec<t::Param>> {
        let (splices, fills) = own_parts(piece);
        let mut params = Vec::new();
        for splice in splices {
            let Some(code) = first_code(splice) else {
                return unsupported(splice, "an empty splice");
            };
            let ty = self.expr_ty(code)?;
            let local = self.declare(splice, "placed", ty, false);
            params.push(t::Param {
                local,
                mode: t::Mode::Val,
                ty,
            });
        }
        for fill in fills {
            let inner = self.expr_ty(fill)?;
            let ty = self.code_ty(fill, inner)?;
            let local = self.declare(fill, "filled", ty, false);
            params.push(t::Param {
                local,
                mode: t::Mode::Val,
                ty,
            });
        }
        Ok(params)
    }

    /// `Expr<inner>`, the type of code.
    fn code_ty(&mut self, at: Node<'_>, inner: t::TyId) -> R<t::TyId> {
        let Some(expr) = self.resolved.world.lang_item("macros.expr") else {
            return unsupported(at, "code with no `Expr` type in the library");
        };
        let path = self.path(item_path(self.resolved, expr));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: vec![inner],
            indices: Vec::new(),
        }))
    }

    /// A filler in the macro's own code (`macro.template.fill`): its
    /// header runs, and it makes the code of the bodies it chooses.
    fn fill_made(&mut self, n: Node<'a>) -> R<t::Expr> {
        let inner = self.expr_ty(n)?;
        let ty = self.code_ty(n, inner)?;
        let parts: Vec<Node<'a>> = n.children().filter(|c| !c.is_token()).collect();
        let kind = match n.children().nth(1).map(|w| w.kind()) {
            // `{ let mut placed = nothing(); for p in head { placed =
            // seq(placed, body) } placed }`: each body the loop reaches,
            // in order
            Some(K::For) => return self.for_made(n, ty, &parts),
            Some(K::If) => {
                let [cond, then, rest @ ..] = parts.as_slice() else {
                    return unsupported(n, "a `$if` with a missing part");
                };
                if cond.kind() == K::LetExpr {
                    return unsupported(*cond, "`$if let`");
                }
                let cond = self.value(*cond)?;
                let then = self.value(*then)?;
                let els = match rest.first() {
                    Some(e) => self.value(*e)?,
                    // nothing is placed
                    None => {
                        let item = t::Macro::nothing_path(&self.run_path());
                        let item = self.path(item);
                        self.node_expr(
                            n,
                            ty,
                            t::ExprKind::Call {
                                callee: t::Callee {
                                    item,
                                    types: Vec::new(),
                                    logical: Vec::new(),
                                    impls: Vec::new(),
                                },
                                args: Vec::new(),
                                needs: Vec::new(),
                            },
                        )
                    }
                };
                t::ExprKind::If {
                    cond: Box::new(cond),
                    then: t::Block {
                        node: t::NodeId(then.node.0),
                        ty,
                        stmts: Vec::new(),
                        tail: Some(Box::new(then)),
                    },
                    els: Some(Box::new(els)),
                    name: None,
                }
            }
            // each arm's body is the code it makes
            _ => self.match_expr(n)?,
        };
        Ok(self.node_expr(n, ty, kind))
    }

    /// A `$for` in the macro's own code: a loop that adds the body it
    /// chooses at each step to what the filler places (`macro.template.fill`).
    fn for_made(&mut self, n: Node<'a>, ty: t::TyId, parts: &[Node<'a>]) -> R<t::Expr> {
        let (Some(pat), Some(head), Some(body), Some(at)) = (
            parts.iter().copied().find(|c| is_pattern(c.kind())),
            parts
                .iter()
                .copied()
                .find(|c| !is_pattern(c.kind()) && c.kind() != K::Block),
            parts.iter().copied().rfind(|c| c.kind() == K::Block),
            n.children().next(),
        ) else {
            return unsupported(n, "a `$for` with a missing part");
        };
        let call = |e: &mut Self, path: String, args: Vec<t::Expr>| {
            let item = e.path(path);
            e.node_expr(
                n,
                ty,
                t::ExprKind::Call {
                    callee: t::Callee {
                        item,
                        types: Vec::new(),
                        logical: Vec::new(),
                        impls: Vec::new(),
                    },
                    args,
                    needs: Vec::new(),
                },
            )
        };
        // what is placed so far, a local of the macro's code
        let placed = self.declare(at, "placed", ty, true);
        let read = |e: &mut Self| {
            let place = e.node_expr(n, ty, t::ExprKind::Local(placed));
            e.node_expr(
                n,
                ty,
                t::ExprKind::Use {
                    mode: t::UseMode::Copy,
                    place: Box::new(place),
                },
            )
        };
        let nothing = call(self, t::Macro::nothing_path(&self.run_path()), Vec::new());
        let chosen = self.value(body)?;
        let so_far = read(self);
        let more = call(
            self,
            t::Macro::seq_path(&self.run_path()),
            vec![so_far, chosen],
        );
        let unit = self.intern(t::Ty::Tuple(Vec::new()));
        let target = self.node_expr(n, ty, t::ExprKind::Local(placed));
        let assign = self.node_expr(
            n,
            unit,
            t::ExprKind::Assign {
                place: Box::new(target),
                value: Box::new(more),
            },
        );
        let step = t::Block {
            node: t::NodeId(body.index()),
            ty: unit,
            stmts: vec![t::Stmt::Expr(assign)],
            tail: None,
        };
        let lp = self.for_loop(n, pat, head, ForBody::Built(step))?;
        let lp = self.node_expr(n, unit, lp);
        let bind = t::Pat {
            node: t::NodeId(at.index()),
            ty,
            kind: t::PatKind::Bind {
                local: placed,
                mode: t::BindMode::ByValue,
                sub: None,
            },
        };
        let tail = read(self);
        Ok(self.node_expr(
            n,
            ty,
            t::ExprKind::Block(t::Block {
                node: t::NodeId(n.index()),
                ty,
                stmts: vec![
                    t::Stmt::Let {
                        pat: bind,
                        init: Some(nothing),
                        els: None,
                        name: None,
                    },
                    t::Stmt::Expr(lp),
                ],
                tail: Some(Box::new(tail)),
            }),
        ))
    }

    fn run_path(&self) -> String {
        match &self.form {
            Form::Run { path, .. } => path.clone(),
            _ => String::new(),
        }
    }

    /// A filler in the code of a template: what the macro's code chose
    /// for it is a part, and each of its bodies is code whose splices are
    /// parameters as a template's are.
    fn fill_code(&mut self, n: Node<'a>) -> R<t::Expr> {
        let (part, paths, holes) = match &self.form {
            Form::Template { holes, fills } => match fills.get(&n.index()) {
                Some((part, paths)) => (*part, paths.clone(), holes.clone()),
                None => return unsupported(n, "a filler this stage did not number"),
            },
            Form::Run { .. } => return self.fill_made(n),
            Form::Plain => return unsupported(n, "a filler outside a template"),
        };
        let mut bodies = Vec::new();
        for (body, path) in fill_bodies(n).into_iter().zip(paths) {
            let (splices, fills) = own_parts(body);
            let params = splices
                .iter()
                .map(|s| {
                    let Some(&local) = holes.get(&s.index()) else {
                        return unsupported(*s, "a splice this stage did not number");
                    };
                    Ok(t::Param {
                        local,
                        mode: t::Mode::Val,
                        ty: self.locals[local.0 as usize].ty,
                    })
                })
                .collect::<R<Vec<_>>>()?;
            bodies.push(t::FillBody {
                path,
                params,
                fills: fills.len() as u32,
                code: self.value(body)?,
            });
        }
        let ty = self.expr_ty(n)?;
        Ok(self.node_expr(n, ty, t::ExprKind::Fill { part, bodies }))
    }

    /// A splice in the code of a template: a read of the parameter that
    /// stands for what it places (`macro.template.splice`).
    fn splice_read(&mut self, n: Node<'a>) -> R<t::Expr> {
        let hole = match &self.form {
            Form::Template { holes, .. } => holes.get(&n.index()).copied(),
            _ => None,
        };
        let Some(hole) = hole else {
            return unsupported(n, "a splice outside the code of a template");
        };
        let ty = self.expr_ty(n)?;
        let copy = self
            .body
            .exprs
            .get(&n.index())
            .is_some_and(|ty| self.is_copy(*ty));
        let place = self.node_expr(n, ty, t::ExprKind::Local(hole));
        Ok(self.node_expr(
            n,
            ty,
            t::ExprKind::Use {
                mode: if copy {
                    t::UseMode::Copy
                } else {
                    t::UseMode::Move
                },
                place: Box::new(place),
            },
        ))
    }

    /// `m!(a, b)`: a call of the function the macro is checked as. The
    /// template takes its place in `emit_all`.
    fn macro_use(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (sig, callee) = self.callee(n)?;
        let written: Vec<Node<'a>> = n.children().filter(|c| !c.is_token()).skip(1).collect();
        if written.len() != sig.params.len() {
            return unsupported(n, "a use with a different number of arguments");
        }
        let args = written
            .into_iter()
            .map(|a| self.value(a))
            .collect::<R<Vec<_>>>()?;
        // a use passes no permission: a macro's `needs` are its own code's,
        // granted where that code runs (`macro.fn.code`)
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs: Vec::new(),
        })
    }

    fn expr(&mut self, n: Node<'a>) -> R<t::Expr> {
        if let Form::Run { bodies, .. } = &self.form
            && let Some(path) = bodies.get(&n.index())
        {
            // a filler's body, in the macro's code, is the code it makes
            let path = path.clone();
            let inner = self.expr_ty(n)?;
            let ty = self.code_ty(n, inner)?;
            return self.made_call(n, path, n, ty);
        }
        match n.kind() {
            K::TemplateExpr => return self.template_made(n),
            K::Splice => return self.splice_read(n),
            K::Fill => return self.fill_code(n),
            _ => {}
        }
        if self.logic && !matches!(n.kind(), K::MatchExpr | K::IfExpr | K::Block) {
            return self.term(n);
        }
        if n.kind() == K::WithPerms {
            return self.with_givens(n);
        }
        if n.kind() == K::Hole {
            return self.hole(n);
        }
        // a proof in a runtime body: its type names its proposition
        if matches!(n.kind(), K::ProveExpr | K::AssumeExpr) {
            return self.prove(n);
        }
        if n.kind() == K::UnfoldExpr {
            return self.unfold(n);
        }
        if n.kind() == K::PathExpr
            && self
                .body
                .exprs
                .get(&n.index())
                .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
        {
            return self.term(n);
        }
        self.expr_inner(n)
    }

    fn expr_inner(&mut self, n: Node<'a>) -> R<t::Expr> {
        let kind = match n.kind() {
            K::ParenExpr => {
                let inner = n
                    .children()
                    .find(|c| !c.is_token())
                    .ok_or_else(|| Unsupported {
                        node: n.index(),
                        what: "empty parentheses".into(),
                    })?;
                return self.expr(inner);
            }
            K::Lit => t::ExprKind::Lit(self.lit(n)?),
            K::PathExpr | K::PathType => match self.def_of_path(n) {
                Some(Def::Local(l)) => match self.local_index.get(&l.decl) {
                    Some(&id) => t::ExprKind::Local(id),
                    None => return unsupported(n, "a name bound outside this function"),
                },
                // a function's address (`fn.pointer.from`): the use was
                // recorded as a call is
                _ if self.body.calls.contains_key(&n.index())
                    && self
                        .body
                        .exprs
                        .get(&n.index())
                        .is_some_and(|&t| matches!(self.view.kind(t), Kind::FnPtr(..))) =>
                {
                    t::ExprKind::FnItem(self.any_callee(n)?.1)
                }
                _ => match self.variant_def(n) {
                    Some(Def::Variant(id, v)) => {
                        let variant = &self.sigs.adts[&id].variants[v as usize];
                        if !variant.payload.is_empty() {
                            return unsupported(n, "a variant that holds values, as a function");
                        }
                        t::ExprKind::Variant {
                            variant: variant.name.clone(),
                            fields: Vec::new(),
                        }
                    }
                    _ => return unsupported(n, "this name as a value"),
                },
            },
            K::IndexExpr => {
                let mut parts = n.children().filter(|c| !c.is_token());
                let (Some(base), Some(index)) = (parts.next(), parts.next()) else {
                    return unsupported(n, "an index with a missing part");
                };
                if index.kind() == K::RangeExpr {
                    self.index_range(n, base, index)?
                } else {
                    let base_ty = self.body.exprs.get(&base.index()).copied();
                    if !base_ty.is_some_and(|t| {
                        matches!(self.view.kind(t), Kind::Array(..) | Kind::Slice(_))
                    }) {
                        return unsupported(n, "an index of a value that is not an array or slice");
                    }
                    if !self.place_expr(base) {
                        return unsupported(n, "an index of a value that is not a place");
                    }
                    t::ExprKind::Index {
                        base: Box::new(self.expr(base)?),
                        index: Box::new(self.value(index)?),
                        via: None,
                    }
                }
            }
            K::MatchExpr => self.match_expr(n)?,
            K::MatchesExpr => self.matches_form(n)?,
            K::FieldExpr => {
                let base = n.children().find(|c| !c.is_token()).unwrap();
                // `.$f` in a generated method: the field the run placed
                let field = match n.children().find(|c| c.kind() == K::Splice) {
                    Some(s) => match self.spliced_fields.get(&s.index()) {
                        Some(name) => name.clone(),
                        None => return unsupported(n, "a field a template places"),
                    },
                    None => n
                        .children()
                        .filter(|c| matches!(c.kind(), K::Ident | K::Int))
                        .last()
                        .ok_or_else(|| Unsupported {
                            node: n.index(),
                            what: "a field with no name".into(),
                        })?
                        .text(self.text)
                        .to_string(),
                };
                if !self.place_expr(base) {
                    return unsupported(n, "a field of a value that is not a place");
                }
                t::ExprKind::Field {
                    base: Box::new(self.expr(base)?),
                    field,
                }
            }
            K::TupleExpr => {
                let parts = n
                    .children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.value(c))
                    .collect::<R<Vec<_>>>()?;
                t::ExprKind::Tuple(parts)
            }
            K::ArrayExpr => {
                let elems = n
                    .children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.value(c))
                    .collect::<R<Vec<_>>>()?;
                t::ExprKind::Array(elems)
            }
            K::RepeatExpr => {
                let value = n.children().find(|c| !c.is_token()).unwrap();
                let value = Box::new(self.value(value)?);
                let ty = self.expr_ty(n)?;
                let t::Ty::Array {
                    len: t::LenKey::Lit(len),
                    ..
                } = self.tys[ty.0 as usize]
                else {
                    return unsupported(
                        n,
                        "an array repeated a number of times that is not a literal",
                    );
                };
                t::ExprKind::Repeat { value, len }
            }
            K::Block => t::ExprKind::Block(self.block(n)?),
            K::IfExpr => self.if_expr(n)?,
            K::WhileExpr => {
                let Some((cond, body, els)) = n.conditional_parts() else {
                    return unsupported(n, "a `while` with no body");
                };
                let gives = self.loop_gives(n)?;
                match self.condition_links(cond)? {
                    Some(links) => {
                        let name = self.named_links(n, &links)?;
                        let body = self.loop_block(n, body)?;
                        let (els, else_entries) = self.loop_else(n, els)?;
                        t::ExprKind::WhileLet {
                            label: None,
                            links,
                            body,
                            name,
                            gives,
                            els,
                            else_entries,
                        }
                    }
                    None => {
                        let cond = self.value(cond)?;
                        // `while h: c` (`ops.loop.named`)
                        let name = match n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) {
                            Some(h) => {
                                let prop = self.condition_prop(&cond)?;
                                Some(self.proof_local(h, prop))
                            }
                            None => None,
                        };
                        let body = self.loop_block(n, body)?;
                        let (els, else_entries) = self.loop_else(n, els)?;
                        t::ExprKind::While {
                            label: None,
                            cond: Box::new(cond),
                            body,
                            name,
                            gives,
                            els,
                            else_entries,
                        }
                    }
                }
            }
            K::ForExpr => self.for_expr(n)?,
            K::LoopExpr => {
                let gives = self.loop_gives(n)?;
                let body = n.child(K::Block).unwrap();
                t::ExprKind::Loop {
                    label: None,
                    body: self.loop_block(n, body)?,
                    gives,
                }
            }
            K::BreakExpr => {
                // `break v # (p)`: the value, and the loop's entries
                // (`ops.loop.gives`)
                let (value, entries) = match n.children().find(|c| !c.is_token()) {
                    Some(w) if w.kind() == K::WithPerms => {
                        let value = w.children().find(|c| {
                            !c.is_token() && !matches!(c.kind(), K::Args | K::NamedPerms)
                        });
                        let gives = self.loop_gives_nodes.last().copied().flatten();
                        (value, self.exit_entries(w, gives)?)
                    }
                    v => (v, vec![]),
                };
                let value = match value {
                    Some(v) => Some(Box::new(self.value(v)?)),
                    None => None,
                };
                t::ExprKind::Break {
                    label: None,
                    value,
                    entries,
                }
            }
            K::ContinueExpr => t::ExprKind::Continue { label: None },
            K::ReturnExpr => {
                let value = match n.children().find(|c| !c.is_token()) {
                    Some(v) => Some(Box::new(self.value(v)?)),
                    None => None,
                };
                t::ExprKind::Return(value)
            }
            K::AssignExpr => self.assign(n)?,
            K::ByExpr => return self.by_expr(n),
            K::BinExpr => self.binary(n)?,
            K::ChainExpr => self.chain(n)?,
            K::PrefixExpr => match self.negative_lit(n) {
                Some(lit) => t::ExprKind::Lit(lit?),
                None => self.prefix(n)?,
            },
            // a call of a logic function in run-time code, a lemma's
            // included, is logical code: its value is a term or a proof
            K::CallExpr if self.applies_proof(n) => return self.apply_proof(n),
            K::CallExpr | K::MethodCall if self.calls_logic_fn(n) => {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            K::CallExpr => self.call(n)?,
            K::BangExpr => self.macro_use(n)?,
            K::MethodCall => self.method_call(n)?,
            K::StructExpr => self.struct_expr(n)?,
            // `a..b` is std's `Range { start: a, end: b }` (`ops.range`)
            K::RangeExpr => {
                let (Some(start), Some(end)) = range_ends(n)? else {
                    return unsupported(n, "a range with a missing end as a value");
                };
                t::ExprKind::Struct {
                    fields: vec![
                        ("start".to_string(), self.value(start)?),
                        ("end".to_string(), self.value(end)?),
                    ],
                    base: None,
                }
            }
            K::CastExpr => {
                let value = n.children().find(|c| !c.is_token()).unwrap();
                t::ExprKind::Cast {
                    value: Box::new(self.value(value)?),
                }
            }
            _ => return unsupported(n, format!("this expression ({:?})", n.kind())),
        };
        let ty = self.expr_ty(n)?;
        let ty = self.coerced_whole(ty, &kind);
        Ok(self.node_expr(n, ty, kind))
    }

    /// A `bool` conditional or block whose every branch was coerced to a
    /// proposition is one (`types.logical.bool`).
    fn coerced_whole(&mut self, ty: t::TyId, kind: &t::ExprKind) -> t::TyId {
        if self.tys[ty.0 as usize] != t::Ty::Bool {
            return ty;
        }
        let prop = |s: &Self, t: t::TyId| s.tys[t.0 as usize] == t::Ty::Prop;
        let all = match kind {
            t::ExprKind::If {
                then,
                els: Some(els),
                ..
            } => prop(self, then.ty) && prop(self, els.ty),
            t::ExprKind::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| prop(self, a.body.ty))
            }
            t::ExprKind::Block(b) => prop(self, b.ty),
            _ => false,
        };
        if all { self.intern(t::Ty::Prop) } else { ty }
    }

    fn lit(&mut self, n: Node<'a>) -> R<t::Lit> {
        let tok = n.children().next().ok_or_else(|| Unsupported {
            node: n.index(),
            what: "an empty literal".into(),
        })?;
        self.lit_token(n, tok, false)
    }

    /// The value of a literal token, negated when written after `-` in a
    /// pattern.
    fn lit_token(&mut self, at: Node<'a>, tok: Node<'a>, negated: bool) -> R<t::Lit> {
        let text = tok.text(self.text);
        let lit = match tok.kind() {
            K::True => t::Lit::Bool(true),
            K::False => t::Lit::Bool(false),
            K::Int => {
                let Some((value, _)) = crate::check::int_value(text) else {
                    return unsupported(at, "an integer literal out of range");
                };
                let sign = if negated && value != 0 { "-" } else { "" };
                return Ok(t::Lit::Int(format!("{sign}{value}")));
            }
            K::Char => {
                let Some(c) = proverb_syntax::lex::char_value(text) else {
                    return unsupported(at, "a character literal this stage cannot read");
                };
                if text.starts_with('b') {
                    t::Lit::Int((c as u32).to_string())
                } else {
                    t::Lit::Char(c as u32)
                }
            }
            K::Str => match proverb_syntax::lex::string_value(text) {
                Some(s) => t::Lit::Str(s),
                None => return unsupported(at, "a string literal this stage cannot read"),
            },
            _ => return unsupported(at, "this literal"),
        };
        if negated {
            return unsupported(at, "`-` before a literal that is not a number");
        }
        Ok(lit)
    }

    /// `f(..) # (..)`: the call, with the entries written for its `needs`
    /// (`fn.contract`).
    pub(super) fn with_givens(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(call) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`#` with no call");
        };
        if !matches!(call.kind(), K::CallExpr | K::MethodCall) {
            return unsupported(n, "`#` after something that is not a call");
        }
        let Some(target) = self.body.calls.get(&call.index()).map(|c| c.function) else {
            return unsupported(call, "a call this stage did not resolve");
        };
        let sig = &self.sigs.fns[target.0 as usize];
        let file = self.resolved.world.file(sig.file);
        let decl = file.parsed.tree.node(sig.node);
        let slots = if let Some(list) = n.child(K::Args) {
            list.children()
                .filter(|c| !c.is_token())
                .map(Some)
                .collect()
        } else if let Some(list) = n.child(K::NamedPerms) {
            let labels: Vec<Option<&str>> = crate::items::contract_entries(decl, K::Needs)
                .map(|e| e.child(K::Ident).map(|l| l.text(&file.text)))
                .collect();
            match crate::items::contract_labels(list, self.text, &labels) {
                Ok(slots) => slots
                    .into_iter()
                    .map(|s| s.and_then(|e| e.children().find(|c| !c.is_token())))
                    .collect(),
                Err(_) => return unsupported(n, "`#` entries with wrong labels"),
            }
        } else {
            return unsupported(n, "`#` with no entries");
        };
        let was = self.givens.replace((call.index(), slots));
        let e = self.expr(call);
        self.givens = was;
        e
    }

    /// `e by p` (RFC 0036): the operation with its proof; `by _` is the
    /// same as no `by`.
    fn by_expr(&mut self, n: Node<'a>) -> R<t::Expr> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(e), Some(p)) = (parts.next(), parts.next()) else {
            return unsupported(n, "`by` with a missing part");
        };
        let mut target = self.expr(e)?;
        match p.kind() {
            K::Hole => return Ok(target),
            K::ComputeProof => return unsupported(p, "a proof by a named procedure"),
            _ => {}
        }
        // the operation `p` proves, through parentheses
        let was = std::mem::replace(&mut self.logic, true);
        let proof = self.term(p);
        self.logic = was;
        let proof = proof?;
        match &mut target.kind {
            t::ExprKind::Prim { proof: slot, .. } => *slot = Some(Box::new(proof)),
            _ => return unsupported(n, "a proof given with `by` to this operation"),
        }
        Ok(target)
    }

    /// `-N`, a negative literal: checking types it as one value.
    fn negative_lit(&mut self, n: Node<'a>) -> Option<R<t::Lit>> {
        if self.operator_token(n) != Some("-") {
            return None;
        }
        let operand = n.children().find(|c| !c.is_token())?;
        let tok = operand.children().next().filter(|t| t.kind() == K::Int)?;
        if operand.kind() != K::Lit || self.body.exprs.contains_key(&operand.index()) {
            return None;
        }
        Some(self.lit_token(operand, tok, true))
    }

    fn if_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let cond = parts.next().unwrap();
        let then = parts.next().unwrap();
        let els = parts.next();
        if let Some(links) = self.condition_links(cond)? {
            let name = self.named_links(n, &links)?;
            return Ok(t::ExprKind::IfLet {
                links,
                then: self.block(then)?,
                els: match els {
                    Some(e) => Some(Box::new(self.expr(e)?)),
                    None => None,
                },
                name,
            });
        }
        let cond_e = self.value(cond)?;
        // `if h: c`: `h` is a proof of `c` (`ops.match.named`)
        let name = match n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) {
            Some(h) => {
                let prop = self.condition_prop(&cond_e)?;
                Some(self.proof_local(h, prop))
            }
            None => None,
        };
        Ok(t::ExprKind::If {
            cond: Box::new(cond_e),
            then: self.block(then)?,
            els: match els {
                Some(e) => Some(Box::new(self.expr(e)?)),
                None => None,
            },
            name,
        })
    }

    /// `for pat in head { .. }` (`ops.for.iter`, `ops.for.place`): the
    /// iterator, the loop's own local or the place of `&mut it`, stepped by
    /// `let Some(pat) = Iterator::next(&mut it)` before each pass.
    fn for_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let Some(pat_node) = n.children().find(|c| is_pattern(c.kind())) else {
            return unsupported(n, "a `for` loop with no pattern");
        };
        let (Some(head_node), (_, Some(body), els)) =
            (crate::check::first_expr(n), crate::check::loop_parts(n))
        else {
            return unsupported(n, "a `for` loop with no head or body");
        };
        self.for_loop(n, pat_node, head_node, ForBody::Written { body, els })
    }

    /// A `for` loop at `n`, whose children hold its `for` and `in` (by
    /// which the typer kept the loop's iterator calls), of the pattern
    /// `pat_node` and the head `head_node` (`ops.for.iter`); its body as
    /// written, or one the caller built (a template's `$for`, which has no
    /// `gives`, `else` or label).
    pub(crate) fn for_loop(
        &mut self,
        n: Node<'a>,
        pat_node: Node<'a>,
        head_node: Node<'a>,
        body: ForBody<'a>,
    ) -> R<t::ExprKind> {
        let (Some(for_tok), Some(in_tok)) = (n.child(K::For), n.child(K::In)) else {
            return unsupported(n, "a `for` loop with no `for` or `in`");
        };
        let in_place = head_node.kind() == K::RefExpr && head_node.child(K::Mut).is_some();
        let (head, iter) = if in_place {
            let Some(inner) = head_node.children().find(|c| !c.is_token()) else {
                return unsupported(head_node, "a borrow of nothing");
            };
            (self.expr(inner)?, None)
        } else if head_node.kind() == K::RefExpr {
            return unsupported(head_node, "a `for` loop over a lent collection");
        } else {
            let head = self.value(head_node)?;
            let it = self.declare(for_tok, "it", head.ty, true);
            (head, Some(it))
        };
        let iter_ty = head.ty;
        let place = match iter {
            Some(it) => self.node_expr(for_tok, iter_ty, t::ExprKind::Local(it)),
            None => head.clone(),
        };
        // the step: `Iterator::next(&mut it)`, which the typer kept by the loop
        let (sig, callee) = self.callee(n)?;
        let needs = self.call_needs(n, sig, &callee.types)?;
        let borrow = self.node_expr(
            for_tok,
            iter_ty,
            t::ExprKind::Borrow {
                mode: mode(Mode::Mut),
                place: Box::new(place),
            },
        );
        let item_ty = self.expr_ty(in_tok)?;
        let next = self.node_expr(
            in_tok,
            item_ty,
            t::ExprKind::Call {
                callee,
                args: vec![borrow],
                needs,
            },
        );
        let item = self.declare(in_tok, "item", item_ty, false);
        let item_read = t::Expr {
            node: t::NodeId(in_tok.index()),
            ty: item_ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Use {
                mode: t::UseMode::Move,
                place: Box::new(self.node_expr(in_tok, item_ty, t::ExprKind::Local(item))),
            },
        };
        let gives = match body {
            ForBody::Written { .. } => self.loop_gives(n)?,
            ForBody::Built(_) => vec![],
        };
        let pat = self.pattern(pat_node)?;
        let step = t::Link::Let {
            pat: t::Pat {
                node: t::NodeId(pat_node.index()),
                ty: item_ty,
                kind: t::PatKind::Variant {
                    variant: "Some".into(),
                    fields: vec![pat],
                },
            },
            value: item_read,
        };
        let within = self.for_within(n, pat_node)?;
        let (body, els, else_entries) = match body {
            ForBody::Written { body, els } => {
                let body = self.loop_block(n, body)?;
                let (els, else_entries) = self.loop_else(n, els)?;
                (body, els, else_entries)
            }
            ForBody::Built(body) => (body, None, vec![]),
        };
        Ok(t::ExprKind::For {
            label: None,
            head: Box::new(head),
            iter,
            item,
            next: Box::new(next),
            step: Box::new(step),
            gives,
            body,
            els,
            else_entries,
            within,
        })
    }

    /// The `Iterator` members by which a `for` loop knows where its
    /// iterator has been (`gen.std.iter.within`), which the typer kept by
    /// the loop's pattern, `for` and `in`; and the names `# (st, w)`.
    fn for_within(&mut self, n: Node<'a>, pat_node: Node<'a>) -> R<Option<Box<t::ForWithin>>> {
        let (Some(for_tok), Some(in_tok)) = (n.child(K::For), n.child(K::In)) else {
            return Ok(None);
        };
        let keyed = |k: Node<'_>| self.body.calls.contains_key(&k.index());
        if !(keyed(pat_node) && keyed(for_tok) && keyed(in_tok)) {
            return Ok(None);
        }
        let (_, within) = self.any_callee(pat_node)?;
        let (_, start) = self.any_callee(for_tok)?;
        let (_, step) = self.any_callee(in_tok)?;
        // `# (st, w)`: proofs whose propositions the loop states
        let mut names = n
            .child(K::PermBinds)
            .into_iter()
            .flat_map(|b| b.children().filter(|t| t.kind() == K::Ident));
        let name = |this: &mut Self, h: Option<Node<'a>>| {
            h.map(|h| {
                let hole = this.prop_hole(h);
                this.proof_local(h, hole)
            })
        };
        let (st, w) = (names.next(), names.next());
        if let Some(extra) = names.next() {
            return unsupported(extra, "a third name for a `for` loop's step");
        }
        let st = name(self, st);
        let w = name(self, w);
        Ok(Some(Box::new(t::ForWithin {
            within,
            start,
            step,
            st,
            w,
        })))
    }

    /// A proposition left for elaboration to state, at `n`.
    fn prop_hole(&mut self, n: Node<'_>) -> t::Expr {
        let ty = self.intern(t::Ty::Prop);
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Prop,
            kind: t::ExprKind::Hole,
        }
    }

    /// A loop's body, where its `break`s pass the entries of its `gives`.
    fn loop_block(&mut self, n: Node<'a>, body: Node<'a>) -> R<t::Block> {
        self.loop_gives_nodes.push(n.child(K::Gives));
        let b = self.block(body);
        self.loop_gives_nodes.pop();
        b
    }

    /// The `else` block of `while` or `for`, and the entries its tail
    /// `v # (p)` passes at the condition-false exit (`ops.loop.gives`).
    fn loop_else(
        &mut self,
        n: Node<'a>,
        els: Option<Node<'a>>,
    ) -> R<(Option<t::Block>, Vec<t::Entry>)> {
        let Some(b) = els else {
            return Ok((None, vec![]));
        };
        let was = self.exit_tail.take();
        self.exit_tail = crate::check::exit_tail(b).map(|t| (t.index(), n.child(K::Gives)));
        let block = self.block(b);
        self.exit_tail = was;
        let entries = std::mem::take(&mut self.exit_entries);
        Ok((Some(block?), entries))
    }

    /// The entries `# (p, ..)` or `# {h: p}` pass at a loop's exit, in the
    /// order of its `gives`; one not passed is a hole (`ops.loop.gives`).
    fn exit_entries(&mut self, w: Node<'a>, gives: Option<Node<'a>>) -> R<Vec<t::Entry>> {
        let slots: Vec<Option<Node<'a>>> = if let Some(list) = w.child(K::Args) {
            list.children()
                .filter(|c| !c.is_token())
                .map(Some)
                .collect()
        } else if let Some(list) = w.child(K::NamedPerms) {
            let Some(g) = gives else {
                return unsupported(w, "entries passed to a loop with no `gives`");
            };
            let labels: Vec<Option<&str>> = g
                .children()
                .filter(|c| c.kind() == K::ContractItem)
                .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
                .collect();
            match crate::items::contract_labels(list, self.text, &labels) {
                Ok(slots) => slots
                    .into_iter()
                    .map(|s| s.and_then(|e| e.children().find(|c| !c.is_token())))
                    .collect(),
                Err(_) => return unsupported(w, "`#` entries with wrong labels"),
            }
        } else {
            vec![]
        };
        let mut entries = vec![];
        for a in slots {
            entries.push(match a {
                None => t::Entry::Hole,
                Some(a) if a.kind() == K::Hole => t::Entry::Hole,
                Some(a) => t::Entry::Given(Box::new(self.expr(a)?)),
            });
        }
        Ok(entries)
    }

    /// A local `h` proving `prop`.
    /// A loop's `gives` (`ops.loop.gives`): each entry's proof type, and
    /// the local the `let` around the loop binds it to.
    fn loop_gives(&mut self, n: Node<'a>) -> R<Vec<t::LoopGive>> {
        let Some(g) = n.child(K::Gives) else {
            return Ok(vec![]);
        };
        let binds: Vec<Option<Node<'a>>> = match self.loop_binds.take() {
            Some((at, list)) if at == n.index() => match list.child(K::NamedPerms) {
                // `let r # {h: e} = ..`: `e` bound to the entry named `h`
                Some(named) => {
                    let labels: Vec<Option<&str>> = g
                        .children()
                        .filter(|c| c.kind() == K::ContractItem)
                        .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
                        .collect();
                    match crate::items::contract_labels(named, self.text, &labels) {
                        Ok(slots) => slots
                            .into_iter()
                            .map(|s| {
                                s.and_then(|e| e.children().filter(|c| c.kind() == K::Ident).nth(1))
                            })
                            .collect(),
                        Err(_) => return unsupported(list, "`#` entries with wrong labels"),
                    }
                }
                None => list
                    .children()
                    .filter(|c| matches!(c.kind(), K::Ident | K::Underscore))
                    .map(|c| (c.kind() == K::Ident).then_some(c))
                    .collect(),
            },
            other => {
                self.loop_binds = other;
                vec![]
            }
        };
        let mut out = vec![];
        for (i, entry) in g
            .children()
            .filter(|c| c.kind() == K::ContractItem)
            .enumerate()
        {
            let Some(pt) = entry.child(K::ProofType) else {
                return unsupported(entry, "a loop that gives a permission");
            };
            let ty = self.proof_ty(pt)?;
            let local = match binds.get(i).copied().flatten() {
                Some(tok) => Some(self.declare(tok, tok.text(self.text), ty, false)),
                None => None,
            };
            out.push(t::LoopGive { ty, local });
        }
        Ok(out)
    }

    fn proof_local(&mut self, h: Node<'a>, prop: t::Expr) -> t::LocalId {
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(prop);
        let ty = self.intern(t::Ty::Proof(id));
        self.declare(h, h.text(self.text), ty, false)
    }

    /// `if h: let ..` and `while h: let ..` (`ops.match.named.let`): `h`
    /// proves the conjunction of the links' propositions, a `let` link's
    /// being what the arm `h: p =>` of a `match` on its value would prove.
    fn named_links(&mut self, n: Node<'a>, links: &[t::Link]) -> R<Option<t::LocalId>> {
        let Some(h) = n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) else {
            return Ok(None);
        };
        let node = t::NodeId(n.index());
        let mut props = Vec::with_capacity(links.len());
        for link in links {
            props.push(match link {
                t::Link::Test(c) | t::Link::Named { test: c, .. } => self.condition_prop(c)?,
                t::Link::Let { pat, value } => {
                    let m = self.model_of(value)?;
                    self.arm_prop(node, m, pat, None)?
                }
            });
        }
        let prop_ty = self.intern(t::Ty::Prop);
        let mut whole = props.pop().expect("a condition has a link");
        while let Some(p) = props.pop() {
            whole = t::Expr {
                node,
                ty: prop_ty,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::And,
                    args: vec![p, whole],
                },
            };
        }
        Ok(Some(self.proof_local(h, whole)))
    }

    /// The proposition a run-time condition, as typed, states: what a
    /// named branch proves (`ops.match.named`). A comparison of integers
    /// or characters is the comparison of their models, `!` the
    /// negation, a `bool` place `b === true` (`logic.prop`).
    fn condition_prop(&mut self, e: &t::Expr) -> R<t::Expr> {
        use t::{LogicOp as L, PrimOp as P};
        let prop = self.intern(t::Ty::Prop);
        let node = e.node;
        let logic = |op, args| t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::LogicOp { op, args },
        };
        if let t::ExprKind::Prim { op, args, .. } = &e.kind {
            let cmp = match op {
                P::Eq => Some(L::Eq),
                P::Ne => Some(L::Ne),
                P::Lt => Some(L::Lt),
                P::Le => Some(L::Le),
                P::Gt => Some(L::Gt),
                P::Ge => Some(L::Ge),
                _ => None,
            };
            if let (Some(cmp), [a, b]) = (cmp, &args[..])
                && !matches!(self.tys[a.ty.0 as usize], t::Ty::Bool)
            {
                let args = vec![self.model_of(a)?, self.model_of(b)?];
                return Ok(logic(cmp, args));
            }
            if let (P::Not, [a]) = (op, &args[..]) {
                let inner = self.condition_prop(a)?;
                return Ok(logic(L::Not, vec![inner]));
            }
        }
        // `a && b` and `a || b`, and a comparison chain, run as `if`s
        // (`ops.compare.chain.eval`)
        if let t::ExprKind::If {
            cond,
            then,
            els: Some(els),
            ..
        } = &e.kind
            && then.stmts.is_empty()
            && let Some(tail) = &then.tail
        {
            let joined = match (&tail.kind, &els.kind) {
                (_, t::ExprKind::Lit(t::Lit::Bool(false))) => Some((L::And, &**tail)),
                (t::ExprKind::Lit(t::Lit::Bool(true)), _) => Some((L::Or, &**els)),
                _ => None,
            };
            if let Some((op, rest)) = joined {
                let a = self.condition_prop(cond)?;
                let b = self.condition_prop(rest)?;
                return Ok(logic(op, vec![a, b]));
            }
        }
        // `matches!(s, p if g)` states itself over models (`logic.matches`)
        if let t::ExprKind::Matches {
            scrutinee,
            pat,
            guard,
        } = &e.kind
        {
            let m = self.model_of(scrutinee)?;
            let shape = self.shape_matches(node, m, pat)?;
            return Ok(match guard {
                None => shape,
                Some(g) => {
                    let g = self.condition_prop(g)?;
                    logic(L::And, vec![shape, g])
                }
            });
        }
        let truth = t::Expr {
            node,
            ty: e.ty,
            role: t::Role::Term,
            kind: t::ExprKind::Lit(t::Lit::Bool(true)),
        };
        let b = self.model_of(e)?;
        Ok(logic(L::StrictEq, vec![b, truth]))
    }

    /// The model of a run-time operand of a condition: a literal as the
    /// number it is, a place read as its `Model` (`logic.capture`).
    fn model_of(&mut self, e: &t::Expr) -> R<t::Expr> {
        let ty = self.model_tid(e.node, e.ty)?;
        let kind = match &e.kind {
            t::ExprKind::Lit(t::Lit::Char(c)) => t::ExprKind::Lit(t::Lit::Int(c.to_string())),
            t::ExprKind::Lit(l) => t::ExprKind::Lit(l.clone()),
            t::ExprKind::Use { place, .. } => t::ExprKind::Model(place.clone()),
            t::ExprKind::Local(_) | t::ExprKind::Field { .. } => {
                t::ExprKind::Model(Box::new(e.clone()))
            }
            _ => {
                return Err(Unsupported {
                    node: e.node.0,
                    what: "a named branch whose condition reads a value that is not a place".into(),
                });
            }
        };
        Ok(t::Expr {
            node: e.node,
            ty,
            role: t::Role::Term,
            kind,
        })
    }

    /// The model of a run-time type (`types.logical.model.structural`):
    /// `Int` for a signed integer, `Nat` for an unsigned one and `char`,
    /// `bool` for `bool`, a struct or enum over its arguments' models.
    fn model_tid(&mut self, at: t::NodeId, ty: t::TyId) -> R<t::TyId> {
        let model = match self.tys[ty.0 as usize].clone() {
            t::Ty::Int(
                t::IntTy::I8
                | t::IntTy::I16
                | t::IntTy::I32
                | t::IntTy::I64
                | t::IntTy::I128
                | t::IntTy::Isize,
            ) => t::Ty::IntLogic,
            t::Ty::Int(_) | t::Ty::Char => t::Ty::Nat,
            t::Ty::Bool => t::Ty::Bool,
            t::Ty::Adt {
                path,
                args,
                indices,
            } if indices.is_empty() => {
                let args = args
                    .into_iter()
                    .map(|a| self.model_tid(at, a))
                    .collect::<R<Vec<_>>>()?;
                t::Ty::Adt {
                    path,
                    args,
                    indices,
                }
            }
            _ => {
                return Err(Unsupported {
                    node: at.0,
                    what: "a named branch on a value whose model is not computed yet".into(),
                });
            }
        };
        Ok(self.intern(model))
    }

    /// A place read as its model, for a named arm's proposition.
    fn place_model(&mut self, place: t::Expr) -> R<t::Expr> {
        let place = match place.kind {
            t::ExprKind::Use { place, .. } => *place,
            _ => place,
        };
        if !matches!(
            place.kind,
            t::ExprKind::Local(_) | t::ExprKind::Field { .. }
        ) {
            return Err(Unsupported {
                node: place.node.0,
                what: "a named arm of a `match` on a value that is not a place".into(),
            });
        }
        let ty = self.model_tid(place.node, place.ty)?;
        Ok(t::Expr {
            node: place.node,
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Model(Box::new(place)),
        })
    }

    /// A named arm's pattern read as a term (`ops.match.named`): each
    /// binding stands for the part of the scrutinee it names.
    /// What a named arm proves (`ops.match.named`): `s === p` when every
    /// part of `p` is named, else `matches!(s, q if x' === x && ..)`, `q`
    /// being `p` over models with each binding `x` tied to a fresh `x'`; a
    /// guard `g` adds `&& g`.
    fn arm_prop(
        &mut self,
        node: t::NodeId,
        s: t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
    ) -> R<t::Expr> {
        let prop = self.intern(t::Ty::Prop);
        let shape = if fully_named(pat) {
            let rhs = self.pattern_term(pat)?;
            t::Expr {
                node,
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::StrictEq,
                    args: vec![s, rhs],
                },
            }
        } else {
            self.shape_matches(node, s, pat)?
        };
        let Some(g) = guard else {
            return Ok(shape);
        };
        let g = self.condition_prop(g)?;
        Ok(t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::LogicOp {
                op: t::LogicOp::And,
                args: vec![shape, g],
            },
        })
    }

    /// `matches!(s, q if x' === x && ..)` for a run-time pattern `p`.
    fn shape_matches(&mut self, node: t::NodeId, s: t::Expr, p: &t::Pat) -> R<t::Expr> {
        let mut ties = Vec::new();
        let q = self.model_pattern(p, &mut ties)?;
        let prop = self.intern(t::Ty::Prop);
        let mut guard: Option<t::Expr> = None;
        for (fresh, orig, ty, at) in ties.into_iter().rev() {
            let fresh_e = t::Expr {
                node: at,
                ty,
                role: t::Role::Term,
                kind: t::ExprKind::Local(fresh),
            };
            let orig_ty = self.locals[orig.0 as usize].ty;
            let orig_e = t::Expr {
                node: at,
                ty: orig_ty,
                role: t::Role::Runtime,
                kind: t::ExprKind::Local(orig),
            };
            let tie = t::Expr {
                node: at,
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::StrictEq,
                    args: vec![fresh_e, self.model_of(&orig_e)?],
                },
            };
            guard = Some(match guard {
                None => tie,
                Some(rest) => t::Expr {
                    node: at,
                    ty: prop,
                    role: t::Role::Prop,
                    kind: t::ExprKind::LogicOp {
                        op: t::LogicOp::And,
                        args: vec![tie, rest],
                    },
                },
            });
        }
        Ok(t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::Matches {
                scrutinee: Box::new(s),
                pat: q,
                guard: guard.map(Box::new),
            },
        })
    }

    /// `p` over models (`types.logical.model.structural`): each binding a
    /// fresh logical local, recorded in `ties` with the run-time one, its
    /// model type and its node; `&` patterns dropped, as a model is not
    /// borrowed.
    fn model_pattern(
        &mut self,
        p: &t::Pat,
        ties: &mut Vec<(t::LocalId, t::LocalId, t::TyId, t::NodeId)>,
    ) -> R<t::Pat> {
        let ty = self.model_tid(p.node, p.ty)?;
        let lit = |l: &t::Lit| match l {
            t::Lit::Char(c) => t::Lit::Int(c.to_string()),
            l => l.clone(),
        };
        let kind = match &p.kind {
            t::PatKind::Wild => t::PatKind::Wild,
            t::PatKind::Deref(inner) => return self.model_pattern(inner, ties),
            t::PatKind::Bind { local, sub, .. } => {
                let fresh = match ties.iter().find(|t| t.1 == *local) {
                    Some(t) => t.0,
                    None => {
                        let decl = &self.locals[local.0 as usize];
                        let name = decl.name.clone();
                        let fresh = t::LocalId(self.locals.len() as u32);
                        self.locals.push(t::LocalDecl {
                            name,
                            ty,
                            mutable: false,
                            node: p.node,
                        });
                        ties.push((fresh, *local, ty, p.node));
                        fresh
                    }
                };
                t::PatKind::Bind {
                    local: fresh,
                    mode: t::BindMode::ByValue,
                    sub: match sub {
                        Some(sub) => Some(Box::new(self.model_pattern(sub, ties)?)),
                        None => None,
                    },
                }
            }
            t::PatKind::Lit(l) => t::PatKind::Lit(lit(l)),
            t::PatKind::Range { lo, hi, inclusive } => t::PatKind::Range {
                lo: lo.as_ref().map(lit),
                hi: hi.as_ref().map(lit),
                inclusive: *inclusive,
            },
            t::PatKind::Tuple(ps) => t::PatKind::Tuple(
                ps.iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            ),
            t::PatKind::Struct { fields, rest } => t::PatKind::Struct {
                fields: fields
                    .iter()
                    .map(|(n, q)| Ok((n.clone(), self.model_pattern(q, ties)?)))
                    .collect::<R<Vec<_>>>()?,
                rest: *rest,
            },
            t::PatKind::Variant { variant, fields } => t::PatKind::Variant {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            },
            t::PatKind::Or(ps) => t::PatKind::Or(
                ps.iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            ),
            t::PatKind::Slice { .. } => {
                return Err(Unsupported {
                    node: p.node.0,
                    what: "a named arm with a slice pattern".into(),
                });
            }
            t::PatKind::Any { .. } => {
                return Err(Unsupported {
                    node: p.node.0,
                    what: "a named arm with a trait value pattern".into(),
                });
            }
        };
        Ok(t::Pat {
            node: p.node,
            ty,
            kind,
        })
    }

    fn pattern_term(&mut self, p: &t::Pat) -> R<t::Expr> {
        let unsupported = |what: &str| {
            Err(Unsupported {
                node: p.node.0,
                what: what.into(),
            })
        };
        let ty = self.model_tid(p.node, p.ty)?;
        let kind = match &p.kind {
            t::PatKind::Bind { sub: Some(sub), .. } => return self.pattern_term(sub),
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } => {
                let place = t::Expr {
                    node: p.node,
                    ty: p.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Local(*local),
                };
                t::ExprKind::Model(Box::new(place))
            }
            t::PatKind::Lit(t::Lit::Char(c)) => t::ExprKind::Lit(t::Lit::Int(c.to_string())),
            t::PatKind::Lit(l) => t::ExprKind::Lit(l.clone()),
            t::PatKind::Variant { variant, fields } => t::ExprKind::Variant {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|f| self.pattern_term(f))
                    .collect::<R<Vec<_>>>()?,
            },
            t::PatKind::Struct {
                fields,
                rest: false,
            } => t::ExprKind::Struct {
                fields: fields
                    .iter()
                    .map(|(n, f)| Ok((n.clone(), self.pattern_term(f)?)))
                    .collect::<R<Vec<_>>>()?,
                base: None,
            },
            t::PatKind::Wild | t::PatKind::Struct { rest: true, .. } => {
                return unsupported("a named arm whose pattern leaves a part unnamed");
            }
            _ => return unsupported("a named arm with this pattern"),
        };
        Ok(t::Expr {
            node: p.node,
            ty,
            role: t::Role::Term,
            kind,
        })
    }

    /// The operator of a binary or prefix expression, all its tokens
    /// (`==>` is more than one).
    fn operator_token(&self, n: Node<'a>) -> Option<&'a str> {
        let mut toks = n
            .children()
            .filter(|c| c.is_token() && !matches!(c.kind(), K::LParen | K::RParen));
        let first = toks.next()?;
        let last = toks.last().unwrap_or(first);
        Some(&self.text[first.span().start as usize..last.span().end as usize])
    }

    /// An operator on primitive operands: the operation the compiler
    /// provides (`ops.split`).
    fn operator_call(
        &mut self,
        at: Node<'a>,
        op: &str,
        lhs: t::Expr,
        rhs: t::Expr,
        lhs_ty: Ty,
    ) -> R<t::ExprKind> {
        let Some(op) = prim_op(op) else {
            return unsupported(at, format!("the operator `{op}`"));
        };
        if !matches!(
            self.view.kind(lhs_ty),
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_)
        ) {
            return unsupported(at, "an operator on a type that is not primitive");
        }
        Ok(t::ExprKind::Prim {
            op,
            args: vec![lhs, rhs],
            proof: None,
        })
    }

    fn binary(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut operands = n.children().filter(|c| !c.is_token());
        let (Some(a), Some(b)) = (operands.next(), operands.next()) else {
            return unsupported(n, "an operator with a missing operand");
        };
        let op = self.operator_token(n).unwrap_or("");
        if let Some(operands) = self.named_chain(n, op) {
            return self.runtime_named_chain(n, op, &operands);
        }
        match op {
            "&&" | "||" => {
                let lhs = self.value(a)?;
                let rhs = self.value(b)?;
                let bool_ty = self.bool();
                let constant = |value: bool| t::Expr {
                    node: t::NodeId(n.index()),
                    ty: bool_ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Lit(t::Lit::Bool(value)),
                };
                let block = |e: t::Expr| t::Block {
                    node: e.node,
                    ty: e.ty,
                    stmts: Vec::new(),
                    tail: Some(Box::new(e)),
                };
                let (then, els) = if op == "&&" {
                    (block(rhs), constant(false))
                } else {
                    (block(constant(true)), rhs)
                };
                Ok(t::ExprKind::If {
                    cond: Box::new(lhs),
                    then,
                    els: Some(Box::new(els)),
                    name: None,
                })
            }
            _ => self.comparison(n, n, op, Operand::Node(a), Operand::Node(b)),
        }
    }

    /// The operands of a chain of `&&`, `||` or `==>` at `n`, read without
    /// regard to associativity, when one of them is named
    /// (`logic.facts.flow.named`); a parenthesized operand is a chain of
    /// its own.
    fn named_chain(&self, n: Node<'a>, op: &str) -> Option<Vec<Node<'a>>> {
        if !matches!(op, "&&" | "||" | "==>") {
            return None;
        }
        fn walk<'a>(this: &Emit<'a>, n: Node<'a>, op: &str, into: &mut Vec<Node<'a>>) {
            for c in n.children().filter(|c| !c.is_token()) {
                if c.kind() == K::BinExpr && this.operator_token(c) == Some(op) {
                    walk(this, c, op, into);
                } else {
                    into.push(c);
                }
            }
        }
        let mut operands = Vec::new();
        walk(self, n, op, &mut operands);
        operands
            .iter()
            .any(|o| o.kind() == K::NamedCond)
            .then_some(operands)
    }

    /// A run-time chain of `&&` or `||` that names an operand, right-nested:
    /// `(h: a) && b` is `if h: a { b } else { false }`, `(h: a) || b` is
    /// `if h: a { true } else { b }`, `h` proving `!a` there
    /// (`logic.facts.flow.named`).
    fn runtime_named_chain(
        &mut self,
        n: Node<'a>,
        op: &str,
        operands: &[Node<'a>],
    ) -> R<t::ExprKind> {
        let node = t::NodeId(n.index());
        let bool_ty = self.bool();
        let mut firsts = Vec::with_capacity(operands.len());
        let (last, before) = operands.split_last().expect("a chain has operands");
        for &o in before {
            let (inner, h) = match o.kind() {
                K::NamedCond => (
                    o.children().find(|c| !c.is_token()).unwrap_or(o),
                    o.child(K::Ident),
                ),
                _ => (o, None),
            };
            let cond = self.value(inner)?;
            let name = match h {
                Some(h) => {
                    let prop = self.condition_prop(&cond)?;
                    Some(self.proof_local(h, prop))
                }
                None => None,
            };
            firsts.push((cond, name));
        }
        let constant = |value: bool| t::Expr {
            node,
            ty: bool_ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Lit(t::Lit::Bool(value)),
        };
        let block = |e: t::Expr| t::Block {
            node: e.node,
            ty: e.ty,
            stmts: Vec::new(),
            tail: Some(Box::new(e)),
        };
        let mut acc = self.value(*last)?;
        while let Some((cond, name)) = firsts.pop() {
            let (then, els) = if op == "&&" {
                (block(acc), constant(false))
            } else {
                (block(constant(true)), acc)
            };
            let kind = t::ExprKind::If {
                cond: Box::new(cond),
                then,
                els: Some(Box::new(els)),
                name,
            };
            if firsts.is_empty() {
                return Ok(kind);
            }
            acc = t::Expr {
                node,
                ty: bool_ty,
                role: t::Role::Runtime,
                kind,
            };
        }
        unsupported(n, "a chain with one operand")
    }

    /// A comparison, alone or as a link of a chain keyed by `key`: a call
    /// of the operand type's `eq` where checking found one, else the
    /// primitive operator.
    fn comparison(
        &mut self,
        at: Node<'a>,
        key: Node<'a>,
        op: &str,
        a: Operand<'a>,
        b: Operand<'a>,
    ) -> R<t::ExprKind> {
        if self.body.calls.contains_key(&key.index()) {
            // a comparison of a type with its own `eq`, `lt`, `le`, `gt`
            // or `ge` (`ops.trait.compare`)
            let (sig, callee) = self.callee(key)?;
            let modes = Self::modes(sig);
            if modes.len() != 2 {
                return unsupported(at, format!("`{op}` through a member with other arguments"));
            }
            let args = vec![self.operand(a, modes[0])?, self.operand(b, modes[1])?];
            let call = t::ExprKind::Call {
                callee,
                args,
                needs: Vec::new(),
            };
            return match (op, sig.name.as_str()) {
                ("==", "eq")
                | ("!=", "ne")
                | ("<", "lt")
                | ("<=", "le")
                | (">", "gt")
                | (">=", "ge") => Ok(call),
                ("!=", "eq") => {
                    let bool_ty = self.bool();
                    let eq = self.node_expr(at, bool_ty, call);
                    Ok(t::ExprKind::Prim {
                        op: t::PrimOp::Not,
                        args: vec![eq],
                        proof: None,
                    })
                }
                _ => unsupported(at, format!("`{op}` through the member `{}`", sig.name)),
            };
        }
        let lhs_ty = match a {
            Operand::Node(a) => match self.body.exprs.get(&a.index()) {
                Some(&ty) => ty,
                None => return unsupported(a, "an operand this stage did not type"),
            },
            Operand::Temp { ty, .. } => ty,
        };
        let lhs = self.operand(a, Mode::Val)?;
        let rhs = self.operand(b, Mode::Val)?;
        self.operator_call(at, op, lhs, rhs, lhs_ty)
    }

    /// An operand passed in mode `m`, as [`Self::argument`] passes one.
    fn operand(&mut self, o: Operand<'a>, m: Mode) -> R<t::Expr> {
        let Operand::Temp {
            local,
            ty,
            ty_id,
            at,
        } = o
        else {
            let Operand::Node(n) = o else { unreachable!() };
            return self.argument(n, m);
        };
        let place = self.node_expr(at, ty_id, t::ExprKind::Local(local));
        let kind = match m {
            Mode::Val => t::ExprKind::Use {
                mode: if self.is_copy(ty) {
                    t::UseMode::Copy
                } else {
                    t::UseMode::Move
                },
                place: Box::new(place),
            },
            m => t::ExprKind::Borrow {
                mode: mode(m),
                place: Box::new(place),
            },
        };
        Ok(self.node_expr(at, ty_id, kind))
    }

    /// Whether evaluating an operand twice is evaluating it once: a
    /// literal, or a place reached by fields and built-in indexing with
    /// such operands.
    fn pure(&self, n: Node<'_>) -> bool {
        fn inner(n: Node<'_>) -> Vec<Node<'_>> {
            n.children().filter(|c| !c.is_token()).collect()
        }
        match n.kind() {
            K::Lit => true,
            K::PathExpr => matches!(self.def_of_path(n), Some(Def::Local(_))),
            K::ParenExpr | K::FieldExpr => inner(n).first().is_some_and(|b| self.pure(*b)),
            K::IndexExpr => {
                let parts = inner(n);
                !self.body.calls.contains_key(&n.index())
                    && parts.len() == 2
                    && parts[1].kind() != K::RangeExpr
                    && parts.iter().all(|p| self.pure(*p))
            }
            _ => false,
        }
    }

    /// A comparison chain (`ops.compare.chain.eval`), written out: each
    /// link is the comparison it is alone, joined as `&&` joins them, and
    /// each operand is evaluated at most once and in order. An operand
    /// that a later link reads again, and that evaluating twice would not
    /// leave the same, is first bound to a local, which is dropped where
    /// the chain ends.
    fn chain(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (operands, links) = crate::check::chain::parts(n, self.text);
        if operands.len() != links.len() + 1 || links.is_empty() {
            return unsupported(n, "a chain with a missing operand");
        }
        let keys: Vec<Node<'a>> = links
            .iter()
            .map(|l| {
                n.children()
                    .find(|c| c.index() == l.key)
                    .expect("a link's key is a token of its chain")
            })
            .collect();
        let ops: Vec<String> = links.into_iter().map(|l| l.op).collect();
        let mut stmts = Vec::new();
        let first = if !self.pure(operands[0]) && !self.pure(operands[1]) {
            self.bind_operand(operands[0], &mut stmts)?
        } else {
            Operand::Node(operands[0])
        };
        let e = self.links(n, &operands, &keys, &ops, 0, first, stmts)?;
        Ok(e.kind)
    }

    /// The links from `i` on, with operand `i` evaluated as `lhs`, after
    /// the statements `stmts`.
    #[allow(clippy::too_many_arguments)]
    fn links(
        &mut self,
        n: Node<'a>,
        operands: &[Node<'a>],
        keys: &[Node<'a>],
        ops: &[String],
        i: usize,
        lhs: Operand<'a>,
        mut stmts: Vec<t::Stmt>,
    ) -> R<t::Expr> {
        let bool_ty = self.bool();
        let last = i + 1 == ops.len();
        let rhs = if last || self.pure(operands[i + 1]) {
            Operand::Node(operands[i + 1])
        } else {
            self.bind_operand(operands[i + 1], &mut stmts)?
        };
        let link = self.comparison(n, keys[i], &ops[i], lhs, rhs)?;
        let mut e = self.node_expr(n, bool_ty, link);
        if !last {
            let rest = self.links(n, operands, keys, ops, i + 1, rhs, Vec::new())?;
            let block = |e: t::Expr| t::Block {
                node: e.node,
                ty: e.ty,
                stmts: Vec::new(),
                tail: Some(Box::new(e)),
            };
            let no = self.node_expr(n, bool_ty, t::ExprKind::Lit(t::Lit::Bool(false)));
            e = self.node_expr(
                n,
                bool_ty,
                t::ExprKind::If {
                    cond: Box::new(e),
                    then: block(rest),
                    els: Some(Box::new(no)),
                    name: None,
                },
            );
        }
        if stmts.is_empty() {
            return Ok(e);
        }
        Ok(self.node_expr(
            n,
            bool_ty,
            t::ExprKind::Block(t::Block {
                node: t::NodeId(n.index()),
                ty: bool_ty,
                stmts,
                tail: Some(Box::new(e)),
            }),
        ))
    }

    /// Binds an operand's value to a new local, read in place of it.
    fn bind_operand(&mut self, o: Node<'a>, stmts: &mut Vec<t::Stmt>) -> R<Operand<'a>> {
        let Some(&ty) = self.body.exprs.get(&o.index()) else {
            return unsupported(o, "an operand this stage did not type");
        };
        if self.place_expr(o) && !self.is_copy(ty) {
            // a place is borrowed by its links, never moved out
            return unsupported(
                o,
                "a chain operand that is a place reached through a call or an index computed in place",
            );
        }
        let ty_id = self.ty(o, ty)?;
        let init = self.value(o)?;
        let local = t::LocalId(self.locals.len() as u32);
        self.locals.push(t::LocalDecl {
            name: "$chain".to_string(),
            ty: ty_id,
            mutable: false,
            node: t::NodeId(o.index()),
        });
        stmts.push(t::Stmt::Let {
            name: None,
            pat: t::Pat {
                node: t::NodeId(o.index()),
                ty: ty_id,
                kind: t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                },
            },
            init: Some(init),
            els: None,
        });
        Ok(Operand::Temp {
            local,
            ty,
            ty_id,
            at: o,
        })
    }

    fn prefix(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let op = self.operator_token(n).unwrap_or("");
        let operand = n.children().find(|c| !c.is_token()).unwrap();
        let ty = match self.body.exprs.get(&operand.index()) {
            Some(&ty) => ty,
            None => return unsupported(operand, "an operand this stage did not type"),
        };
        let op = match op {
            "-" => t::PrimOp::Neg,
            "!" => t::PrimOp::Not,
            _ => return unsupported(n, format!("the prefix `{op}`")),
        };
        if !matches!(
            self.view.kind(ty),
            Kind::Int(_) | Kind::Bool | Kind::Float(_)
        ) {
            return unsupported(n, "an operator on a type that is not primitive");
        }
        let value = self.value(operand)?;
        Ok(t::ExprKind::Prim {
            op,
            args: vec![value],
            proof: None,
        })
    }

    fn assign(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut sides = n.children().filter(|c| !c.is_token());
        let (Some(place), Some(value)) = (sides.next(), sides.next()) else {
            return unsupported(n, "an assignment with a missing side");
        };
        if !self.place_expr(place) {
            return unsupported(
                place,
                "an assignment to something that is not a local or field",
            );
        }
        let op = self.operator_token(n).unwrap_or("=");
        let target = self.expr(place)?;
        let value = match compound_operator(op) {
            None => self.value(value)?,
            Some(binary) => {
                let place_ty = match self.body.exprs.get(&place.index()) {
                    Some(&ty) => ty,
                    None => return unsupported(place, "a place this stage did not type"),
                };
                let current = self.value(place)?;
                let rhs = self.value(value)?;
                let ty = current.ty;
                let kind = self.operator_call(n, binary, current, rhs, place_ty)?;
                self.node_expr(n, ty, kind)
            }
        };
        Ok(t::ExprKind::Assign {
            place: Box::new(target),
            value: Box::new(value),
        })
    }

    fn call(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        // `Any<..>(e)`: a trait value built (`gen.any.construct`)
        if let Ok(i) = self
            .body
            .constructions
            .binary_search_by_key(&n.index(), |c| c.node)
        {
            let c = &self.body.constructions[i];
            let witnesses = self.ty_list(n, &c.witnesses)?;
            let [value] = n
                .child(K::Args)
                .map(|l| l.children().filter(|c| !c.is_token()).collect::<Vec<_>>())
                .unwrap_or_default()[..]
            else {
                return unsupported(n, "a trait value built from other than one value");
            };
            return Ok(t::ExprKind::AnyMk {
                witnesses,
                value: Box::new(self.value(value)?),
            });
        }
        if let Some(f) = n.children().find(|c| !c.is_token())
            && f.kind() == K::PathExpr
            && let Some(Def::Item(id)) = self.variant_def(f)
            && let Some(adt) = self.sigs.adts.get(&id).filter(|a| a.tuple)
        {
            // `Name(e, ..)`: a struct literal by position
            let written: Vec<Node<'a>> = match n.child(K::Args) {
                Some(list) => list.children().filter(|c| !c.is_token()).collect(),
                None => Vec::new(),
            };
            if written.len() != adt.fields.len() {
                return unsupported(n, "a struct with a different number of fields");
            }
            let fields = written
                .into_iter()
                .enumerate()
                .map(|(i, a)| Ok((i.to_string(), self.value(a)?)))
                .collect::<R<Vec<_>>>()?;
            return Ok(t::ExprKind::Struct { fields, base: None });
        }
        if let Some(f) = n.children().find(|c| !c.is_token())
            && f.kind() == K::PathExpr
            && let Some(Def::Variant(id, v)) = self.variant_def(f)
        {
            let variant = &self.sigs.adts[&id].variants[v as usize];
            let written: Vec<Node<'a>> = match n.child(K::Args) {
                Some(list) => list.children().filter(|c| !c.is_token()).collect(),
                None => Vec::new(),
            };
            if written.len() != variant.payload.len() {
                return unsupported(n, "a variant with a different number of values");
            }
            let fields = written
                .into_iter()
                .map(|a| self.value(a))
                .collect::<R<Vec<_>>>()?;
            return Ok(t::ExprKind::Variant {
                variant: variant.name.clone(),
                fields,
            });
        }
        // through a function pointer (`fn.pointer.call`)
        if let Some(f) = n.children().find(|c| !c.is_token())
            && let Some(&ty) = self.body.exprs.get(&f.index())
            && let Kind::FnPtr(params, _, ext) = self.view.kind(ty)
        {
            if ext {
                return unsupported(n, "a call through an `extern fn` pointer");
            }
            let modes: Vec<Mode> = self
                .view
                .list(params)
                .iter()
                .map(|&p| match self.view.kind(p) {
                    Kind::Lent(_, true) => Mode::Mut,
                    Kind::Lent(_, false) => Mode::Shr,
                    _ => Mode::Val,
                })
                .collect();
            let written: Vec<Node<'a>> = match n.child(K::Args) {
                Some(list) => list.children().filter(|c| !c.is_token()).collect(),
                None => Vec::new(),
            };
            if written.len() != modes.len() {
                return unsupported(n, "a call with a different number of arguments");
            }
            let args = written
                .into_iter()
                .zip(modes)
                .map(|(a, m)| self.argument(a, m))
                .collect::<R<Vec<_>>>()?;
            return Ok(t::ExprKind::CallPtr {
                f: Box::new(self.value(f)?),
                args,
            });
        }
        let (sig, callee) = self.callee(n)?;
        let args_node = n.child(K::Args).ok_or_else(|| Unsupported {
            node: n.index(),
            what: "a call with no arguments list".into(),
        })?;
        let written: Vec<Node<'a>> = args_node.children().filter(|c| !c.is_token()).collect();
        let modes = Self::modes(sig);
        if written.len() != modes.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        let args = written
            .into_iter()
            .zip(modes)
            .map(|(a, m)| self.argument(a, m))
            .collect::<R<Vec<_>>>()?;
        let needs = self.call_needs(n, sig, &callee.types)?;
        let (callee, args) = self.with_type_values(n, sig, callee, args)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// `recv.m(args)`: a call with the receiver first, borrowed or read as
    /// the method's `self` asks.
    /// `v[a..b]` on a built-in array or slice: the range place
    /// (`elab.element`). A range with `..=` is not written out yet.
    fn index_range(&mut self, n: Node<'a>, base: Node<'a>, range: Node<'a>) -> R<t::ExprKind> {
        let base_ty = self.body.exprs.get(&base.index()).copied();
        if !base_ty.is_some_and(|t| matches!(self.view.kind(t), Kind::Array(..) | Kind::Slice(_))) {
            return unsupported(n, "a range of a value that is not an array or slice");
        }
        if !self.place_expr(base) {
            return unsupported(n, "a range of a value that is not a place");
        }
        let (start, end) = range_ends(range)?;
        Ok(t::ExprKind::IndexRange {
            base: Box::new(self.expr(base)?),
            start: start.map(|e| self.value(e).map(Box::new)).transpose()?,
            end: end.map(|e| self.value(e).map(Box::new)).transpose()?,
        })
    }

    /// `v.len()` on a built-in array, slice or `str`, which the type
    /// checker types with no call: its receiver, if `n` is one.
    pub(super) fn builtin_len(&self, n: Node<'a>) -> Option<Node<'a>> {
        if n.kind() != K::MethodCall || self.body.calls.contains_key(&n.index()) {
            return None;
        }
        let recv = n.children().find(|c| is_expr(c.kind()))?;
        let name = n
            .children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| c.kind() == K::Ident)?;
        let no_args = n
            .child(K::Args)
            .is_none_or(|a| a.children().all(|c| c.is_token()));
        let ty = self.body.exprs.get(&recv.index()).copied()?;
        (name.text(self.text) == "len"
            && no_args
            && matches!(
                self.view.kind(ty),
                Kind::Array(..) | Kind::Slice(_) | Kind::Str
            ))
        .then_some(recv)
    }

    fn method_call(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        if let Some(recv) = self.builtin_len(n) {
            if !self.place_expr(recv) {
                return unsupported(n, "the length of a value that is not a place");
            }
            return Ok(t::ExprKind::Len {
                base: Box::new(self.expr(recv)?),
            });
        }
        let recv = n
            .children()
            .find(|c| is_expr(c.kind()))
            .ok_or_else(|| Unsupported {
                node: n.index(),
                what: "a method call with no receiver".into(),
            })?;
        let (sig, callee) = self.callee(n)?;
        let Some((recv_mode, _)) = sig.receiver else {
            return unsupported(n, "a method call of a function with no `self`");
        };
        let mut args = vec![self.argument(recv, recv_mode)?];
        let written: Vec<Node<'a>> = match n.child(K::Args) {
            Some(list) => list.children().filter(|c| !c.is_token()).collect(),
            None => Vec::new(),
        };
        if written.len() != sig.params.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        for (a, p) in written.into_iter().zip(&sig.params) {
            args.push(self.argument(a, p.mode)?);
        }
        let needs = self.call_needs(n, sig, &callee.types)?;
        let (callee, args) = self.with_type_values(n, sig, callee, args)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// `match`: the arms first, so that the scrutinee is read by a move
    /// only when an arm binds a part that is not `Copy` by value;
    /// otherwise a place is matched where it is.
    /// `matches!(e, p if g)` (`logic.matches`, `ops.matches`): in logic the
    /// scrutinee is read as its model; at run time a place is matched
    /// where it is.
    pub(crate) fn matches_form(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(e), Some(p)) = (parts.next(), parts.next()) else {
            return unsupported(n, "a `matches!` with no pattern");
        };
        if !is_pattern(p.kind()) {
            return unsupported(n, "a `matches!` with no pattern");
        }
        let scrutinee = if self.logic {
            self.term(e)?
        } else {
            self.scrutinee(e, false)?
        };
        let pat = self.pattern(p)?;
        let guard = match parts.next() {
            Some(g) if self.logic => Some(Box::new(self.term(g)?)),
            Some(g) => Some(Box::new(self.value(g)?)),
            None => None,
        };
        Ok(t::ExprKind::Matches {
            scrutinee: Box::new(scrutinee),
            pat,
            guard,
        })
    }

    fn match_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let scrut = n
            .children()
            .find(|c| is_expr(c.kind()) || c.kind() == K::RefExpr)
            .ok_or_else(|| Unsupported {
                node: n.index(),
                what: "a `match` with nothing to match".into(),
            })?;
        // a named arm's proposition reads the scrutinee, a place, where it is
        let named = n
            .children()
            .any(|c| c.kind() == K::MatchArm && c.child(K::Ident).is_some());
        let scrut_model = if named {
            let place = match scrut.kind() {
                K::RefExpr => scrut.children().find(|c| !c.is_token()).unwrap_or(scrut),
                _ => scrut,
            };
            let place = self.expr(place)?;
            Some(self.place_model(place)?)
        } else {
            None
        };
        let outer = std::mem::replace(&mut self.moves, false);
        let mut arms = Vec::new();
        for arm in n.children().filter(|c| c.kind() == K::MatchArm) {
            let p = arm
                .children()
                .find(|c| is_pattern(c.kind()))
                .ok_or_else(|| Unsupported {
                    node: arm.index(),
                    what: "an arm with no pattern".into(),
                })?;
            let pat = self.pattern(p)?;
            let mut es = arm.children().filter(|c| is_expr(c.kind()));
            let guard = if arm.child(K::If).is_some() {
                match es.next() {
                    Some(g) => Some(self.value(g)?),
                    None => return unsupported(arm, "a guard with no condition"),
                }
            } else {
                None
            };
            // `h: p if g =>`: `h` proves the arm's proposition
            // (`ops.match.named`)
            let name = match (arm.child(K::Ident), &scrut_model) {
                (Some(h), Some(s)) => {
                    let prop =
                        self.arm_prop(t::NodeId(arm.index()), s.clone(), &pat, guard.as_ref())?;
                    let id = t::TermId(self.terms.len() as u32);
                    self.terms.push(prop);
                    let ty = self.intern(t::Ty::Proof(id));
                    Some(self.declare(h, h.text(self.text), ty, false))
                }
                _ => None,
            };
            let body = es.next().ok_or_else(|| Unsupported {
                node: arm.index(),
                what: "an arm with no body".into(),
            })?;
            let body = self.value(body)?;
            arms.push(t::Arm {
                pat,
                guard,
                body,
                name,
            });
        }
        let moves = std::mem::replace(&mut self.moves, outer);
        let scrutinee = self.scrutinee(scrut, moves)?;
        Ok(t::ExprKind::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    /// What a `match` or a `let` link takes apart: `&e` and `&mut e` as the
    /// place `e`, a place where it is unless a pattern `moves` a part out,
    /// else the value.
    fn scrutinee(&mut self, scrut: Node<'a>, moves: bool) -> R<t::Expr> {
        if scrut.kind() == K::RefExpr {
            let inner = scrut
                .children()
                .find(|c| !c.is_token())
                .ok_or_else(|| Unsupported {
                    node: scrut.index(),
                    what: "a borrow of nothing".into(),
                })?;
            if !self.place_expr(inner) {
                return unsupported(scrut, "a borrow of a value that is not a place");
            }
            self.expr(inner)
        } else if self.place_expr(scrut) && !moves {
            self.expr(scrut)
        } else {
            self.value(scrut)
        }
    }

    /// The links of an `if` or `while` condition joined by `&&`, when one
    /// is `let p = e` (`ops.match.if-let`); `None` for a plain condition.
    fn condition_links(&mut self, cond: Node<'a>) -> R<Option<Vec<t::Link>>> {
        let mut parts = Vec::new();
        let mut work = vec![cond];
        while let Some(n) = work.pop() {
            // a bracketed `&&` is one Boolean link
            if n.kind() == K::BinExpr && self.operator_token(n) == Some("&&") {
                let sides: Vec<Node<'a>> = n.children().filter(|c| is_expr(c.kind())).collect();
                work.extend(sides.into_iter().rev());
            } else {
                parts.push(n);
            }
        }
        if !parts.iter().any(|p| p.kind() == K::LetExpr) {
            return Ok(None);
        }
        let mut links = Vec::with_capacity(parts.len());
        for part in parts {
            if part.kind() == K::NamedCond
                && let Some(h) = part.child(K::Ident)
                && let Some(inner) = part.children().find(|c| !c.is_token())
            {
                let test = self.value(inner)?;
                let prop = self.condition_prop(&test)?;
                let local = self.proof_local(h, prop);
                links.push(t::Link::Named { local, test });
                continue;
            }
            if part.kind() != K::LetExpr {
                links.push(t::Link::Test(self.value(part)?));
                continue;
            }
            let (Some(p), Some(value)) = (
                part.children().find(|c| is_pattern(c.kind())),
                part.children()
                    .skip_while(|c| c.kind() != K::Eq)
                    .find(|c| is_expr(c.kind())),
            ) else {
                return unsupported(part, "a `let` link with no pattern or value");
            };
            let outer = std::mem::replace(&mut self.moves, false);
            let pat = self.pattern(p)?;
            let moves = std::mem::replace(&mut self.moves, outer);
            let value = self.scrutinee(value, moves)?;
            links.push(t::Link::Let { pat, value });
        }
        Ok(Some(links))
    }

    fn struct_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut fields = Vec::new();
        for init in n.children().filter(|c| c.kind() == K::FieldInit) {
            let name = init.child(K::Ident).ok_or_else(|| Unsupported {
                node: init.index(),
                what: "a field with no name".into(),
            })?;
            let value = match init.children().filter(|c| !c.is_token()).last() {
                Some(v) => self.value(v)?,
                None => {
                    // `P { x }` reads the local `x`
                    let Some(Def::Local(l)) = self.def_at(name) else {
                        return unsupported(init, "a field written by its name alone");
                    };
                    let (Some(&id), Some(local)) = (
                        self.local_index.get(&l.decl),
                        self.body.locals.get(&l.decl).copied(),
                    ) else {
                        return unsupported(init, "a name bound outside this function");
                    };
                    let ty = self.ty(init, local.ty)?;
                    let place = self.node_expr(name, ty, t::ExprKind::Local(id));
                    let mode = if self.is_copy(local.ty) {
                        t::UseMode::Copy
                    } else {
                        t::UseMode::Move
                    };
                    self.node_expr(
                        name,
                        ty,
                        t::ExprKind::Use {
                            mode,
                            place: Box::new(place),
                        },
                    )
                }
            };
            fields.push((name.text(self.text).to_string(), value));
        }
        if n.children().any(|c| c.kind() == K::DotDot) {
            return unsupported(n, "a struct literal with `..`");
        }
        Ok(t::ExprKind::Struct { fields, base: None })
    }
}

/// The written ends of a range `a..b`, `..b`, `a..` or `..`; `..=` is
/// not written out yet.
fn range_ends<'a>(range: Node<'a>) -> R<(Option<Node<'a>>, Option<Node<'a>>)> {
    if range.child(K::DotDotEq).is_some() {
        return unsupported(range, "a range with `..=` as an index");
    }
    let Some(dots) = range.child(K::DotDot) else {
        return unsupported(range, "a range with no `..`");
    };
    let mut start = None;
    let mut end = None;
    for part in range.children().filter(|c| is_expr(c.kind())) {
        if part.span().start < dots.span().start {
            start = Some(part);
        } else {
            end = Some(part);
        }
    }
    Ok((start, end))
}

fn is_expr(k: K) -> bool {
    matches!(
        k,
        K::Lit
            | K::PathExpr
            | K::ParenExpr
            | K::NamedCond
            | K::TupleExpr
            | K::ArrayExpr
            | K::RepeatExpr
            | K::Block
            | K::IfExpr
            | K::WhileExpr
            | K::LoopExpr
            | K::BreakExpr
            | K::ContinueExpr
            | K::ReturnExpr
            | K::AssignExpr
            | K::BinExpr
            | K::PrefixExpr
            | K::CallExpr
            | K::StructExpr
            | K::CastExpr
            | K::FieldExpr
            | K::MatchExpr
            | K::MethodCall
            | K::IndexExpr
            | K::LetExpr
            | K::WithPerms
            | K::ByExpr
            | K::BangExpr
            | K::TemplateExpr
            | K::Splice
    )
}

fn is_pattern(k: K) -> bool {
    matches!(
        k,
        K::WildPat
            | K::IdentPat
            | K::LitPat
            | K::RefPat
            | K::TuplePat
            | K::PathPat
            | K::TupleStructPat
            | K::StructPat
            | K::RestPat
            | K::WitnessPat
            | K::BindPat
            | K::OrPat
            | K::RangePat
            | K::SlicePat
            | K::ParenPat
    )
}

/// The typed tree of a struct or enum declaration.
///
/// `fields` is what checking found in the logical code of a struct's field
/// types, if it has any.
/// The typed tree of a declared proposition with no ways to prove it,
/// `prop Dead(k: Lifetime);` (`logic.prop.decl`): its parameters, each at
/// its type.
pub fn emit_prop(resolved: &Resolved, sigs: &Sigs, item: ItemId) -> R<t::TypedDecl> {
    let it = resolved.world.item(item);
    let decl = resolved.world.file(it.file).parsed.tree.node(it.node);
    let (Some(names), Some(tys)) = (crate::items::prop_parameters(decl), sigs.props.get(&item))
    else {
        return unsupported(decl, "a proposition with type parameters");
    };
    // `prop P(..) { Name(..) => { .. } }`: a proposition with its ways to
    // prove it
    if decl.children().any(|c| c.kind() == K::LBrace) {
        return unsupported(decl, "a proposition with its ways to prove it");
    }
    let empty = Body::default();
    let mut e = Emit::new(resolved, sigs, &empty, &[], it.file);
    let path = e.path(item_path(resolved, item));
    let mut params = Vec::new();
    for (&(name, _), &ty) in names.iter().zip(tys) {
        params.push(t::LogicalParam {
            name: e.text[name.span().start as usize..name.span().end as usize].to_string(),
            ty: e.ty(name, ty)?,
            default: None,
            // a proposition is not represented: its parameters only type
            // its arguments
            opaque: false,
        });
    }
    Ok(e.finish(path, it.file, it.node, t::DeclKind::Prop { params }))
}

pub fn emit_adt(
    resolved: &Resolved,
    sigs: &Sigs,
    fields: Option<&Body>,
    item: ItemId,
) -> R<t::TypedDecl> {
    let adt = &sigs.adts[&item];
    let world = &resolved.world;
    let it = world.item(item);
    let file = world.file(it.file);
    let decl = file.parsed.tree.node(it.node);
    let empty = Body::default();
    let mut e = Emit::new(
        resolved,
        sigs,
        fields.unwrap_or(&empty),
        &adt.generics,
        adt.file,
    );
    let path = e.path(item_path(resolved, item));
    // its opaque indices (`types.logical.opaque`): locals first, which the
    // field types may name
    let indices = e.opaque_indices(decl, &adt.generics)?;
    // each parameter with the bounds whose receiver it is (`Asset<C:
    // Charter>`); a bound on another type has no place in a type's tree
    let (type_params, wheres) = e.type_params(decl, &adt.generics, &adt.bounds, false)?;
    if !wheres.is_empty() {
        return unsupported(decl, "a type whose `where` bounds are on other types");
    }
    let kind = match adt.kind {
        crate::items::AdtKind::Struct => {
            // a field's type may name the fields: each is a local, in order
            let named = crate::check::named_fields(decl);
            let dependent = fields.is_some();
            if dependent {
                if named.len() != adt.fields.len() {
                    return unsupported(decl, "a tuple struct with logical code in its fields");
                }
                for ((name, _), f) in named.iter().zip(&adt.fields) {
                    let ty = if f.proof {
                        e.intern(t::Ty::Prop)
                    } else {
                        e.ty(decl, f.ty)?
                    };
                    // a proof field's local is never read; its type is
                    // given below
                    e.declare(*name, &f.name, ty, false);
                }
            }
            let mut out = Vec::new();
            for (i, f) in adt.fields.iter().enumerate() {
                let written = named.get(i).map(|&(_, ty)| ty);
                let value = match e.view.kind(f.ty) {
                    Kind::Adt(id, _) => sigs.adts.get(&id).is_some_and(|a| a.logical),
                    k => k.logical(),
                };
                if f.logical && !f.proof && !value {
                    let at = written.unwrap_or(decl);
                    return unsupported(at, "a permission field");
                }
                let ty = match written {
                    Some(w) if dependent => e.written_ty(w, f.ty)?,
                    _ if f.proof => return unsupported(decl, "a proof field of a tuple struct"),
                    _ => e.ty(decl, f.ty)?,
                };
                out.push(t::FieldDecl {
                    name: f.name.clone(),
                    ty,
                    public: matches!(f.vis, proverb_resolve::Vis::Public),
                });
            }
            if dependent {
                for (i, f) in adt.fields.iter().enumerate() {
                    if f.proof {
                        e.locals[indices.len() + i].ty = out[i].ty;
                    }
                }
            }
            let fields = out;
            let locals = std::mem::take(&mut e.locals);
            t::DeclKind::Struct(t::StructDecl {
                type_params,
                indices,
                fields,
                tuple: adt.tuple,
                locals,
                logical: adt.logical,
                copy: adt.copy,
                linear: adt.not_discard,
                drops: implements_drop(sigs, adt.item),
                drop: drop_method(sigs, adt.item).map(|id| e.path(fn_path(resolved, sigs, id))),
            })
        }
        crate::items::AdtKind::Enum => {
            let mut variants = Vec::new();
            for v in &adt.variants {
                let mut fields = Vec::new();
                for (i, ty) in v.payload.iter().enumerate() {
                    fields.push(t::FieldDecl {
                        name: i.to_string(),
                        ty: e.ty(decl, *ty)?,
                        public: true,
                    });
                }
                variants.push((v.name.clone(), fields));
            }
            t::DeclKind::Enum(t::EnumDecl {
                type_params,
                variants,
                logical: adt.logical,
                copy: adt.copy,
                linear: adt.not_discard,
                drops: implements_drop(sigs, adt.item),
                drop: drop_method(sigs, adt.item).map(|id| e.path(fn_path(resolved, sigs, id))),
            })
        }
        crate::items::AdtKind::Union => return unsupported(decl, "a union"),
    };
    Ok(e.finish(path, adt.file, it.node, kind))
}

/// Whether a declaration implements `Drop`.
/// The `drop` method of a type's `Drop` implementation.
fn drop_method(sigs: &Sigs, item: ItemId) -> Option<FnId> {
    sigs.impls_of
        .get(&item)
        .into_iter()
        .flatten()
        .map(|i| &sigs.impls[i.0 as usize])
        .filter(|imp| matches!(&imp.interface, Some((_, n)) if n == "Drop"))
        .flat_map(|imp| imp.methods.iter().copied())
        .find(|id| sigs.fns[id.0 as usize].name == "drop")
}

fn implements_drop(sigs: &Sigs, item: ItemId) -> bool {
    sigs.impls_of
        .get(&item)
        .into_iter()
        .flatten()
        .any(|i| matches!(&sigs.impls[i.0 as usize].interface, Some((_, n)) if n == "Drop"))
}

/// The typed trees of every declaration of the packages that are not the
/// standard library: structs and enums, then traits, by item; then `impl`
/// blocks, then functions, in the order of the signatures. Each is a tree
/// or why there is none.
pub fn emit_all(resolved: &Resolved, checked: &crate::Checked) -> Vec<(u32, R<t::TypedDecl>)> {
    emit_where(
        resolved,
        checked,
        |file| !resolved.world.beside_std(file),
        Some(&mut no_run),
    )
    .into_iter()
    .map(|(file, _, tree)| (file, tree))
    .collect()
}

/// [`emit_all`] before any use of a macro is placed, each declaration with
/// its name as [`emit_std_named`] gives it: what [`place_macros`] takes.
pub fn emit_unplaced(
    resolved: &Resolved,
    checked: &crate::Checked,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    emit_where(
        resolved,
        checked,
        |file| !resolved.world.beside_std(file),
        None,
    )
}

/// The typed trees of the standard library's declarations, in the order
/// of [`emit_all`]. The standard library is checked once, as a package of
/// its own, and joined with each program after.
pub fn emit_std(resolved: &Resolved, checked: &crate::Checked) -> Vec<(u32, R<t::TypedDecl>)> {
    emit_std_named(resolved, checked)
        .into_iter()
        .map(|(file, _, tree)| (file, tree))
        .collect()
}

/// [`emit_std`], with each declaration's name, which a declaration that
/// has no tree also has: its kind (`type`, `trait`, `impl` or `fn`) and
/// its canonical path. The kind tells an inherent `impl` from its type,
/// which share a path.
pub fn emit_std_named(
    resolved: &Resolved,
    checked: &crate::Checked,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    emit_where(
        resolved,
        checked,
        |file| resolved.world.beside_std(file),
        Some(&mut no_run),
    )
}

fn emit_where(
    resolved: &Resolved,
    checked: &crate::Checked,
    wanted: impl Fn(FileId) -> bool,
    place: Option<t::place::Run<'_>>,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    let world = &resolved.world;
    let sigs = &checked.sigs;
    let mut out = Vec::new();
    let mut adts: Vec<ItemId> = sigs.adts.keys().copied().collect();
    adts.sort_by_key(|id| id.0);
    for id in adts {
        let item = world.item(id);
        if wanted(item.file) {
            out.push((
                item.file.0,
                format!("type {}", item_path(resolved, id)),
                emit_adt(resolved, sigs, checked.structs.get(&id), id),
            ));
        }
    }
    let mut traits: Vec<ItemId> = sigs.traits.keys().copied().collect();
    traits.sort_by_key(|id| id.0);
    for id in traits {
        let item = world.item(id);
        if wanted(item.file) {
            out.push((
                item.file.0,
                format!("trait {}", item_path(resolved, id)),
                emit_trait(resolved, sigs, id),
            ));
        }
    }
    for (i, imp) in sigs.impls.iter().enumerate() {
        if wanted(imp.file) {
            let id = crate::items::ImplId(i as u32);
            out.push((
                imp.file.0,
                format!("impl {}", impl_path(resolved, sigs, id)),
                emit_impl(resolved, sigs, &checked.associated[i], id),
            ));
        }
    }
    let mut props: Vec<ItemId> = (0..world.items.len() as u32)
        .map(ItemId)
        .filter(|&id| world.item(id).kind == ItemKind::Prop && wanted(world.item(id).file))
        .collect();
    props.sort_by_key(|id| id.0);
    for id in props {
        out.push((
            world.item(id).file.0,
            format!("prop {}", item_path(resolved, id)),
            emit_prop(resolved, sigs, id),
        ));
    }
    let empty = Body::default();
    for (i, f) in sigs.fns.iter().enumerate() {
        // a macro is no declaration of the program: its template is placed
        // at each use, below
        // nor is a function that builds code: it runs while the program
        // is compiled, as the code of the macros that call it
        if !wanted(f.file) || f.is_macro || f.compile_time {
            continue;
        }
        let id = FnId(i as u32);
        // `..` as a body is a body to come (std only): the declaration
        // stands without one, as a primitive
        let has_body = world
            .file(f.file)
            .parsed
            .tree
            .node(f.node)
            .child(K::Block)
            .is_some_and(|b| !crate::check::elided(b));
        let checked_body = checked
            .bodies
            .get(i)
            .and_then(|b| b.as_ref())
            .or_else(|| checked.logical.get(i).and_then(|b| b.as_ref()));
        let tree = match checked_body {
            _ if f.generated.is_some() => emit_generated(resolved, checked, id),
            Some(body) => emit_fn(resolved, sigs, body, id),
            None if !has_body => emit_fn(resolved, sigs, &empty, id),
            None => Err(Unsupported {
                node: f.node,
                what: "a function whose body was not checked".into(),
            }),
        };
        out.push((
            f.file.0,
            format!("fn {}", fn_path(resolved, sigs, id)),
            tree,
        ));
    }
    if let Some(run) = place {
        place_macros(&macros(resolved, checked), &mut out, run);
    }
    out
}

/// What placement reads, for the comparison with its reference: the typed
/// trees of the program's declarations as type checking leaves them, each
/// use of a macro still a call, and each macro by its path.
#[allow(clippy::type_complexity)]
pub fn emit_before_placing(
    resolved: &Resolved,
    checked: &crate::Checked,
) -> (Vec<(u32, R<t::TypedDecl>)>, Macros) {
    let trees = emit_where(
        resolved,
        checked,
        |file| !resolved.world.beside_std(file),
        None,
    )
    .into_iter()
    .map(|(file, _, tree)| (file, tree))
    .collect();
    (trees, macros(resolved, checked))
}

/// The macros of every package, by path, each as typed trees or why it
/// has none.
pub type Macros = std::collections::BTreeMap<String, R<t::Macro>>;

/// The first part of a node that is not a token: the code of a template,
/// of a splice or of a statement.
fn first_code<'a>(n: Node<'a>) -> Option<Node<'a>> {
    n.children().find(|c| !c.is_token())
}

/// Whether a compile-time function is the compiler's to supply when macro
/// code runs (`ConstArray::len`): one written `{ .. }` in `std`
/// (`macro.value.array`).
pub(crate) fn supplied(resolved: &Resolved, f: &FnSig) -> bool {
    f.compile_time
        && resolved.world.in_std(resolved.world.file(f.file).module)
        && resolved
            .world
            .file(f.file)
            .parsed
            .tree
            .node(f.node)
            .child(K::Block)
            .is_some_and(crate::check::elided)
}

/// The templates in `n`, in the order written; one inside a splice of
/// another follows it.
pub(crate) fn templates_in<'a>(n: Node<'a>, out: &mut Vec<Node<'a>>) {
    for c in n.children().filter(|c| !c.is_token()) {
        if c.kind() == K::TemplateExpr {
            out.push(c);
        }
        templates_in(c, out);
    }
}

/// Whether a template's type is one of declarations (`macro.template`):
/// `Items`, `Impl<S>`, `Struct<S>` or `Fields`.
fn declares(resolved: &Resolved, sigs: &Sigs, body: &Body, template: Node<'_>) -> bool {
    let Some(&ty) = body.exprs.get(&template.index()) else {
        return false;
    };
    let view = crate::ty::View {
        global: &sigs.interner,
        local: &body.local,
    };
    let Kind::Adt(id, _) = view.kind(ty) else {
        return false;
    };
    [
        "macros.items",
        "macros.impl",
        "macros.struct",
        "macros.fields",
    ]
    .iter()
    .any(|n| resolved.world.lang_item(n) == Some(id))
}

/// The first filler in a template, outside the templates in it.
fn first_fill(n: Node<'_>) -> Option<Node<'_>> {
    n.children().filter(|c| !c.is_token()).find_map(|c| {
        if c.kind() == K::Fill {
            Some(c)
        } else if c.kind() == K::TemplateExpr {
            None
        } else {
            first_fill(c)
        }
    })
}

/// The splices of the template `n` itself, in the order written: not
/// those of a template inside one of them.
fn direct_splices<'a>(n: Node<'a>) -> Vec<Node<'a>> {
    fn walk<'a>(n: Node<'a>, out: &mut Vec<Node<'a>>) {
        for c in n.children().filter(|c| !c.is_token()) {
            if c.kind() == K::Splice {
                out.push(c);
            } else {
                walk(c, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(n, &mut out);
    out
}

/// The splices and fillers of a piece of template code that are its own:
/// not those in the body of one of its fillers, nor in a template inside
/// one of its splices.
pub(crate) fn own_parts<'a>(code: Node<'a>) -> (Vec<Node<'a>>, Vec<Node<'a>>) {
    fn walk<'a>(n: Node<'a>, splices: &mut Vec<Node<'a>>, fills: &mut Vec<Node<'a>>) {
        for c in n.children().filter(|c| !c.is_token()) {
            match c.kind() {
                K::Splice => splices.push(c),
                K::Fill => fills.push(c),
                _ => walk(c, splices, fills),
            }
        }
    }
    let (mut splices, mut fills) = (Vec::new(), Vec::new());
    match code.kind() {
        K::Splice => splices.push(code),
        K::Fill => fills.push(code),
        _ => walk(code, &mut splices, &mut fills),
    }
    (splices, fills)
}

/// The bodies of a filler, in the order written: the body of `$for`, the
/// branches of `$if` (an `else $if` is one), the arms' bodies of `$match`.
fn fill_bodies<'a>(n: Node<'a>) -> Vec<Node<'a>> {
    let parts: Vec<Node<'a>> = n.children().filter(|c| !c.is_token()).collect();
    match n.children().nth(1).map(|w| w.kind()) {
        Some(K::For) => parts
            .into_iter()
            .rfind(|c| c.kind() == K::Block)
            .into_iter()
            .collect(),
        Some(K::If) => parts.into_iter().skip(1).collect(),
        _ => n
            .children()
            .filter(|c| c.kind() == K::MatchArm)
            .filter_map(|arm| {
                arm.children()
                    .filter(|c| !c.is_token() && !is_pattern(c.kind()))
                    .last()
            })
            .collect(),
    }
}

/// Each filler of the template at `path` whose code is `code`, in the
/// order numbered: its node, its part in the code it is in, and each of
/// its bodies with its path.
type Fills<'a> = Vec<(Node<'a>, u32, Vec<(Node<'a>, String)>)>;

fn fills_of<'a>(path: &str, code: Node<'a>) -> Fills<'a> {
    fn visit<'a>(path: &str, code: Node<'a>, out: &mut Fills<'a>) {
        let (splices, fills) = own_parts(code);
        for (i, fill) in fills.into_iter().enumerate() {
            let j = out.len();
            let bodies: Vec<(Node<'a>, String)> = fill_bodies(fill)
                .into_iter()
                .enumerate()
                .map(|(b, body)| (body, t::Macro::body_path(path, j, b)))
                .collect();
            out.push((fill, (splices.len() + i) as u32, bodies.clone()));
            // a body that is a filler (`else $if`) has it as its own part
            for (body, _) in bodies {
                visit(path, body, out);
            }
        }
    }
    let mut out = Vec::new();
    visit(path, code, &mut out);
    out
}

/// The typed trees of one macro (`macro.fn`): each template as code, and
/// either what the macro yields, when no code need run to know it, or its
/// own code to run.
pub fn emit_macro(resolved: &Resolved, sigs: &Sigs, body: &Body, id: FnId) -> R<t::Macro> {
    let f = &sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    let path = fn_path(resolved, sigs, id);
    let Some(block) = decl.child(K::Block) else {
        return unsupported(decl, "a macro with no body");
    };
    if f.generics.iter().any(|g| g.kind != GenericKind::Type) {
        return unsupported(decl, "a macro with a parameter that is not a type");
    }
    let mut nodes = Vec::new();
    templates_in(block, &mut nodes);
    let mut templates = Vec::new();
    let mut fills = Vec::new();
    let mut bodies = Vec::new();
    for (k, template) in nodes.iter().enumerate() {
        let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
        e.equalities = &f.equalities;
        let template_path = t::Macro::template_path(&path, k);
        let own = e.path(template_path.clone());
        let (type_params, wheres) = e.type_params(decl, &f.generics, &f.bounds, true)?;
        // A template of declarations: what it declares is entered for each
        // use and typed from this body there (`macro.fn.tier`); for the
        // macro's code it is a template with no body, as any is.
        if declares(resolved, sigs, body, *template) {
            if first_fill(*template).is_some() {
                return unsupported(*template, "a template of declarations with fillers");
            }
            let ret = e.expr_ty(*template)?;
            fills.push(0);
            let kind = t::FnDecl {
                type_params,
                wheres,
                generic: Vec::new(),
                params: Vec::new(),
                needs: Vec::new(),
                ret,
                ret_mode: t::Mode::Val,
                result: None,
                result_parts: Vec::new(),
                gives: Vec::new(),
                decreases: None,
                attrs: t::FnAttrs::default(),
                unwritten: Vec::new(),
                locals: Vec::new(),
                body: None,
            };
            templates.push(e.finish(own, f.file, template.index(), t::DeclKind::Fn(kind)));
            continue;
        }
        let Some(code) = first_code(*template) else {
            return unsupported(*template, "an empty template");
        };
        let fillers = fills_of(&template_path, code);
        // each splice, the template's own and its fillers' bodies', is a
        // parameter of the code it is in
        let mut holes = HashMap::new();
        let params = e.holes(code, &mut holes)?;
        for (_, _, fill_bodies) in &fillers {
            for (b, body_path) in fill_bodies {
                let params = e.holes(*b, &mut holes)?;
                bodies.push(t::BodyParts {
                    path: body_path.clone(),
                    template: k as u32,
                    params,
                    fills: own_parts(*b).1.len() as u32,
                });
            }
        }
        fills.push(own_parts(code).1.len() as u32);
        e.form = Form::Template {
            holes,
            fills: fillers
                .iter()
                .map(|(n, part, bs)| {
                    (
                        n.index(),
                        (*part, bs.iter().map(|(_, p)| p.clone()).collect()),
                    )
                })
                .collect(),
        };
        let code = e.value(code)?;
        let ret = code.ty;
        let kind = t::FnDecl {
            type_params,
            wheres,
            generic: Vec::new(),
            params,
            needs: Vec::new(),
            ret,
            ret_mode: t::Mode::Val,
            result: None,
            result_parts: Vec::new(),
            gives: Vec::new(),
            decreases: None,
            attrs: t::FnAttrs::default(),
            unwritten: body
                .unwritten
                .iter()
                .filter_map(|n| e.local_index.get(n).copied())
                .collect(),
            locals: std::mem::take(&mut e.locals),
            body: Some(t::Block {
                node: t::NodeId(template.index()),
                ty: ret,
                stmts: Vec::new(),
                tail: Some(Box::new(code)),
            }),
        };
        templates.push(e.finish(own, f.file, template.index(), t::DeclKind::Fn(kind)));
    }
    // the body is one template, each splice of which names a parameter:
    // what the macro yields is known here
    let stmts: Vec<Node<'_>> = block.children().filter(|c| !c.is_token()).collect();
    let fixed = match (stmts.as_slice(), nodes.as_slice()) {
        ([only], [template])
            if f.is_macro
                && only.kind() == K::ExprStmt
                && first_code(*only).is_some_and(|c| c.index() == template.index())
                && fills.iter().all(|n| *n == 0) =>
        {
            let uses = &resolved.files[f.file.0 as usize].uses;
            direct_splices(*template)
                .into_iter()
                .map(|splice| {
                    let code = first_code(splice).filter(|c| c.kind() == K::PathExpr)?;
                    let segments: Vec<Node<'_>> =
                        code.children().filter(|c| c.kind() == K::PathSeg).collect();
                    let [segment] = segments.as_slice() else {
                        return None;
                    };
                    let token = segment.children().find(|c| c.kind() == K::Ident)?;
                    let at = uses.binary_search_by_key(&token.index(), |u| u.at).ok()?;
                    let Def::Local(local) = uses[at].def else {
                        return None;
                    };
                    let i = f.params.iter().position(|p| p.decl == local.decl)?;
                    Some(t::Made::Argument(i as u32))
                })
                .collect::<Option<Vec<_>>>()
                .map(|parts| t::Made::Template {
                    template: t::Macro::template_path(&path, 0),
                    types: Vec::new(),
                    parts,
                })
        }
        _ => None,
    };
    let expr = resolved.world.lang_item("macros.expr");
    let code = match &f.written {
        Some((params, _)) => params
            .iter()
            .map(
                |ty| matches!(sigs.interner.global_kind(*ty), Kind::Adt(id, _) if Some(id) == expr),
            )
            .collect(),
        None => vec![true; f.params.len()],
    };
    // the macro's own code: where this stage cannot lower it, its
    // templates are still placed as a run recorded elsewhere yields them,
    // and a use that must run it says why it cannot
    let lowered = || -> R<(Vec<t::TypedDecl>, Vec<t::TypedDecl>)> {
        let mut run = Vec::new();
        let mut shapes = Vec::new();

        let fillers: Vec<(usize, Fills<'_>)> = nodes
            .iter()
            .enumerate()
            .filter_map(|(k, n)| {
                first_code(*n).map(|code| (k, fills_of(&t::Macro::template_path(&path, k), code)))
            })
            .collect();
        let form = || Form::Run {
            path: path.clone(),
            templates: nodes.iter().map(|n| n.index()).collect(),
            bodies: fillers
                .iter()
                .flat_map(|(_, fs)| fs.iter().flat_map(|(_, _, bs)| bs.iter()))
                .map(|(b, p)| (b.index(), p.clone()))
                .collect(),
        };
        let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
        e.form = form();
        let own = e.path(path.clone());
        let kind = e.fn_decl(decl, f)?;
        let named = std::mem::take(&mut e.shapes);
        run.push(e.finish(own, f.file, f.node, t::DeclKind::Fn(kind)));
        // each type the code names for a function that builds code: as
        // placement reads it, written with the type parameters, and in the
        // code, a function with no body given the values that stand for them
        for (k, ty) in named.into_iter().enumerate() {
            let shape = t::Macro::shape_path(&path, k);
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            let own = e.path(shape.clone());
            let (type_params, _) = e.type_params(decl, &f.generics, &f.bounds, true)?;
            let ret = e.ty(decl, ty)?;
            let mut kind = made_fn(Vec::new(), ret, Vec::new());
            kind.type_params = type_params;
            shapes.push(e.finish(own, f.file, f.node, t::DeclKind::Fn(kind)));
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            e.form = form();
            let own = e.path(shape);
            let params = e.type_value_params(decl, f)?;
            let ret = e.type_value_ty(decl)?;
            let kind = made_fn(params, ret, std::mem::take(&mut e.locals));
            run.push(e.finish(own, f.file, f.node, t::DeclKind::Fn(kind)));
        }
        // the function each template is in that code: it has no body, and
        // what runs the code makes its result
        for (k, template) in nodes.iter().enumerate() {
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            e.form = form();
            let own = e.path(t::Macro::template_path(&path, k));
            if first_code(*template).is_none() {
                return unsupported(*template, "an empty template");
            }
            // the values that stand for the type parameters, then the parts
            let mut params = e.type_value_params(decl, f)?;
            params.extend(e.made_params(*template)?);
            let ret = e.expr_ty(*template)?;
            let kind = made_fn(params, ret, std::mem::take(&mut e.locals));
            run.push(e.finish(own, f.file, template.index(), t::DeclKind::Fn(kind)));
        }
        // the function each `require` call is in that code: it has no
        // body, and what runs the code gives back the field it is given
        for (j, &(call, _, _)) in body.requires.iter().enumerate() {
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            e.form = form();
            let own = e.path(t::Macro::require_path(&path, j));
            let call = e.node(call);
            let Some(receiver) = call.children().find(|c| is_expr(c.kind())) else {
                return unsupported(call, "a `require` with no field");
            };
            let ty = e.expr_ty(receiver)?;
            let local = e.declare(receiver, "field", ty, false);
            let params = vec![t::Param {
                local,
                mode: t::Mode::Val,
                ty,
            }];
            let ret = e.expr_ty(call)?;
            let kind = made_fn(params, ret, std::mem::take(&mut e.locals));
            run.push(e.finish(own, f.file, call.index(), t::DeclKind::Fn(kind)));
        }
        // the function each filler body is, and the one that places
        // nothing: none has a body, and what runs the code makes their
        // results
        for (_, fs) in &fillers {
            for (_, _, bs) in fs {
                for (b, body_path) in bs {
                    let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
                    e.form = form();
                    let own = e.path(body_path.clone());
                    let params = e.made_params(*b)?;
                    let inner = e.expr_ty(*b)?;
                    let ret = e.code_ty(*b, inner)?;
                    let locals = std::mem::take(&mut e.locals);
                    let kind = t::DeclKind::Fn(made_fn(params, ret, locals));
                    run.push(e.finish(own, f.file, b.index(), kind));
                }
            }
        }
        if fillers.iter().any(|(_, fs)| !fs.is_empty()) {
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            e.form = form();
            let own = e.path(t::Macro::nothing_path(&path));
            let unit = e.intern(t::Ty::Tuple(Vec::new()));
            let ret = e.code_ty(decl, unit)?;
            let kind = t::DeclKind::Fn(made_fn(Vec::new(), ret, Vec::new()));
            run.push(e.finish(own, f.file, f.node, kind));
            // what a `$for` placed so far, followed by one more body
            let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
            e.form = form();
            let own = e.path(t::Macro::seq_path(&path));
            let unit = e.intern(t::Ty::Tuple(Vec::new()));
            let ret = e.code_ty(decl, unit)?;
            let node = t::NodeId(f.node);
            let locals: Vec<t::LocalDecl> = ["placed", "more"]
                .iter()
                .map(|name| t::LocalDecl {
                    name: name.to_string(),
                    ty: ret,
                    mutable: false,
                    node,
                })
                .collect();
            let params = (0..2)
                .map(|i| t::Param {
                    local: t::LocalId(i),
                    mode: t::Mode::Val,
                    ty: ret,
                })
                .collect();
            let kind = t::DeclKind::Fn(made_fn(params, ret, locals));
            run.push(e.finish(own, f.file, f.node, kind));
        }
        Ok((run, shapes))
    };
    let (run, shapes, unrunnable) = if fixed.is_some() {
        (Vec::new(), Vec::new(), None)
    } else {
        match lowered() {
            Ok((run, shapes)) => (run, shapes, None),
            Err(why) => (Vec::new(), Vec::new(), Some(why.what)),
        }
    };
    Ok(t::Macro {
        path,
        templates,
        fills,
        bodies,
        code,
        fixed,
        run,
        unrunnable,
        helper: !f.is_macro,
        shapes,
        type_params: f
            .generics
            .iter()
            .filter(|g| g.kind == GenericKind::Type)
            .count() as u32,
        supplied: None,
    })
}

/// A function with no body that stands, in a macro's code, for code it
/// makes.
fn made_fn(params: Vec<t::Param>, ret: t::TyId, locals: Vec<t::LocalDecl>) -> t::FnDecl {
    t::FnDecl {
        type_params: Vec::new(),
        wheres: Vec::new(),
        generic: Vec::new(),
        params,
        needs: Vec::new(),
        ret,
        ret_mode: t::Mode::Val,
        result: None,
        result_parts: Vec::new(),
        gives: Vec::new(),
        decreases: None,
        attrs: t::FnAttrs::default(),
        unwritten: Vec::new(),
        locals,
        body: None,
    }
}

/// Each macro of every package, by its path.
pub fn macros(resolved: &Resolved, checked: &crate::Checked) -> Macros {
    let sigs = &checked.sigs;
    let mut macros = Macros::new();
    for (i, f) in sigs
        .fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.is_macro || f.compile_time)
    {
        let id = FnId(i as u32);
        // a compile-time function written `{ .. }` in `std` is the
        // compiler's to supply when macro code runs (`ConstArray::len`):
        // a function with no body, at its own types, which the code calls
        // as any other
        if supplied(resolved, f) {
            let path = fn_path(resolved, sigs, id);
            // the run knows it by its path: the declaration binds no
            // language item, the macro records which it is
            let mut lang = None;
            let decl = emit_fn(resolved, sigs, &Body::default(), id).map(|mut d| {
                if let t::DeclKind::Fn(f) = &mut d.kind {
                    lang = f.attrs.lang.take();
                }
                d
            });
            let decl = decl.map(|d| t::Macro {
                path: path.clone(),
                templates: Vec::new(),
                fills: Vec::new(),
                bodies: Vec::new(),
                code: Vec::new(),
                fixed: None,
                run: vec![d],
                unrunnable: None,
                helper: true,
                shapes: Vec::new(),
                type_params: 0,
                supplied: lang,
            });
            macros.insert(path, decl);
            continue;
        }
        let tree = checked.bodies.get(i).and_then(|b| b.as_ref()).map_or_else(
            || unsupported_at(f.node, "a macro whose body was not checked"),
            |body| emit_macro(resolved, sigs, body, id),
        );
        macros.insert(fn_path(resolved, sigs, id), tree);
    }
    macros
}

/// What a build without an evaluator says of a macro that has code to run.
pub fn no_run(m: &t::Macro, _: &[t::Lit]) -> Result<t::Made, String> {
    Err(format!(
        "a use of `{}`, a macro that runs code of its own, where nothing can run it",
        m.path
    ))
}

/// Put the code each macro yields in place of its uses
/// (`macro.use.expansion`). The macros are those of every package: a
/// macro is used wherever it is visible. `run` runs the code of a macro
/// that has some. Gives each use not placed, by its file: every use whose
/// macro's code gave nothing, and the first each declaration refuses.
pub fn place_macros(
    macros: &Macros,
    out: &mut [(u32, String, R<t::TypedDecl>)],
    run: t::place::Run<'_>,
) -> Vec<(u32, Unsupported)> {
    let mut failed = Vec::new();
    if macros.is_empty() {
        return failed;
    }
    let find = |path: &str| macros.get(path).and_then(|t| t.as_ref().ok());
    for (_, _, tree) in out.iter_mut() {
        let Ok(decl) = tree else { continue };
        if let Some(why) = decl.paths.iter().find_map(|p| match macros.get(p) {
            Some(Err(why)) => Some(why),
            _ => None,
        }) {
            *tree = Err(Unsupported {
                node: decl.node.0,
                what: format!("a use of a macro that has {}", why.what),
            });
            continue;
        }
        if let Err(nots) = t::place::place_macros(decl, &find, &mut *run) {
            let file = decl.file;
            for not in &nots {
                failed.push((
                    file,
                    Unsupported {
                        node: not.node.0,
                        what: not.what.clone(),
                    },
                ));
            }
            *tree = Err(Unsupported {
                node: nots[0].node.0,
                what: nots[0].what.clone(),
            });
        }
    }
    failed
}

/// Whether every part of `p` is named or a literal, so that it reads as a
/// term (`ops.match.named`).
fn fully_named(p: &t::Pat) -> bool {
    match &p.kind {
        t::PatKind::Bind {
            mode: t::BindMode::ByValue,
            sub: None,
            ..
        }
        | t::PatKind::Lit(_) => true,
        t::PatKind::Bind { sub: Some(sub), .. } => fully_named(sub),
        t::PatKind::Variant { fields, .. } => fields.iter().all(fully_named),
        t::PatKind::Struct {
            fields,
            rest: false,
        } => fields.iter().all(|(_, q)| fully_named(q)),
        _ => false,
    }
}

/// The expressions whose value is the value of `n`: through blocks'
/// tails, parentheses and the branches of `if` and `match`.
fn yielded<'a>(n: Node<'a>, out: &mut HashSet<u32>) {
    fn inner<'a>(n: Node<'a>) -> Option<Node<'a>> {
        n.children().find(|c| !c.is_token())
    }
    match n.kind() {
        K::Block => {
            let Some(last) = n.children().filter(|c| !c.is_token()).last() else {
                return;
            };
            match last.kind() {
                K::ExprStmt if last.child(K::Semi).is_none() => {
                    if let Some(e) = inner(last) {
                        yielded(e, out);
                    }
                }
                k if is_expr(k) => yielded(last, out),
                _ => {}
            }
        }
        K::ParenExpr => {
            if let Some(e) = inner(n) {
                yielded(e, out);
            }
        }
        K::IfExpr => {
            for c in n.children() {
                if matches!(c.kind(), K::Block | K::IfExpr) {
                    yielded(c, out);
                }
            }
        }
        K::MatchExpr => {
            for arm in n.children().filter(|c| c.kind() == K::MatchArm) {
                if let Some(body) = arm.children().filter(|c| is_expr(c.kind())).last() {
                    yielded(body, out);
                }
            }
        }
        _ => {
            out.insert(n.index());
        }
    }
}

/// The value of each `return` in `n`, outside closures: what it yields.
fn returned(n: Node<'_>, out: &mut HashSet<u32>) {
    for c in n.children() {
        match c.kind() {
            K::ClosureExpr => {}
            K::ReturnExpr => {
                if let Some(v) = c.children().find(|c| !c.is_token()) {
                    yielded(v, out);
                }
            }
            _ => returned(c, out),
        }
    }
}

/// The body of a `for` loop: as written, with its `else` block, or one the
/// caller built (`for_loop`).
pub(crate) enum ForBody<'a> {
    Written {
        body: Node<'a>,
        els: Option<Node<'a>>,
    },
    /// built by a template's `$for`, in a macro's own code
    Built(t::Block),
}
