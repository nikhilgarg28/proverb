//! The values of constants and of the initial values of statics
//! (`const.expr`).
//!
//! A value is read from the initializer's syntax, which is checked against
//! its type where it is declared. The value holds no types: the stage that
//! places it reads each part's type from the type it is used at.
//!
//! An operator needs the integer type it works in. That is the type an
//! operand has, or else the one expected of the expression. Types are read
//! from the declarations' syntax too, so that an array's length can be
//! worked out before the declarations are.

mod layout;

use std::collections::HashMap;
use std::rc::Rc;

use proverb_resolve::names::BUILTIN;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};
use proverb_target::Target;

use crate::arithmetic::{self, Stop};
use crate::associated::{Constant, HeadIndex, Root, implemented, qualifier};
use crate::items::{
    ImplSig, Reader, Sigs, generic_default, last_args, last_segment, logical_type_node,
};
use crate::ty::{IntTy, Interner, Kind, Std, Ty, View};
pub(crate) use layout::{Query, measured, query, size_call};
use proverb_target::layout::Layout;

/// The value of a constant expression.
#[derive(Clone, Debug)]
pub(crate) enum ConstValue {
    Int(i128),
    Char(char),
    Bool(bool),
    Tuple(Vec<ConstValue>),
    /// each written field, by name; a tuple struct's by position
    Struct(Vec<(String, ConstValue)>),
    /// a variant of an enum or union, by position
    Variant(u32, Vec<ConstValue>),
    Array(Vec<ConstValue>),
    /// `[v; n]`, with `n` where it is known here
    Repeat(Box<ConstValue>, Option<u64>),
    /// a text, the value that a `Static<str>` leads to
    Text(String),
    /// A handle to a value placed in the compiled program
    /// (`types.static.form`), with the length of the array that a handle to
    /// a slice leads to.
    Placed(Box<ConstValue>, Option<u64>),
    /// a handle to a static, with the length of the array likewise
    Static(ItemId, Option<u64>),
}

impl ConstValue {
    /// The statics that the value leads to directly.
    pub(crate) fn statics(&self, into: &mut Vec<ItemId>) {
        match self {
            Self::Int(_) | Self::Char(_) | Self::Bool(_) | Self::Text(_) => {}
            Self::Tuple(parts) | Self::Variant(_, parts) | Self::Array(parts) => {
                parts.iter().for_each(|v| v.statics(into));
            }
            Self::Struct(fields) => fields.iter().for_each(|(_, v)| v.statics(into)),
            Self::Repeat(v, _) | Self::Placed(v, _) => v.statics(into),
            Self::Static(id, _) => into.push(*id),
        }
    }
}

/// Why an initializer has no value here.
#[derive(Clone, Debug)]
pub(crate) enum NoValue {
    /// It is no constant expression (`const.expr`): the error to report.
    NotConstant(FileId, Box<Diagnostic>),
    /// An operation in it has no result, as one past the range of its type
    /// (`const.eval`): the error to report.
    Stops(FileId, Box<Diagnostic>),
    /// These constants need each other in a circle, each the next one and
    /// the last the first (`const.eval.order`).
    Circle(Vec<Spot>),
    /// It names a `static mut` where a handle is expected
    /// (`types.static.form`).
    NoHandle(FileId, Span),
    /// It is one that this compiler does not evaluate yet.
    Unsupported,
}

/// What needs a value, by where it is declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Spot {
    Item(ItemId),
    /// a constant of an implementation, by the nodes of both
    Associated {
        file: FileId,
        owner: u32,
        decl: u32,
    },
    /// the size of a declared type
    Size(ItemId),
}

impl Spot {
    /// The constant of `imp` at the position `k`.
    pub(crate) fn associated(imp: &ImplSig, k: usize) -> Self {
        Self::Associated {
            file: imp.file,
            owner: imp.node,
            decl: imp.consts[k].node,
        }
    }

    /// Where it is declared.
    fn declaration<'r>(self, reader: &Reader<'r>) -> (FileId, Node<'r>) {
        let (file, node) = match self {
            Self::Item(id) | Self::Size(id) => {
                let item = reader.item(id);
                (item.file, item.node)
            }
            Self::Associated { file, decl, .. } => (file, decl),
        };
        (file, reader.node(file, node))
    }

    /// The implementation that it is declared in, also in a function of it.
    fn owner(self, reader: &Reader<'_>) -> Option<Owner> {
        match self {
            Self::Associated { file, owner, .. } => Some((file, owner)),
            Self::Item(id) => {
                let item = reader.item(id);
                let declared = item.local.then(|| reader.node(item.file, item.node))?;
                Some((item.file, crate::associated::around(declared)?.index()))
            }
            Self::Size(_) => None,
        }
    }
}

/// An implementation, by where it is declared.
type Owner = (FileId, u32);

/// The declarations that a constant expression is read among.
#[derive(Clone, Copy)]
pub(crate) struct ConstCx<'e, 'r> {
    pub(crate) reader: &'e Reader<'r>,
    pub(crate) target: Target,
    pub(crate) heads: &'e HeadIndex,
    /// whether a signature needs the value
    pub(crate) signature: bool,
}

impl<'e, 'r> ConstCx<'e, 'r> {
    /// For an expression of a body, or for one that no signature needs.
    pub(crate) fn of_body(reader: &'e Reader<'r>, sigs: &'e Sigs) -> Self {
        Self {
            reader,
            target: sigs.target,
            heads: &sigs.short_heads,
            signature: false,
        }
    }

    /// The constant that the path `Type::NAME` of `file` names.
    pub(crate) fn member(self, file: FileId, path: Node<'_>) -> Option<Constant<'r>> {
        let of = qualifier(self.reader, file, path)?;
        (self.heads).constant(self.reader, of, (file, path), self.signature)
    }

    /// Check the name of an implementation's constant, `Type::NAME`, in an
    /// expression that no body checks.
    pub(crate) fn names_member(self, file: FileId, path: Node<'_>) -> R<()> {
        let stops = |d| Err(NoValue::Stops(file, Box::new(d)));
        let Some(constant) = self.member(file, path) else {
            return match qualifier(self.reader, file, path) {
                Some(of) => stops(no_constant(self.reader, of, file, path)),
                None => Err(NoValue::Unsupported),
            };
        };
        if !constant.of_plain_type(file, path) {
            return Err(NoValue::Unsupported);
        }
        let world = &self.reader.unrecorded().world;
        let vis = world.visibility_of(constant.file, constant.decl);
        if self.reader.visibility_permits(vis, constant.file, file) {
            return Ok(());
        }
        let last = last_segment(path).unwrap_or(path);
        let name = last.text(self.reader.text(file));
        stops(Diagnostic::new(
            crate::codes::MEMBER_NOT_VISIBLE,
            format!("the constant `{name}` is not visible here"),
            last.span(),
            "used outside its visibility",
        ))
    }
}

/// The error where the path `Type::NAME` of `file` names no constant of the
/// type `of`.
pub(crate) fn no_constant(
    reader: &Reader<'_>,
    of: Root,
    file: FileId,
    path: Node<'_>,
) -> Diagnostic {
    let of = match of {
        Root::Data(id) => reader.item(id).name.as_str(),
        Root::Primitive(i) => BUILTIN[i as usize].0,
    };
    let last = last_segment(path).unwrap_or(path);
    let name = last.text(reader.text(file));
    Diagnostic::new(
        crate::codes::NO_MEMBER,
        format!("`{of}` has no constant `{name}`"),
        last.span(),
        "not found",
    )
}

type R<T> = Result<T, NoValue>;

/// How many parts a value written out may have, counted at every use of a
/// constant within it.
const PARTS: u32 = 1 << 20;
/// How many bytes an initializer may give (`const.eval`).
const BYTES: u128 = 256 << 20;
/// How many type aliases one type may stand for, one after another.
const ALIASES: u32 = 64;

/// The value of the constant `id`.
pub(crate) fn const_value(reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> R<ConstValue> {
    if reader.item(id).kind != ItemKind::Const {
        return Err(NoValue::Unsupported);
    }
    item_value(reader, sigs, id)
}

/// Constant arguments to a macro use the ordinary constant evaluator.
/// Admission walks both sides of a short circuit, even when one side
/// cannot affect this value. Record reads of named initializers through
/// Reader so that the caller's replay key includes them.
pub(crate) fn macro_scalar_source<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
) -> bool {
    macro_constant_source(reader, sigs, file, arg, false)
}

// Attributes also admit data constructors. Inspect all operands before
// evaluation so an unevaluated branch cannot hide a call or a layout read.
// The evaluator still short-circuits when computing the actual value.
pub(crate) fn macro_constant_source<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
    aggregate: bool,
) -> bool {
    if arg.kind() == K::Lit {
        return true;
    }
    let mut pending = vec![(file, arg, None)];
    let mut seen = std::collections::HashSet::new();
    let eval = Eval::new(ConstCx::of_body(reader, sigs));
    while let Some((file, e, owner)) = pending.pop() {
        match e.kind() {
            K::Lit => continue,
            K::ParenExpr | K::TupleExpr => {}
            K::PrefixExpr if e.child(K::Bang).is_some() || e.child(K::Minus).is_some() => {}
            K::BinExpr
                if matches!(
                    eval.operator(file, e).as_str(),
                    "&&" | "||"
                        | "&"
                        | "|"
                        | "^"
                        | "+"
                        | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "<<"
                        | ">>"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                ) => {}
            K::ArrayExpr | K::RepeatExpr | K::CastExpr | K::ChainExpr if aggregate => {}
            K::StructExpr if aggregate => {
                pending.extend(
                    e.children()
                        .filter(|n| n.kind() == K::FieldInit)
                        .map(|n| (file, n, owner)),
                );
                continue;
            }
            K::FieldInit if aggregate && e.children().any(|n| !n.is_token()) => {}
            K::CallExpr if aggregate => {
                let Some(callee) = e.child(K::PathExpr) else {
                    return false;
                };
                match crate::items::last_segment(callee).and_then(|n| reader.def(file, n.index())) {
                    Some(Def::Variant(..)) => {}
                    Some(Def::Item(id)) if sigs.adts.get(&id).is_some_and(|a| a.tuple) => {}
                    _ => return false,
                }
                let Some(args) = e.child(K::Args) else {
                    return false;
                };
                pending.extend(
                    args.children()
                        .filter(|n| !n.is_token())
                        .map(|n| (file, n, owner)),
                );
                continue;
            }
            K::PathExpr | K::FieldInit => {
                let Some(def) = constant_path(reader, file, e) else {
                    return false;
                };
                if matches!(def, Def::Item(id) | Def::Variant(id, _) if reader.module_output(id)) {
                    return false;
                }
                if aggregate && matches!(def, Def::Variant(..)) {
                    continue;
                }
                let Some((source, node, scope)) =
                    initializer_site(reader, sigs, file, e, owner, def)
                else {
                    return false;
                };
                if !aggregate && scope.is_some() {
                    return false;
                }
                if seen.insert((source, node)) {
                    let Some(init) = initializer(reader.node(source, node)) else {
                        return false;
                    };
                    pending.push((source, init, scope));
                }
                continue;
            }
            _ => return false,
        }
        pending.extend(
            e.children()
                .filter(|n| crate::check::is_expr(n.kind()))
                .map(|n| (file, n, owner)),
        );
    }
    true
}

// Shorthand fields name the constant directly on the identifier.
// Resolve the same dependencies for admission and diagnostic tracing.
fn constant_path(reader: &Reader<'_>, file: FileId, e: Node<'_>) -> Option<Def> {
    let name = match e.kind() {
        K::PathExpr => crate::items::last_segment(e)?,
        K::FieldInit if e.children().all(|n| n.is_token()) => e.child(K::Ident)?,
        _ => return None,
    };
    reader.def(file, name.index())
}

fn initializer_site(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    e: Node<'_>,
    _owner: Option<crate::items::ImplId>,
    def: Def,
) -> Option<(FileId, u32, Option<crate::items::ImplId>)> {
    match def {
        Def::Member => {
            let (imp, k) = crate::items::declared_const(
                sigs,
                &ConstCx::of_body(reader, sigs).member(file, e)?,
            )?;
            let i = &sigs.impls[imp.0 as usize];
            Some((i.file, i.consts[k].node, Some(imp)))
        }
        Def::Item(id) => {
            let item = reader.item(id);
            (item.kind == ItemKind::Const).then_some((item.file, item.node, None))
        }
        _ => None,
    }
}

/// Explain a rejected macro input in terms of the forbidden dependency it
/// depends on. Only follow resolved constant reads and direct calls. This
/// walk never grants permission to run a call in a constant expression.
pub(crate) fn argument_restriction<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
) -> Option<String> {
    let std = reader.std();
    let queries = [
        (std.lang_item("mem.size_of"), "size_of"),
        (std.lang_item("mem.align_of"), "align_of"),
        (std.lang_item("layout.size"), "layout_size"),
        (std.lang_item("layout.align"), "layout_align"),
    ];
    let mut pending = vec![(file, arg, None)];
    let mut seen = std::collections::HashSet::new();
    while let Some((file, node, owner)) = pending.pop() {
        if matches!(node.kind(), K::FnItem | K::MacroItem | K::TemplateExpr) {
            continue;
        }
        pending.extend(
            node.children()
                .filter(|n| !n.is_token())
                .map(|n| (file, n, owner)),
        );
        let Some(def) = constant_path(reader, file, node) else {
            continue;
        };
        if let Def::Item(id) | Def::Variant(id, _) = def
            && reader.module_output(id)
        {
            return Some(format!(
                "cannot name generated declaration `{}`",
                reader.item(id).name
            ));
        }
        if let Some((source, index, scope)) = initializer_site(reader, sigs, file, node, owner, def)
        {
            if seen.insert((source, index))
                && let Some(body) = initializer(reader.node(source, index))
            {
                pending.push((source, body, scope));
            }
            continue;
        }
        let Def::Item(id) = def else { continue };
        if !node.parent().is_some_and(|p| p.kind() == K::CallExpr) {
            continue;
        }
        let item = reader.item(id);
        if item.kind != ItemKind::Fn || !seen.insert((item.file, item.node)) {
            continue;
        }
        if let Some((_, name)) = queries.iter().find(|(q, _)| *q == Some(id)) {
            return Some(format!("does not use {name}"));
        }
        if let Some(body) = reader.node(item.file, item.node).child(K::Block) {
            pending.push((item.file, body, None));
        }
    }
    None
}

/// The inferred type is local to the struct header. Rebuild a closed
/// attribute's type from its resolved declaration so the constant evaluator
/// sees the field types, including Static targets and integer widths.
pub(crate) fn attribute_value<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
    declaration: ItemId,
) -> R<ConstValue> {
    if !macro_constant_source(reader, sigs, file, arg, true) {
        return Err(not_constant(
            file,
            arg,
            "a nonconstant attribute",
            "expected a constant",
        ));
    }
    let mut types = crate::ty::Types::new(&sigs.interner);
    let expected = sigs
        .adts
        .get(&declaration)
        .filter(|a| a.generics.is_empty() && a.indices.is_empty())
        .map(|_| {
            let empty = types.mk_list(&[]);
            Want::Type(types.mk(Kind::Adt(declaration, empty)))
        });
    let mut eval = Eval::new(ConstCx::of_body(reader, sigs));
    eval.types = Some(types.view());
    eval.expr(file, arg, &expected.ok_or(NoValue::Unsupported)?)
}

pub(crate) fn macro_scalar(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'_>,
    ty: Ty,
) -> R<ConstValue> {
    // Option arguments use the declaration's types. The evaluator
    // needs that view to follow array elements and immutable handles.
    let types = crate::ty::Types::new(&sigs.interner);
    let mut eval = Eval::new(ConstCx::of_body(reader, sigs));
    eval.types = Some(types.view());
    eval.expr(file, arg, &Want::Type(ty))
}

/// The value the constant or static `id` is declared with.
pub(crate) fn item_value(reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> R<ConstValue> {
    Eval::new(ConstCx::of_body(reader, sigs)).item(id)
}

/// The value of the constant or static at `spot`, where it is declared: it
/// takes no more than [`BYTES`] (`const.eval`).
pub(crate) fn declared_value(reader: &Reader<'_>, sigs: &Sigs, spot: Spot) -> R<ConstValue> {
    let mut eval = Eval::new(ConstCx::of_body(reader, sigs));
    let value = eval.declared(spot)?;
    let (file, decl) = spot.declaration(reader);
    let ty = eval.declared_ty(file, decl, spot.owner(reader));
    let bytes = eval.bytes(&value, &ty);
    if bytes <= BYTES {
        return Ok(value);
    }
    let at = decl.child(K::Ident).unwrap_or(decl);
    let name = at.text(reader.text(file));
    let d = Diagnostic::new(
        crate::codes::NOT_BUILT,
        format!("the value of `{name}` takes more than 256 MiB"),
        at.span(),
        format!("its initializer gives {bytes} bytes"),
    )
    .help("allocate the memory when the program runs");
    Err(NoValue::Stops(file, Box::new(d)))
}

/// The value of an implementation's associated constant, `usize::MAX`.
pub(crate) fn associated_value(cx: ConstCx<'_, '_>, constant: &Constant<'_>) -> R<ConstValue> {
    Eval::new(cx).associated(constant)
}

/// What a constant expression that stands for a count is.
pub(crate) enum Count {
    Number(u64),
    /// a value of another type than `usize`, as an error says it
    Of(String),
}

/// The count that the constant expression `e` of `file` stands for.
pub(crate) fn count(cx: ConstCx<'_, '_>, (file, e): (FileId, Node<'_>)) -> R<Count> {
    let mut eval = Eval::new(cx);
    let ty = eval.ty(file, e);
    let usize = match eval.shape(&ty) {
        Shape::Int(IntTy::Usize) => Want::Int(IntTy::Usize),
        shape => {
            let found = shape.describe(cx.reader).ok_or(NoValue::Unsupported)?;
            return Ok(Count::Of(found));
        }
    };
    match eval.expr(file, e, &usize)? {
        ConstValue::Int(n) => u64::try_from(n)
            .map(Count::Number)
            .map_err(|_| NoValue::Unsupported),
        _ => Err(NoValue::Unsupported),
    }
}

/// Check the fields, the elements and the length that `e` reads from a
/// constant by its name, for an expression that no body checks: each is one
/// that a value of the type has. Gives the indices, which are counts
/// themselves.
pub(crate) fn reads<'r>(cx: ConstCx<'_, 'r>, (file, e): (FileId, Node<'r>)) -> R<Vec<Node<'r>>> {
    let eval = Eval::new(cx);
    let mut indices = vec![];
    let mut e = unparenthesized(e);
    loop {
        if let K::PathExpr | K::Ident = e.kind() {
            eval.name(file, e)?;
            let named = name_of(e).and_then(|n| cx.reader.def(file, n.index()));
            if let Some(Def::Member) = named {
                cx.names_member(file, e)?;
            }
            return Ok(indices);
        }
        let parts = eval.parts(file, e, &Want::Unknown)?;
        let base = parts.first().ok_or(NoValue::Unsupported)?.0;
        let of = eval.ty(file, base);
        match e.kind() {
            K::FieldExpr => eval.has_field(file, e, &of)?,
            K::IndexExpr => match (eval.shape(&of), parts.as_slice()) {
                (Shape::Array(..), [_, (at, _)]) => indices.push(*at),
                _ => return Err(NoValue::Unsupported),
            },
            // the dot follows one `Static`, and `.*` before it another
            K::MethodCall => {
                let steps = u32::from(e.child(K::DerefExpr).is_some());
                if !(steps..=steps + 1).contains(&eval.handles(&of)) {
                    return Err(NoValue::Unsupported);
                }
            }
            _ => return Err(NoValue::Unsupported),
        }
        e = unparenthesized(base);
    }
}

/// What a constant expression is made of (`const.expr`).
pub(crate) const MADE_OF: &str = "literals, other constants, operators, `if` with `else`, `size_of` and `align_of`, fields, elements and `len()` of constants, and tuples, arrays, structs and enums of them";

/// What the label of an operator or an index says that a type defines.
const DEFINED: &str = "a function of the type defines this";

/// The error where `e` does what no constant can (`const.expr`).
fn not_constant(file: FileId, e: Node<'_>, does: &str, label: &str) -> NoValue {
    let d = Diagnostic::new(
        crate::codes::NOT_CONSTANT,
        format!("a constant cannot {does}"),
        e.span(),
        label,
    )
    .note(format!(
        "its value is worked out when the program is compiled, from {MADE_OF}"
    ));
    NoValue::NotConstant(file, Box::new(d))
}

/// The error for constants and sizes that need each other in a circle, at
/// the constant that is declared first, or else the type.
pub(crate) fn circle(reader: &Reader<'_>, path: &[Spot]) -> Option<(FileId, Diagnostic)> {
    let named = |spot: &Spot| {
        let (file, decl) = spot.declaration(reader);
        let text = reader.text(file);
        let name = decl.child(K::Ident)?.text(text);
        Some(match *spot {
            Spot::Item(_) => format!("`{name}`"),
            Spot::Size(_) => format!("the size of `{name}`"),
            Spot::Associated { owner, .. } => {
                let of = implemented(reader.node(file, owner))?;
                format!("`{}::{name}`", of.text(text))
            }
        })
    };
    let start = (0..path.len()).min_by_key(|&i| {
        let (file, decl) = path[i].declaration(reader);
        (matches!(path[i], Spot::Size(_)), file, decl.index())
    })?;
    let (file, decl) = path[start].declaration(reader);
    let at = decl.child(K::Ident)?;
    let first = named(&path[start])?;
    let (message, whose) = match path[start] {
        Spot::Size(_) => {
            let name = at.text(reader.text(file));
            (
                format!("`{name}` needs its own size"),
                "an array length or alignment",
            )
        }
        _ => (format!("{first} needs its own value"), "its initializer"),
    };
    let error = |label| Diagnostic::new(crate::codes::CONSTANT_CIRCLE, message, at.span(), label);
    let mut rest = path[start + 1..].iter().chain(&path[..start]);
    let d = match rest.next() {
        None => error(format!("{whose} needs it")),
        Some(second) => {
            let second = named(second)?;
            let mut path = format!("{first} needs {second}");
            for next in rest {
                path.push_str(&format!(", which needs {}", named(next)?));
            }
            error(format!("{whose} needs {second}")).note(format!("{path}, which needs {first}"))
        }
    };
    Some((file, d))
}

/// The body that a handle is formed in: its own types, and the
/// implementation it belongs to.
#[derive(Clone, Copy)]
pub(crate) struct Within<'e, 'r> {
    pub(crate) reader: &'e Reader<'r>,
    pub(crate) sigs: &'e Sigs,
    pub(crate) local: &'e Interner,
    pub(crate) owner: Option<Owner>,
}

impl<'e, 'r> Within<'e, 'r> {
    fn eval(self) -> Eval<'e, 'r> {
        Eval {
            types: Some(View {
                global: &self.sigs.interner,
                local: self.local,
            }),
            owner: self.owner,
            ..Eval::new(ConstCx::of_body(self.reader, self.sigs))
        }
    }

    /// Whether `e` forms a handle where a `Static<target>` is expected
    /// (`types.static.form`), by how it is written. `target` names no
    /// parameter.
    pub(crate) fn forms_handle(self, file: FileId, e: Node<'r>, target: Ty) -> R<bool> {
        let eval = self.eval();
        let target = Want::Type(target);
        match eval.forms(file, e, &target)? {
            Formed::Own => Ok(false),
            Formed::Static(_) => Ok(true),
            Formed::Value(e) => eval.is_constant(file, e, &target).map(|()| true),
        }
    }

    /// The handle that `e` forms there. None if `e` is of the type
    /// `Static<target>` itself, or its branches form the handle.
    pub(crate) fn handle(self, file: FileId, e: Node<'r>, target: Ty) -> R<Option<ConstValue>> {
        self.eval().formed(file, e, &Want::Type(target))
    }
}

/// The error where a `static mut` is named and a handle is expected.
pub(crate) fn no_handle(at: Span) -> Diagnostic {
    Diagnostic::new(
        crate::codes::MISMATCH,
        "a `static mut` has no handle",
        at,
        "a `Static` is expected here",
    )
    .note("a `Static` leads to a value that never changes, and a `static mut` is written while the program runs")
}

/// The expression a declaration is initialized with.
pub(crate) fn initializer(decl: Node<'_>) -> Option<Node<'_>> {
    decl.children()
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| !c.is_token())
}

/// The value of a literal's token.
pub(crate) fn scalar(tok: Node<'_>, text: &str, negative: bool) -> Option<ConstValue> {
    let written = tok.text(text);
    match tok.kind() {
        K::Int => {
            let (v, _) = crate::check::int_value(written)?;
            let v = i128::try_from(v).ok()?;
            Some(ConstValue::Int(if negative { -v } else { v }))
        }
        K::Char if !negative => proverb_syntax::lex::char_value(written).map(|c| {
            if written.starts_with('b') {
                ConstValue::Int(c as i128)
            } else {
                ConstValue::Char(c)
            }
        }),
        K::True if !negative => Some(ConstValue::Bool(true)),
        K::False if !negative => Some(ConstValue::Bool(false)),
        _ => None,
    }
}

/// The type that is expected of an expression, or that one has.
#[derive(Clone)]
enum Want<'r> {
    Unknown,
    Int(IntTy),
    /// a type of the body that a handle is formed in
    Type(Ty),
    /// one written in a declaration
    Written(FileId, Node<'r>, Scope<'r>),
    /// a struct, enum or union at these arguments
    Data(ItemId, Rc<[Want<'r>]>),
}

/// What the parameters of a declaration and `Self` stand for in it.
#[derive(Clone, Default)]
struct Scope<'r> {
    params: Option<Node<'r>>,
    args: Rc<[Want<'r>]>,
    this: Option<Rc<Want<'r>>>,
    /// the implementation that it is, if it is one
    owner: Option<Owner>,
}

/// A type by its outermost part, as far as values are read by it.
enum Shape<'r> {
    Int(IntTy),
    Slice(Want<'r>),
    Array(Want<'r>, Length<'r>),
    Tuple(Vec<Want<'r>>),
    Data(ItemId, Rc<[Want<'r>]>),
    Static(Want<'r>),
    Pointer,
    /// a pointer to a function
    Function,
    /// a logical type or a proof, whose values take no bytes
    Empty,
    /// `!`, which has no values
    Never,
    /// another type of the language, by its name
    Named(&'static str),
    Other,
}

impl Shape<'_> {
    /// What a value of the type is, as an error says it.
    fn describe(&self, reader: &Reader<'_>) -> Option<String> {
        Some(match self {
            Shape::Int(i) => format!("`{}`", i.name()),
            Shape::Named(name) => format!("`{name}`"),
            Shape::Data(id, _) => format!("`{}`", reader.item(*id).name),
            Shape::Slice(_) => "a slice".to_string(),
            Shape::Array(..) => "an array".to_string(),
            Shape::Tuple(_) => "a tuple".to_string(),
            Shape::Static(_) => "a `Static`".to_string(),
            Shape::Pointer | Shape::Function | Shape::Empty | Shape::Never | Shape::Other => {
                return None;
            }
        })
    }
}

#[derive(Clone)]
enum Length<'r> {
    Known(u64),
    Written(FileId, Node<'r>, Scope<'r>),
    Open,
}

/// What an expression does where a `Static` is expected
/// (`types.static.form`).
enum Formed<'r> {
    /// It is one itself, or each of its branches forms one.
    Own,
    /// a handle to this static
    Static(ItemId),
    /// a handle to the value of this expression
    Value(Node<'r>),
}

struct Eval<'e, 'r> {
    cx: ConstCx<'e, 'r>,
    reader: &'e Reader<'r>,
    /// the types of the body that a handle is formed in
    types: Option<View<'e>>,
    /// the implementation the constant being read is declared in
    owner: Option<Owner>,
    /// the constants being worked out, each one needed by the one before
    active: Vec<Spot>,
    parts: u32,
    /// The numbers, truth values and characters of the constants read so
    /// far: one that is named twice is not worked out twice.
    known: HashMap<Spot, ConstValue>,
    /// the layouts found so far of declared types without parameters
    layouts: HashMap<ItemId, Layout>,
    /// how deep the type being laid out stands in others
    depth: u32,
    /// Where `active` stood when the last array length was begun: the types
    /// after it are held inline, one by the other.
    inline: usize,
}

/// The parts of an expression, each with the type expected of it.
type Parts<'r> = Vec<(Node<'r>, Want<'r>)>;

impl<'e, 'r> Eval<'e, 'r> {
    fn new(cx: ConstCx<'e, 'r>) -> Self {
        Self {
            cx,
            reader: cx.reader,
            types: None,
            owner: None,
            active: Vec::new(),
            parts: 0,
            known: HashMap::new(),
            layouts: HashMap::new(),
            depth: 0,
            inline: 0,
        }
    }

    fn item(&mut self, id: ItemId) -> R<ConstValue> {
        self.declared(Spot::Item(id))
    }

    fn associated(&mut self, constant: &Constant<'_>) -> R<ConstValue> {
        self.declared(Spot::Associated {
            file: constant.file,
            owner: constant.owner.index(),
            decl: constant.decl.index(),
        })
    }

    /// The value that the constant or static at `spot` is declared with.
    fn declared(&mut self, spot: Spot) -> R<ConstValue> {
        if matches!(spot, Spot::Size(_)) {
            return Err(NoValue::Unsupported);
        }
        if let Some(value) = self.known.get(&spot) {
            return Ok(value.clone());
        }
        if let Some(first) = self.active.iter().position(|&s| s == spot) {
            return Err(NoValue::Circle(self.active[first..].to_vec()));
        }
        let (file, decl) = spot.declaration(self.reader);
        let init = initializer(decl).ok_or(NoValue::Unsupported)?;
        self.active.push(spot);
        let outer = std::mem::replace(&mut self.owner, spot.owner(self.reader));
        let want = self.declared_ty(file, decl, self.owner);
        let value = self.expr(file, init, &want);
        self.owner = outer;
        self.active.pop();
        if let Ok(value @ (ConstValue::Int(_) | ConstValue::Bool(_) | ConstValue::Char(_))) = &value
        {
            self.known.insert(spot, value.clone());
        }
        value
    }

    /// The type written in a declaration of the implementation `owner`, or
    /// of a module.
    fn declared_ty(&self, file: FileId, decl: Node<'r>, owner: Option<Owner>) -> Want<'r> {
        (decl.children())
            .find(|c| c.kind().is_type_node())
            .map_or(Want::Unknown, |ty| {
                Want::Written(file, ty, self.scope(owner))
            })
    }

    /// What `Self` stands for in the implementation `owner`. Its parameters
    /// have no value here.
    fn scope(&self, owner: Option<Owner>) -> Scope<'r> {
        let this = owner.and_then(|(file, imp)| {
            let ty = implemented(self.reader.node(file, imp))?;
            Some(Rc::new(Want::Written(file, ty, Scope::default())))
        });
        Scope {
            this,
            owner,
            ..Scope::default()
        }
    }

    // ---- types

    fn shape(&self, want: &Want<'r>) -> Shape<'r> {
        let mut want = want.clone();
        for _ in 0..ALIASES {
            want = match self.named_ty(&want) {
                Ok(shape) => return shape,
                Err(other) => other,
            };
        }
        Shape::Other
    }

    /// The shape of `want`, or the type that `want` is only a name of.
    fn named_ty(&self, want: &Want<'r>) -> Result<Shape<'r>, Want<'r>> {
        let (file, n, scope) = match want {
            Want::Unknown => return Ok(Shape::Other),
            Want::Int(i) => return Ok(Shape::Int(*i)),
            Want::Data(id, args) => return Ok(Shape::Data(*id, args.clone())),
            Want::Type(ty) => return Ok(self.body_ty(*ty)),
            Want::Written(file, n, scope) => (*file, n.unparenthesized_type(), scope),
        };
        let within = |n| Want::Written(file, n, scope.clone());
        let mut parts = n.children().filter(|c| !c.is_token());
        match n.kind() {
            K::ArrayType => {
                let elem = parts.next().map_or(Want::Unknown, within);
                let len = (parts.next()).map_or(Length::Open, |len| {
                    Length::Written(file, len, scope.clone())
                });
                return Ok(Shape::Array(elem, len));
            }
            K::SliceType => {
                return Ok(Shape::Slice(parts.next().map_or(Want::Unknown, within)));
            }
            K::TupleType => {
                let parts = parts.map(|c| component(c).map_or(Want::Unknown, within));
                return Ok(Shape::Tuple(parts.collect()));
            }
            // `fn.pointer.extern`: an `Option` of one is a nullable pointer
            K::FnType if n.child(K::Extern).is_some() => return Ok(Shape::Pointer),
            K::FnType => return Ok(Shape::Function),
            K::NeverType => return Ok(Shape::Never),
            _ if logical_type_node(self.reader, file, n) => return Ok(Shape::Empty),
            K::PathType | K::PathExpr => {}
            _ => return Ok(Shape::Other),
        }
        let args = || -> Rc<[Want<'r>]> {
            let written = last_args(n).into_iter().flat_map(|l| l.children());
            written.filter(|c| !c.is_token()).map(within).collect()
        };
        let named = last_segment(n).and_then(|last| self.reader.def(file, last.index()));
        match named {
            Some(Def::Builtin(i)) => {
                let (name, kind) = (BUILTIN[i as usize].0, BUILTIN[i as usize].1);
                Ok(match IntTy::from_name(name) {
                    Some(int) => Shape::Int(int),
                    None if name == "Static" => {
                        Shape::Static(args().first().cloned().unwrap_or(Want::Unknown))
                    }
                    None if name == "Ptr" => Shape::Pointer,
                    None if kind == "prim" => Shape::Named(name),
                    None => Shape::Other,
                })
            }
            Some(Def::Item(id)) => {
                let item = self.reader.item(id);
                match item.kind {
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union => {
                        Ok(Shape::Data(id, args()))
                    }
                    ItemKind::Type => {
                        let decl = self.reader.node(item.file, item.node);
                        let scope = Scope {
                            params: decl.child(K::Generics),
                            args: args(),
                            ..Scope::default()
                        };
                        let ty = decl.children().find(|c| c.kind().is_type_node());
                        Err(ty.map_or(Want::Unknown, |ty| Want::Written(item.file, ty, scope)))
                    }
                    _ => Ok(Shape::Other),
                }
            }
            Some(Def::Local(l)) if l.kind == LocalKind::Generic => {
                Err(argument(file, l.decl, scope))
            }
            Some(Def::SelfType) => Err(scope.this.as_deref().cloned().unwrap_or(Want::Unknown)),
            _ => Ok(Shape::Other),
        }
    }

    /// The shape of a type of the body that a handle is formed in.
    fn body_ty(&self, ty: Ty) -> Shape<'r> {
        let Some(types) = &self.types else {
            return Shape::Other;
        };
        let list = |l| types.list(l).iter().map(|&t| Want::Type(t));
        match types.kind(ty) {
            Kind::Int(i) => Shape::Int(i),
            Kind::Slice(elem) => Shape::Slice(Want::Type(elem)),
            Kind::Array(elem, n) => Shape::Array(
                Want::Type(elem),
                match types.kind(n) {
                    Kind::Numeral(n) => Length::Known(n),
                    _ => Length::Open,
                },
            ),
            Kind::Tuple(l) => Shape::Tuple(list(l).collect()),
            Kind::Adt(id, l) => Shape::Data(id, list(l).collect()),
            Kind::Std(Std::Static, l) => Shape::Static(list(l).next().unwrap_or(Want::Unknown)),
            Kind::Std(Std::Ptr, _) => Shape::Pointer,
            Kind::FnPtr(_, _, true) => Shape::Pointer,
            Kind::FnPtr(..) => Shape::Function,
            _ => Shape::Other,
        }
    }

    /// The type of a part of the struct, enum or union `id`, which `part`
    /// finds in its declaration.
    fn part_ty(
        &self,
        id: ItemId,
        args: &Rc<[Want<'r>]>,
        part: impl Fn(Node<'r>) -> Option<Node<'r>>,
    ) -> Want<'r> {
        let item = self.reader.item(id);
        let decl = self.reader.node(item.file, item.node);
        let scope = Scope {
            params: decl.child(K::Generics),
            args: args.clone(),
            this: Some(Rc::new(Want::Data(id, args.clone()))),
            owner: None,
        };
        part(decl).map_or(Want::Unknown, |ty| Want::Written(item.file, ty, scope))
    }

    /// The type of the field `name` of a value of the type `of`.
    fn field_ty(&self, of: &Want<'r>, name: &str) -> Want<'r> {
        match self.shape(of) {
            Shape::Tuple(parts) => {
                let part = name.parse().ok().and_then(|i: usize| parts.get(i).cloned());
                part.unwrap_or(Want::Unknown)
            }
            Shape::Data(id, args) => self.part_ty(id, &args, |_| {
                let field = self.field(id, name)?;
                field.children().find(|c| c.kind().is_type_node())
            }),
            _ => Want::Unknown,
        }
    }

    /// The declaration of the field `name` in the struct or union `id`.
    fn field(&self, id: ItemId, name: &str) -> Option<Node<'r>> {
        let item = self.reader.item(id);
        let text = self.reader.text(item.file);
        let decl = self.reader.node(item.file, item.node);
        match decl.child(K::TupleFieldList) {
            Some(list) => (list.children())
                .filter(|f| f.kind() == K::TupleField)
                .nth(name.parse().ok()?),
            None => (decl.child(K::FieldList)?.children())
                .filter(|f| f.kind() == K::Field)
                .find(|f| f.child(K::Ident).is_some_and(|n| n.text(text) == name)),
        }
    }

    /// Whether a value of the type `of` has the field that `e` names, and
    /// `e` may name it.
    fn has_field(&self, file: FileId, e: Node<'r>, of: &Want<'r>) -> R<()> {
        let at = field_name(e).ok_or(NoValue::Unsupported)?;
        let name = at.text(self.reader.text(file));
        let stops = |d| Err(NoValue::Stops(file, Box::new(d)));
        let shape = self.shape(of);
        let id = match &shape {
            Shape::Tuple(parts) => match name.parse().ok().and_then(|i: usize| parts.get(i)) {
                Some(_) => return Ok(()),
                None => {
                    return stops(Diagnostic::new(
                        crate::codes::NO_MEMBER,
                        format!("a tuple of {} has no field `{name}`", parts.len()),
                        at.span(),
                        "not a field",
                    ));
                }
            },
            Shape::Data(id, _) => *id,
            _ => return Err(NoValue::Unsupported),
        };
        let item = self.reader.item(id);
        let shown = &item.name;
        let Some(field) = self.field(id, name) else {
            return stops(Diagnostic::new(
                crate::codes::NO_MEMBER,
                format!("`{shown}` has no field `{name}`"),
                at.span(),
                "not a field",
            ));
        };
        let world = &self.reader.unrecorded().world;
        let vis = world.visibility_of(item.file, field).min(item.vis);
        if self.reader.visibility_permits(vis, item.file, file) {
            return Ok(());
        }
        stops(Diagnostic::new(
            crate::codes::MEMBER_NOT_VISIBLE,
            format!("field `{name}` of `{shown}` is not visible here"),
            at.span(),
            "used outside its visibility",
        ))
    }

    /// The type of each part of a value of the type `of`, whose name is
    /// that of the tuple struct or variant `def`.
    fn payload_ty(&self, of: &Want<'r>, def: Def, i: usize) -> Want<'r> {
        let (Def::Variant(_, v), Shape::Data(id, args)) = (def, self.shape(of)) else {
            return self.field_ty(of, &i.to_string());
        };
        self.part_ty(id, &args, |decl| {
            let variants = decl.child(K::VariantList)?;
            let variant = (variants.children())
                .filter(|v| v.kind() == K::Variant)
                .nth(v as usize)?;
            let payload = variant.child(K::TupleType)?;
            component(payload.children().filter(|c| !c.is_token()).nth(i)?)
        })
    }

    /// The type that the constant or static named at `e` is declared with,
    /// and the static.
    fn declaration(&self, file: FileId, e: Node<'r>) -> Option<(Want<'r>, Option<ItemId>)> {
        match self.reader.def(file, name_of(e)?.index())? {
            Def::Member => {
                let of = self.cx.member(file, e)?;
                let owner = Some((of.file, of.owner.index()));
                Some((self.declared_ty(of.file, of.decl, owner), None))
            }
            Def::Item(id) => {
                let item = self.reader.item(id);
                let of = match item.kind {
                    ItemKind::Static => Some(id),
                    ItemKind::Const => None,
                    _ => return None,
                };
                let decl = self.reader.node(item.file, item.node);
                let ty = decl.children().find(|c| c.kind().is_type_node())?;
                Some((Want::Written(item.file, ty, Scope::default()), of))
            }
            _ => None,
        }
    }

    /// The type of `e`, as far as `e` alone says it.
    fn ty(&self, file: FileId, e: Node<'r>) -> Want<'r> {
        let mut parts = e.children().filter(|c| !c.is_token());
        let mut next = || parts.next().map_or(Want::Unknown, |p| self.ty(file, p));
        match e.kind() {
            K::Lit => e
                .child(K::Int)
                .and_then(|t| crate::check::int_value(t.text(self.reader.text(file)))?.1)
                .map_or(Want::Unknown, |suffix| match suffix {
                    crate::check::Suffix::Int(i) => Want::Int(i),
                    crate::check::Suffix::Float(_) => Want::Unknown,
                }),
            K::ParenExpr | K::PrefixExpr | K::Block | K::ExprStmt => next(),
            K::BinExpr => match self.operator(file, e).as_str() {
                // the count's type says nothing of the result's
                "<<" | ">>" => next(),
                "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => match next() {
                    Want::Unknown => next(),
                    ty => ty,
                },
                _ => Want::Unknown,
            },
            K::IfExpr => {
                let Some((_, then, Some(other))) = e.conditional_parts() else {
                    return Want::Unknown;
                };
                match self.ty(file, then) {
                    Want::Unknown => self.ty(file, other),
                    ty => ty,
                }
            }
            K::CastExpr => self.declared_ty(file, e, self.owner),
            K::PathExpr | K::PathType | K::Ident => {
                (self.declaration(file, e)).map_or(Want::Unknown, |(ty, _)| ty)
            }
            // `len()` is the only call of a method that has a value
            K::MethodCall => Want::Int(IntTy::Usize),
            K::FieldExpr => {
                let (Some(base), Some(name)) = (parts.next(), field_name(e)) else {
                    return Want::Unknown;
                };
                let name = name.text(self.reader.text(file));
                match unparenthesized(base) {
                    // a tuple written out has no type until it is used
                    tuple if tuple.kind() == K::TupleExpr => name
                        .parse()
                        .ok()
                        .and_then(|i| tuple.children().filter(|c| !c.is_token()).nth(i))
                        .map_or(Want::Unknown, |part| self.ty(file, part)),
                    base => self.field_ty(&self.ty(file, base), name),
                }
            }
            K::IndexExpr => match parts.next().map(unparenthesized) {
                Some(array) if array.kind() == K::ArrayExpr => (array.children())
                    .find(|c| !c.is_token())
                    .map_or(Want::Unknown, |part| self.ty(file, part)),
                Some(base) => match self.shape(&self.ty(file, base)) {
                    Shape::Array(elem, _) => elem,
                    _ => Want::Unknown,
                },
                None => Want::Unknown,
            },
            K::CallExpr if query(self.reader, file, e).is_some() => Want::Int(IntTy::Usize),
            K::StructExpr | K::CallExpr => {
                let path = parts.find(|c| matches!(c.kind(), K::PathExpr | K::PathType));
                match path.and_then(|p| Some((p, self.reader.def(file, name_of(p)?.index())?))) {
                    Some((_, Def::Variant(id, _))) => Want::Data(id, Rc::default()),
                    Some((path, Def::Item(_) | Def::SelfType)) => {
                        Want::Written(file, path, self.scope(self.owner))
                    }
                    _ => Want::Unknown,
                }
            }
            _ => Want::Unknown,
        }
    }

    /// The integer type of `e`: `i32` for one made only of numbers that
    /// nothing gives a type (`types.primitive`).
    fn int(&self, file: FileId, e: Node<'r>) -> Option<IntTy> {
        match self.shape(&self.ty(file, e)) {
            Shape::Int(i) => Some(i),
            _ => None,
        }
    }

    /// Whether `e` is made only of numbers without a type.
    fn untyped(&self, file: FileId, e: Node<'r>) -> bool {
        let mut parts = e.children().filter(|c| !c.is_token());
        match e.kind() {
            K::Lit => e.child(K::Int).is_some() && matches!(self.ty(file, e), Want::Unknown),
            K::IfExpr => parts.skip(1).all(|p| self.untyped(file, p)),
            K::ParenExpr | K::PrefixExpr | K::Block | K::ExprStmt | K::BinExpr => {
                parts.all(|p| self.untyped(file, p))
            }
            _ => false,
        }
    }

    /// How many `Static`s the type starts with.
    fn handles(&self, ty: &Want<'r>) -> u32 {
        let mut ty = ty.clone();
        let mut n = 0;
        while let Shape::Static(target) = self.shape(&ty) {
            (ty, n) = (target, n + 1);
        }
        n
    }

    // ---- what is a constant expression

    /// The parts of `e`, or why `e` is no constant expression, whatever its
    /// parts are (`const.expr`).
    fn parts(&self, file: FileId, e: Node<'r>, want: &Want<'r>) -> R<Parts<'r>> {
        let refused = |does| {
            let label = "this happens only while the program runs";
            Err(not_constant(file, e, does, label))
        };
        let nodes = || e.children().filter(|c| !c.is_token());
        let plain = |parts: &[Node<'r>]| parts.iter().map(|&p| (p, Want::Unknown)).collect();
        let text = self.reader.text(file);
        Ok(match e.kind() {
            K::Lit => vec![],
            K::PathExpr | K::PathType | K::Ident => {
                return self.name(file, e).map(|()| vec![]);
            }
            K::ParenExpr => nodes().map(|c| (c, want.clone())).collect(),
            K::Block => match nodes().collect::<Vec<_>>()[..] {
                [only] if crate::check::is_expr(only.kind()) && only.kind() != K::ExprStmt => {
                    vec![(only, want.clone())]
                }
                [only] if only.kind() == K::ExprStmt && only.child(K::Semi).is_none() => {
                    let inner = only.children().find(|c| !c.is_token());
                    vec![(inner.ok_or(NoValue::Unsupported)?, want.clone())]
                }
                _ => return refused("have statements"),
            },
            K::TupleExpr => {
                let types = match self.shape(want) {
                    Shape::Tuple(types) => types,
                    _ => vec![],
                };
                let types = types.into_iter().chain(std::iter::repeat(Want::Unknown));
                nodes().zip(types).collect()
            }
            K::ArrayExpr | K::RepeatExpr => {
                let elem = match self.shape(want) {
                    Shape::Array(elem, _) | Shape::Slice(elem) => elem,
                    _ => Want::Unknown,
                };
                let mut parts: Parts<'r> = nodes().map(|c| (c, elem.clone())).collect();
                if e.kind() == K::RepeatExpr
                    && let Some((_, count)) = parts.get_mut(1)
                {
                    *count = Want::Int(IntTy::Usize);
                }
                parts
            }
            K::StructExpr => {
                if e.child(K::DotDot).is_some() {
                    return Err(NoValue::Unsupported);
                }
                let inits = e.children().filter(|c| c.kind() == K::FieldInit);
                inits
                    .map(|init| {
                        let name = init.child(K::Ident)?;
                        // `P { x }` names the constant `x`
                        let value = init.children().filter(|c| !c.is_token()).last();
                        Some((value.unwrap_or(name), self.field_ty(want, name.text(text))))
                    })
                    .collect::<Option<_>>()
                    .ok_or(NoValue::Unsupported)?
            }
            K::CallExpr if query(self.reader, file, e).is_some() => vec![],
            K::CallExpr => {
                let Some(def) = self.constructor(file, e) else {
                    return refused("call a function");
                };
                let args = e.child(K::Args).ok_or(NoValue::Unsupported)?;
                (args.children().filter(|c| !c.is_token()).enumerate())
                    .map(|(i, c)| (c, self.payload_ty(want, def, i)))
                    .collect()
            }
            K::PrefixExpr | K::ChainExpr => plain(&nodes().collect::<Vec<_>>()),
            K::CastExpr => plain(&nodes().take(1).collect::<Vec<_>>()),
            K::BinExpr => match nodes().collect::<Vec<_>>()[..] {
                [l, r] => plain(&[l, r]),
                // a proof written with the operator (`by`) is a third part
                _ => return Err(NoValue::Unsupported),
            },
            K::IfExpr => {
                let (test, then, other) = e.conditional_parts().ok_or(NoValue::Unsupported)?;
                let Some(other) = other else {
                    return refused("use `if` without `else`");
                };
                vec![
                    (test, Want::Unknown),
                    (then, want.clone()),
                    (other, want.clone()),
                ]
            }
            K::FieldExpr | K::IndexExpr => {
                let parts: Vec<_> = nodes().collect();
                let base = *parts.first().ok_or(NoValue::Unsupported)?;
                if self.handles(&self.ty(file, base)) > 0 {
                    return refused("read what a `Static` leads to");
                }
                match parts[..] {
                    [base] => plain(&[base]),
                    [_, range] if range.kind() == K::RangeExpr => {
                        return refused("take a part of an array");
                    }
                    [base, at] => vec![(base, Want::Unknown), (at, Want::Int(IntTy::Usize))],
                    _ => return Err(NoValue::Unsupported),
                }
            }
            K::MethodCall => {
                let mut of = nodes().next().ok_or(NoValue::Unsupported)?;
                // `NAME.*.len()` and `NAME.len()` are the same
                if of.kind() == K::DerefExpr {
                    of = of
                        .children()
                        .find(|c| !c.is_token())
                        .ok_or(NoValue::Unsupported)?;
                }
                let name = (e.children().skip_while(|c| c.kind() != K::Dot))
                    .find(|c| c.kind() == K::Ident);
                let args = e.child(K::Args).into_iter().flat_map(|a| a.children());
                if name.is_none_or(|n| n.text(text) != "len")
                    || args.filter(|c| !c.is_token()).count() > 0
                    || matches!(self.shape(&self.ty(file, of)), Shape::Data(..))
                {
                    return refused("call a method");
                }
                plain(&[of])
            }
            K::DerefExpr => return refused("read what a `Static` leads to"),
            K::LetExpr => return refused("use `let`"),
            K::MatchExpr => return refused("use `match`"),
            K::WhileExpr | K::LoopExpr | K::ForExpr => return refused("use a loop"),
            K::TryExpr => return refused("use `?`"),
            K::TryBlockExpr => return refused("use `try`"),
            K::ClosureExpr => return refused("use a closure"),
            K::RefExpr => return refused("borrow"),
            _ => return Err(NoValue::Unsupported),
        })
    }

    /// Whether the name at `e` is one of a constant or a variant.
    fn name(&self, file: FileId, e: Node<'r>) -> R<()> {
        let tok = name_of(e).ok_or(NoValue::Unsupported)?;
        let name = || tok.text(self.reader.text(file));
        match self.reader.def(file, tok.index()) {
            Some(Def::Member | Def::Variant(..)) => Ok(()),
            Some(Def::Item(id)) => match self.reader.item(id).kind {
                ItemKind::Const => Ok(()),
                ItemKind::Static => {
                    let does = format!("read the static `{}`", name());
                    let label = "a static is read while the program runs";
                    Err(not_constant(file, e, &does, label))
                }
                _ => Err(NoValue::Unsupported),
            },
            // the parameters of an implementation (`const.impl`)
            Some(Def::Local(l)) if l.kind == LocalKind::Generic => Err(NoValue::Unsupported),
            Some(Def::Local(l)) => {
                let kind = match l.kind {
                    LocalKind::Param | LocalKind::SelfValue => "parameter",
                    _ => "variable",
                };
                let does = format!("use the {kind} `{}`", name());
                let label = "this has a value only while the program runs";
                Err(not_constant(file, e, &does, label))
            }
            _ => Err(NoValue::Unsupported),
        }
    }

    /// The variant or tuple struct that the call `e` builds.
    fn constructor(&self, file: FileId, e: Node<'r>) -> Option<Def> {
        let callee = e.children().find(|c| c.kind() == K::PathExpr)?;
        let def = self.reader.def(file, name_of(callee)?.index())?;
        let builds = match def {
            Def::Variant(..) => true,
            Def::Item(id) => {
                let item = self.reader.item(id);
                item.kind == ItemKind::Struct
                    && (self.reader.node(item.file, item.node))
                        .child(K::TupleFieldList)
                        .is_some()
            }
            _ => false,
        };
        builds.then_some(def)
    }

    /// What `e` does where a `Static<target>` is expected.
    fn forms(&self, file: FileId, e: Node<'r>, target: &Want<'r>) -> R<Formed<'r>> {
        let bare = unparenthesized(e);
        if matches!(bare.kind(), K::IfExpr | K::Block)
            || self.handles(&self.ty(file, bare)) > self.handles(target)
        {
            return Ok(Formed::Own);
        }
        if let K::PathExpr | K::Ident = bare.kind()
            && let Some((_, Some(id))) = self.declaration(file, bare)
        {
            let item = self.reader.item(id);
            let decl = self.reader.node(item.file, item.node);
            if decl.child(K::Mut).is_some() {
                return Err(NoValue::NoHandle(file, e.span()));
            }
            return Ok(Formed::Static(id));
        }
        Ok(Formed::Value(bare))
    }

    /// Whether `e`, which is not computed, is a constant expression.
    fn is_constant(&self, file: FileId, e: Node<'r>, want: &Want<'r>) -> R<()> {
        if let Shape::Static(target) = self.shape(want) {
            match self.forms(file, e, &target)? {
                Formed::Own => {}
                Formed::Static(_) => return Ok(()),
                Formed::Value(e) => return self.is_constant(file, e, &target),
            }
        }
        let parts = self.parts(file, e, want)?;
        (parts.iter()).try_for_each(|(part, want)| self.is_constant(file, *part, want))
    }

    // ---- values

    fn expr(&mut self, file: FileId, e: Node<'r>, want: &Want<'r>) -> R<ConstValue> {
        self.parts += 1;
        if self.parts > PARTS {
            return Err(NoValue::Unsupported);
        }
        if let Shape::Static(target) = self.shape(want)
            && let Some(handle) = self.formed(file, e, &target)?
        {
            return Ok(handle);
        }
        let parts = self.parts(file, e, want)?;
        match (e.kind(), parts.as_slice()) {
            (K::Lit, _) => self.literal(file, e, false),
            (K::PathExpr | K::PathType | K::Ident, _) => self.named(file, e),
            (K::ParenExpr | K::Block, [(inner, want)]) => self.expr(file, *inner, want),
            (K::TupleExpr, parts) => Ok(ConstValue::Tuple(self.all(file, parts)?)),
            (K::ArrayExpr, parts) => Ok(ConstValue::Array(self.all(file, parts)?)),
            (K::RepeatExpr, [(value, elem), (count, usize)]) => {
                let value = self.expr(file, *value, elem)?;
                // a length that is a parameter is known only in its type
                let count = match self.expr(file, *count, usize) {
                    Ok(ConstValue::Int(n)) => u64::try_from(n).ok(),
                    Ok(_) | Err(NoValue::Unsupported) => None,
                    Err(why) => return Err(why),
                };
                Ok(ConstValue::Repeat(Box::new(value), count))
            }
            (K::StructExpr, parts) => {
                let values = self.all(file, parts)?;
                let text = self.reader.text(file);
                let names = (e.children())
                    .filter(|c| c.kind() == K::FieldInit)
                    .filter_map(|init| Some(init.child(K::Ident)?.text(text).to_string()));
                Ok(ConstValue::Struct(names.zip(values).collect()))
            }
            (K::CallExpr, parts) => {
                if let Some((query, ty)) = query(self.reader, file, e) {
                    let ty = Want::Written(file, ty, self.scope(self.owner));
                    return self.measure(query, &ty);
                }
                let values = self.all(file, parts)?;
                Ok(match self.constructor(file, e) {
                    Some(Def::Variant(_, i)) => ConstValue::Variant(i, values),
                    _ => ConstValue::Struct(
                        (values.into_iter().enumerate())
                            .map(|(i, v)| (i.to_string(), v))
                            .collect(),
                    ),
                })
            }
            (K::PrefixExpr, [(operand, _)]) => self.prefix(file, e, *operand, want),
            (K::BinExpr, [(l, _), (r, _)]) => self.binary(file, e, (*l, *r), want),
            (K::ChainExpr, _) => self.chain(file, e),
            (K::CastExpr, [(from, _)]) => self.cast(file, e, *from),
            (K::IfExpr, [(test, _), (then, want), (other, _)]) => {
                let test = self.truth(file, *test)?;
                let (taken, left) = if test { (then, other) } else { (other, then) };
                self.is_constant(file, *left, want)?;
                self.expr(file, *taken, want)
            }
            (K::FieldExpr, [(base, _)]) => {
                let name = field_name(e).ok_or(NoValue::Unsupported)?;
                let name = name.text(self.reader.text(file));
                let field = match self.expr(file, *base, &Want::Unknown)? {
                    ConstValue::Struct(fields) => {
                        fields.into_iter().find(|(n, _)| n == name).map(|(_, v)| v)
                    }
                    ConstValue::Tuple(parts) => {
                        (name.parse().ok()).and_then(|i| parts.into_iter().nth(i))
                    }
                    _ => None,
                };
                field.ok_or(NoValue::Unsupported)
            }
            (K::IndexExpr, [(base, _), (at, usize)]) => {
                let array = self.expr(file, *base, &Want::Unknown)?;
                let ConstValue::Int(at) = self.expr(file, *at, usize)? else {
                    return Err(NoValue::Unsupported);
                };
                self.element(file, e, array, at)
            }
            (K::MethodCall, [(of, _)]) => {
                let of = self.expr(file, *of, &Want::Unknown)?;
                let len = self.len(&of)?;
                Ok(ConstValue::Int(len.into()))
            }
            _ => Err(NoValue::Unsupported),
        }
    }

    fn all(&mut self, file: FileId, parts: &[(Node<'r>, Want<'r>)]) -> R<Vec<ConstValue>> {
        (parts.iter())
            .map(|(part, want)| self.expr(file, *part, want))
            .collect()
    }

    /// The value of a condition.
    fn truth(&mut self, file: FileId, e: Node<'r>) -> R<bool> {
        match self.expr(file, e, &Want::Unknown)? {
            ConstValue::Bool(b) => Ok(b),
            _ => Err(NoValue::Unsupported),
        }
    }

    /// The element `at` of `array`, read by `e`.
    fn element(&self, file: FileId, e: Node<'r>, array: ConstValue, at: i128) -> R<ConstValue> {
        let i = usize::try_from(at).ok();
        let (element, len) = match array {
            ConstValue::Array(parts) => {
                let len = parts.len() as u64;
                (i.and_then(|i| parts.into_iter().nth(i)), len)
            }
            ConstValue::Repeat(value, Some(len)) => {
                (i.filter(|&i| (i as u64) < len).map(|_| *value), len)
            }
            ConstValue::Struct(_) | ConstValue::Variant(..) => {
                return Err(not_constant(file, e, "call a function", DEFINED));
            }
            _ => return Err(NoValue::Unsupported),
        };
        element.ok_or_else(|| {
            let written = e.text(self.reader.text(file));
            let elements = if len == 1 { "element" } else { "elements" };
            let d = Diagnostic::new(
                crate::codes::LITERAL_RANGE,
                format!("`{written}` is out of bounds"),
                e.span(),
                format!("the index is {at}, and the array has {len} {elements}"),
            );
            NoValue::Stops(file, Box::new(d))
        })
    }

    /// The length of a text or an array, or of one that a handle leads to.
    fn len(&mut self, value: &ConstValue) -> R<u64> {
        match value {
            ConstValue::Text(text) => Ok(text.len() as u64),
            ConstValue::Array(parts) => Ok(parts.len() as u64),
            ConstValue::Repeat(_, Some(len))
            | ConstValue::Placed(_, Some(len))
            | ConstValue::Static(_, Some(len)) => Ok(*len),
            ConstValue::Placed(value, None) => self.len(value),
            ConstValue::Static(id, None) => {
                let value = self.item(*id)?;
                self.len(&value)
            }
            _ => Err(NoValue::Unsupported),
        }
    }

    /// How many bytes the value gives as one of the type `ty`: those of its
    /// numbers, not what lies between them. The value that a handle leads to
    /// counts too, unless it is a static, which counts by itself.
    fn bytes(&self, value: &ConstValue, ty: &Want<'r>) -> u128 {
        let pointer = u128::from(IntTy::Usize.bits(self.cx.target)) / 8;
        let elem = |want: &Want<'r>| match self.shape(want) {
            Shape::Array(elem, _) | Shape::Slice(elem) => elem,
            _ => Want::Unknown,
        };
        match value {
            ConstValue::Int(_) => match self.shape(ty) {
                Shape::Int(int) => u128::from(int.bits(self.cx.target)) / 8,
                _ => 0,
            },
            ConstValue::Bool(_) => 1,
            ConstValue::Char(_) => 4,
            ConstValue::Text(text) => text.len() as u128,
            ConstValue::Static(..) => pointer,
            ConstValue::Placed(value, _) => match self.shape(ty) {
                Shape::Static(target) => pointer + self.bytes(value, &target),
                _ => pointer,
            },
            ConstValue::Tuple(parts) => {
                let types = match self.shape(ty) {
                    Shape::Tuple(types) => types,
                    _ => vec![],
                };
                let types = types.iter().chain(std::iter::repeat(&Want::Unknown));
                parts
                    .iter()
                    .zip(types)
                    .map(|(v, ty)| self.bytes(v, ty))
                    .sum()
            }
            ConstValue::Struct(fields) => (fields.iter())
                .map(|(name, v)| self.bytes(v, &self.field_ty(ty, name)))
                .sum(),
            ConstValue::Variant(i, parts) => match self.shape(ty) {
                Shape::Data(id, _) => (parts.iter().enumerate())
                    .map(|(at, v)| self.bytes(v, &self.payload_ty(ty, Def::Variant(id, *i), at)))
                    .sum(),
                _ => 0,
            },
            ConstValue::Array(parts) => {
                let elem = elem(ty);
                parts.iter().map(|v| self.bytes(v, &elem)).sum()
            }
            ConstValue::Repeat(value, len) => {
                u128::from(len.unwrap_or(0)).saturating_mul(self.bytes(value, &elem(ty)))
            }
        }
    }

    /// An operator's tokens: `<<` is two.
    fn operator(&self, file: FileId, e: Node<'r>) -> String {
        let text = self.reader.text(file);
        e.children()
            .filter(|c| c.is_token())
            .map(|c| c.text(text))
            .collect()
    }

    /// What `result` gives, which `e` computes in the type `ty`.
    /// `operation` writes `e` with the values of its operands.
    fn settled(
        &self,
        (file, e): (FileId, Node<'r>),
        ty: IntTy,
        operation: impl Fn() -> String,
        result: Result<i128, Stop>,
    ) -> R<ConstValue> {
        match result {
            Ok(v) => Ok(ConstValue::Int(v)),
            Err(Stop::Unheld) => Err(NoValue::Unsupported),
            Err(why) => {
                let d = arithmetic::no_result(&operation(), e.span(), ty, self.cx.target, why);
                Err(NoValue::Stops(file, Box::new(d)))
            }
        }
    }

    fn prefix(
        &mut self,
        file: FileId,
        e: Node<'r>,
        operand: Node<'r>,
        want: &Want<'r>,
    ) -> R<ConstValue> {
        let minus = e.child(K::Minus).is_some();
        if minus && operand.kind() == K::Lit {
            return self.literal(file, operand, true);
        }
        let int = self.int_in(file, operand, want);
        let value = self.operand(file, operand, int)?;
        match (value, int) {
            (ConstValue::Bool(b), _) if e.child(K::Bang).is_some() => Ok(ConstValue::Bool(!b)),
            (ConstValue::Int(v), Some(int)) if minus => {
                let result = arithmetic::negate(int, self.cx.target, v);
                self.settled((file, e), int, || format!("-({v})"), result)
            }
            (ConstValue::Int(v), Some(int)) if e.child(K::Bang).is_some() => {
                let result = arithmetic::complement(int, self.cx.target, v);
                self.settled((file, e), int, || format!("!{v}"), result)
            }
            (value, _) => Err(self.defined(file, e, &[&value])),
        }
    }

    fn binary(
        &mut self,
        file: FileId,
        e: Node<'r>,
        (l, r): (Node<'r>, Node<'r>),
        want: &Want<'r>,
    ) -> R<ConstValue> {
        let op = self.operator(file, e);
        match op.as_str() {
            // the right side is computed only where the program would run it
            "&&" | "||" => {
                let left = self.truth(file, l)?;
                if left == (op == "&&") {
                    return self.truth(file, r).map(ConstValue::Bool);
                }
                self.is_constant(file, r, &Want::Unknown)?;
                return Ok(ConstValue::Bool(left));
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                return self.compare(file, e, l, &op, r).map(ConstValue::Bool);
            }
            _ => {}
        }
        let shift = matches!(op.as_str(), "<<" | ">>");
        let int = self.int_in(file, e, want);
        let a = self.operand(file, l, int)?;
        // a count without a type is a `u32` (`ops.int.bits`)
        let count = || self.int(file, r).or(Some(IntTy::U32));
        let b = if shift { count() } else { int };
        let b = self.operand(file, r, b)?;
        match (a, b, int) {
            (ConstValue::Bool(a), ConstValue::Bool(b), _) => match op.as_str() {
                "&" => Ok(ConstValue::Bool(a & b)),
                "|" => Ok(ConstValue::Bool(a | b)),
                "^" => Ok(ConstValue::Bool(a ^ b)),
                _ => Err(NoValue::Unsupported),
            },
            (ConstValue::Int(a), ConstValue::Int(b), Some(int)) => {
                let result = arithmetic::binary(&op, int, self.cx.target, a, b)
                    .ok_or(NoValue::Unsupported)?;
                self.settled((file, e), int, || format!("{a} {op} {b}"), result)
            }
            (a, b, _) => Err(self.defined(file, e, &[&a, &b])),
        }
    }

    /// The integer type of `e` where `want` is expected.
    fn int_in(&self, file: FileId, e: Node<'r>, want: &Want<'r>) -> Option<IntTy> {
        self.int(file, e).or(match self.shape(want) {
            Shape::Int(i) => Some(i),
            _ => None,
        })
    }

    /// Why the operator at `e` has no value for these operands.
    fn defined(&self, file: FileId, e: Node<'r>, operands: &[&ConstValue]) -> NoValue {
        let supplied = |v: &&ConstValue| {
            matches!(
                v,
                ConstValue::Int(_) | ConstValue::Bool(_) | ConstValue::Char(_)
            )
        };
        if operands.iter().all(supplied) {
            return NoValue::Unsupported;
        }
        not_constant(file, e, "call a function", DEFINED)
    }

    /// The value of an operand in the integer type `int`, unless it has
    /// another.
    fn operand(&mut self, file: FileId, e: Node<'r>, int: Option<IntTy>) -> R<ConstValue> {
        self.expr(file, e, &int.map_or(Want::Unknown, Want::Int))
    }

    /// `l op r` in the comparison `e`.
    fn compare(
        &mut self,
        file: FileId,
        e: Node<'r>,
        l: Node<'r>,
        op: &str,
        r: Node<'r>,
    ) -> R<bool> {
        let int = (self.int(file, l))
            .or_else(|| self.int(file, r))
            .or_else(|| (self.untyped(file, l) && self.untyped(file, r)).then_some(IntTy::I32));
        let a = self.operand(file, l, int)?;
        let b = self.operand(file, r, int)?;
        let order = match (&a, &b) {
            (ConstValue::Int(a), ConstValue::Int(b)) => a.cmp(b),
            (ConstValue::Bool(a), ConstValue::Bool(b)) => a.cmp(b),
            (ConstValue::Char(a), ConstValue::Char(b)) => a.cmp(b),
            _ => return Err(self.defined(file, e, &[&a, &b])),
        };
        Ok(match op {
            "==" => order.is_eq(),
            "!=" => order.is_ne(),
            "<" => order.is_lt(),
            "<=" => order.is_le(),
            ">" => order.is_gt(),
            ">=" => order.is_ge(),
            _ => return Err(NoValue::Unsupported),
        })
    }

    /// `a <= b < c`: each neighbors' comparison, up to the first that fails.
    fn chain(&mut self, file: FileId, e: Node<'r>) -> R<ConstValue> {
        let text = self.reader.text(file);
        let mut left = None;
        let mut op = String::new();
        let mut holds = true;
        for c in e.children() {
            if c.is_token() {
                op.push_str(c.text(text));
                continue;
            }
            let op = std::mem::take(&mut op);
            if let Some(l) = left.replace(c) {
                if holds {
                    holds = self.compare(file, e, l, &op, c)?;
                } else {
                    self.is_constant(file, c, &Want::Unknown)?;
                }
            }
        }
        Ok(ConstValue::Bool(holds))
    }

    /// `x as T` (`ops.int.convert`): the same number in the type `T`.
    fn cast(&mut self, file: FileId, e: Node<'r>, from: Node<'r>) -> R<ConstValue> {
        let to = self.int(file, e).ok_or(NoValue::Unsupported)?;
        // a number written under `as` has the type it is converted to
        let number = match from.kind() {
            K::PrefixExpr if from.child(K::Minus).is_some() => {
                from.children().find(|c| !c.is_token()).unwrap_or(from)
            }
            _ => from,
        };
        let int = match self.int(file, from) {
            None if number.kind() == K::Lit => Some(to),
            None if self.untyped(file, from) => Some(IntTy::I32),
            int => int,
        };
        let v = match self.operand(file, from, int)? {
            ConstValue::Int(v) => v,
            ConstValue::Char(c) => i128::from(u32::from(c)),
            _ => return Err(NoValue::Unsupported),
        };
        let result = arithmetic::fit(to, self.cx.target, Some(v));
        self.settled((file, e), to, || format!("{v} as {}", to.name()), result)
    }

    fn literal(&mut self, file: FileId, lit: Node<'r>, negative: bool) -> R<ConstValue> {
        let text = self.reader.text(file);
        let value = match lit.child(K::Str) {
            Some(tok) if !negative => written_text(tok.text(text)),
            _ => (lit.children().next()).and_then(|tok| scalar(tok, text, negative)),
        };
        value.ok_or(NoValue::Unsupported)
    }

    /// The value of the constant or variant named at `e`.
    fn named(&mut self, file: FileId, e: Node<'r>) -> R<ConstValue> {
        let tok = name_of(e).ok_or(NoValue::Unsupported)?;
        match self.reader.def(file, tok.index()) {
            Some(Def::Item(id)) => self.item(id),
            Some(Def::Variant(_, i)) => Ok(ConstValue::Variant(i, Vec::new())),
            Some(Def::Member) => {
                let constant = self.cx.member(file, e).ok_or(NoValue::Unsupported)?;
                self.associated(&constant)
            }
            _ => Err(NoValue::Unsupported),
        }
    }

    /// The handle that `e` forms where a `Static<target>` is expected
    /// (`types.static.form`), or None if `e` is one itself or its branches
    /// form it.
    fn formed(&mut self, file: FileId, e: Node<'r>, target: &Want<'r>) -> R<Option<ConstValue>> {
        let slice = matches!(self.shape(target), Shape::Slice(_));
        Ok(match self.forms(file, e, target)? {
            Formed::Own => None,
            Formed::Static(id) => {
                let mut len = None;
                if slice {
                    let item = self.reader.item(id);
                    let ty =
                        self.declared_ty(item.file, self.reader.node(item.file, item.node), None);
                    if let Shape::Array(_, n) = self.shape(&ty) {
                        len = self.length(n).ok();
                    }
                }
                Some(ConstValue::Static(id, len))
            }
            Formed::Value(e) => {
                let value = self.expr(file, e, target)?;
                let len = if slice { Some(self.len(&value)?) } else { None };
                Some(ConstValue::Placed(Box::new(value), len))
            }
        })
    }

    /// An array's length, as its type has it.
    fn length(&mut self, len: Length<'r>) -> R<u64> {
        let (mut file, mut e, mut scope) = match len {
            Length::Known(n) => return Ok(n),
            Length::Open => return Err(NoValue::Unsupported),
            Length::Written(file, e, scope) => (file, crate::count::sole(e), scope),
        };
        // a const parameter is what stands for it where the type is written
        while let Some(Def::Local(l)) = name_of(e).and_then(|n| self.reader.def(file, n.index()))
            && l.kind == LocalKind::Generic
        {
            (file, e, scope) = match argument(file, l.decl, &scope) {
                Want::Written(file, e, scope) => (file, crate::count::sole(e), scope),
                Want::Type(ty) => {
                    return match self.types.as_ref().map(|types| types.kind(ty)) {
                        Some(Kind::Numeral(n)) => Ok(n),
                        _ => Err(NoValue::Unsupported),
                    };
                }
                _ => return Err(NoValue::Unsupported),
            };
        }
        let owner = std::mem::replace(&mut self.owner, scope.owner);
        let inline = std::mem::replace(&mut self.inline, self.active.len());
        let value = self.expr(file, e, &Want::Int(IntTy::Usize));
        (self.owner, self.inline) = (owner, inline);
        match value? {
            ConstValue::Int(n) => u64::try_from(n).map_err(|_| NoValue::Unsupported),
            _ => Err(NoValue::Unsupported),
        }
    }
}

/// What the parameter declared at `decl` stands for in `scope`, a
/// declaration of `file`: the argument written for it, or its default.
fn argument<'r>(file: FileId, decl: u32, scope: &Scope<'r>) -> Want<'r> {
    let params = scope.params.into_iter().flat_map(|p| p.children());
    let mut params = (params.filter_map(|p| Some((p, p.child(K::Ident)?)))).enumerate();
    let Some((i, (param, _))) = params.find(|(_, (_, name))| name.index() == decl) else {
        return Want::Unknown;
    };
    match scope.args.get(i) {
        Some(arg) => arg.clone(),
        None => generic_default(param).map_or(Want::Unknown, |default| {
            Want::Written(file, default, scope.clone())
        }),
    }
}

/// The value of a text or byte literal.
fn written_text(written: &str) -> Option<ConstValue> {
    Some(if written.starts_with('b') {
        let bytes = proverb_syntax::lex::byte_string_value(written)?;
        ConstValue::Array(bytes.iter().map(|b| ConstValue::Int((*b).into())).collect())
    } else {
        ConstValue::Text(proverb_syntax::lex::string_value(written)?)
    })
}

/// `e` without the parentheses around it.
fn unparenthesized(mut e: Node<'_>) -> Node<'_> {
    while e.kind() == K::ParenExpr
        && let Some(inner) = e.children().find(|c| !c.is_token())
    {
        e = inner;
    }
    e
}

/// The type of a part of a tuple type, which may have a name.
fn component(part: Node<'_>) -> Option<Node<'_>> {
    match part.kind() {
        K::Param => part.children().find(|c| c.kind().is_type_node()),
        _ => Some(part),
    }
}

/// The last name of a path, or the name `e` itself is.
fn name_of(e: Node<'_>) -> Option<Node<'_>> {
    if e.kind() == K::Ident {
        return Some(e);
    }
    last_segment(e)
}

/// The name of the field that `e` reads.
fn field_name(e: Node<'_>) -> Option<Node<'_>> {
    e.children()
        .skip_while(|c| c.kind() != K::Dot)
        .find(|c| matches!(c.kind(), K::Ident | K::Int))
}
