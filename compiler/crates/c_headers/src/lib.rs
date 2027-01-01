//! Each C import block checked against its header (`trust.import.check`).
//!
//! The declarations of a `import c "x.h" { .. }` block are complete in
//! themselves; the header only confirms them. For each header the loader
//! writes one C translation unit, a probe, that includes the header and
//! states each declaration: a function is required to be declared and
//! is then declared again with the block's prototype, which C rejects
//! unless the two types are compatible; a layout or a value is a
//! compile-time assertion. The target C compiler checks the probe
//! without generating code, and each error it reports on a probe line is
//! the declaration written there.
//!
//! A borrow may differ from the header in a few ways (`foreign.borrow.header`),
//! such as a missing `const`. C has no way to ask for the type of one
//! parameter, so where a function that borrows is not declared as the block
//! says, the compiler's error gives the type that it has. A second probe states
//! what the block allows for each parameter of that type, and the whole type
//! once more: the text of the error is a hint, and never evidence.
//!
//! A quoted header is found next to the importing file first, then on the
//! compiler's own include path (`-iquote`, then the system directories).

use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::{Code, Diagnostic, Kind as K, Node, Span};
use proverb_types::items::{AdtKind, Generic, GenericKind};
use proverb_types::{IntTy, Kind, List, Mode, Std, Ty};
use std::{
    collections::HashMap,
    fmt::Write as _,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
};

mod confirmed;
pub use confirmed::Confirmed;

/// A header that cannot be read, does not compile, or cannot be checked
/// because there is no C compiler.
pub const HEADER_UNAVAILABLE: Code = Code(908);
/// A declaration of an import block that its header contradicts.
pub const HEADER_MISMATCH: Code = Code(909);

/// What a probe line asserts about one declaration.
#[derive(Clone, Debug)]
enum Claim {
    Prototype,
    /// The whole type of a function that borrows, which the header has so.
    Whole(String),
    /// The prototype of a function that borrows, with what each of its C
    /// parameters, and then its result, may be in the header.
    Borrows(Arc<Vec<Slot>>),
    /// One of these does not match: what the error says, and its label.
    Slot(String, String),
    /// The header gives the parameter another C type than the declaration
    /// stands for, which these arguments do not have.
    Named(Vec<(usize, Span)>, String),
    Macro,
    Size,
    Field,
    Value,
    /// The C compiler's `char` and `long` are those of the target.
    Model,
}

/// A C parameter, or the result, of a function that borrows.
#[derive(Clone, Debug)]
struct Slot {
    /// The C type that the declaration stands for.
    c: String,
    /// Where it is written, and how.
    span: Span,
    written: String,
    role: Role,
}

#[derive(Clone, Debug)]
enum Role {
    /// It has this C type and no other.
    Exact,
    /// The C types that the borrow matches.
    Borrow(Vec<String>),
    /// The length of the slice before it.
    Length,
    /// A pointer to a function: what the header may have for each of its
    /// parameters and its result (`foreign.callback.type`).
    Callback(Arc<Callback>),
}

#[derive(Clone, Debug)]
struct Callback {
    slots: Vec<Slot>,
    /// The arguments given for it that are not the name of a function, each
    /// with its file. They have the C type that the declaration stands for.
    values: Vec<(usize, Span)>,
}

/// A function that borrows and is not declared as its header has it.
struct Borrowing {
    /// Its name, and where the block writes it.
    name: String,
    span: Span,
    /// What the block allows for each parameter and the result, and what the
    /// header has there.
    slots: Arc<Vec<Slot>>,
    types: Vec<String>,
}

/// One header and the assertions that check a block against it.
#[derive(Clone, Debug)]
pub struct Probe {
    file: usize,
    /// The importing file's directory, searched first, when the file
    /// is on disk.
    dir: Option<PathBuf>,
    header: String,
    /// Where the header's name is written.
    span: Span,
    text: String,
    /// The line of the `#include`, and the length of the text up to its end.
    include: u32,
    prelude: usize,
    /// Probe lines, each with the declaration it states and its name.
    claims: Vec<(u32, Span, String, Claim)>,
}

/// What of a file concerns C.
#[derive(Debug, Default, PartialEq)]
pub struct Concern {
    /// The nodes of its import blocks.
    blocks: Vec<u32>,
    /// Whether it has a declaration with the word `extern`.
    exports: bool,
    /// Whether the compiler made the file for Rust crates. Only its functions
    /// may return `&str` or `&[T]` (`rust.types.slices`).
    pub lends: bool,
}

impl Concern {
    pub fn of(file: &proverb_resolve::File) -> Self {
        let mut concern = Self::default();
        for node in file.parsed.tree.all() {
            match node.kind() {
                K::Extern => concern.exports = true,
                K::ForeignBlock => concern.blocks.push(node.index()),
                _ => (),
            }
        }
        concern
    }

    /// Whether it has a declaration that C can see, or one of C's.
    pub fn any(&self) -> bool {
        self.exports || !self.blocks.is_empty()
    }
}

/// The items of the files with import blocks, by their nodes.
fn importing(resolved: &Resolved, concerns: &[&Concern]) -> HashMap<(u32, u32), ItemId> {
    if concerns.iter().all(|concern| concern.blocks.is_empty()) {
        return HashMap::new();
    }
    let items = resolved.world.items.iter();
    let items = items.filter(|(_, item)| !concerns[item.file.0 as usize].blocks.is_empty());
    items
        .map(|(id, item)| ((item.file.0, item.node), id))
        .collect()
}

/// The probes for every import block of the program, and the
/// declarations no probe can state. A declaration that cannot be stated
/// is an error, never skipped.
pub fn probes(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    c: proverb_target::CModel,
    concerns: &[&Concern],
) -> (Vec<Probe>, Vec<(usize, Diagnostic)>) {
    let world = &resolved.world;
    let items = importing(resolved, concerns);
    let mut probes = Vec::new();
    let mut errors = Vec::new();
    let values = match items.is_empty() {
        true => CallbackValues::new(),
        false => callback_values(resolved, sigs, &items),
    };
    for (index, source) in world.files.iter().enumerate() {
        let file = FileId(index as u32);
        let generic = proverb_resolve::generic_for_rust(&source.path);
        if world.beside_std(file) || generic {
            continue;
        }
        let tree = &source.parsed.tree;
        for block in concerns[index].blocks.iter().map(|&at| tree.node(at)) {
            let (Some(name), Some(list)) = (block.child(K::Str), block.child(K::ItemList)) else {
                continue;
            };
            let Some(header) = proverb_syntax::lex::string_value(name.text(&source.text)) else {
                continue;
            };
            let dir = Path::new(&source.path)
                .parent()
                .map(|p| {
                    if p.as_os_str().is_empty() {
                        Path::new(".")
                    } else {
                        p
                    }
                })
                .and_then(|p| p.canonicalize().ok());
            let mut writer = Writer {
                resolved,
                sigs,
                items: &items,
                values: &values,
                file,
                lends: concerns[index].lends,
                uses: resolved.files[file.0 as usize]
                    .uses
                    .iter()
                    .map(|u| (u.at, u.def))
                    .collect(),
                text: String::new(),
                line: 1,
                claims: Vec::new(),
                errors: Vec::new(),
            };
            if header.contains(['"', '\n', '\r', '\\']) {
                writer.errors.push(Diagnostic::new(
                    HEADER_UNAVAILABLE,
                    "a C header's name cannot hold a quote, a backslash or a line break",
                    name.span(),
                    "this header name",
                ));
            }
            writer.line_out("#include <stddef.h>");
            writer.line_out("#include <stdint.h>");
            writer.line_out("#include <stdbool.h>");
            writer.line_out("#include <limits.h>");
            // the C names of `std::ffi` stand for the target's integer types
            writer.claim(
                &format!(
                    "_Static_assert((CHAR_MIN < 0) == {} && sizeof(long) * CHAR_BIT == {}, \"the C model\");",
                    u8::from(c.char_signed),
                    c.long.bits()
                ),
                name.span(),
                &header,
                Claim::Model,
            );
            let include = writer.line;
            writer.line_out(&format!("#include \"{header}\""));
            let prelude = writer.text.len();
            for item in list.children() {
                match item.kind() {
                    K::FnItem => writer.function(item),
                    K::StructItem => writer.structure(item),
                    K::ConstItem => writer.constant(item),
                    _ => {}
                }
            }
            errors.extend(writer.errors.drain(..).map(|d| (index, d)));
            probes.push(Probe {
                file: index,
                dir,
                header,
                span: name.span(),
                text: writer.text,
                include,
                prelude,
                claims: writer.claims,
            });
        }
    }
    (probes, errors)
}

/// A pointer to `inner`, as written at `at`: `const Ptr<T>` points to a
/// `const` `T` (`trust.import.types`), which C spells `T const *` for
/// any `T`, a pointer type included.
fn pointer_to(inner: String, at: Option<Node<'_>>) -> String {
    if at.and_then(proverb_syntax::const_mark).is_some() {
        format!("{inner} const *")
    } else {
        format!("{inner} *")
    }
}

/// What a type has at run time once its parts with no run-time form are
/// left out, with where that part is written.
enum Part<'t> {
    Nothing,
    One(Option<Node<'t>>, Ty),
    Several,
}

/// The parts of a tuple written at `at`, when it writes `n` of them.
fn written_parts(at: Option<Node<'_>>, n: usize) -> Vec<Option<Node<'_>>> {
    let parts: Vec<_> = at
        .filter(|n| matches!(n.kind(), K::TupleType | K::NamedRet))
        .map(|n| n.children().filter(|c| !c.is_token()).collect())
        .unwrap_or_default();
    if parts.len() != n {
        return vec![None; n];
    }
    parts
        .into_iter()
        .map(|c| match c.kind() {
            K::Param => type_node(c),
            _ => Some(c),
        })
        .collect()
}

struct Writer<'a> {
    resolved: &'a Resolved,
    sigs: &'a proverb_types::Sigs,
    items: &'a HashMap<(u32, u32), ItemId>,
    /// [`callback_values`]
    values: &'a CallbackValues,
    file: FileId,
    /// [`Concern::lends`]
    lends: bool,
    /// What each name of the file refers to, by its token.
    uses: HashMap<u32, proverb_resolve::Def>,
    text: String,
    line: u32,
    claims: Vec<(u32, Span, String, Claim)>,
    errors: Vec<Diagnostic>,
}

impl Writer<'_> {
    fn line_out(&mut self, s: &str) {
        self.text.push_str(s);
        self.text.push('\n');
        self.line += 1;
    }

    fn claim(&mut self, s: &str, at: Span, name: &str, claim: Claim) {
        self.claims.push((self.line, at, name.into(), claim));
        self.line_out(s);
    }

    fn item(&self, node: Node<'_>) -> Option<ItemId> {
        self.items.get(&(self.file.0, node.index())).copied()
    }

    fn no_c_type(&mut self, at: Span) {
        self.errors.push(Diagnostic::new(
            proverb_elab::codes::NOT_YET,
            "the compiler cannot check this type against a C header yet",
            at,
            "this type has no C spelling the compiler knows",
        ));
    }

    fn is_enum(&self, ty: Ty) -> bool {
        let Kind::Adt(id, _) = self.sigs.interner.global_kind(ty) else {
            return false;
        };
        let adt = self.sigs.adts.get(&id);
        adt.is_some_and(|adt| adt.kind == AdtKind::Enum && !adt.foreign)
    }

    /// The part of `ty`, as written at `at`, that C sees: a tuple is its
    /// one part with a run-time form, since its logical parts, its proofs
    /// and its permissions are passed to no one.
    fn part<'t>(&self, generics: &[Generic], at: Option<Node<'t>>, ty: Ty) -> Part<'t> {
        if proverb_types::phantom(self.sigs, generics, ty) == Some(true) {
            return Part::Nothing;
        }
        let Kind::Tuple(parts) = self.sigs.interner.global_kind(ty) else {
            return Part::One(at, ty);
        };
        let parts = self.sigs.interner.global_list(parts);
        let mut seen = Part::Nothing;
        for (at, &ty) in written_parts(at, parts.len()).into_iter().zip(parts) {
            seen = match (seen, self.part(generics, at, ty)) {
                (seen, Part::Nothing) => seen,
                (Part::Nothing, part) => part,
                _ => return Part::Several,
            };
        }
        seen
    }

    /// The C type of a runtime type as it is written at `at`: a C type
    /// name of `std::ffi` is spelled as C spells it (`c_long` is `long`,
    /// not `int64_t`), since C compares prototypes by their types' names
    /// and not only their sizes. Elsewhere the type alone decides.
    fn spelled(&self, generics: &[Generic], at: Option<Node<'_>>, ty: Ty) -> Option<String> {
        if let Some(c) = at.and_then(|n| self.c_name(n)) {
            return Some(c.into());
        }
        let sigs = self.sigs;
        let pointee = |args| match sigs.interner.global_list(args) {
            [pointee] => Some(*pointee),
            _ => None,
        };
        match sigs.interner.global_kind(ty) {
            Kind::Std(Std::Ptr, args) => {
                let inner = self.spelled(generics, at.and_then(type_argument), pointee(args)?)?;
                Some(pointer_to(inner, at))
            }
            // Where its one part is a pointer, an option is that pointer or
            // null (`trust.layout`).
            Kind::Adt(id, args)
                if Some(id) == self.resolved.world.lang_item("option")
                    && let Some(held) = pointee(args)
                    && let Part::One(ptr, held) =
                        self.part(generics, at.and_then(type_argument), held)
                    && let Kind::Std(Std::Ptr, _) | Kind::FnPtr(_, _, true) =
                        sigs.interner.global_kind(held) =>
            {
                self.spelled(generics, ptr, held)
            }
            Kind::FnPtr(params, ret, true) => {
                Some(function_pointer(&self.callback(generics, at, params, ret)?))
            }
            // what Rust lends for one of its lifetimes (`rust.references`)
            Kind::Adt(id, _)
                if self.lends
                    && ["ref", "ref_mut"]
                        .iter()
                        .any(|lang| self.resolved.world.is_lang(id, lang)) =>
            {
                Some("void *".into())
            }
            _ => self.c_type(ty),
        }
    }

    /// The C type of a struct's field, which may also be an array of a fixed
    /// length (`foreign.value.struct`). C has none without elements.
    fn field(&self, generics: &[Generic], at: Option<Node<'_>>, ty: Ty) -> Option<String> {
        let interner = &self.sigs.interner;
        let Kind::Array(element, length) = interner.global_kind(ty) else {
            return self.spelled(generics, at, ty);
        };
        let Kind::Numeral(length @ 1..) = interner.global_kind(length) else {
            return None;
        };
        let element = self.field(generics, at.and_then(type_node), element)?;
        Some(format!("__typeof__(__typeof__({element})[{length}])"))
    }

    /// The C name of a type written as one of `std::ffi`'s C type names
    /// (`trust.import.types`), which are language items.
    fn c_name(&self, n: Node<'_>) -> Option<&'static str> {
        let seg = n.children().filter(|c| c.kind() == K::PathSeg).last()?;
        let name = seg.children().find(|c| c.kind() == K::Ident)?;
        let proverb_resolve::Def::Item(id) = *self.uses.get(&name.index())? else {
            return None;
        };
        let world = &self.resolved.world;
        C_NAMES
            .iter()
            .find(|(lang, _)| world.is_lang(id, lang))
            .map(|(_, c)| *c)
    }

    /// The C type of a runtime type that is no pointer, as an abstract
    /// declarator.
    fn c_type(&self, ty: Ty) -> Option<String> {
        let sigs = self.sigs;
        let kind = sigs.interner.global_kind(ty);
        Some(match kind {
            Kind::Int(int) => c_integer(int)?.into(),
            Kind::Bool => "bool".into(),
            Kind::Char => "uint32_t".into(),
            // C sees no logical argument: `db<id>` is its `struct db`
            Kind::Adt(id, _)
                if sigs.adts.get(&id).is_some_and(|adt| {
                    adt.generics
                        .iter()
                        .all(|g| g.logical || g.kind == GenericKind::Logical)
                }) =>
            {
                match self.imported_struct(id) {
                    Some(name) => format!("struct {name}"),
                    None => self.c_type(self.held_for_rust(id)?)?,
                }
            }
            _ => return None,
        })
    }

    /// What a struct of the bridge to Rust holds in its cell: the bytes of a
    /// Rust value, which give it its size (`rust.generic.values`).
    fn held_for_rust(&self, id: ItemId) -> Option<Ty> {
        let adt = self.sigs.adts.get(&id).filter(|_| self.lends)?;
        let cell = adt.fields.first()?.ty;
        match self.sigs.interner.global_kind(cell) {
            Kind::Adt(_, args) => self.sigs.interner.global_list(args).first().copied(),
            _ => None,
        }
    }

    /// The C tag of a struct declared in an import block.
    fn imported_struct(&self, id: ItemId) -> Option<String> {
        let item = self.resolved.world.item(id);
        let tree = &self.resolved.world.file(item.file).parsed.tree;
        let in_block = tree.all().any(|block| {
            block.kind() == K::ForeignBlock
                && block.child(K::ItemList).is_some_and(|list| {
                    list.children()
                        .any(|n| n.kind() == K::StructItem && n.index() == item.node)
                })
        });
        in_block.then(|| item.name.clone())
    }

    fn function(&mut self, node: Node<'_>) {
        let Some(id) = self.item(node) else { return };
        let Some(fid) = self.sigs.fn_of_item.get(&id) else {
            return;
        };
        let f = &self.sigs.fns[fid.0 as usize];
        if f.logic {
            return;
        }
        let written: Vec<Node<'_>> = node
            .child(K::Params)
            .map(|ps| ps.children().filter(|p| p.kind() == K::Param).collect())
            .unwrap_or_default();
        let written = |i: usize| {
            (written.len() == f.params.len())
                .then(|| type_node(written[i]).map(unreferenced))
                .flatten()
        };
        let mut slots = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let slotted = match self.part(&f.generics, written(i), p.ty) {
                Part::Nothing => continue,
                Part::One(at, ty) => self.slots(&f.generics, at, p.mode, ty, p.span, &mut slots),
                Part::Several => false,
            };
            if !slotted {
                self.no_c_type(p.span);
                return;
            }
            if let Some(Slot { role, .. }) = slots.last_mut()
                && let Role::Callback(callback) = role
                && let Some(values) = self.values.get(&(id, i))
            {
                Arc::make_mut(callback).values.clone_from(values);
            }
        }
        let ret = node.child(K::Ret).and_then(|r| {
            let Some(named) = r.child(K::NamedRet) else {
                return type_node(r);
            };
            // One named result is that result, not a tuple of it.
            let mut results = named.children().filter(|c| c.kind() == K::Param);
            match (results.next(), results.next()) {
                (Some(one), None) => type_node(one),
                _ => Some(named),
            }
        });
        let at = f.ret_span.unwrap_or(f.name_span);
        let params = slots.len();
        let slotted = match self.part(&f.generics, ret.map(unreferenced), f.ret) {
            Part::Nothing => {
                slots.push(Slot {
                    c: "void".into(),
                    span: at,
                    written: String::new(),
                    role: Role::Exact,
                });
                true
            }
            Part::One(ret, ty) => self.slots(&f.generics, ret, f.ret_mode, ty, at, &mut slots),
            Part::Several => false,
        };
        // The header has a struct for it, as one for an exported function does.
        if self.lends && slots.len() > params + 1 {
            let interner = &self.sigs.interner;
            let named = match interner.global_kind(f.ret) {
                Kind::Str => Some("Str".to_string()),
                Kind::Slice(e) if f.ret_mode == Mode::Shr => match interner.global_kind(e) {
                    Kind::Int(int) => Some(format!("Slice_{}", format!("{int:?}").to_lowercase())),
                    _ => None,
                },
                _ => None,
            };
            if let Some(c) = named {
                slots.truncate(params);
                slots.push(Slot {
                    c,
                    span: at,
                    written: String::new(),
                    role: Role::Exact,
                });
            }
        }
        // Only an exported function returns these, in a struct that its
        // generated header declares (`foreign.borrow.result`, `foreign.result`).
        let refused = if slots.len() > params + 1 {
            Some((
                "a C function cannot return a borrowed slice or text",
                "C has one result, and this is a pointer and a length",
            ))
        } else if !slotted && self.is_enum(f.ret) {
            Some((
                "a C function cannot return an `Option` or `Result` that is not one pointer",
                "C's header has no type for this enum",
            ))
        } else {
            None
        };
        if let Some((message, label)) = refused {
            self.errors.push(
                Diagnostic::new(proverb_types::codes::FOREIGN_ENTRY, message, at, label)
                    .help("Return a plain value or one pointer, and give the rest back through an `&mut` parameter."),
            );
            return;
        }
        if !slotted {
            self.no_c_type(at);
            return;
        }
        let name = f.name.clone();
        self.line_out(&format!("#ifdef {name}"));
        self.claim(
            "_Static_assert(0, \"a macro\");",
            f.name_span,
            &name,
            Claim::Macro,
        );
        self.line_out("#else");
        let (declaration, claim) = if slots.iter().all(|s| matches!(s.role, Role::Exact)) {
            let types: Vec<_> = slots.iter().map(|s| s.c.as_str()).collect();
            (prototype(&types, &name), Claim::Prototype)
        } else {
            let types: Vec<_> = slots.iter().map(|s| s.c.as_str()).collect();
            // an error in an initializer gives the type that the header has
            let text = pointer_to_function(&types, &name, id.0);
            (text, Claim::Borrows(Arc::new(slots)))
        };
        self.claim(
            &format!("_Static_assert(sizeof(&{name}) > 0, \"declared\"); {declaration}"),
            f.name_span,
            &name,
            claim,
        );
        self.line_out("#endif");
    }

    /// What a `Foreign` or a `Box` owns, also where it stands in an `Option`, and
    /// where that is written.
    fn owned<'t>(&self, at: Option<Node<'t>>, ty: Ty) -> Option<(Option<Node<'t>>, Ty)> {
        let interner = &self.sigs.interner;
        let Kind::Adt(id, args) = interner.global_kind(ty) else {
            return None;
        };
        let (held, at) = (
            *interner.global_list(args).first()?,
            at.and_then(type_argument),
        );
        if [self.sigs.foreign_adt, self.sigs.box_adt].contains(&Some(id)) {
            return Some((at, held));
        }
        let world = &self.resolved.world;
        // an option in an option is no pointer
        let Kind::Adt(inner, _) = interner.global_kind(held) else {
            return None;
        };
        (world.is_lang(id, "option") && !world.is_lang(inner, "option"))
            .then(|| self.owned(at, held))
            .flatten()
    }

    /// The parameters and the result of the function that a value of this type
    /// points to, if C can call one, and where they are written.
    fn called<'t>(&self, at: Option<Node<'t>>, ty: Ty) -> Option<(Option<Node<'t>>, List, Ty)> {
        let interner = &self.sigs.interner;
        match interner.global_kind(ty) {
            Kind::FnPtr(params, ret, true) => Some((at, params, ret)),
            Kind::Adt(id, args) if self.resolved.world.is_lang(id, "option") => {
                let held = interner.global_list(args)[0];
                match interner.global_kind(held) {
                    Kind::FnPtr(params, ret, true) => {
                        Some((at.and_then(type_argument), params, ret))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The parameters and the result of a function that C calls, written at
    /// `at`, where a `void *` stands for each borrow of one value or object,
    /// each `Box` and each `Foreign` (`foreign.callback.type`).
    fn callback(
        &self,
        generics: &[Generic],
        at: Option<Node<'_>>,
        params: List,
        ret: Ty,
    ) -> Option<Vec<Slot>> {
        let interner = &self.sigs.interner;
        let written: Vec<_> = at
            .into_iter()
            .flat_map(|at| at.children())
            .filter(|n| type_node_kind(n.kind()))
            .collect();
        let mut out = Vec::new();
        // C passes nothing for what the callback needs
        // (`foreign.callback.pointer`), and `written` has no type of it
        let params: Vec<Ty> = (interner.global_list(params).iter().copied())
            .filter(|&p| !matches!(interner.global_kind(p), Kind::Entry(..)))
            .collect();
        for (i, &ty) in params.iter().chain([&ret]).enumerate() {
            let at = written.get(i).copied();
            let (mode, ty) = match interner.global_kind(ty) {
                Kind::Lent(ty, true) => (Mode::Mut, ty),
                Kind::Lent(ty, false) => (Mode::Shr, ty),
                _ => (Mode::Val, ty),
            };
            let from = out.len();
            let span = at.map_or(Span { start: 0, end: 0 }, |n| n.span());
            match self.part(generics, at.map(unreferenced), ty) {
                // the result of a function that returns nothing
                Part::Nothing if i == params.len() => out.push(Slot {
                    c: "void".into(),
                    span,
                    written: String::new(),
                    role: Role::Exact,
                }),
                // C has the address of a value without bytes too
                Part::Nothing if mode == Mode::Val => continue,
                Part::Nothing | Part::Several => return None,
                Part::One(at, ty) => {
                    if !self.slots(generics, at, mode, ty, span, &mut out) {
                        return None;
                    }
                }
            }
            // C has no result that is a pointer and a length
            if i == params.len() && out.len() != from + 1 {
                return None;
            }
            if let [
                Slot {
                    c,
                    role: role @ Role::Borrow(_),
                    ..
                },
            ] = &mut out[from..]
                && !proverb_types::c_text(self.resolved, self.sigs, ty)
            {
                *c = match mode {
                    Mode::Shr => "void const *".into(),
                    Mode::Val | Mode::Mut => "void *".into(),
                };
                // only a parameter may have another type in the header
                if i == params.len() {
                    *role = Role::Exact;
                }
            }
        }
        Some(out)
    }

    /// What C calls an object of Proverb (`foreign.object`), which it holds a
    /// pointer to.
    fn object(&self, ty: Ty) -> Option<String> {
        let id = match self.sigs.interner.global_kind(ty) {
            Kind::Adt(id, _) => id,
            // the context of a callback (`foreign.callback`)
            Kind::Param(_) => return Some("void".into()),
            _ => return None,
        };
        let object = self.sigs.adts.get(&id)?;
        let named = matches!(object.kind, AdtKind::Struct | AdtKind::Enum)
            && object.generics.is_empty()
            && object.indices.is_empty()
            && !object.logical;
        named.then(|| format!("struct {}", object.name))
    }

    /// The C parameters that one parameter stands for, or the result
    /// (`foreign.borrow`), added to `out`; false if it has no C type.
    fn slots(
        &self,
        generics: &[Generic],
        at: Option<Node<'_>>,
        mode: Mode,
        ty: Ty,
        span: Span,
        out: &mut Vec<Slot>,
    ) -> bool {
        let interner = &self.sigs.interner;
        let kind = interner.global_kind(ty);
        let written = {
            let source = &self.resolved.world.file(self.file).text;
            let ty = at.map_or("", |n| n.text(source));
            match mode {
                Mode::Val => ty.to_string(),
                Mode::Shr => format!("&{ty}"),
                Mode::Mut => format!("&mut {ty}"),
            }
        };
        let slot = |c, role| Slot {
            c,
            span,
            written: written.clone(),
            role,
        };
        if mode == Mode::Val
            && let Some((at, object)) = self.owned(at, ty)
        {
            // the pointer that it holds (`foreign.own.cross`)
            let spelled = self.spelled(generics, at, object);
            let Some(c) = spelled.or_else(|| self.object(object)) else {
                return false;
            };
            let matching = vec![format!("{c} *"), "void *".into()];
            out.push(slot(matching[0].clone(), Role::Borrow(matching)));
            return true;
        }
        if mode == Mode::Val
            && let Some((at, params, ret)) = self.called(at, ty)
        {
            let Some(slots) = self.callback(generics, at, params, ret) else {
                return false;
            };
            let c = function_pointer(&slots);
            let values = vec![];
            out.push(slot(
                c,
                Role::Callback(Arc::new(Callback { slots, values })),
            ));
            return true;
        }
        if mode == Mode::Val {
            let Some(c) = self.spelled(generics, at, ty) else {
                return false;
            };
            out.push(slot(c, Role::Exact));
            return true;
        }
        // what the pointer points to, the first one as it is declared
        let bytes = ["void", "char", "signed char", "unsigned char"].map(String::from);
        let (targets, slice) = match kind {
            Kind::Str if mode == Mode::Shr => {
                let mut targets = vec!["char".to_string()];
                targets.extend(bytes);
                (targets, true)
            }
            _ if proverb_types::c_text(self.resolved, self.sigs, ty) => {
                (bytes[1..].to_vec(), false)
            }
            Kind::Slice(element) => {
                let Some(c) = self.spelled(generics, at.and_then(type_node), element) else {
                    return false;
                };
                let mut targets = vec![c];
                if matches!(interner.global_kind(element), Kind::Int(IntTy::U8)) {
                    targets.extend(bytes);
                }
                (targets, true)
            }
            _ => {
                let spelled = self.spelled(generics, at, ty);
                let Some(c) = spelled.or_else(|| self.object(ty)) else {
                    return false;
                };
                (vec![c, "void".into()], false)
            }
        };
        let mut matching = Vec::new();
        for target in targets {
            if mode == Mode::Shr {
                matching.push(format!("{target} const *"));
            }
            matching.push(format!("{target} *"));
        }
        out.push(slot(matching[0].clone(), Role::Borrow(matching)));
        if slice {
            out.push(slot("size_t".into(), Role::Length));
        }
        true
    }

    fn structure(&mut self, node: Node<'_>) {
        let Some(id) = self.item(node) else { return };
        let Some(adt) = self.sigs.adts.get(&id) else {
            return;
        };
        // C has nothing to compare: `struct sqlite3;` exists only behind a
        // pointer, and logical fields are for contracts
        // (`foreign.object.fields`)
        if adt.foreign_object {
            return;
        }
        let written: Vec<Node<'_>> = node
            .child(K::FieldList)
            .map(|l| l.children().filter(|f| f.kind() == K::Field).collect())
            .unwrap_or_default();
        let mut fields = Vec::new();
        for (i, f) in adt.fields.iter().enumerate() {
            let at = (written.len() == adt.fields.len())
                .then(|| type_node(written[i]))
                .flatten();
            match self.field(&adt.generics, at, f.ty) {
                Some(c) => fields.push((f, c)),
                None => {
                    self.no_c_type(f.span);
                    return;
                }
            }
        }
        let item = self.resolved.world.item(id);
        let (name, at) = (adt.name.clone(), item.name_span);
        let mine = format!("pv_check_{}", id.0);
        let mut decl = format!("struct {mine} {{");
        for (f, c) in &fields {
            write!(decl, " {c} {};", f.name).unwrap();
        }
        decl.push_str(" };");
        self.line_out(&decl);
        self.claim(
            &format!(
                "_Static_assert(sizeof(struct {name}) == sizeof(struct {mine}) && _Alignof(struct {name}) == _Alignof(struct {mine}), \"the size\");"
            ),
            at,
            &name,
            Claim::Size,
        );
        for (f, c) in &fields {
            let field = &f.name;
            self.claim(
                &format!(
                    "_Static_assert(offsetof(struct {name}, {field}) == offsetof(struct {mine}, {field}) && __builtin_types_compatible_p(__typeof__(((struct {name} *)0)->{field}), {c}), \"the field\");"
                ),
                f.span,
                field,
                Claim::Field,
            );
        }
    }

    fn constant(&mut self, node: Node<'_>) {
        let Some(name) = node.child(K::Ident) else {
            return;
        };
        let source = &self.resolved.world.file(self.file).text;
        let text = name.text(source).to_string();
        let value = node
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| !c.is_token());
        match value.and_then(|v| literal(v, source)) {
            Some(value) => self.claim(
                &format!("_Static_assert(({text}) == ({value}), \"the value\");"),
                name.span(),
                &text,
                Claim::Value,
            ),
            None => self.errors.push(Diagnostic::new(
                proverb_elab::codes::NOT_YET,
                "the compiler can check only a literal value against a C header yet",
                value.map_or(name.span(), |v| v.span()),
                "write the constant's value as a literal",
            )),
        }
    }
}

/// The arguments for the callbacks of each imported function, by its parameter,
/// that are not the name of a function, `Some` of one or `None`.
type CallbackValues = HashMap<(ItemId, usize), Vec<(usize, Span)>>;

fn callback_values(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    items: &HashMap<(u32, u32), ItemId>,
) -> CallbackValues {
    let world = &resolved.world;
    let beside_blocks: std::collections::HashSet<ItemId> = items.values().copied().collect();
    let mut out = CallbackValues::new();
    for (index, source) in world.files.iter().enumerate() {
        let file = FileId(index as u32);
        if world.beside_std(file) {
            continue;
        }
        // Another file calls no imported function.
        let of = |def: &Def| matches!(def, Def::Item(id) if beside_blocks.contains(id));
        if !resolved.files[index].uses.iter().any(|u| of(&u.def)) {
            continue;
        }
        let uses: HashMap<u32, Def> = resolved.files[index]
            .uses
            .iter()
            .map(|u| (u.at, u.def))
            .collect();
        // what the path that a node consists of names
        let named = |n: Node<'_>| {
            let path = std::iter::once(n)
                .chain(n.children())
                .find(|n| n.children().any(|c| c.kind() == K::PathSeg))?;
            let last = path.children().filter(|c| c.kind() == K::PathSeg).last()?;
            uses.get(&last.child(K::Ident)?.index()).copied()
        };
        let function = |n: Node<'_>| {
            n.kind() != K::CallExpr
                && matches!(named(n), Some(Def::Item(id)) if sigs.fn_of_item.contains_key(&id))
        };
        for call in source.parsed.tree.all().filter(|n| n.kind() == K::CallExpr) {
            let (Some(callee), Some(args)) = (operand(call), call.child(K::Args)) else {
                continue;
            };
            let Some(Def::Item(id)) = named(callee) else {
                continue;
            };
            if !sigs.fn_of_item.contains_key(&id) {
                continue;
            }
            for (i, arg) in args.children().filter(|c| !c.is_token()).enumerate() {
                let is_option =
                    |n| matches!(named(n), Some(Def::Variant(e, _)) if world.is_lang(e, "option"));
                let given = match (arg.kind() == K::CallExpr, arg.child(K::Args)) {
                    (true, Some(held)) => {
                        operand(arg).is_some_and(is_option)
                            && held.children().filter(|c| !c.is_token()).all(function)
                    }
                    _ => function(arg) || is_option(arg),
                };
                if !given {
                    out.entry((id, i)).or_default().push((index, arg.span()));
                }
            }
        }
    }
    out
}

/// The first part of an expression that is not a token.
fn operand(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| !c.is_token())
}

/// The C type of an integer (`foreign.value`). Standard C has none of 128 bits.
pub fn c_integer(int: IntTy) -> Option<&'static str> {
    Some(match int {
        IntTy::I8 => "int8_t",
        IntTy::I16 => "int16_t",
        IntTy::I32 => "int32_t",
        IntTy::I64 => "int64_t",
        IntTy::Isize => "ptrdiff_t",
        IntTy::U8 => "uint8_t",
        IntTy::U16 => "uint16_t",
        IntTy::U32 => "uint32_t",
        IntTy::U64 => "uint64_t",
        IntTy::Usize => "size_t",
        IntTy::I128 | IntTy::U128 => return None,
    })
}

/// The declaration of a function with these types of its parameters and, last,
/// its result.
fn prototype(types: &[&str], name: &str) -> String {
    let (result, params) = types.split_last().expect("a function has a result");
    format!("extern {result} {name}({});", parameters(params))
}

/// A pointer of this type that points to the function: C rejects it unless the
/// two types are compatible.
fn pointer_to_function(types: &[&str], name: &str, id: u32) -> String {
    let (result, params) = types.split_last().expect("a function has a result");
    format!(
        "static {result} (*const pv_check_{id})({}) = {name};",
        parameters(params)
    )
}

/// The type of a pointer to a function, spelled so that it stands wherever the
/// name of a type does.
fn function_pointer(slots: &[Slot]) -> String {
    let types: Vec<_> = slots.iter().map(|s| s.c.as_str()).collect();
    let (result, params) = types.split_last().expect("a function has a result");
    format!("__typeof__({result} (*)({}))", parameters(params))
}

fn parameters(types: &[&str]) -> String {
    if types.is_empty() {
        "void".into()
    } else {
        types.join(", ")
    }
}

/// The types of a function's parameters and, last, its result, from the C
/// compiler's error about a pointer to a function of another type.
///
/// A type that is only a name says nothing about a callback's parameters. The
/// second list has the types behind the names, where the compiler gives them.
fn header_types(message: &str) -> Option<(Vec<String>, Option<Vec<String>>)> {
    // GCC, then Clang; each gives the type as written and may add the type
    // behind its names
    let (_, actual) = message
        .split_once("from incompatible pointer type ")
        .or_else(|| message.split_once("with an expression of type "))?;
    let mut types = actual
        .split('\'')
        .skip(1)
        .step_by(2)
        .take(2)
        .filter_map(function_type);
    Some((types.next()?, types.next()))
}

/// How the header may declare a function of these types.
fn c_declaration(types: &[String], name: &str) -> String {
    let (result, params) = types.split_last().expect("a function has a result");
    let params: Vec<_> = params.iter().map(String::as_str).collect();
    let space = if result.ends_with('*') { "" } else { " " };
    format!("{result}{space}{name}({})", parameters(&params))
}

/// Splits `R (*)(A, B)` or `R (A, B)`.
fn function_type(text: &str) -> Option<Vec<String>> {
    let inner = text.trim().strip_suffix(')')?;
    let mut depth = 0;
    let open = inner.char_indices().rev().find_map(|(i, c)| {
        match c {
            ')' => depth += 1,
            '(' if depth == 0 => return Some(i),
            '(' => depth -= 1,
            _ => {}
        }
        None
    })?;
    let result = inner[..open].trim_end();
    let result = result.strip_suffix("(*)").unwrap_or(result).trim();
    if result.is_empty() || result.contains('(') {
        return None;
    }
    // GCC writes two spaces before a type that is only a name
    let words = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut types = Vec::new();
    let mut from = 0;
    let list = &inner[open + 1..];
    for (i, c) in list.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                types.push(words(&list[from..i]));
                from = i + 1;
            }
            _ => {}
        }
    }
    types.push(words(&list[from..]));
    if types == ["void"] {
        types.clear();
    }
    types.push(result.into());
    Some(types)
}

impl Callback {
    /// The condition, in C, that a pointer to a function of the type `ty`
    /// matches this one.
    fn matches(&self, ty: &str) -> String {
        let types = function_type(ty).filter(|types| types.len() == self.slots.len());
        let Some(types) = types else {
            return "0".into();
        };
        let slots = self.slots.iter().zip(types);
        let each: Vec<_> = slots
            .map(|(slot, ty)| match &slot.role {
                Role::Callback(callback) => callback.matches(&ty),
                Role::Borrow(matching) => {
                    let any = |ty: &str| {
                        let any = matching.iter();
                        let any = any.map(|c| format!("__builtin_types_compatible_p({ty}, {c})"));
                        any.collect::<Vec<_>>().join(" || ")
                    };
                    // what a type parameter stands for may be behind any
                    // pointer, which keeps its `const` as a `void *`
                    if matching[0].starts_with("void ") {
                        let pointer = format!("__builtin_classify_type(({ty})0) == 5");
                        let seen = any(&format!("__typeof__(1 ? ({ty})0 : (void *)1)"));
                        format!("({pointer} && ({seen}))")
                    } else {
                        format!("({})", any(ty.as_str()))
                    }
                }
                Role::Exact | Role::Length => {
                    format!("__builtin_types_compatible_p({ty}, {})", slot.c)
                }
            })
            .collect();
        each.join(" && ")
    }
}

impl Probe {
    /// The probe that checks functions that borrow against the types that the
    /// header gave them (`foreign.borrow.header`).
    fn second(&self, functions: &[Borrowing]) -> Probe {
        let mut text = self.text[..self.prelude].to_string();
        let mut line = self.include + 1;
        let mut claims = Vec::new();
        let mut claim = |c: String, span: Span, name: &str, claim: Claim| {
            claims.push((line, span, name.to_string(), claim));
            text.push_str(&c);
            text.push('\n');
            line += 1;
        };
        for (i, function) in functions.iter().enumerate() {
            let Borrowing {
                name,
                span,
                slots,
                types,
            } = function;
            let mut whole = Vec::new();
            for (slot, ty) in slots.iter().zip(types) {
                let label = format!("`{ty}` in `{}`", self.header);
                let (matching, why) = match &slot.role {
                    Role::Callback(callback) => {
                        whole.push(ty.as_str());
                        claim(
                            format!("_Static_assert({}, \"borrowed\");", callback.matches(ty)),
                            slot.span,
                            name,
                            Claim::Slot(
                                format!("`{}` does not match `{ty}`", slot.written),
                                label.clone(),
                            ),
                        );
                        if !callback.values.is_empty() {
                            claim(
                                format!(
                                    "_Static_assert(__builtin_types_compatible_p({ty}, {}), \"named\");",
                                    slot.c
                                ),
                                slot.span,
                                name,
                                Claim::Named(callback.values.clone(), label),
                            );
                        }
                        continue;
                    }
                    Role::Exact => {
                        whole.push(slot.c.as_str());
                        continue;
                    }
                    Role::Borrow(matching) => (
                        matching.clone(),
                        format!("`{}` does not match `{ty}`", slot.written),
                    ),
                    Role::Length => (
                        vec![slot.c.clone()],
                        format!("the length of a slice is a `size_t`, and `{name}` takes `{ty}`"),
                    ),
                };
                whole.push(ty);
                let any: Vec<_> = matching
                    .iter()
                    .map(|c| format!("__builtin_types_compatible_p({ty}, {c})"))
                    .collect();
                claim(
                    format!("_Static_assert({}, \"borrowed\");", any.join(" || ")),
                    slot.span,
                    name,
                    Claim::Slot(why, label),
                );
            }
            claim(
                pointer_to_function(&whole, name, i as u32),
                *span,
                name,
                Claim::Whole(c_declaration(types, name)),
            );
        }
        Probe {
            text,
            claims,
            ..self.clone()
        }
    }
}

/// The language items of `std::ffi` and the C types they name.
const C_NAMES: [(&str, &str); 12] = [
    ("c.char", "char"),
    ("c.schar", "signed char"),
    ("c.uchar", "unsigned char"),
    ("c.short", "short"),
    ("c.ushort", "unsigned short"),
    ("c.int", "int"),
    ("c.uint", "unsigned int"),
    ("c.long", "long"),
    ("c.ulong", "unsigned long"),
    ("c.longlong", "long long"),
    ("c.ulonglong", "unsigned long long"),
    ("c.void", "void"),
];

/// The type written in a parameter, field or result.
fn type_node(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| type_node_kind(c.kind()))
}

/// The type a `&` or `&mut` parameter refers to: the C parameter is a
/// pointer to it.
fn unreferenced(n: Node<'_>) -> Node<'_> {
    match n.kind() {
        K::RefType => type_node(n).unwrap_or(n),
        _ => n,
    }
}

/// The one type argument written to a path type (`Ptr<c_char>`).
fn type_argument(n: Node<'_>) -> Option<Node<'_>> {
    let args = n
        .children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .child(K::GenericArgs)
        .or_else(|| n.child(K::GenericArgs))?;
    let mut types = args.children().filter(|c| type_node_kind(c.kind()));
    let first = types.next()?;
    types.next().is_none().then_some(first)
}

fn type_node_kind(k: K) -> bool {
    matches!(
        k,
        K::PathType
            | K::RefType
            | K::TupleType
            | K::ArrayType
            | K::SliceType
            | K::QualifiedType
            | K::FnType
            | K::NeverType
    )
}

/// An integer or `bool` literal, as C writes it.
fn literal(n: Node<'_>, source: &str) -> Option<String> {
    match n.kind() {
        K::PrefixExpr if n.child(K::Minus).is_some() => {
            let inner = n.children().find(|c| !c.is_token())?;
            let value = literal(inner, source)?;
            value.strip_suffix("ULL").map(|v| format!("-{v}LL"))
        }
        K::Lit => {
            let token = n.children().next()?;
            match token.kind() {
                K::True => Some("1".into()),
                K::False => Some("0".into()),
                K::Int => {
                    let digits: String = token.text(source).chars().filter(|c| *c != '_').collect();
                    let (radix, body) = match digits.get(..2) {
                        Some("0x") => (16, &digits[2..]),
                        Some("0o") => (8, &digits[2..]),
                        Some("0b") => (2, &digits[2..]),
                        _ => (10, digits.as_str()),
                    };
                    let end = body
                        .find(|c: char| !c.is_digit(radix))
                        .unwrap_or(body.len());
                    let value = u64::from_str_radix(&body[..end], radix).ok()?;
                    Some(format!("{value}ULL"))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The host's C compiler, `$CC` or else `cc`, run in `scratch`, with
/// `dir` searched for quoted headers first.
pub fn host_compiler(scratch: &Path, dir: Option<&Path>) -> Command {
    let mut c = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
    c.current_dir(scratch);
    if let Some(dir) = dir {
        c.arg("-iquote").arg(dir);
    }
    c
}

/// Check every probe, each with a C compiler from `compiler`: given the
/// scratch directory the probe is written to and the importing file's
/// directory, it gives a command that runs in the scratch directory and
/// searches that directory for quoted headers first. The diagnostics are
/// each reported in the file of its import block; an error is the reason
/// a probe could not be run at all.
pub fn check<C>(probes: &[Probe], compiler: C) -> Result<Vec<(usize, Diagnostic)>, String>
where
    C: Fn(&Path, Option<&Path>) -> Result<Command, String> + Sync,
{
    let probes: Vec<_> = probes.iter().collect();
    let results = collect(&probes, |probe| run(probe, &compiler, |_| ()));
    let mut out = Vec::new();
    for result in results {
        out.extend(result?);
    }
    Ok(out)
}

/// What `f` gives for each probe, all at the same time.
fn collect<T: Send>(probes: &[&Probe], f: impl Fn(&Probe) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|scope| {
        let threads = probes.iter().map(|&probe| scope.spawn(move || f(probe)));
        let threads: Vec<_> = threads.collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// `accepted` sees the scratch directory of a probe that has no errors.
fn run<C>(
    probe: &Probe,
    compiler: &C,
    accepted: impl FnOnce(&Path),
) -> Result<Vec<(usize, Diagnostic)>, String>
where
    C: Fn(&Path, Option<&Path>) -> Result<Command, String>,
{
    let scratch = std::env::temp_dir().join(format!(
        "proverb-header-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let io = |e: std::io::Error| {
        format!(
            "cannot write the C header probe in {}: {e}",
            scratch.display()
        )
    };
    std::fs::create_dir_all(&scratch).map_err(io)?;
    let attempt = |probe: &Probe, borrowing: &mut Vec<_>| {
        std::fs::write(scratch.join("probe.c"), &probe.text).map_err(io)?;
        let mut command = compiler(&scratch, probe.dir.as_deref())?;
        command.args([
            "-std=c11",
            "-fsyntax-only",
            "-fdiagnostics-color=never",
            "-Werror=incompatible-pointer-types",
            "probe.c",
        ]);
        // the text of an error is read below
        command.env("LC_ALL", "C");
        let output = match command.output() {
            Ok(output) => output,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(vec![(
                    probe.file,
                    Diagnostic::new(
                        HEADER_UNAVAILABLE,
                        format!("no C compiler to check `{}` with", probe.header),
                        probe.span,
                        "checking this import needs the target's C compiler",
                    )
                    .help("install a C compiler, or name one with the CC environment variable"),
                )]);
            }
            Err(e) => {
                return Err(format!(
                    "cannot start the C header check: {e}. Command: {command:?}"
                ));
            }
        };
        if output.status.success() {
            return Ok(vec![]);
        }
        let stderr = String::from_utf8_lossy(&output.stderr);
        Ok(diagnostics(probe, &stderr, borrowing))
    };
    let mut borrowing = Vec::new();
    let result = attempt(probe, &mut borrowing).and_then(|mut found: Vec<_>| {
        if !borrowing.is_empty() {
            found.extend(attempt(&probe.second(&borrowing), &mut Vec::new())?);
            found.sort_by_key(|(file, d): &(usize, Diagnostic)| (*file, d.primary.span.start));
        }
        if found.is_empty() {
            accepted(&scratch);
        }
        Ok(found)
    });
    let _ = std::fs::remove_dir_all(&scratch);
    result
}

/// The compiler's errors, each at the declaration its probe line states.
/// Functions that borrow and have another type in the header go to `borrowing`
/// with that type: only `Probe::second` tells whether it matches.
fn diagnostics(
    probe: &Probe,
    stderr: &str,
    borrowing: &mut Vec<Borrowing>,
) -> Vec<(usize, Diagnostic)> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut wrong = std::collections::HashSet::new();
    let mut elsewhere = None;
    for line in stderr.lines() {
        let Some((_, message)) = line
            .split_once(": fatal error: ")
            .or_else(|| line.split_once(": error: "))
        else {
            continue;
        };
        let at = line
            .strip_prefix("probe.c:")
            .and_then(|rest| rest.split(':').next())
            .and_then(|n| n.parse::<u32>().ok());
        let Some(at) = at else {
            // an error inside the header, or a header it includes
            elsewhere.get_or_insert_with(|| line.to_string());
            continue;
        };
        if at == probe.include {
            out.push((
                probe.file,
                Diagnostic::new(
                    HEADER_UNAVAILABLE,
                    format!("cannot read the C header `{}`", probe.header),
                    probe.span,
                    "not next to this file or on the C compiler's include path",
                )
                .help(format!("the C compiler reports: {message}")),
            ));
            return out;
        }
        let Some((_, span, name, claim)) = probe.claims.iter().find(|c| c.0 == at) else {
            elsewhere.get_or_insert_with(|| line.to_string());
            continue;
        };
        if !seen.insert(at) {
            continue;
        }
        let header = &probe.header;
        let mut help = format!("the C compiler reports: {message}");
        match claim {
            Claim::Whole(actual) => help = format!("`{header}` has `{actual}`"),
            Claim::Borrows(slots) => {
                if let Some((mut types, behind)) = header_types(message) {
                    if types.len() == slots.len() {
                        for (i, slot) in slots.iter().enumerate() {
                            if matches!(slot.role, Role::Callback(_))
                                && function_type(&types[i]).is_none()
                                && let Some(ty) = behind.as_ref().and_then(|b| b.get(i))
                            {
                                types[i].clone_from(ty);
                            }
                        }
                        borrowing.push(Borrowing {
                            name: name.clone(),
                            span: *span,
                            slots: slots.clone(),
                            types,
                        });
                        continue;
                    }
                    help = format!("`{header}` has `{}`", c_declaration(&types, name));
                }
            }
            _ => {}
        }
        if let Claim::Named(values, label) = claim {
            for &(file, at) in values {
                let text = format!("this argument does not have the C type that `{name}` takes");
                out.push((
                    file,
                    Diagnostic::new(HEADER_MISMATCH, text, at, "may be any function")
                        .note(format!("it is {label}"))
                        .help("pass the name of a function, `Some` of one, or `None`"),
                ));
            }
            continue;
        }
        let (code, text, label) = match claim {
            Claim::Named(..) => unreachable!("reported above"),
            Claim::Slot(why, label) => {
                wrong.insert(name);
                (HEADER_MISMATCH, why.clone(), label.as_str())
            }
            // said about one of its parameters already
            Claim::Whole(_) if wrong.contains(name) => continue,
            Claim::Prototype | Claim::Whole(_) | Claim::Borrows(_) => (
                HEADER_MISMATCH,
                format!("`{name}` does not have this prototype in `{header}`"),
                "declared here",
            ),
            Claim::Macro => (
                proverb_elab::codes::NOT_YET,
                format!("the compiler cannot call the C macro `{name}` yet"),
                "a macro in the header",
            ),
            Claim::Size => (
                HEADER_MISMATCH,
                format!("`struct {name}` has another size or alignment in `{header}`"),
                "declared here",
            ),
            Claim::Field => (
                HEADER_MISMATCH,
                format!("field `{name}` has another offset or type in `{header}`"),
                "declared here",
            ),
            Claim::Value => (
                HEADER_MISMATCH,
                format!("`{name}` has another value in `{header}`"),
                "declared here",
            ),
            Claim::Model => (
                HEADER_MISMATCH,
                "the target's C compiler does not agree with the target on the sign of `char` or the width of `long`".to_string(),
                "checked with this header",
            ),
        };
        let d = Diagnostic::new(code, text, *span, label);
        let d = match claim {
            Claim::Macro => d,
            _ if message.contains("static assert") => d,
            _ => d.help(help),
        };
        out.push((probe.file, d));
    }
    if out.is_empty() && borrowing.is_empty() {
        let detail = elsewhere.unwrap_or_else(|| stderr.trim().to_string());
        out.push((
            probe.file,
            Diagnostic::new(
                HEADER_UNAVAILABLE,
                format!("the C header `{}` does not compile", probe.header),
                probe.span,
                "this header",
            )
            .help(format!("the C compiler reports: {detail}")),
        ));
    }
    out
}

/// Each trusted function of an import block, by its program path, with
/// the C function it is: a build calls that symbol, and linking finds it.
pub fn imports(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    concerns: &[&Concern],
) -> Vec<(String, String)> {
    let world = &resolved.world;
    let items = importing(resolved, concerns);
    let mut out = Vec::new();
    for (index, concern) in concerns.iter().enumerate() {
        let file = FileId(index as u32);
        if world.beside_std(file) {
            continue;
        }
        let tree = &world.file(file).parsed.tree;
        let lists = concern.blocks.iter().map(|&at| tree.node(at));
        for decl in lists
            .filter_map(|block| block.child(K::ItemList))
            .flat_map(|l| l.children())
        {
            if decl.kind() != K::FnItem || decl.child(K::TrustedNote).is_none() {
                continue;
            }
            if let Some(id) = items.get(&(file.0, decl.index()))
                && let Some(f) = sigs.fn_of_item.get(id)
                && !sigs.fns[f.0 as usize].logic
            {
                out.push((
                    proverb_types::typed_out::fn_path(resolved, sigs, *f),
                    world.item(*id).name.clone(),
                ));
            }
        }
    }
    out
}
