//! Structural admission for defined extern functions and explicitly extern types.
use crate::births::sees_fields;
use crate::codes;
use crate::items::{AdtKind, AdtSig, FnSig, GenericKind, Mode, Reader, Sigs};
use crate::ty::{FastMap, Kind, Std, Ty};
use proverb_resolve::{FileId, ItemId, World};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};
use std::collections::BTreeMap;

fn fail(code: proverb_syntax::Code, name: &str, span: Span, why: String) -> Diagnostic {
    let d = Diagnostic::new(
        code,
        format!("`{name}` cannot have an extern interface"),
        span,
        why,
    );
    if code == codes::FOREIGN_TYPE {
        d.note("extern type declarations are validated even when private or unused")
            .help("remove `extern`, or use a nonempty Copy and Discard struct, or an enum with `#[repr(u8)]`, whose fields are plain values")
    } else {
        d.note("the rule applies to every defined extern function; no validation checks are inserted")
            .help("C passes plain values, `extern` structs, `Foreign`, `Box`, an `Option` of either or of a `Ptr`, borrows and slices of plain values, `&str`, `&CStr`, `extern fn` pointers, and other structs and enums behind `&` or `&mut`; establish required facts inside the boundary function")
    }
}
pub(crate) struct Values<'a> {
    reader: Reader<'a>,
    sigs: &'a Sigs,
    // Visiting (None), or the cached first obstruction for the type.
    seen: FastMap<ItemId, Option<Result<(), String>>>,
    objects: bool,
}
impl<'a> Values<'a> {
    pub(crate) fn new(reader: Reader<'a>, sigs: &'a Sigs) -> Self {
        let mut this = Self {
            reader,
            sigs,
            seen: FastMap::default(),
            objects: sigs.adts.values().any(|d| d.foreign_object),
        };
        // Analyze requested extern layouts and their dependencies once before
        // parallel body checking. Ordinary types need no eager error allocation.
        // In a set order, to make the first reported cycle deterministic.
        debug_assert!(
            sigs.adts.iter().filter(|(_, d)| d.foreign).count() == sigs.foreign_adts.len()
                && (sigs.foreign_adts.iter()).all(|id| sigs.adts[id].foreign),
            "the extern types are listed"
        );
        for &id in &sigs.foreign_adts {
            let _ = this.adt(id);
        }
        this
    }
    /// Each extern layout worked out before any body, with its answer
    /// (`Dep::Derived(2)`).
    pub(crate) fn layouts(&self) -> impl Iterator<Item = (ItemId, Option<&Result<(), String>>)> {
        self.seen.iter().map(|(id, r)| (*id, r.as_ref()))
    }
    /// Whether the program declares a foreign object (`foreign.object`). A
    /// body that has one names its declaration, and depends on that: so this
    /// answer, which only saves work, is not recorded.
    pub(crate) fn objects(&self) -> bool {
        self.objects
    }
    fn cached_adt(&self, id: ItemId) -> Result<(), String> {
        // worked out before any body, over every extern type's fields
        crate::record::record(crate::record::Dep::Derived(2));
        self.seen
            .get(&id)
            .and_then(|r| r.as_ref())
            .cloned()
            .unwrap_or_else(|| {
                Err(match self.sigs.adts.get(&id) {
                    Some(d) if !d.foreign => undeclared(&d.name),
                    _ => "unknown type".into(),
                })
            })
    }
    /// `foreign.value`: a value that crosses as itself.
    fn cached_value(&self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Adt(id, _) => self.cached_adt(id),
            _ => self.scalar(t),
        }
    }
    fn value(&mut self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Adt(id, _) => self.adt(id),
            Kind::FnPtr(..) => self.handed(t).and_then(|()| self.scalar(t)),
            _ => self.scalar(t),
        }
    }
    /// Work out the extern layouts that a function pointer's own type hands over
    /// by value or in a slice, before `crosses_unnamed` asks for them.
    fn handed(&mut self, t: Ty) -> Result<(), String> {
        let sigs = self.sigs;
        match sigs.interner.global_kind(t) {
            Kind::Adt(id, args) if self.reader.resolved().world.is_lang(id, "option") => {
                self.handed(sigs.interner.global_list(args)[0])
            }
            Kind::Adt(id, _) if sigs.adts.get(&id).is_some_and(|d| d.foreign) => self.adt(id),
            Kind::Lent(lent, _) if let Kind::Slice(e) = sigs.interner.global_kind(lent) => {
                self.handed(e)
            }
            Kind::FnPtr(params, ret, true) => {
                let mut parts = sigs.interner.global_list(params).iter().chain([&ret]);
                parts.try_for_each(|part| self.handed(*part))
            }
            _ => Ok(()),
        }
    }
    fn phantom(&self, t: Ty) -> bool {
        let Kind::Adt(id, _) = self.sigs.interner.global_kind(t) else {
            return false;
        };
        self.sigs.adts.get(&id).is_some_and(|d| d.phantom)
    }
    /// Standard C has no 128-bit integer. A pointer is an address and no
    /// right, whatever it points to.
    fn scalar(&self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Int(i) if i.bits(self.sigs.target) <= 64 => Ok(()),
            Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Std(Std::Ptr, _) => Ok(()),
            Kind::FnPtr(_, _, true) => self.crosses_unnamed(Mode::Val, t),
            // a right beside a value (`foreign.result.right`)
            Kind::Tuple(parts)
                if let Some(right) = (self.sigs.interner.global_list(parts).iter())
                    .find(|part| self.phantom(**part)) =>
            {
                Err(format!("foreign code cannot hold `{}`", self.show(*right)))
            }
            _ => Err(format!("`{}` cannot cross to foreign code", self.show(t))),
        }
    }
    fn show(&self, t: Ty) -> String {
        crate::show(&self.reader, self.sigs, &[], t)
    }
    /// What a callback takes or returns, where C has a `void *` for a borrow, a
    /// `Box` or a `Foreign`, whatever it points to (`foreign.callback.type`).
    fn crosses_unnamed(&self, mode: Mode, t: Ty) -> Result<(), String> {
        let interner = &self.sigs.interner;
        let held = match interner.global_kind(t) {
            Kind::Adt(id, args)
                if mode == Mode::Val && self.reader.resolved().world.is_lang(id, "option") =>
            {
                interner.global_list(args)[0]
            }
            _ => t,
        };
        match (mode, interner.global_kind(held)) {
            // an address and nothing of what lies there
            (Mode::Val, Kind::Adt(id, _)) if Some(id) == self.sigs.box_adt => return Ok(()),
            (Mode::Val, Kind::FnPtr(params, ret, true)) => {
                for &p in interner.global_list(params) {
                    // what the callback needs, which C doesn't see
                    // (`foreign.callback.pointer`)
                    if let Kind::Entry(t, false) = interner.global_kind(p) {
                        let (mode, t) = match interner.global_kind(t) {
                            Kind::Lent(t, true) => (Mode::Mut, t),
                            Kind::Lent(t, false) => (Mode::Shr, t),
                            _ => (Mode::Val, t),
                        };
                        if !self.phantom(t) {
                            self.right(mode, t)?;
                        }
                        continue;
                    }
                    let (mode, p) = match interner.global_kind(p) {
                        Kind::Lent(p, true) => (Mode::Mut, p),
                        Kind::Lent(p, false) => (Mode::Shr, p),
                        _ => (Mode::Val, p),
                    };
                    self.crosses_unnamed(mode, p)?;
                }
                return match self.unit(ret) {
                    true => Ok(()),
                    false => self.crosses_unnamed(Mode::Val, ret),
                };
            }
            (Mode::Val, Kind::Param(_)) => {
                return Err("a type parameter crosses only behind a pointer".into());
            }
            (Mode::Shr | Mode::Mut, Kind::Param(_) | Kind::Tuple(_) | Kind::Array(..)) => {
                return Ok(());
            }
            (Mode::Shr | Mode::Mut, Kind::Adt(id, _))
                if !self.c_text(t)
                    && self
                        .sigs
                        .adts
                        .get(&id)
                        .is_some_and(|d| !d.phantom && !d.logical && d.kind != AdtKind::Union) =>
            {
                return Ok(());
            }
            _ => {}
        }
        self.crosses(mode, t)
    }
    /// What crosses in a mode, as a parameter (`foreign.borrow`) or a result
    /// (`foreign.borrow.result`), and `foreign.value.phantom` in every mode.
    fn crosses(&self, mode: Mode, t: Ty) -> Result<(), String> {
        let interner = &self.sigs.interner;
        let kind = interner.global_kind(t);
        if let Kind::Adt(id, _) = kind
            && let Some(d) = self.sigs.adts.get(&id)
            && d.phantom
        {
            return Err(format!(
                "`{}` has no counterpart in C; list it in `needs`",
                d.name
            ));
        }
        match (mode, kind) {
            // text as C writes it (`foreign.borrow.text`)
            (Mode::Mut, _) if self.c_text(t) => Err("a `CStr` crosses only behind `&`".into()),
            // one pointer, null for `None`
            (Mode::Val, Kind::Adt(id, args))
                if self.reader.resolved().world.is_lang(id, "option")
                    && let [held] = interner.global_list(args)
                    && self.pointer(*held) =>
            {
                self.crosses(mode, *held)
            }
            // nothing is said about how one lies in memory (`foreign.result`)
            (_, Kind::Adt(id, _)) if self.tagged(id).is_some() => Err(format!(
                "`{}` crosses only as a result, and only an `Option` of a `Ptr`, a `Box` or a `Foreign` is one pointer in C",
                self.show(t)
            )),
            // the pointer that it holds (`foreign.own.cross`)
            (Mode::Val, Kind::Adt(id, args)) if Some(id) == self.sigs.box_adt => {
                self.boxed(interner.global_list(args)[0])
            }
            (Mode::Val, Kind::Adt(id, args)) => match self.sigs.adts.get(&id) {
                Some(d) if object(d) => Err(format!(
                    "`{}` crosses only behind a pointer: it is not declared `extern`",
                    d.name
                )),
                // the pointer that it holds (`foreign.own.cross`)
                _ if Some(id) == self.sigs.foreign_adt => {
                    match self.c_text(interner.global_list(args)[0]) {
                        true => Err("a `CStr` crosses only behind `&`".into()),
                        false => Ok(()),
                    }
                }
                _ => self.cached_adt(id),
            },
            (Mode::Val, _) => self.cached_value(t),
            (Mode::Shr, Kind::Str) => Ok(()),
            (Mode::Mut, Kind::Str) => Err("a text crosses only behind `&`".into()),
            (_, Kind::Slice(e)) => self.cached_value(e).map_err(|_| {
                format!(
                    "the elements of a slice that crosses are plain values, and `{}` is not one",
                    self.show(e)
                )
            }),
            (_, Kind::Adt(id, _)) => match self.sigs.adts.get(&id) {
                Some(d) if object(d) => Ok(()),
                Some(d) if !d.foreign && !d.logical && d.kind != AdtKind::Union => {
                    Err(format!("`{}` has no name in C", self.show(t)))
                }
                _ => self.cached_adt(id),
            },
            _ => self.cached_value(t),
        }
    }
    /// std's `CStr`.
    fn c_text(&self, t: Ty) -> bool {
        c_text(self.reader.resolved(), self.sigs, t)
    }
    /// What crosses as a result: also an `Option` or a `Result` that is not one
    /// pointer, as a struct (`foreign.result`).
    fn returns(&self, mode: Mode, t: Ty) -> Result<(), String> {
        if mode == Mode::Val
            && let Some(payloads) = self.as_struct(t)
        {
            return payloads
                .into_iter()
                .filter(|(_, held)| !self.unit(*held))
                .try_for_each(|(_, held)| self.returns(mode, held));
        }
        self.crosses(mode, t)
    }
    fn unit(&self, t: Ty) -> bool {
        let interner = &self.sigs.interner;
        matches!(interner.global_kind(t), Kind::Tuple(l) if interner.global_list(l).is_empty())
    }
    /// The names of an enum whose value foreign code gets as a struct: its own
    /// and those of the members, one for each type argument.
    fn tagged(&self, id: ItemId) -> Option<(&'static str, &'static [&'static str])> {
        let world = &self.reader.resolved().world;
        if world.is_lang(id, "option") {
            Some(("Option", &["some"]))
        } else if world.is_lang(id, "result") {
            Some(("Result", &["ok", "err"]))
        } else {
            None
        }
    }
    /// The payloads of `t`, each with its member's name, if foreign code gets a
    /// struct of a tag and a union for a result of this type (`foreign.result`).
    fn as_struct(&self, t: Ty) -> Option<Vec<(&'static str, Ty)>> {
        let Kind::Adt(id, args) = self.sigs.interner.global_kind(t) else {
            return None;
        };
        let (name, members) = self.tagged(id)?;
        let args = self.sigs.interner.global_list(args);
        if name == "Option" && self.pointer(args[0]) {
            return None;
        }
        Some(members.iter().copied().zip(args.iter().copied()).collect())
    }
    /// A type of which one pointer that is not null is all that runs.
    fn pointer(&self, t: Ty) -> bool {
        match self.sigs.interner.global_kind(t) {
            Kind::Std(Std::Ptr, _) | Kind::FnPtr(_, _, true) => true,
            Kind::Adt(id, _) => [self.sigs.foreign_adt, self.sigs.box_adt].contains(&Some(id)),
            _ => false,
        }
    }
    /// What a `Box` that crosses may hold: an object, whose name C knows, or a
    /// plain value.
    fn boxed(&self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Adt(id, _) => match self.sigs.adts.get(&id) {
                Some(d) if object(d) => Ok(()),
                Some(d) if !d.foreign => Err(format!("`{}` has no name in C", self.show(t))),
                _ => self.cached_adt(id),
            },
            _ => self.cached_value(t),
        }
    }
    /// A type that has a name of its own in C: a plain value or an object.
    fn named(&self, t: Ty) -> bool {
        self.boxed(t).is_ok()
    }
    /// What the generated header calls a plain value's type inside a longer
    /// name, and what tells it from another type of that name
    /// (`foreign.names`).
    fn c_name(&self, t: Ty) -> (String, String) {
        let join = |name: &str, parts: &[Ty]| {
            let mut out = (name.to_string(), name.to_string());
            for part in parts {
                let (name, which) = self.c_name(*part);
                out.0.push_str(&format!("_{name}"));
                out.1.push_str(&format!("_{which}"));
            }
            out
        };
        // C sees a `void *` where the target has no C type
        let behind = |name: &str, target, named| match named {
            true => join(name, &[target]),
            false => (format!("{name}_void"), format!("{name}_void")),
        };
        let interner = &self.sigs.interner;
        match interner.global_kind(t) {
            _ if self.unit(t) => ("unit".into(), "unit".into()),
            Kind::Adt(id, args) if let Some((name, _)) = self.tagged(id) => {
                join(name, interner.global_list(args))
            }
            Kind::Adt(id, args) if Some(id) == self.sigs.foreign_adt => {
                join("Foreign", interner.global_list(args))
            }
            // the allocator is no part of the name, so two of them clash
            Kind::Adt(id, args) if Some(id) == self.sigs.box_adt => {
                let args = interner.global_list(args);
                let (name, which) = behind("Box", args[0], self.named(args[0]));
                (name, format!("{which} {}", join("", &args[1..]).1))
            }
            Kind::Std(Std::Ptr, args) => {
                let target = interner.global_list(args)[0];
                behind("Ptr", target, self.cached_value(target).is_ok())
            }
            Kind::FnPtr(params, ret, _) => {
                let mut parts = interner.global_list(params).to_vec();
                parts.push(ret);
                join("Fn", &parts)
            }
            Kind::Lent(lent, exclusive) => {
                let mode = if exclusive { Mode::Mut } else { Mode::Shr };
                self.view(mode, lent).unwrap_or_else(|| {
                    let name = if exclusive { "RefMut" } else { "Ref" };
                    behind(name, lent, self.named(lent))
                })
            }
            Kind::Adt(id, _) => {
                let name = self.sigs.adts.get(&id).map_or("", |d| &d.name);
                (name.into(), format!("{name}#{}", id.0))
            }
            _ => (self.show(t), self.show(t)),
        }
    }
    /// The name of the struct that holds a borrowed slice or text as a result
    /// (`foreign.borrow.result`, `foreign.names`).
    fn view(&self, mode: Mode, t: Ty) -> Option<(String, String)> {
        match self.sigs.interner.global_kind(t) {
            Kind::Str if mode != Mode::Val => Some(("Str".into(), "Str".into())),
            Kind::Slice(e) if mode != Mode::Val => {
                let slice = if mode == Mode::Mut {
                    "SliceMut"
                } else {
                    "Slice"
                };
                let (name, which) = self.c_name(e);
                Some((format!("{slice}_{name}"), format!("{slice}_{which}")))
            }
            _ => None,
        }
    }
    fn lang(&self, t: Ty, name: &str) -> bool {
        matches!(self.sigs.interner.global_kind(t), Kind::Adt(id, _)
            if self.reader.resolved().world.is_lang(id, name))
    }
    /// Whether the type names the parameter `i`, in any of its arguments.
    fn names(&self, t: Ty, i: u32) -> bool {
        let types = &self.sigs.interner;
        let any = |l| types.global_list(l).iter().any(|&t| self.names(t, i));
        match types.global_kind(t) {
            Kind::Param(j) => i == j,
            Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Tuple(l) => any(l),
            Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) => self.names(t, i),
            Kind::FnPtr(l, t, _) => any(l) || self.names(t, i),
            _ => false,
        }
    }
    /// `foreign.roots`: foreign code lends an entry of `needs`, or the call
    /// brings a new one. It lends the thread's `Current` and `Suspend` too.
    fn right(&self, mode: Mode, t: Ty) -> Result<(), String> {
        if self.lang(t, "current") {
            return match mode {
                Mode::Shr => Ok(()),
                _ => Err("a `Current` is only lent, with `&`".into()),
            };
        }
        if self.lang(t, "suspend") {
            return match mode {
                Mode::Mut => Ok(()),
                _ => Err("a defined extern function borrows `Suspend` with `&mut`".into()),
            };
        }
        let root = matches!(self.sigs.interner.global_kind(t), Kind::Adt(id, _)
            if roots(&self.reader, self.sigs).any(|(root, _)| root == id));
        if !root {
            return Err(format!(
                "foreign code can lend only roots, and `{}` is not one",
                self.show(t)
            ));
        }
        if mode == Mode::Mut {
            return Err(
                "a defined extern function borrows a root with `&`, or takes one by value".into(),
            );
        }
        Ok(())
    }
    fn adt(&mut self, id: ItemId) -> Result<(), String> {
        if let Some(r) = self.seen.get(&id) {
            return r
                .clone()
                .unwrap_or_else(|| Err("recursive value layout".into()));
        }
        let Some(d) = self.sigs.adts.get(&id) else {
            return Err("unknown type".into());
        };
        self.seen.insert(id, None);
        let result = (|| {
            if !d.foreign {
                return Err(undeclared(&d.name));
            }
            if d.kind == AdtKind::Union {
                return Err("a union has no form that crosses".into());
            }
            if !d.generics.is_empty() || d.logical {
                return Err("extern types cannot be generic or logical".into());
            }
            if !d.copy || d.not_discard {
                return Err("extern types must be Copy and Discard".into());
            }
            if d.kind == AdtKind::Enum {
                if d.tag.is_none() {
                    return Err(
                        "an `extern enum` names the type of its tag with `repr`, as in `#[repr(u8)]`"
                            .into(),
                    );
                }
                for v in &d.variants {
                    for t in &v.payload {
                        self.value(*t)
                            .map_err(|why| format!("variant `{}`: {why}", v.name))?;
                    }
                }
                return Ok(());
            }
            if d.fields.is_empty() {
                return Err("empty extern layouts are not supported yet".into());
            }
            for f in &d.fields {
                if f.logical {
                    return Err(format!("field `{}` is logical", f.name));
                }
                self.value(f.ty)
                    .map_err(|why| format!("field `{}`: {why}", f.name))?;
            }
            Ok(())
        })();
        self.seen.insert(id, Some(result.clone()));
        result
    }
}
fn undeclared(name: &str) -> String {
    format!("`{name}` cannot cross to foreign code by value: it is not declared `extern`")
}
/// The type of a Proverb object (`foreign.object`): C holds a pointer to one,
/// calls it `struct Name` and never looks inside. A type with parameters has
/// no name in C.
fn object(d: &AdtSig) -> bool {
    matches!(d.kind, AdtKind::Struct | AdtKind::Enum)
        && !d.foreign
        && !d.logical
        && !d.phantom
        && d.generics.is_empty()
        && (d.foreign_object || d.indices.is_empty())
}
/// The root permissions (`perm.root`) that the program's `std` declares.
fn roots<'a>(
    reader: &'a Reader<'_>,
    sigs: &'a Sigs,
) -> impl Iterator<Item = (ItemId, &'a crate::AdtSig)> {
    let world = &reader.resolved().world;
    [
        "root.abort",
        "root.heap",
        "root.globals",
        "root.spawn",
        "root.deadlock",
    ]
    .into_iter()
    .filter_map(|lang| world.lang_item(lang))
    .filter_map(|id| Some((id, sigs.adts.get(&id)?)))
}
fn proof_gives(n: Node<'_>) -> bool {
    n.children()
        .filter(|x| x.kind() == K::ContractItem)
        .all(|x| x.proof_annotation().is_some())
}
pub(crate) fn function(reader: &Reader<'_>, values: &Values<'_>, f: &FnSig) -> Option<Diagnostic> {
    let sigs = values.sigs;
    let decl = reader.node(f.file, f.node);
    let keyword = decl.child(K::Extern)?;
    let result: Result<(), (Span, String)> = (|| {
        for kind in [K::Needs, K::Gives] {
            if let Some(contract) = decl.child(kind)
                && contract.child(K::Elided).is_some()
            {
                return Err((
                    contract.span(),
                    "extern contracts cannot contain `..`".into(),
                ));
            }
        }
        if f.logic {
            return Err((
                keyword.span(),
                "logical functions have no runtime C ABI".into(),
            ));
        }
        // only a function that C knows by name has a signature in the header
        let exported = decl
            .child(K::Vis)
            .is_some_and(|v| v.child(K::LParen).is_none());
        // a thread's id says nothing at run time (`foreign.thread.current`)
        let thread_id = |i: usize| {
            let world = &values.reader.resolved().world;
            let g = &f.generics[i];
            (g.opaque_index).is_some_and(|id| world.is_lang(id, "thread_id"))
                || matches!(f.logical_tys.get(i).copied().flatten(), Some(t) if values.lang(t, "thread_id"))
        };
        for (i, g) in f.generics.iter().enumerate() {
            let why = match g.kind {
                GenericKind::Logical if thread_id(i) => continue,
                GenericKind::Logical => {
                    "an exported function has no logical parameters but of the type `ThreadId`"
                }
                GenericKind::Type if !exported => continue,
                GenericKind::Const if !exported => "an extern function has no const parameters",
                _ => "an exported function has no type parameters",
            };
            return Err((keyword.span(), why.into()));
        }
        let crosses = |mode, t| match exported {
            true => values.crosses(mode, t),
            false => values.crosses_unnamed(mode, t),
        };
        let mut lent = vec![];
        let mut current = false;
        for need in &f.needs {
            let entry = need.permission.map(|i| &f.contract_tys[i]);
            let Some(entry) = entry else {
                return Err((
                    need.span,
                    "foreign code cannot give a proof, so test the condition in the body".into(),
                ));
            };
            values
                .right(entry.mode, entry.ty)
                .map_err(|why| (need.span, why))?;
            if values.lang(entry.ty, "current") && std::mem::replace(&mut current, true) {
                return Err((
                    need.span,
                    "a call runs on one thread, so it borrows one `Current`".into(),
                ));
            }
            if lent.contains(&entry.ty) {
                return Err((need.span, "each root is listed at most once".into()));
            }
            lent.push(entry.ty);
        }
        for (i, g) in f.generics.iter().enumerate() {
            if exported && thread_id(i) {
                let named = |t: Ty| values.names(t, i as u32);
                let entries = (f.needs.iter()).filter_map(|n| n.permission);
                if !f.params.iter().any(|p| named(p.ty))
                    && !entries.into_iter().any(|e| named(f.contract_tys[e].ty))
                {
                    return Err((
                        keyword.span(),
                        format!(
                            "no parameter and no `Current` says which thread `{}` is",
                            g.name
                        ),
                    ));
                }
            }
        }
        if let Some(n) = decl.child(K::Gives)
            && !proof_gives(n)
        {
            return Err((
                n.span(),
                "only pure propositions may be returned in gives".into(),
            ));
        }
        if let Some((mode, _)) = f.receiver {
            let Some(owner) = f.owner else {
                return Err((
                    keyword.span(),
                    "extern receiver has no concrete admitted type".into(),
                ));
            };
            crosses(mode, sigs.impls[owner.0 as usize].self_ty)
                .map_err(|why| (keyword.span(), format!("receiver: {why}")))?;
        }
        for a in &f.params {
            crosses(a.mode, a.ty)
                .map_err(|why| (a.span, format!("parameter `{}`: {why}", a.name)))?;
        }
        let unit = values.unit(f.ret);
        if f.has_borrowed_gives() || !f.ret_places.is_empty() {
            return Err((
                f.ret_span.unwrap_or(f.name_span),
                "an extern function returns at most one borrow".into(),
            ));
        }
        if !unit || f.ret_mode != Mode::Val {
            let returned = match values.as_struct(f.ret) {
                Some(_) => values.returns(f.ret_mode, f.ret),
                None => crosses(f.ret_mode, f.ret),
            };
            returned
                .map_err(|why| (f.ret_span.unwrap_or(f.name_span), format!("result: {why}")))?;
        }
        Ok(())
    })();
    result.err().map(|(span, why)| {
        let d = fail(codes::FOREIGN_ENTRY, &f.name, span, why);
        if span == keyword.span() {
            d
        } else {
            d.also(keyword.span(), "C ABI requested here")
        }
    })
}
pub(crate) fn types(reader: &Reader<'_>, values: &Values<'_>) -> Vec<(FileId, Diagnostic)> {
    let sigs = values.sigs;
    let mut out = Vec::new();
    let mut adts: Vec<_> = sigs.adts.values().filter(|a| a.foreign).collect();
    adts.sort_by_key(|a| a.item.0);
    for a in adts {
        if let Err(why) = values.cached_adt(a.item) {
            let item = reader.resolved().world.item(a.item);
            out.push((
                a.file,
                fail(codes::FOREIGN_TYPE, &a.name, item.name_span, why),
            ));
        }
    }
    for (_, item) in reader.resolved().world.items.iter() {
        if matches!(
            item.kind,
            proverb_resolve::ItemKind::Perm | proverb_resolve::ItemKind::Prop
        ) && reader.node(item.file, item.node).child(K::Extern).is_some()
        {
            out.push((
                item.file,
                fail(
                    codes::FOREIGN_TYPE,
                    &item.name,
                    item.name_span,
                    "logical declarations have no extern value representation".into(),
                ),
            ));
        }
    }
    // Aliases are transparent. An extern alias requests validation and may
    // publish a spelling, but cannot turn an unqualified target into extern.
    let mut aliases: Vec<_> = sigs.aliases.iter().collect();
    aliases.sort_by_key(|(id, _)| id.0);
    for (id, (file, node)) in aliases {
        let decl = reader.node(*file, *node);
        if decl.child(K::Extern).is_none() {
            continue;
        }
        let item = reader.resolved().world.item(*id);
        let why = if decl.child(K::Generics).is_some() {
            Some("extern aliases cannot be generic".to_string())
        } else if let Some(ty) = sigs.foreign_aliases.get(id) {
            values.cached_value(*ty).err()
        } else {
            Some("alias target has no admitted extern value representation".into())
        };
        if let Some(why) = why {
            out.push((
                *file,
                fail(codes::FOREIGN_TYPE, &item.name, item.name_span, why),
            ));
        }
    }
    out.extend(names(reader, values));
    out
}

/// Whether `t` is std's `CStr`, text that C calls a `const char *`
/// (`foreign.borrow.text`).
pub fn c_text(resolved: &proverb_resolve::Resolved, sigs: &Sigs, t: Ty) -> bool {
    matches!(sigs.interner.global_kind(t), Kind::Adt(id, _) if resolved.world.is_lang(id, "c.str"))
}

/// The struct that the generated header declares for an `Option` or a `Result`
/// (`foreign.result`).
pub struct ResultStruct {
    pub name: String,
    /// The members of the union: the name and the type of each payload that
    /// is not `()`.
    pub members: Vec<(&'static str, Ty)>,
}

/// The names that the generated header gives to results.
pub struct ViewNames<'a>(Values<'a>);
impl<'a> ViewNames<'a> {
    /// Whether `t` is std's `CStr`.
    pub fn c_text(&self, t: Ty) -> bool {
        self.0.c_text(t)
    }
    pub fn new(resolved: &'a proverb_resolve::Resolved, sigs: &'a Sigs) -> Self {
        Self(Values::new(Reader::new(resolved), sigs))
    }
    /// The struct of the pointer and the length, where `f` returns a borrowed
    /// slice or text.
    pub fn result(&self, f: &FnSig) -> Option<String> {
        self.0.view(f.ret_mode, f.ret).map(|(name, _)| name)
    }
    /// The name of a public `extern enum` without payloads, which is its tag in
    /// C (`foreign.value.enum`).
    pub fn tag(&self, t: Ty) -> Option<&str> {
        let Kind::Adt(id, _) = self.0.sigs.interner.global_kind(t) else {
            return None;
        };
        let d = self.0.sigs.adts.get(&id)?;
        let public = || {
            let item = self.0.reader.resolved().world.item(id);
            item.vis == proverb_resolve::Vis::Public
        };
        let tag = d.foreign && d.tag.is_some() && d.variants.iter().all(|v| v.payload.is_empty());
        (tag && public()).then_some(&d.name)
    }
    /// The struct of a tag and a union, where C gets one for a `t` by value.
    pub fn as_struct(&self, t: Ty) -> Option<ResultStruct> {
        let mut members = self.0.as_struct(t)?;
        members.retain(|(_, held)| !self.0.unit(*held));
        Some(ResultStruct {
            name: self.0.c_name(t).0,
            members,
        })
    }
}

/// One C name for two things in the generated header is an error
/// (`foreign.names`). A type of either kind is known by its tag, and one with
/// a layout by a typedef as well, which shares its names with functions.
fn names(reader: &Reader<'_>, values: &Values<'_>) -> Vec<(FileId, Diagnostic)> {
    let sigs = values.sigs;
    let world = &reader.resolved().world;
    let mut out = vec![];
    let mut types: BTreeMap<String, String> = BTreeMap::new();
    let mut plain: BTreeMap<String, String> = BTreeMap::new();
    let mut take = |file, span, name: &str, which: &str, is_type: bool, layout: bool| {
        let clash = |known: &mut BTreeMap<String, String>| match known.get(name) {
            Some(other) => other != which,
            None => {
                known.insert(name.into(), which.into());
                false
            }
        };
        let why = if is_type && clash(&mut types) {
            format!("two types would be `struct {name}` in C")
        } else if (layout || !is_type) && clash(&mut plain) {
            format!("two declarations would be `{name}` in C")
        } else {
            return;
        };
        out.push((
            file,
            Diagnostic::new(
                codes::FOREIGN_NAME,
                format!("the C header has one name, `{name}`, for two things"),
                span,
                why,
            )
            .help("rename one of them"),
        ));
    };
    for (id, item) in world.items.iter() {
        if item.vis != proverb_resolve::Vis::Public
            || reader.node(item.file, item.node).child(K::Extern).is_none()
        {
            continue;
        }
        let own = format!("{}#{}", item.name, id.0);
        match item.kind {
            proverb_resolve::ItemKind::Struct | proverb_resolve::ItemKind::Type => {
                take(item.file, item.name_span, &item.name, &own, true, true);
            }
            proverb_resolve::ItemKind::Enum => {
                take(item.file, item.name_span, &item.name, &own, true, true);
                let variants = sigs.adts.get(&id).map_or(&[][..], |d| &d.variants);
                for v in variants {
                    let constant = format!("{}_{}", item.name, v.name);
                    let which = format!("{own}_{}", v.name);
                    take(item.file, item.name_span, &constant, &which, false, true);
                }
            }
            proverb_resolve::ItemKind::Fn => {
                take(item.file, item.name_span, &item.name, &own, false, false);
                let Some(f) = sigs.fn_of_item.get(&id) else {
                    continue;
                };
                let f = &sigs.fns[f.0 as usize];
                let result = (f.ret_mode, f.ret, f.ret_span.unwrap_or(f.name_span));
                let mut held = vec![];
                let mut todo = vec![result.1];
                while let Some(ty) = todo.pop() {
                    let of = values.as_struct(ty).filter(|_| result.0 == Mode::Val);
                    let Some(of) = of else {
                        held.push((result.0, ty, result.2));
                        continue;
                    };
                    let (name, which) = values.c_name(ty);
                    take(item.file, result.2, &name, &which, true, true);
                    todo.extend(of.iter().rev().map(|(_, ty)| *ty));
                }
                for (mode, ty, span) in f.params.iter().map(|p| (p.mode, p.ty, p.span)).chain(held)
                {
                    let ty = match sigs.interner.global_kind(ty) {
                        Kind::Adt(id, args) if world.is_lang(id, "option") => {
                            sigs.interner.global_list(args)[0]
                        }
                        _ => ty,
                    };
                    // the object that a box holds is named as a borrowed one
                    let (seen, ty) = match sigs.interner.global_kind(ty) {
                        Kind::Adt(id, args) if Some(id) == sigs.box_adt => {
                            (true, sigs.interner.global_list(args)[0])
                        }
                        _ => (mode != Mode::Val, ty),
                    };
                    if let Kind::Adt(id, _) = sigs.interner.global_kind(ty)
                        && seen
                        && let Some(d) = sigs.adts.get(&id).filter(|d| object(d))
                    {
                        let which = format!("{}#{}", d.name, id.0);
                        take(item.file, span, &d.name, &which, true, false);
                    }
                }
                if let Some((name, which)) = values.view(result.0, result.1) {
                    take(item.file, result.2, &name, &which, true, true);
                }
            }
            _ => (),
        }
    }
    out
}

/// A trusted signature cannot supply a root on its own
/// (`trust.import.roots.give`), outside the module that declares that
/// root: `duplicate` gives a second one (`perm.root.duplicate`). Check the resolved declarations even when
/// nobody calls them. A shared or exclusive borrow is not a transfer. The
/// entry receives the sealed roots once from the standard library's
/// `start` declaration (RFC 0080 D7, D19).
pub(crate) fn trusted_roots(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let roots: Vec<_> = roots(reader, sigs).collect();
    let world = &reader.resolved().world;
    // Heap is declared in its own module. Identify the single entry
    // grant by declaration, independently of where the roots are defined.
    let start = world.lang_item("start").map(|id| {
        let item = world.item(id);
        (item.file, item.node)
    });
    let mut errors = vec![];
    let mut held = FastMap::default();
    for f in sigs.pending_functions() {
        if start == Some((f.file, f.node)) {
            continue;
        }
        let decl = reader.node(f.file, f.node);
        if decl.child(K::TrustedNote).is_none() || decl.child(K::Block).is_some() {
            continue;
        }
        // FnSig records the typed entries of needs, then gives.
        let count = f.needs.iter().filter_map(|q| q.permission).count();
        let (needs, gives) = f.contract_tys.split_at(count);
        let by_value = |ty: Ty, mode: Mode, root: ItemId| {
            mode == Mode::Val
                && matches!(sigs.interner.global_kind(ty), Kind::Adt(id, _) if id == root)
        };
        let taken = |root: ItemId| {
            f.params.iter().any(|p| by_value(p.ty, p.mode, root))
                || needs.iter().any(|e| by_value(e.ty, e.mode, root))
        };
        let outputs = std::iter::once((f.ret, f.ret_span.unwrap_or(f.name_span))).chain(
            gives
                .iter()
                .map(|q| (q.ty, reader.node(f.file, q.node).span())),
        );
        for &(root, adt) in &roots {
            // who sees a root's fields says that there may be a second one
            if sees_fields(reader, adt, f.file) || taken(root) {
                continue;
            }
            if let Some((_, span)) = outputs
                .clone()
                .find(|(ty, _)| holds_root(sigs, root, *ty, &[], &mut held))
            {
                let name = &adt.name;
                errors.push((
                    f.file,
                    Diagnostic::new(
                        proverb_resolve::codes::TRUSTED_DECLARATION,
                        format!("a trusted declaration cannot give {name} it does not take"),
                        span,
                        format!("this output holds {name}"),
                    )
                    .help(format!(
                        "Take {name} by value in `needs`, or remove it from the output."
                    )),
                ));
            }
        }
    }
    errors
}

/// A declaration has no body that shows where a `&mut` result comes from, so
/// its signature must lend something with `&mut` (`foreign.borrow.result`).
pub(crate) fn exclusive_results(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut errors = vec![];
    for f in sigs.pending_functions() {
        if f.ret_mode != Mode::Mut
            && !f.ret_places.contains(&Mode::Mut)
            && !f.permission_outputs().any(|(_, g)| g.mode == Mode::Mut)
        {
            continue;
        }
        let decl = reader.node(f.file, f.node);
        if decl.child(K::TrustedNote).is_none() || decl.child(K::Block).is_some() {
            continue;
        }
        let lent = f.receiver.is_some_and(|(mode, _)| mode == Mode::Mut)
            || f.params.iter().any(|p| p.mode == Mode::Mut)
            || f.needs
                .iter()
                .filter_map(|q| q.permission)
                .any(|i| f.contract_tys[i].mode == Mode::Mut);
        if !lent {
            errors.push((
                f.file,
                Diagnostic::new(
                    codes::FOREIGN_LOAN,
                    format!(
                        "a `&mut` result needs something that `{}` borrows with `&mut`",
                        f.name
                    ),
                    f.ret_span.unwrap_or(f.name_span),
                    "nothing says that no other borrow has this",
                )
                .help("borrow what the result is a part of with `&mut`, or return `&`"),
            ));
        }
    }
    errors
}

/// What a trusted import lists for the functions that it may call
/// (`foreign.roots.import`): each root that the type of a parameter lists, in
/// that mode or by value, and `&mut Suspend`; and which thread each of its
/// `ThreadId` parameters is (`foreign.thread.object`).
fn callbacks_of(
    reader: &Reader<'_>,
    sigs: &Sigs,
    f: &FnSig,
) -> Option<(Span, String, &'static str)> {
    let interner = &sigs.interner;
    let world = &reader.resolved().world;
    let own: Vec<(Mode, Ty)> = (f.needs.iter().filter_map(|need| need.permission))
        .map(|i| (f.contract_tys[i].mode, f.contract_tys[i].ty))
        .collect();
    let lists = |mode: Mode, t: Ty| {
        own.iter()
            .any(|&(m, u)| u == t && (m == mode || m == Mode::Val))
    };
    let rooted: Vec<ItemId> = roots(reader, sigs).map(|(root, _)| root).collect();
    let shown = |t| crate::show(reader, sigs, &f.generics, t);
    for p in &f.params {
        let mut entries = vec![];
        callback_entries(sigs, p.ty, &mut Vec::new(), &mut entries);
        for (mode, t) in entries {
            let Kind::Adt(id, _) = interner.global_kind(t) else {
                continue;
            };
            let suspend = world.is_lang(id, "suspend");
            if !(suspend || rooted.contains(&id)) || lists(mode, t) {
                continue;
            }
            let (verb, what) = match mode {
                Mode::Val => ("takes", shown(t)),
                Mode::Shr => ("borrows", format!("&{}", shown(t))),
                Mode::Mut => ("borrows", format!("&mut {}", shown(t))),
            };
            let why = format!(
                "`{}` may call `{}`, so it {verb} `{what}` too",
                f.name, p.name
            );
            return Some((p.span, why, "list it in the `needs` of the declaration"));
        }
    }
    // a thread that only a callback's `needs` names is no thread the call says
    for (i, g) in f.generics.iter().enumerate() {
        if !is_thread_id(reader, sigs, f, i) {
            continue;
        }
        let named = |t: Ty| names_outside_entries(sigs, t, i as u32);
        if !f.params.iter().any(|p| named(p.ty)) && !own.iter().any(|&(_, t)| named(t)) {
            let why = format!(
                "no parameter and no `Current` says which thread `{}` is",
                g.name
            );
            return Some((f.name_span, why, "borrow the `Current` of that thread"));
        }
    }
    None
}

/// The entries of the `extern fn` types in `t`, at any depth.
fn callback_entries(sigs: &Sigs, t: Ty, seen: &mut Vec<ItemId>, out: &mut Vec<(Mode, Ty)>) {
    let interner = &sigs.interner;
    let all = |list, seen: &mut Vec<ItemId>, out: &mut Vec<(Mode, Ty)>| {
        for &t in interner.global_list(list) {
            callback_entries(sigs, t, seen, out);
        }
    };
    match interner.global_kind(t) {
        Kind::Lent(t, _) | Kind::Slice(t) | Kind::Array(t, _) => {
            callback_entries(sigs, t, seen, out)
        }
        Kind::Tuple(l) | Kind::Std(Std::Ptr, l) => all(l, seen, out),
        Kind::Adt(id, args) => {
            all(args, seen, out);
            if let Some(d) = sigs.adts.get(&id).filter(|d| d.foreign)
                && !seen.contains(&id)
            {
                seen.push(id);
                for f in &d.fields {
                    callback_entries(sigs, f.ty, seen, out);
                }
            }
        }
        Kind::FnPtr(params, ret, true) => {
            for &p in interner.global_list(params) {
                match interner.global_kind(p) {
                    Kind::Entry(t, false) => out.push(match interner.global_kind(t) {
                        Kind::Lent(t, true) => (Mode::Mut, t),
                        Kind::Lent(t, false) => (Mode::Shr, t),
                        _ => (Mode::Val, t),
                    }),
                    _ => callback_entries(sigs, p, seen, out),
                }
            }
            callback_entries(sigs, ret, seen, out);
        }
        _ => {}
    }
}

/// Whether `t` names the logical parameter `i` other than in an entry of a
/// function's type.
fn names_outside_entries(sigs: &Sigs, t: Ty, i: u32) -> bool {
    let interner = &sigs.interner;
    let named = |t| names_outside_entries(sigs, t, i);
    let any = |l| interner.global_list(l).iter().any(|&t| named(t));
    match interner.global_kind(t) {
        Kind::Param(j) => i == j,
        Kind::Lent(t, _) | Kind::Slice(t) | Kind::Array(t, _) => named(t),
        Kind::Tuple(l) | Kind::Std(Std::Ptr, l) | Kind::Adt(_, l) => any(l),
        Kind::FnPtr(params, ret, _) => {
            let params = interner.global_list(params);
            params
                .iter()
                .any(|&p| !matches!(interner.global_kind(p), Kind::Entry(..)) && named(p))
                || named(ret)
        }
        _ => false,
    }
}

/// Whether `t` is a C object, or points to one: the object, a `Foreign`, a
/// pointer or a borrow of one, or a sequence of those. A type that only names
/// one, as `Pair<Foreign<W>, T>` does, is not.
fn is_object(sigs: &Sigs, world: &World, t: Ty) -> bool {
    let interner = &sigs.interner;
    let next = |t| is_object(sigs, world, t);
    let only = |l| matches!(*interner.global_list(l), [t] if next(t));
    match interner.global_kind(t) {
        Kind::Lent(t, _) | Kind::Slice(t) | Kind::Array(t, _) => next(t),
        Kind::Std(Std::Ptr, l) => only(l),
        Kind::Adt(id, args) => {
            sigs.adts.get(&id).is_some_and(|d| d.foreign_object)
                || world.is_lang(id, "foreign") && only(args)
        }
        _ => false,
    }
}

/// Whether the generic parameter `i` of `f` is a thread's id.
fn is_thread_id(reader: &Reader<'_>, sigs: &Sigs, f: &FnSig, i: usize) -> bool {
    let world = &reader.resolved().world;
    let lang = |t| {
        matches!(sigs.interner.global_kind(t), Kind::Adt(id, _)
        if world.is_lang(id, "thread_id"))
    };
    (f.generics[i].opaque_index).is_some_and(|id| world.is_lang(id, "thread_id"))
        || f.logical_tys.get(i).copied().flatten().is_some_and(lang)
}

/// The type in `t` that lacks `Send` where nothing keeps it on one thread.
/// `bound`: the function that passes `t` borrows a `Current`.
fn leaves_its_thread(
    reader: &Reader<'_>,
    sigs: &Sigs,
    f: &FnSig,
    t: Ty,
    bound: bool,
) -> Option<Ty> {
    let interner = &sigs.interner;
    let lang = |t, name: &str| {
        matches!(interner.global_kind(t), Kind::Adt(id, _)
        if reader.resolved().world.is_lang(id, name))
    };
    let next = |t, bound| leaves_its_thread(reader, sigs, f, t, bound);
    match interner.global_kind(t) {
        Kind::Lent(t, _) => next(t, bound),
        // a named result, part by part
        Kind::Tuple(parts) => (interner.global_list(parts).iter()).find_map(|&t| next(t, bound)),
        Kind::FnPtr(params, ret, true) => {
            let params = interner.global_list(params);
            let entry = |p| match interner.global_kind(p) {
                Kind::Entry(t, _) => Some(match interner.global_kind(t) {
                    Kind::Lent(t, _) => t,
                    _ => t,
                }),
                _ => None,
            };
            let bound = (params.iter()).any(|&p| entry(p).is_some_and(|t| lang(t, "current")));
            (params.iter().map(|&p| entry(p).unwrap_or(p)))
                .chain([ret])
                .find_map(|t| next(t, bound))
        }
        // what may be missing, or tagged, is judged part by part
        Kind::Adt(id, args)
            if ["option", "result"]
                .iter()
                .any(|l| reader.resolved().world.is_lang(id, l)) =>
        {
            (interner.global_list(args).iter()).find_map(|&t| next(t, bound))
        }
        _ => {
            // what becomes of a C object between threads is for C's caller
            // (`foreign.caller`)
            let world = &reader.resolved().world;
            if bound || lang(t, "current") || lang(t, "suspend") || is_object(sigs, world, t) {
                return None;
            }
            let mut store = crate::ty::Types::new(interner);
            let asked = crate::queries::Asked {
                copy: false,
                discard: false,
                send: true,
                literal: false,
            };
            let scope = (f.file, &f.generics[..], &[][..]);
            let missing =
                crate::queries::associated_value_classes(reader, sigs, &store, scope, t, asked);
            let lacks = match missing {
                Ok(class) => class.is_some(),
                // a bound beside it that the question cannot express
                Err(_) => crate::send::may_lack(sigs, &mut store, &f.generics, t),
            };
            lacks.then_some(t)
        }
    }
}

/// Whether Rust has the function, which checks itself what these rules are for.
fn generic(reader: &Reader<'_>, f: &FnSig) -> bool {
    proverb_resolve::generic_for_rust(&reader.resolved().world.file(f.file).path)
}

/// A type that lacks `Send` crosses only where the function borrows the
/// `Current` of a thread (`foreign.thread.send`): in the signature of a
/// function that C knows, and in that of each `extern fn` type there, which
/// counts as a function of its own.
pub(crate) fn thread_bound(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let lang = |t, name: &str| {
        matches!(sigs.interner.global_kind(t), Kind::Adt(id, _)
        if reader.resolved().world.is_lang(id, name))
    };
    let mut errors = vec![];
    for (_, f) in sigs.fns.beside_image() {
        // what the compiler prints for Rust takes each thread's values there
        let rust = proverb_resolve::made_for_rust(&reader.resolved().world.file(f.file).path);
        if f.logic || sigs.done(f.file) || rust {
            continue;
        }
        let decl = reader.node(f.file, f.node);
        if decl.child(K::Extern).is_none() && !crate::objects::imported(decl) {
            continue;
        }
        let needs = f.needs.iter().filter_map(|need| {
            let entry = &f.contract_tys[need.permission?];
            Some((need.span, entry.ty))
        });
        let receiver = (f.receiver.zip(f.owner))
            .map(|(_, owner)| (f.name_span, sigs.impls[owner.0 as usize].self_ty));
        let parts = (receiver.into_iter())
            .chain(f.params.iter().map(|p| (p.span, p.ty)))
            .chain([(f.ret_span.unwrap_or(f.name_span), f.ret)])
            .chain(needs.clone());
        let bound = needs.into_iter().any(|(_, t)| lang(t, "current"));
        if crate::objects::imported(decl)
            && let Some((span, why, help)) = callbacks_of(reader, sigs, f)
        {
            let text = format!("`{}` cannot be a C function", f.name);
            let d = Diagnostic::new(codes::FOREIGN_ENTRY, text, span, why);
            errors.push((f.file, d.help(help.to_string())));
        }
        for (span, ty) in parts {
            if let Some(ty) = leaves_its_thread(reader, sigs, f, ty, bound) {
                let text = format!("`{}` cannot pass this between threads", f.name);
                let why = format!(
                    "`{}` lacks `Send`, so it crosses only where the function borrows a `Current`",
                    crate::show(reader, sigs, &f.generics, ty)
                );
                let d = Diagnostic::new(codes::FOREIGN_ENTRY, text, span, why);
                let help = "list `&Current<t>` in `needs`, so that it stays on that thread";
                errors.push((f.file, d.help(help.to_string())));
                break;
            }
        }
    }
    errors
}

/// A type parameter of an imported function (`foreign.callback`): C sees a
/// `void *`, so it stands only behind a pointer and has no bound. One that only
/// permissions and logical types name has nothing in C.
pub(crate) fn imported_parameters(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut errors = vec![];
    for f in sigs.pending_functions() {
        let of_types = |g: &&crate::items::Generic| g.kind != GenericKind::Logical;
        if f.logic || !f.generics.iter().any(|g| of_types(&g)) || generic(reader, f) {
            continue;
        }
        if !crate::objects::imported(reader.node(f.file, f.node)) {
            continue;
        }
        let mut fail = |span, why: &str, help: &str| {
            let text = format!("`{}` cannot be a C function", f.name);
            let d = Diagnostic::new(codes::FOREIGN_ENTRY, text, span, why);
            errors.push((f.file, d.help(help.to_string())));
        };
        let lent = f.needs.iter().filter_map(|q| q.permission);
        let signature = f.params.iter().map(|p| p.ty).chain([f.ret]);
        let signature = signature.chain(lent.clone().map(|i| f.contract_tys[i].ty));
        let signature: Vec<Ty> = signature.collect();
        for (i, g) in f.generics.iter().enumerate().filter(|(_, g)| of_types(g)) {
            if g.kind == GenericKind::Const {
                let at = reader.node(f.file, g.decl).span();
                let help = "write the number in the declaration";
                fail(at, "C has no parameter for a constant", help);
            }
            let i = Some(i as u32);
            if !signature.iter().any(|&t| mentions_parameter(sigs, t, i)) {
                continue;
            }
            for &bound in &g.bound_nodes {
                let bound = reader.node(f.file, bound);
                if bound.child(K::Question).is_none() {
                    let help = "remove the bound, and ask for it where the callback is defined";
                    fail(bound.span(), "C cannot use a bound", help);
                }
            }
        }
        for p in &f.params {
            if !behind_pointers(sigs, p.mode, p.ty) {
                fail(
                    p.span,
                    "a type parameter crosses only behind a pointer",
                    "take it behind `&` or `&mut`, or in a `Box`",
                );
            }
        }
        let named = |t: Ty| mentions_parameter(sigs, t, None);
        if named(f.ret) || lent.clone().any(|i| named(f.contract_tys[i].ty)) {
            fail(
                f.ret_span.unwrap_or(f.name_span),
                "a type parameter stands only in the types of the parameters",
                "take it behind `&` or `&mut`, or in a `Box`",
            );
        }
    }
    errors
}

/// Whether each type parameter in the type of a parameter is what `&`, `&mut`
/// or a `Box` points to, also in the type of a callback.
fn behind_pointers(sigs: &Sigs, mode: Mode, t: Ty) -> bool {
    let types = &sigs.interner;
    if !mentions_parameter(sigs, t, None) {
        return true;
    }
    match types.global_kind(t) {
        Kind::Param(_) if mode != Mode::Val => true,
        Kind::Adt(id, args) if Some(id) == sigs.box_adt && mode == Mode::Val => {
            let args = types.global_list(args);
            let held = matches!(types.global_kind(args[0]), Kind::Param(_));
            args.iter()
                .skip(usize::from(held))
                .all(|&t| !mentions_parameter(sigs, t, None))
        }
        Kind::Adt(_, args) if mode == Mode::Val && types.global_list(args).len() == 1 => {
            behind_pointers(sigs, mode, types.global_list(args)[0])
                && !matches!(
                    types.global_kind(types.global_list(args)[0]),
                    Kind::Param(_)
                )
        }
        Kind::FnPtr(params, ret, true) if mode == Mode::Val => {
            !mentions_parameter(sigs, ret, None)
                && types.global_list(params).iter().all(|&p| {
                    let (mode, p) = match types.global_kind(p) {
                        Kind::Lent(p, true) => (Mode::Mut, p),
                        Kind::Lent(p, false) => (Mode::Shr, p),
                        _ => (Mode::Val, p),
                    };
                    behind_pointers(sigs, mode, p)
                })
        }
        _ => false,
    }
}

/// Whether what C sees of `t` names the type parameter `which`, or any.
fn mentions_parameter(sigs: &Sigs, t: Ty, which: Option<u32>) -> bool {
    let types = &sigs.interner;
    let named = |t| mentions_parameter(sigs, t, which);
    let any = |l| types.global_list(l).iter().any(|&t| named(t));
    match types.global_kind(t) {
        Kind::Param(i) => which.is_none_or(|which| which == i),
        Kind::Adt(id, _) if (sigs.adts.get(&id)).is_some_and(|d| d.phantom || d.logical) => false,
        Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Tuple(l) => any(l),
        Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) => named(t),
        Kind::FnPtr(l, t, _) => any(l) || named(t),
        _ => false,
    }
}

/// Only inline fields carry authority. Follow the actual field types,
/// including enum payloads, without expanding generic types recursively.
/// One bit per argument suffices for each root, so even ill-founded source
/// declarations have finitely many states. A pointer never owns its target.
pub(crate) fn holds_root(
    sigs: &Sigs,
    root: ItemId,
    ty: Ty,
    params: &[bool],
    held: &mut FastMap<(ItemId, ItemId, Vec<bool>), bool>,
) -> bool {
    let types = &sigs.interner;
    match types.global_kind(ty) {
        Kind::Param(i) => params.get(i as usize).copied().unwrap_or(false),
        Kind::Tuple(fields) => types
            .global_list(fields)
            .iter()
            .any(|&t| holds_root(sigs, root, t, params, held)),
        Kind::Array(t, _) | Kind::Slice(t) => holds_root(sigs, root, t, params, held),
        Kind::Adt(id, _) if id == root => true,
        Kind::Adt(id, args) => {
            let Some(adt) = sigs.adts.get(&id) else {
                return false;
            };
            let args: Vec<_> = types
                .global_list(args)
                .iter()
                .map(|&t| holds_root(sigs, root, t, params, held))
                .collect();
            let key = (root, id, args);
            if let Some(&answer) = held.get(&key) {
                return answer;
            }
            held.insert(key.clone(), false);
            let answer = adt
                .fields
                .iter()
                .map(|f| f.ty)
                .chain(adt.variants.iter().flat_map(|v| v.payload.iter().copied()))
                .any(|t| holds_root(sigs, root, t, &key.2, held));
            held.insert(key, answer);
            answer
        }
        _ => false,
    }
}
