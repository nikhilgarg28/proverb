//! Structural admission for defined extern functions and explicitly extern types.
use crate::codes;
use crate::items::{AdtKind, FnSig, GenericKind, Mode, Reader, Sigs};
use crate::ty::{FastMap, Kind, Std, Ty};
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

fn fail(code: proverb_syntax::Code, name: &str, span: Span, why: String) -> Diagnostic {
    let d = Diagnostic::new(
        code,
        format!("`{name}` cannot have an extern interface"),
        span,
        why,
    );
    if code == codes::FOREIGN_TYPE {
        d.note("extern type declarations are validated even when private or unused")
            .help("remove `extern`, or use a nonempty Copy and Discard struct with admitted extern field types")
    } else {
        d.note("the rule applies to every defined extern function; no validation checks are inserted")
            .help("C passes plain values, `extern` structs, borrows and slices of these, and `&str`; establish required facts inside the boundary function")
    }
}
pub(crate) struct Values<'a> {
    reader: Reader<'a>,
    sigs: &'a Sigs,
    // Visiting (None), or the cached first obstruction for the type.
    seen: FastMap<ItemId, Option<Result<(), String>>>,
}
impl<'a> Values<'a> {
    pub(crate) fn new(reader: Reader<'a>, sigs: &'a Sigs) -> Self {
        let mut this = Self {
            reader,
            sigs,
            seen: FastMap::default(),
        };
        // Analyze requested extern layouts and their dependencies once before
        // parallel body checking. Ordinary types need no eager error allocation.
        // Sort to make the first reported cycle obstruction deterministic.
        let mut ids: Vec<_> = sigs
            .adts
            .iter()
            .filter_map(|(id, d)| d.foreign.then_some(*id))
            .collect();
        ids.sort_by_key(|id| id.0);
        for id in ids {
            let _ = this.adt(id);
        }
        this
    }
    /// Each extern layout worked out before any body, with its answer
    /// (`Dep::Derived(2)`).
    pub(crate) fn layouts(&self) -> impl Iterator<Item = (ItemId, Option<&Result<(), String>>)> {
        self.seen.iter().map(|(id, r)| (*id, r.as_ref()))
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
            _ => self.scalar(t),
        }
    }
    /// Standard C has no 128-bit integer. A pointer is an address and no
    /// right, whatever it points to.
    fn scalar(&self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Int(i) if i.bits(self.sigs.target) <= 64 => Ok(()),
            Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Std(Std::Ptr, _) => Ok(()),
            _ => Err(format!("`{}` cannot cross to foreign code", self.show(t))),
        }
    }
    fn show(&self, t: Ty) -> String {
        crate::show(&self.reader, self.sigs, &[], t)
    }
    /// `foreign.borrow`, and `foreign.value.phantom` in every mode.
    fn parameter(&self, mode: Mode, t: Ty) -> Result<(), String> {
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
            (Mode::Shr, Kind::Str) => Ok(()),
            (Mode::Mut, Kind::Str) => Err("a text crosses only behind `&`".into()),
            (Mode::Shr | Mode::Mut, Kind::Slice(e)) => self.cached_value(e).map_err(|_| {
                format!(
                    "the elements of a slice that crosses are plain values, and `{}` is not one",
                    self.show(e)
                )
            }),
            _ => self.cached_value(t),
        }
    }
    /// `foreign.roots`: foreign code lends the entries of `needs`.
    fn right(&self, mode: Mode, t: Ty) -> Result<(), String> {
        let root = matches!(self.sigs.interner.global_kind(t), Kind::Adt(id, _)
            if roots(&self.reader, self.sigs).any(|(root, _)| root == id));
        if !root {
            return Err(format!(
                "foreign code can lend only roots, and `{}` is not one",
                self.show(t)
            ));
        }
        if mode != Mode::Shr {
            return Err("a defined extern function borrows a root with `&`".into());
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
            if d.kind != AdtKind::Struct {
                return Err("extern enum and union representations are not supported yet".into());
            }
            if !d.generics.is_empty() || d.logical {
                return Err("extern types cannot be generic or logical".into());
            }
            if !d.copy || d.not_discard {
                return Err("extern structs must be Copy and Discard".into());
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
/// The root permissions (`perm.root`) that the program's `std` declares.
fn roots<'a>(
    reader: &'a Reader<'_>,
    sigs: &'a Sigs,
) -> impl Iterator<Item = (ItemId, &'a crate::AdtSig)> {
    let world = &reader.resolved().world;
    ["root.abort", "root.heap", "root.globals"]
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
        if let Some(first) = f.generics.first() {
            return Err((
                keyword.span(),
                match first.kind {
                    GenericKind::Logical => "an exported function has no logical parameters",
                    _ => "an exported function has no type parameters",
                }
                .into(),
            ));
        }
        let mut lent = vec![];
        for need in &f.needs {
            let entry = need.permission.map(|i| &f.contract_tys[i]);
            let Some(entry) = entry.filter(|_| !need.conditional) else {
                return Err((
                    need.span,
                    "foreign code cannot give a proof, so test the condition in the body".into(),
                ));
            };
            values
                .right(entry.mode, entry.ty)
                .map_err(|why| (need.span, why))?;
            if lent.contains(&entry.ty) {
                return Err((need.span, "each root is listed at most once".into()));
            }
            lent.push(entry.ty);
        }
        if let Some(n) = decl.child(K::Gives)
            && !proof_gives(n)
        {
            return Err((
                n.span(),
                "only pure propositions may be returned in gives".into(),
            ));
        }
        if f.ret_mode != Mode::Val {
            return Err((
                keyword.span(),
                "an extern function cannot return a borrow yet".into(),
            ));
        }
        if let Some((mode, _)) = f.receiver {
            let Some(owner) = f.owner else {
                return Err((
                    keyword.span(),
                    "extern receiver has no concrete admitted type".into(),
                ));
            };
            values
                .parameter(mode, sigs.impls[owner.0 as usize].self_ty)
                .map_err(|why| (keyword.span(), format!("receiver: {why}")))?;
        }
        for a in &f.params {
            values
                .parameter(a.mode, a.ty)
                .map_err(|why| (a.span, format!("parameter `{}`: {why}", a.name)))?;
        }
        let unit = matches!(sigs.interner.global_kind(f.ret), Kind::Tuple(l) if sigs.interner.global_list(l).is_empty());
        if !unit {
            values
                .cached_value(f.ret)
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
    for item in &reader.resolved().world.items {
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
    out
}

/// A trusted signature cannot supply a root on its own
/// (`trust.import.roots.give`). Check the resolved declarations even when
/// nobody calls them. A shared or exclusive borrow is not a transfer. The
/// roots are `std::perm`'s sealed structs, and that module, which builds
/// them for the entry, is trusted to (RFC 0080 D7, D19).
pub(crate) fn trusted_roots(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let roots: Vec<_> = roots(reader, sigs).collect();
    let mut errors = vec![];
    let mut held = FastMap::default();
    for f in &sigs.fns {
        if sigs.done(f.file) {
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
            if adt.file == f.file || taken(root) {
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

/// Only inline fields carry authority. Follow the actual field types,
/// including enum payloads, without expanding generic types recursively.
/// One bit per argument suffices for each root, so even ill-founded source
/// declarations have finitely many states. A pointer never owns its target.
fn holds_root(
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
