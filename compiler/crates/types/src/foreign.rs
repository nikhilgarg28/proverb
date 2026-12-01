//! Structural admission for defined extern functions and explicitly extern types.
use crate::codes;
use crate::items::{AdtKind, FnSig, Mode, Reader, Sigs};
use crate::ty::{FastMap, Kind, Ty};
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
            .help("use admitted extern input and result types, and establish required facts inside the boundary function")
    }
}
pub(crate) struct Values<'a> {
    sigs: &'a Sigs,
    // Visiting (None), or the cached first obstruction for the type.
    seen: FastMap<ItemId, Option<Result<(), String>>>,
}
impl<'a> Values<'a> {
    pub(crate) fn new(sigs: &'a Sigs) -> Self {
        let mut this = Self {
            sigs,
            seen: FastMap::default(),
        };
        // Each nominal layout is analyzed once, before parallel body checking.
        // Sort to make the first reported cycle obstruction deterministic.
        let mut ids: Vec<_> = sigs.adts.keys().copied().collect();
        ids.sort_by_key(|id| id.0);
        for id in ids {
            let _ = this.adt(id);
        }
        this
    }
    fn cached_adt(&self, id: ItemId) -> Result<(), String> {
        self.seen
            .get(&id)
            .and_then(|r| r.as_ref())
            .cloned()
            .unwrap_or_else(|| Err("unknown type".into()))
    }
    fn cached_value(&self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Int(_) | Kind::Float(_) | Kind::Bool => Ok(()),
            Kind::Adt(id, _) => self.cached_adt(id),
            _ => Err("this type has no admitted extern value representation".into()),
        }
    }
    fn value(&mut self, t: Ty) -> Result<(), String> {
        match self.sigs.interner.global_kind(t) {
            Kind::Int(_) | Kind::Float(_) | Kind::Bool => Ok(()),
            Kind::Adt(id, _) => self.adt(id),
            _ => Err("this type has no admitted extern value representation".into()),
        }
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
                return Err(format!("type `{}` is not declared `extern`", d.name));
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
fn contract_has_entries(n: Node<'_>) -> bool {
    n.children().any(|x| x.kind() == K::ContractItem)
}
fn proof_gives(n: Node<'_>) -> bool {
    n.children()
        .filter(|x| x.kind() == K::ContractItem)
        .all(|x| x.child(K::ProofType).is_some())
}
pub(crate) fn function(reader: &Reader<'_>, values: &Values<'_>, f: &FnSig) -> Option<Diagnostic> {
    let sigs = values.sigs;
    let decl = reader.tree(f.file).node(f.node);
    let keyword = decl.child(K::Extern)?;
    let result: Result<(), (Span, String)> = (|| {
        if f.logic {
            return Err((
                keyword.span(),
                "logical functions have no runtime C ABI".into(),
            ));
        }
        if !f.generics.is_empty() {
            return Err((
                keyword.span(),
                "defined extern functions cannot have generic parameters".into(),
            ));
        }
        if let Some(n) = decl.child(K::Needs)
            && contract_has_entries(n)
        {
            return Err((
                n.span(),
                "defined extern functions cannot have a nonempty needs block".into(),
            ));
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
                "extern inputs and results must be by value".into(),
            ));
        }
        if let Some((mode, _)) = f.receiver {
            if mode != Mode::Val {
                return Err((
                    keyword.span(),
                    "extern receiver must be passed by value".into(),
                ));
            }
            let Some(owner) = f.owner else {
                return Err((
                    keyword.span(),
                    "extern receiver has no concrete admitted type".into(),
                ));
            };
            values
                .cached_value(sigs.impls[owner.0 as usize].self_ty)
                .map_err(|why| (keyword.span(), format!("receiver: {why}")))?;
        }
        for a in &f.params {
            if a.mode != Mode::Val {
                return Err((
                    a.span,
                    format!("parameter `{}` must be passed by value", a.name),
                ));
            }
            values
                .cached_value(a.ty)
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
            let item = reader.resolved.world.item(a.item);
            out.push((
                a.file,
                fail(codes::FOREIGN_TYPE, &a.name, item.name_span, why),
            ));
        }
    }
    for item in &reader.resolved.world.items {
        if matches!(
            item.kind,
            proverb_resolve::ItemKind::Perm | proverb_resolve::ItemKind::Prop
        ) && reader
            .tree(item.file)
            .node(item.node)
            .child(K::Extern)
            .is_some()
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
        let decl = reader.tree(*file).node(*node);
        if decl.child(K::Extern).is_none() {
            continue;
        }
        let item = reader.resolved.world.item(*id);
        let mut interner = crate::ty::Interner::default();
        let mut diags = Vec::new();
        let mut lower = crate::items::Lower {
            reader,
            interner: &mut interner,
            file: *file,
            generics: &[],
            self_ty: None,
            diags: &mut diags,
            aliases: &sigs.aliases,
            expanding: Vec::new(),
        };
        // Resolve only this alias in a temporary interner. Nominal item IDs
        // still refer to the shared signatures; no global state is copied.
        let ty_node = decl.children().find(|n| {
            matches!(
                n.kind(),
                K::PathType | K::ProofType | K::TupleType | K::ArrayType | K::FnType | K::RefType
            )
        });
        let why = if decl.child(K::Generics).is_some() {
            Some("extern aliases cannot be generic".to_string())
        } else if let Some(n) = ty_node {
            let t = lower.ty(n);
            match interner.global_kind(t) {
                Kind::Int(_) | Kind::Float(_) | Kind::Bool => None,
                Kind::Adt(a, _) => values.cached_adt(a).err(),
                _ => Some("alias target has no admitted extern value representation".into()),
            }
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
