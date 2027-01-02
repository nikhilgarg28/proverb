//! Lower one data definition. Type and function operands address private
//! tables, even for associated-type records nested inside a witness.
use super::body::TableAt;
use super::ty::{ClosedType, RTy, bind};
use super::{
    Cx, Instance, InstanceKey, RECORD_DROP, RECORD_DROP_NONE, RuntimeStatic, Table, body, bound_at,
    bound_refs, runtime_members, trait_decl, unsupported,
};
use crate::{IntegerValue, Operand, Result, Static, TypeId};
use proverb_core::chapter13::List;
use proverb_core::chapter13::{self as c, Ty};
use proverb_core::intern::Name;
use std::sync::Arc;

/// Whose type arguments an entry of a member table reads through it. Two of
/// the table's words after its records of associated types lead to them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize)]
pub enum Given {
    /// Those of the implementation, for a function that it names.
    Implementation,
    /// The receiver and the trait's own, for a default.
    Receiver,
}

impl Given {
    pub const ALL: [Self; 2] = [Self::Implementation, Self::Receiver];

    /// What the shared body `g` needs as `member` of `trait`.
    pub(super) fn of(cx: &Cx<'_>, r#trait: &str, member: &str, g: &str) -> Result<Self> {
        let default = c::kernel::lookup(&trait_decl(cx, r#trait)?.defaults, member);
        Ok(match default.is_some_and(|default| default == g) {
            true => Self::Receiver,
            false => Self::Implementation,
        })
    }

    /// The field of the trait's member tables that leads to them.
    pub(super) fn field(self, cx: &Cx<'_>, r#trait: &str) -> Result<usize> {
        let records = body::RECORD * trait_decl(cx, r#trait)?.assocs.len();
        Ok(runtime_members(cx, r#trait)?.len() + records + self as usize)
    }
}

/// The shared body that implements a member at a table's type, if one entry
/// can call it at every such type.
#[derive(Clone, Copy)]
pub(super) struct Common {
    pub function: Name,
    pub given: Given,
    /// The field of the table that leads to the type arguments, if it needs
    /// any from there.
    pub field: Option<usize>,
}

/// A default can ask more of its receiver than the trait does, and whether a
/// type meets that is known only there. The entries of the others differ in
/// nothing but the type arguments of their implementation.
pub(super) fn common(
    cx: &Cx<'_>,
    r#trait: &str,
    member: &str,
    e: &c::Ev,
    opened: bool,
) -> Option<Common> {
    let c::Ev::Impl { name, .. } = e else {
        return None;
    };
    let decl = trait_decl(cx, r#trait).ok()?;
    let own = &c::kernel::lookup(&decl.members, member)?.type_params;
    let i = cx.impl_named(name)?;
    let (given, g, lead) = match c::kernel::lookup(&i.members, member) {
        Some(g) => (Given::Implementation, g, i.type_params.clone()),
        None => {
            let g = c::kernel::lookup(&decl.defaults, member)?;
            (Given::Receiver, g, c::kernel::lead_at(decl, vec![]))
        }
    };
    let sig = cx.signature(g)?;
    let params = &sig.type_params;
    if params.len() != lead.len() + own.len()
        || (if opened {
            cx.forced(g)
        } else {
            !cx.shares_any(g, &sig)
        })
    {
        return None;
    }
    // One body can't borrow a `Merged` whose parts lie apart.
    let borrows_merged = |q: &(String, (c::Mode, Ty))| {
        q.1.0 != c::Mode::Val && cx.may_overlap(&q.1.1, &vec![], &vec![], params)
    };
    if sig.params.iter().any(borrows_merged) {
        return None;
    }
    let tables = |p: &c::TyParam| -> Vec<_> {
        let of = bound_refs(cx, p).into_iter();
        of.map(|b| (b.r#trait, b.args)).collect()
    };
    let families = |p: &c::TyParam| -> Vec<_> { tables(p).into_iter().map(|(b, _)| b).collect() };
    let same = |a: &c::TyParam, b: &c::TyParam| a.name == b.name && tables(a) == tables(b);
    let (first, last) = params.split_at(lead.len());
    let fits = first.iter().zip(&lead).all(|(a, b)| same(a, b))
        && last.iter().zip(own).all(|(a, b)| {
            // Each table is passed on in the place of the same trait's.
            let of = families(a);
            let once = (1..of.len()).all(|i| !of[..i].contains(&of[i]));
            once && of == families(b)
        });
    let field = given.field(cx, r#trait).ok()?;
    fits.then(|| Common {
        function: g.as_str().into(),
        given,
        field: (!lead.is_empty()).then_some(field),
    })
}

/// The tables whose addresses make up a block of type arguments: the records
/// of the types, then the member tables of their bounds, which is how the
/// shared bodies take them.
pub(super) fn block(cx: &Cx<'_>, members: &Members, given: Given) -> Result<Vec<TableAt>> {
    let (params, types, evidence) = members.given(cx, given)?;
    let s = bind(&params, &types)?;
    let es = c::kernel::evidence_for(&params, evidence);
    let mut words: Vec<_> = (types.iter())
        .map(|t| (Table::Record, t.clone(), c::List::new()))
        .collect();
    for (p, t) in params.iter().zip(&types) {
        let mine = c::kernel::lookup(&es, p.name.as_str());
        let mine = mine.map_or(&[][..], |mine| mine);
        for b in &bound_refs(cx, p) {
            let e = cx.brought_ev(p, mine, b);
            let b = bound_at(cx, b, &params, &s, &es, &[]);
            let own = &members.bound;
            let word = if (given, &b.r#trait, &b.args) == (Given::Receiver, &own.r#trait, &own.args)
            {
                // The table that leads here. The bound may be written with
                // other indices.
                (own.clone(), members.evidence.clone())
            } else {
                (b.into(), e.into_iter().collect())
            };
            words.push((Table::Members(word.0), t.clone(), word.1));
        }
    }
    Ok(words)
}

pub(super) struct Recipe {
    pub item: Static,
    pub types: Vec<RTy>,
    /// For a member table, how to name its entries, and how many it has.
    /// They are its first words, and the first functions it refers to.
    pub members: Option<(Members, usize)>,
    /// The functions it refers to after those.
    pub imports: Vec<Instance>,
    /// The statics whose addresses it holds, by their place in `Cx::statics`.
    pub statics: Vec<usize>,
}

/// The functions of one member table. Its first words are the trait's
/// runtime members, in order.
pub(super) struct Members {
    bound: Arc<c::Bound>,
    family: Name,
    label: String,
    types: c::List<Ty>,
    evidence: c::List<c::Ev>,
    receiver: ClosedType,
    arguments: Arc<[u8]>,
}

impl Members {
    /// The shared body that every table of its implementation, or of the
    /// trait, can have one entry for.
    pub fn common(&self, cx: &Cx<'_>, member: &str) -> Option<Common> {
        common(cx, &self.family, member, self.evidence.first()?, false)
    }

    /// Whether a shared body can have the type arguments that it reads
    /// through the table.
    pub fn fits(&self, cx: &Cx<'_>, given: Given) -> bool {
        self.given(cx, given)
            .is_ok_and(|(params, types, evidence)| cx.fits_shared(&params, &types, evidence))
    }

    /// The type arguments that a shared body reads through the table: for
    /// which parameters, and with the evidence for their bounds.
    fn given(&self, cx: &Cx<'_>, given: Given) -> Result<(Vec<c::TyParam>, Vec<Ty>, &[c::Ev])> {
        Ok(match (given, self.evidence.first()) {
            (Given::Receiver, _) => {
                let decl = trait_decl(cx, &self.family)?;
                let params = c::kernel::lead_at(decl, vec![]);
                (params, self.types.to_vec(), &self.evidence)
            }
            (
                Given::Implementation,
                Some(c::Ev::Impl {
                    name, types, reqs, ..
                }),
            ) => {
                let i = cx.impl_named(name).ok_or_else(|| {
                    unsupported("a table of an implementation that is not declared")
                })?;
                let types = types[..i.type_params.len()].iter();
                let types = types.map(|t| cx.norm(t, &[], &[])).collect();
                (i.type_params.clone(), types, reqs)
            }
            _ => return Err(unsupported("a table without its implementation")),
        })
    }

    /// The name of its implementation.
    pub fn implementation(&self) -> Option<&str> {
        match self.evidence.first()? {
            c::Ev::Impl { name, .. } => Some(name),
            c::Ev::Bound { .. } => None,
        }
    }

    pub fn shared_entry(&self, member: &str, function: Name) -> Instance {
        let key = InstanceKey::Entry {
            r#trait: self.family,
            member: member.into(),
            function,
        };
        Instance::new(&function, vec![], vec![], key)
    }

    /// Whether an entry of the table is likely to need these arguments.
    pub fn expects(&self, cx: &Cx<'_>, given: Given) -> bool {
        // Its default is called directly otherwise.
        self.some_entry(cx, given, |member| {
            cx.overridden().contains(&(self.family, member))
        })
    }

    /// Whether an entry of the table can ask if these arguments fit.
    pub fn asks(&self, cx: &Cx<'_>, given: Given) -> bool {
        self.some_entry(cx, given, |_| true)
    }

    /// Whether the implementation has type parameters, or takes one of the
    /// trait's defaults that `counts`.
    fn some_entry(&self, cx: &Cx<'_>, given: Given, counts: impl Fn(Name) -> bool) -> bool {
        let i = self.implementation().and_then(|name| cx.impl_named(name));
        i.is_some_and(|i| match given {
            Given::Implementation => !i.type_params.is_empty(),
            Given::Receiver => trait_decl(cx, &self.family).is_ok_and(|decl| {
                let mut defaults = decl.defaults.iter().map(|(member, _)| *member);
                defaults.any(|m| c::kernel::lookup(&i.members, &m).is_none() && counts(m))
            }),
        })
    }

    /// The function that implements the member here.
    pub fn runs(&self, cx: &Cx<'_>, member: &str) -> Option<Name> {
        let i = self.implementation().and_then(|name| cx.impl_named(name));
        let own = i.and_then(|i| c::kernel::lookup(&i.members, member).cloned());
        let g = own.or_else(|| {
            let decl = trait_decl(cx, &self.family).ok()?;
            c::kernel::lookup(&decl.defaults, member).cloned()
        });
        g.map(|g| Name::new(&g))
    }

    pub fn receiver(&self) -> &ClosedType {
        &self.receiver
    }

    pub fn arguments(
        &self,
        st: &proverb_store::terms::Store,
        given: Given,
    ) -> Result<super::DataKey> {
        super::DataKey::arguments(st, self.receiver.clone(), &self.bound, given)
    }

    pub fn block_name(&self, given: Given) -> String {
        let of = match given {
            Given::Implementation => "implementation",
            Given::Receiver => "receiver",
        };
        format!("{} {of} for {}", self.label, self.receiver)
    }

    /// The name of the trait.
    pub fn family(&self) -> Name {
        self.family
    }

    pub fn entry(&self, member: &str) -> Instance {
        let key = InstanceKey::Thunk {
            r#trait: self.family,
            member: member.into(),
            receiver: self.receiver.clone(),
            arguments: self.arguments.clone(),
        };
        let name = format!("{}.{member}", self.label);
        Instance::new(&name, self.types.clone(), self.evidence.clone(), key)
    }

    /// What stands for a member that nothing calls through a table.
    pub fn uncalled(&self, member: &str) -> Instance {
        let key = InstanceKey::Uncalled {
            r#trait: self.family,
            member: member.into(),
        };
        let name = format!("{}.{member}<uncalled>", self.family);
        Instance::new(&name, vec![], vec![], key)
    }
}

impl Recipe {
    fn new(name: String, storage: RTy) -> Self {
        Self {
            item: Static {
                name,
                ty: TypeId(0),
                init: vec![],
                variants: vec![],
            },
            types: vec![storage],
            members: None,
            imports: vec![],
            statics: vec![],
        }
    }

    pub fn entries(&self) -> usize {
        self.members.as_ref().map_or(0, |(_, count)| *count)
    }

    /// The functions it refers to, where every member has its own entry.
    pub fn functions(&self, cx: &Cx<'_>) -> Result<Vec<Instance>> {
        let mut functions = Vec::with_capacity(self.entries() + self.imports.len());
        if let Some((members, _)) = &self.members {
            let names = runtime_members(cx, &members.family)?;
            functions.extend(names.iter().map(|(name, _)| members.entry(name)));
        }
        functions.extend(self.imports.iter().cloned());
        Ok(functions)
    }

    fn address(&mut self, instance: Instance) {
        let function = self.entries() + self.imports.len();
        self.item.init.push(Operand::Function(function));
        self.imports.push(instance);
    }

    fn record(&mut self, cx: &Cx<'_>, t: &Ty) -> Result<()> {
        let rt = cx.rty(t)?;
        let drop = record_drop(cx, t, &rt)?;
        let mut spare = crate::Spare::ALL.map(|_| body::u64_const(0));
        if rt.is_runtime() {
            let id = TypeId(self.types.len());
            self.types.push(rt);
            self.item
                .init
                .extend([Operand::SizeOf(id), Operand::AlignOf(id)]);
            spare = crate::Spare::ALL.map(|part| Operand::SpareOf(id, part));
        } else {
            self.item
                .init
                .extend([cx.usize_const(0), cx.usize_const(1)]);
        }
        self.address(drop);
        self.item.init.extend(spare);
        self.item.init.push(body::u64_const(body::integer(t)));
        Ok(())
    }
}

/// The scalars of the data `d` of type `t` that have a runtime value, in
/// order, and the variants it is of, as in a value a function builds
/// (`Erase.datumInit`).
fn datum(cx: &Cx<'_>, t: &Ty, d: &c::Datum, out: &mut Recipe) -> Result<()> {
    let each = |us: &[Ty], xs: &[c::Datum], out: &mut Recipe| {
        for (u, x) in us.iter().zip(xs) {
            if cx.rty(u)?.is_runtime() {
                datum(cx, u, x, out)?;
            }
        }
        Ok(())
    };
    match (d, t) {
        (c::Datum::Within { x, .. } | c::Datum::Run { x, .. }, _) => datum(cx, t, x, out)?,
        // Zero-byte fields can still have structural operands in IR.
        (c::Datum::Absent, Ty::Tuple { elems, .. }) if elems.is_empty() => {
            out.item.init.push(Operand::Unit)
        }
        (c::Datum::Absent, Ty::Tuple { elems, .. }) => {
            each(elems, &vec![c::Datum::Absent; elems.len()], out)?
        }
        (c::Datum::Absent, Ty::Named { .. }) if cx.rty(t)?.is_runtime() => {
            for (_, field) in cx.struct_fields(t)? {
                if cx.rty(&field)?.is_runtime() {
                    datum(cx, &field, d, out)?;
                }
            }
        }
        (
            c::Datum::Absent,
            Ty::Array {
                len: c::Len::Lit { n },
                ..
            },
        ) if *n != 0 => {
            datum(
                cx,
                t,
                &c::Datum::Repeated {
                    x: Box::new(c::Datum::Absent),
                },
                out,
            )?;
        }
        (c::Datum::Absent | c::Datum::Proof { .. }, _) => (),
        (c::Datum::Unwritten, _) => out.item.variants.push(0),
        (c::Datum::Pointer { o }, _) => match o.as_ref() {
            c::Operand::StaticAddr {
                p: c::Place::Stat { x },
            } => datum(cx, t, &c::Datum::Address { x: x.clone() }, out)?,
            c::Operand::FnAddr {
                g, types, evidence, ..
            } if types.is_empty() && evidence.is_empty() => {
                let sig = cx
                    .signature(g)
                    .ok_or_else(|| unsupported("an unknown callback"))?;
                out.address(
                    Instance::root(g, &sig).ok_or_else(|| unsupported("a generic callback"))?,
                );
            }
            _ => {
                return Err(unsupported(
                    "a projected address or generic callback in static data",
                ));
            }
        },
        (c::Datum::Const { c }, _) => out.item.init.push(body::constant(c)?),
        (c::Datum::Fields { xs }, Ty::Tuple { elems, .. }) => each(elems, xs, out)?,
        (c::Datum::Fields { xs }, _) => {
            let fields = cx.struct_fields(t)?;
            let us: Vec<_> = fields.into_iter().map(|(_, u)| u).collect();
            each(&us, xs, out)?;
        }
        (c::Datum::Variant { v, xs }, _) => {
            let variants = cx.enum_variants(t)?;
            let i = variants
                .iter()
                .position(|(w, _)| w == v)
                .ok_or_else(|| unsupported("a variant its enum does not declare"))?;
            out.item.variants.push(i);
            each(&variants[i].1, xs, out)?;
        }
        (c::Datum::Array { xs }, Ty::Array { elem, .. }) => {
            for x in xs {
                datum(cx, elem, x, out)?;
            }
        }
        (
            c::Datum::Repeated { x },
            Ty::Array {
                elem,
                len: c::Len::Lit { n },
            },
        ) => {
            let (at, tags) = (out.item.init.len(), out.item.variants.len());
            datum(cx, elem, x, out)?;
            let out = &mut out.item;
            let (one, tag) = (out.init[at..].to_vec(), out.variants[tags..].to_vec());
            let n = *n as usize;
            out.init.truncate(at);
            out.variants.truncate(tags);
            out.init
                .extend(one.iter().cycle().take(one.len() * n).cloned());
            out.variants.extend(tag.iter().cycle().take(tag.len() * n));
        }
        (c::Datum::Address { x }, Ty::Static { target }) => {
            let i = *cx
                .static_ids
                .get(x.as_str())
                .ok_or_else(|| unsupported("the address of a static with no runtime value"))?;
            out.item.init.push(Operand::Address(out.statics.len()));
            out.statics.push(i);
            let decl = cx.statics[i].decl;
            let len = match (&**target, decl.init.text(), cx.close(&decl.ty, &vec![])) {
                (Ty::Str, Some(text), _) => Some(text.len() as u64),
                (
                    Ty::Slice { .. },
                    _,
                    Ty::Array {
                        len: c::Len::Lit { n },
                        ..
                    },
                ) => Some(n),
                _ => None,
            };
            out.item.init.extend(len.map(|n| cx.usize_const(n)));
        }
        _ => return Err(unsupported("an array of a type that is not one")),
    }
    Ok(())
}

pub(super) fn source(cx: &Cx<'_>, s: &RuntimeStatic<'_>) -> Result<Recipe> {
    let mut out = Recipe::new(s.decl.name.clone(), s.storage);
    if let Some(text) = s.decl.init.text() {
        out.item.init = text
            .bytes()
            .map(|b| Operand::Integer {
                bits: 8,
                signed: false,
                value: IntegerValue::Unsigned(u128::from(b)),
            })
            .collect();
        return Ok(out);
    }
    if !s.decl.mutable {
        datum(cx, &s.decl.ty, &s.decl.init, &mut out)?;
        return Ok(out);
    }
    let stored = cx
        .static_mut_of(&s.decl.ty)
        .ok_or_else(|| unsupported("a static mut whose place is not a `StaticMut`"))?;
    // A `static mut` starts out free: its storage and its mark are each a
    // union that holds a value. A type with no bytes has no storage.
    if cx.rty(&stored)?.is_runtime() {
        out.item.variants.push(1);
        datum(cx, &stored, &s.decl.init, &mut out)?;
    }
    out.item.variants.push(1);
    out.item.init.push(Operand::Bool(false));
    Ok(out)
}

/// The words that a shared body reads of the enum `t`, where `$layout.enum` puts
/// them for a type that is known only when the body runs (`Erase.enumWords`).
fn enum_words(cx: &Cx<'_>, t: &Ty, name: String) -> Result<Recipe> {
    use crate::{ENUM_HEADER, ENUM_PART, ENUM_RESULT};
    let (rt, variants) = (cx.rty(t)?, cx.enum_variants(t)?);
    let known = rt.is_runtime();
    // where the next words of the type itself are, which has no fields without
    // a runtime form
    let mut at = 0;
    let mut init = vec![];
    let mut take = |n: usize, is: bool| {
        init.extend((at..at + n).map(|i| match is {
            true => Operand::EnumOf(TypeId(1), i),
            false => body::u64_const(0),
        }));
        at += if is { n } else { 0 };
    };
    take(ENUM_RESULT, known);
    for (_, fields) in &variants {
        take(ENUM_HEADER, known);
        for u in fields {
            take(ENUM_PART, known && cx.rty(u)?.is_runtime());
        }
    }
    if !known {
        init[1] = body::u64_const(1);
    }
    let words = RTy::array(RTy::int(64, false), init.len() as u64);
    let mut out = Recipe::new(name, words);
    out.types.extend(known.then_some(rt));
    out.item.init = init;
    Ok(out)
}

/// The static of `table` at the concrete type `t`, `evidence` the type's
/// evidence for a member table's trait (`core.check.evidence`): its thunks
/// call the functions the implementation it names gives.
pub(super) fn table(
    cx: &Cx<'_>,
    table: &Table,
    t: &Ty,
    evidence: &[c::Ev],
    at: &ClosedType,
) -> Result<Recipe> {
    let bound = match table {
        Table::Members(bound) => bound,
        Table::Record => {
            let mut out = Recipe::new(format!("record for {at}"), RTy::record(0));
            out.record(cx, t)?;
            return Ok(out);
        }
        Table::Enum => return enum_words(cx, t, format!("layout of {at}")),
    };
    let family = &bound.r#trait;
    let label = c::print::bound(cx.st, bound);
    let mut out = Recipe::new(format!("{label} table for {at}"), RTy::table(family));
    let entries = runtime_members(cx, family)?.len();
    let assocs = &trait_decl(cx, family)?.assocs;
    // The words of the record of each associated type.
    out.item
        .init
        .reserve_exact(entries + body::RECORD * assocs.len() + 2);
    if entries > 0 {
        let members = Members {
            bound: bound.clone(),
            family: family.as_str().into(),
            label,
            types: std::iter::once(t.clone())
                .chain(bound.args.iter().cloned())
                .collect(),
            evidence: evidence.into(),
            receiver: at.clone(),
            // A type argument may select a different implementation even
            // when it has no runtime value. Do not require its layout here.
            arguments: method_arguments(cx.st, &bound.args)?.into(),
        };
        out.item.init.extend((0..entries).map(Operand::Function));
        out.members = Some((members, entries));
    }
    for a in assocs {
        out.record(cx, &assoc_at(cx, bound, t, evidence, a))?;
    }
    // They lead to the type arguments of entries once a call needs those.
    let itself = Given::ALL.map(|_| Operand::Address(0));
    out.item.init.extend(itself);
    // Links for bounds of projected receivers follow the two type
    // argument blocks, keeping all existing entry offsets stable.
    out.item.init.extend(
        trait_decl(cx, family)?
            .assoc_bounds
            .iter()
            .map(|_| Operand::Address(0)),
    );
    Ok(out)
}

/// The drop entry of the record of the concrete type `t`, of runtime type
/// `rt`: its drop glue, or the entry that does nothing when `t` has no
/// cleanup.
fn record_drop(cx: &Cx<'_>, t: &Ty, rt: &RTy) -> Result<Instance> {
    Ok(if rt.is_runtime() && !cx.plain(t) {
        let key = InstanceKey::RecordDrop(Some(cx.closed_type(t, &[])?));
        Instance::new(RECORD_DROP, vec![t.clone()], vec![], key)
    } else {
        Instance::new(
            RECORD_DROP_NONE,
            vec![],
            vec![],
            InstanceKey::RecordDrop(None),
        )
    })
}

/// The associated type `a` of the trait of `b`, at its arguments, at the
/// concrete type `t`.
pub(super) fn assoc_at(cx: &Cx<'_>, b: &c::Bound, t: &Ty, evidence: &[c::Ev], a: &str) -> Ty {
    cx.close(
        &Ty::Assoc {
            r#trait: b.r#trait,
            args: std::iter::once(t.clone())
                .chain(b.args.iter().cloned())
                .collect(),
            name: a.into(),
            indices: List::new(),
            evidence: c::Evidence(evidence.to_vec().into()),
        },
        &vec![],
    )
}

/// Use Core's portable type representation, including terms within types.
/// A thunk's arguments are shared by every method in the table.
fn method_arguments(st: &proverb_store::terms::Store, args: &[Ty]) -> Result<Vec<u8>> {
    if args.is_empty() {
        return Ok(vec![]);
    }
    let mut args = args.to_vec();
    let mut local = proverb_store::terms::Store::new();
    let mut moved = c::ids::Moved::new(st, &mut local);
    for ty in &mut args {
        ty.ids(&mut moved);
    }
    c::terms::with_store(&mut local, || serde_json::to_vec(&args))
        .map_err(|_| super::unsupported("a method type argument without a portable representation"))
}
