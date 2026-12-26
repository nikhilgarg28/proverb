//! Lower one data definition. Type and function operands address private
//! tables, even for associated-type records nested inside a witness.
use super::ty::RTy;
use super::{
    Cx, Instance, InstanceKey, RECORD_DROP, RECORD_DROP_NONE, RuntimeStatic, Table, body,
    runtime_members, trait_decl, unsupported,
};
use crate::{IntegerValue, Operand, Result, Static, TypeId};
use proverb_core::chapter13::{self as c, Ty};

pub(super) struct Recipe {
    pub item: Static,
    pub types: Vec<RTy>,
    pub imports: Vec<Instance>,
    /// The statics whose addresses it holds, by their place in `Cx::statics`.
    pub statics: Vec<usize>,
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
            imports: vec![],
            statics: vec![],
        }
    }

    fn address(&mut self, instance: Instance) {
        self.item.init.push(Operand::Function(self.imports.len()));
        self.imports.push(instance);
    }

    fn record(&mut self, cx: &Cx<'_>, t: &Ty, rt: RTy) {
        let drop = record_drop(cx, t, &rt);
        let mut pointer = Operand::Bool(false);
        if rt.is_runtime() {
            let id = TypeId(self.types.len());
            self.types.push(rt);
            self.item
                .init
                .extend([Operand::SizeOf(id), Operand::AlignOf(id)]);
            pointer = Operand::IsPointer(id);
        } else {
            self.item
                .init
                .extend([cx.usize_const(0), cx.usize_const(1)]);
        }
        self.address(drop);
        self.item.init.push(pointer);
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
        (c::Datum::Within { x, .. }, _) => datum(cx, t, x, out)?,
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
            out.item.init.push(Operand::Static(out.statics.len()));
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
    let mut out = Recipe::new(s.decl.name.clone(), s.storage.clone());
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

/// The static of `table` at the concrete type `t`, `evidence` the type's
/// evidence for a member table's trait (`core.check.evidence`): its thunks
/// call the functions the implementation it names gives.
pub(super) fn table(
    cx: &Cx<'_>,
    table: &Table,
    t: &Ty,
    evidence: &[c::Ev],
    rt: RTy,
) -> Result<Recipe> {
    let Table::Members(bound) = table else {
        let mut out = Recipe::new(format!("record for {rt}"), RTy::Record(0));
        out.record(cx, t, rt);
        return Ok(out);
    };
    let family = &bound.r#trait;
    let label = c::print::bound(cx.st, bound);
    let mut out = Recipe::new(
        format!("{label} table for {rt}"),
        RTy::Table(family.clone()),
    );
    let members = runtime_members(cx, family)?;
    if !members.is_empty() {
        let types: Vec<_> = std::iter::once(t.clone())
            .chain(bound.args.iter().cloned())
            .collect();
        // A type argument may select a different implementation even
        // when it has no runtime value. Do not require its layout here.
        let arguments = method_arguments(cx.st, &bound.args)?;
        for (name, _) in members {
            out.address(Instance {
                name: format!("{label}.{name}"),
                types: types.clone(),
                key: InstanceKey::Thunk {
                    r#trait: family.clone(),
                    member: name.clone(),
                    receiver: Box::new(rt.clone()),
                    arguments: arguments.clone(),
                },
                evidence: evidence.to_vec(),
            });
        }
    }
    for a in &trait_decl(cx, family)?.assocs {
        let at = assoc_at(cx, bound, t, evidence, a);
        out.record(cx, &at, cx.rty(&at)?);
    }
    Ok(out)
}

/// The drop entry of the record of the concrete type `t`, of runtime type
/// `rt`: its drop glue, or the entry that does nothing when `t` has no
/// cleanup.
fn record_drop(cx: &Cx<'_>, t: &Ty, rt: &RTy) -> Instance {
    if rt.is_runtime() && !cx.plain(t) {
        Instance {
            name: RECORD_DROP.to_string(),
            types: vec![t.clone()],
            key: InstanceKey::RecordDrop(Some(rt.clone())),
            evidence: vec![],
        }
    } else {
        Instance {
            name: RECORD_DROP_NONE.to_string(),
            types: vec![],
            key: InstanceKey::RecordDrop(None),
            evidence: vec![],
        }
    }
}

/// The associated type `a` of the trait of `b`, at its arguments, at the
/// concrete type `t`.
fn assoc_at(cx: &Cx<'_>, b: &c::Bound, t: &Ty, evidence: &[c::Ev], a: &str) -> Ty {
    cx.close(
        &Ty::Assoc {
            r#trait: b.r#trait.clone(),
            args: std::iter::once(t.clone())
                .chain(b.args.iter().cloned())
                .collect(),
            name: a.to_string(),
            indices: vec![],
            evidence: c::Evidence(evidence.to_vec()),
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
