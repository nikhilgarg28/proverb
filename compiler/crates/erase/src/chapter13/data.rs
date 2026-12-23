//! Lower one data definition. Type and function operands address private
//! tables, even for associated-type records nested inside a witness.
use super::ty::RTy;
use super::{
    Cx, Instance, InstanceKey, RECORD_DROP, RECORD_DROP_NONE, RuntimeStatic, Table, body,
    runtime_members, trait_decl,
};
use crate::{IntegerValue, Operand, Result, Static, TypeId};
use proverb_core::chapter13::{self as c, Ty};

pub(super) struct Recipe {
    pub item: Static,
    pub types: Vec<RTy>,
    pub imports: Vec<Instance>,
    /// For a member table, how to name its entries.
    pub members: Option<Members>,
}

/// The functions of one member table. Its first words are the trait's
/// runtime members, in order.
pub(super) struct Members {
    family: String,
    label: String,
    types: Vec<Ty>,
    receiver: Box<RTy>,
    arguments: Vec<u8>,
}

impl Members {
    pub fn entry(&self, member: &str) -> Instance {
        Instance {
            name: format!("{}.{member}", self.label),
            types: self.types.clone(),
            key: InstanceKey::Thunk {
                r#trait: self.family.clone(),
                member: member.into(),
                receiver: self.receiver.clone(),
                arguments: self.arguments.clone(),
            },
        }
    }

    fn uncalled(&self, member: &str) -> Instance {
        Instance {
            name: format!("{}.{member}<uncalled>", self.family),
            types: vec![],
            key: InstanceKey::Uncalled {
                r#trait: self.family.clone(),
                member: member.into(),
            },
        }
    }
}

impl Recipe {
    fn new(name: String, storage: RTy) -> Self {
        Self {
            item: Static {
                name,
                ty: TypeId(0),
                init: vec![],
            },
            types: vec![storage],
            imports: vec![],
            members: None,
        }
    }

    fn address(&mut self, instance: Instance) {
        self.item.init.push(Operand::Function(self.imports.len()));
        self.imports.push(instance);
    }

    fn record(&mut self, cx: &Cx<'_>, t: &Ty, rt: RTy) {
        let drop = record_drop(cx, t, &rt);
        if rt.is_runtime() {
            let id = TypeId(self.types.len());
            self.types.push(rt);
            self.item
                .init
                .extend([Operand::SizeOf(id), Operand::AlignOf(id)]);
        } else {
            self.item
                .init
                .extend([cx.usize_const(0), cx.usize_const(1)]);
        }
        self.address(drop);
    }
}

pub(super) fn source(s: &RuntimeStatic<'_>) -> Result<Recipe> {
    let mut out = Recipe::new(s.decl.name.clone(), s.storage.clone());
    out.item.init = match &s.decl.init {
        c::Const::Str { value } => value
            .bytes()
            .map(|b| Operand::Integer {
                bits: 8,
                signed: false,
                value: IntegerValue::Unsigned(u128::from(b)),
            })
            .collect(),
        other => vec![body::constant(other)?],
    };
    Ok(out)
}

/// `called` tells which of the trait's members get their own entry.
pub(super) fn table(
    cx: &Cx<'_>,
    table: &Table,
    t: &Ty,
    rt: RTy,
    called: impl Fn(usize) -> bool,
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
    let runtime = runtime_members(cx, family)?;
    if !runtime.is_empty() {
        let members = Members {
            family: family.clone(),
            label,
            types: std::iter::once(t.clone())
                .chain(bound.args.iter().cloned())
                .collect(),
            receiver: Box::new(rt),
            // A type argument may select a different implementation even
            // when it has no runtime value. Do not require its layout here.
            arguments: method_arguments(cx.st, &bound.args)?,
        };
        for (i, (name, _)) in runtime.into_iter().enumerate() {
            out.address(if called(i) {
                members.entry(name)
            } else {
                members.uncalled(name)
            });
        }
        out.members = Some(members);
    }
    for a in &trait_decl(cx, family)?.assocs {
        let at = assoc_at(cx, bound, t, a);
        out.record(cx, &at, cx.rty(&at)?);
    }
    Ok(out)
}

/// The drop entry of the record of the concrete type `t`, of runtime type
/// `rt`: its drop glue, or the entry that does nothing when `t` has no
/// cleanup.
fn record_drop(cx: &Cx<'_>, t: &Ty, rt: &RTy) -> Instance {
    if rt.is_runtime() && !cx.classes().plain(t) {
        Instance {
            name: RECORD_DROP.to_string(),
            types: vec![t.clone()],
            key: InstanceKey::RecordDrop(Some(rt.clone())),
        }
    } else {
        Instance {
            name: RECORD_DROP_NONE.to_string(),
            types: vec![],
            key: InstanceKey::RecordDrop(None),
        }
    }
}

/// The associated type `a` of the trait of `b`, at its arguments, at the
/// concrete type `t`.
fn assoc_at(cx: &Cx<'_>, b: &c::Bound, t: &Ty, a: &str) -> Ty {
    cx.close(
        &Ty::Assoc {
            r#trait: b.r#trait.clone(),
            args: std::iter::once(t.clone())
                .chain(b.args.iter().cloned())
                .collect(),
            name: a.to_string(),
            indices: vec![],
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
    let mut local = c::new_store();
    let mut moved = c::ids::Moved::new(st, &mut local);
    for ty in &mut args {
        ty.ids(&mut moved);
    }
    c::terms::with_store(&mut local, || serde_json::to_vec(&args))
        .map_err(|_| super::unsupported("a method type argument without a portable representation"))
}
