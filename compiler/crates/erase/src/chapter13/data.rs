//! Lower one data definition. Type and function operands address private
//! tables, even for associated-type records nested inside a witness.
use super::ty::RTy;
use super::{
    Cx, Instance, Kind, RECORD_DROP, RECORD_DROP_NONE, RuntimeStatic, Table, body, runtime_members,
    trait_decl,
};
use crate::{IntegerValue, Operand, Result, Static, TypeId};
use proverb_core::chapter13::{self as c, Ty};

pub(super) struct Recipe {
    pub item: Static,
    pub types: Vec<RTy>,
    pub imports: Vec<Instance>,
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

pub(super) fn table(cx: &Cx<'_>, table: &Table, t: &Ty, rt: RTy) -> Result<Recipe> {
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
    let types: Vec<_> = std::iter::once(t.clone())
        .chain(bound.args.iter().cloned())
        .collect();
    for (member, (name, _)) in runtime_members(cx, family)?.into_iter().enumerate() {
        out.address(Instance {
            name: format!("{label}.{name}"),
            types: types.clone(),
            key: (format!("{label}.{name}<thunk>"), vec![rt.clone()]),
            kind: Kind::Thunk {
                r#trait: family.clone(),
                member,
            },
        });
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
            key: (RECORD_DROP.to_string(), vec![rt.clone()]),
            kind: Kind::RecordDrop,
        }
    } else {
        Instance {
            name: RECORD_DROP_NONE.to_string(),
            types: vec![],
            key: (RECORD_DROP_NONE.to_string(), vec![]),
            kind: Kind::RecordDrop,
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
