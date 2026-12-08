//! Symbolic field slots between an actual Unpack and Pack. No whole value is
//! available to a source proof while its slots are being moved or replaced.
use super::*;
use crate::runtime_model::{marker, product_type, product_value, project, struct_model, suffix};

enum Slot {
    Original,
    Vacant,
    Held(String),
    Written(Term),
}

enum Origin {
    Whole(Term),
    Vacant(Term),
}

pub(super) struct OpenRecord {
    pub(super) parent: String,
    destructured: bool,
    origin: Origin,
    slots: Vec<(String, Slot)>,
    readers: HashMap<String, usize>,
    domains: Vec<Term>,
    tail: Term,
}

impl OpenRecord {
    pub(super) fn begin(
        d: &Derivation<'_>,
        locals: &mut Locals,
        parent: &str,
        destructured: bool,
    ) -> Result<Box<Self>> {
        let record = locals
            .get_mut(parent)
            .ok_or("unpack of an undeclared local")?;
        let original = record.value.take();
        if destructured && original.is_none() {
            return Err("destruct requires a whole value".into());
        }
        let program = d
            .declarations
            .program
            .ok_or("field edit needs runtime declarations")?;
        let (shape, domains) = struct_model(program, &d.models, &record.ty)?;
        let (tail, marker) = marker(&shape.origin)?;
        let slots = shape
            .fields
            .into_iter()
            .map(|(name, _)| {
                let slot = if original.is_some() {
                    Slot::Original
                } else {
                    Slot::Vacant
                };
                (name, slot)
            })
            .collect();
        Ok(Box::new(Self {
            parent: parent.to_owned(),
            destructured,
            origin: original.map_or(Origin::Vacant(marker), Origin::Whole),
            slots,
            readers: HashMap::new(),
            domains,
            tail,
        }))
    }

    /// Destructuring reads the fields into pattern bindings. Once extraction
    /// finishes, the temporary has no whole model to expose to later proofs.
    pub(super) fn continues(&self, stmt: &Stmt) -> bool {
        !self.destructured
            || match stmt {
                Stmt::Skip | Stmt::TokenStep(_) | Stmt::Block(_) | Stmt::Var(..) => true,
                Stmt::Assign(
                    Place::Loc(_),
                    crate::RVal::Use(
                        Operand::Move(Place::Field(parent, _))
                        | Operand::Copy(Place::Field(parent, _)),
                    ),
                ) => parent == &self.parent,
                _ => false,
            }
    }

    pub(super) fn under_binders(&self, count: u32) -> Result<Box<Self>> {
        let lift = |term: &Term| crate::runtime_model::shift(term, count, 0);
        let slots = self
            .slots
            .iter()
            .map(|(name, slot)| {
                let lifted = match slot {
                    Slot::Original => Slot::Original,
                    Slot::Vacant => Slot::Vacant,
                    Slot::Held(alias) => Slot::Held(alias.clone()),
                    Slot::Written(value) => Slot::Written(lift(value)?),
                };
                Ok((name.clone(), lifted))
            })
            .collect::<Result<_>>()?;
        Ok(Box::new(Self {
            parent: self.parent.clone(),
            destructured: self.destructured,
            origin: match &self.origin {
                Origin::Whole(value) => Origin::Whole(lift(value)?),
                Origin::Vacant(marker) => Origin::Vacant(lift(marker)?),
            },
            domains: self.domains.iter().map(lift).collect::<Result<_>>()?,
            tail: lift(&self.tail)?,
            readers: self.readers.clone(),
            slots,
        }))
    }

    pub(super) fn writable_local(&self, name: &str) -> bool {
        name != self.parent && !self.readers.contains_key(name)
    }

    fn index(&self, parent: &str, name: &str) -> Result<usize> {
        if parent != self.parent {
            return Err("field of another record in an open edit".into());
        }
        self.slots
            .iter()
            .position(|(field, _)| field == name)
            .ok_or_else(|| "unknown field of an open record".into())
    }

    fn value(&self, i: usize) -> Result<Term> {
        match &self.slots[i].1 {
            Slot::Original => {
                let Origin::Whole(original) = &self.origin else {
                    return Err("open record has no original value".into());
                };
                project(&self.domains, &self.tail, original.clone(), i)
            }
            Slot::Vacant => Err("open record field has no value".into()),
            Slot::Held(_) => Err("open record field is held exclusively".into()),
            Slot::Written(v) => Ok(v.clone()),
        }
    }

    /// Reuse the original tail, including the declaration marker. Rebuilding
    /// every untouched sibling would materialize increasingly large projections.
    fn close(self) -> Result<Term> {
        if !self.readers.is_empty() {
            return Err("cannot pack a record with an active field reader".into());
        }
        let count = self
            .slots
            .iter()
            .rposition(|(_, s)| !matches!(s, Slot::Original))
            .map_or(0, |last| last + 1);
        let fields = (0..count)
            .map(|i| self.value(i))
            .collect::<Result<Vec<_>>>()?;
        let rest = match self.origin {
            Origin::Whole(original) if count == 0 => return Ok(original),
            Origin::Whole(original) => suffix(&self.domains, &self.tail, original, count)?,
            Origin::Vacant(marker) => marker,
        };
        let rest_ty = product_type(&self.domains[count..], self.tail)?;
        product_value(&self.domains[..count], rest_ty, &fields, rest)
    }

    pub(super) fn field_operand(&mut self, operand: &Operand) -> Result<Option<Term>> {
        let (Operand::Copy(Place::Field(x, field)) | Operand::Move(Place::Field(x, field))) =
            operand
        else {
            return Ok(None);
        };
        let i = self.index(x, field)?;
        let result = self.value(i)?;
        if matches!(operand, Operand::Move(_)) {
            if self.readers.values().any(|index| *index == i) {
                return Err("cannot move a shared field".into());
            }
            self.slots[i].1 = Slot::Vacant;
        }
        Ok(Some(result))
    }

    fn read(&mut self, d: &Derivation<'_>, locals: &mut Locals, operand: &Operand) -> Result<Term> {
        if let Some(current) = self.field_operand(operand)? {
            return Ok(current);
        }
        match operand {
            Operand::Move(Place::Loc(x)) if self.readers.contains_key(x) => {
                Err("cannot move through a shared field hold".into())
            }
            Operand::Move(Place::Loc(x)) => locals
                .get_mut(x)
                .and_then(|local| local.value.take())
                .ok_or_else(|| "moved local has no current value".into()),
            _ => d.value(locals, operand),
        }
    }

    pub(super) fn step(
        mut self: Box<Self>,
        d: &Derivation<'_>,
        locals: &mut Locals,
        stmt: &Stmt,
    ) -> Result<Option<Box<Self>>> {
        match stmt {
            Stmt::Skip | Stmt::TokenStep(_) => {}
            Stmt::Var(x, ty) => {
                d.declarations.model(&d.models, ty)?;
                if locals.contains_key(x) {
                    return Err("duplicate local inside open record edit".into());
                }
                locals.insert(
                    x.clone(),
                    Local {
                        origin: LocalOrigin::Binding,
                        ty: ty.clone(),
                        value: None,
                    },
                );
            }
            Stmt::Hold(
                alias,
                mode @ (Mode::Shr | Mode::Mut),
                field @ Place::Field(parent, name),
            ) => {
                if locals.contains_key(alias) {
                    return Err("field hold shadows a local in an open record".into());
                }
                let i = self.index(parent, name)?;
                let view = Local {
                    origin: LocalOrigin::Binding,
                    ty: d.operand_type(locals, &Operand::Copy(field.clone()))?,
                    value: Some(self.value(i)?),
                };
                if *mode == Mode::Shr {
                    self.readers.insert(alias.clone(), i);
                } else {
                    if self.readers.values().any(|index| *index == i) {
                        return Err("cannot exclusively hold a shared field".into());
                    }
                    self.slots[i].1 = Slot::Held(alias.clone());
                }
                locals.insert(alias.clone(), view);
            }
            Stmt::Release(alias) => {
                if self.readers.remove(alias).is_some() {
                    locals.remove(alias);
                    return Ok(Some(self));
                }
                let i = self
                    .slots
                    .iter()
                    .position(|(_, slot)| matches!(slot, Slot::Held(name) if name == alias))
                    .ok_or("release does not match an open field hold")?;
                let latest = locals
                    .remove(alias)
                    .and_then(|view| view.value)
                    .ok_or("released field has no current value")?;
                // An unchanged projection restores the original slot. Retaining
                // that identity lets paths agree after a failed guard releases
                // a borrow without writing through it.
                self.slots[i].1 = if matches!(latest, Term::App { .. })
                    && let Origin::Whole(original) = &self.origin
                    && project(&self.domains, &self.tail, original.clone(), i)? == latest
                {
                    Slot::Original
                } else {
                    Slot::Written(latest)
                };
            }
            Stmt::End(x) => {
                if x == &self.parent
                    || self.readers.contains_key(x)
                    || self
                        .slots
                        .iter()
                        .any(|(_, s)| matches!(s, Slot::Held(alias) if alias == x))
                    || locals.remove(x).is_none()
                {
                    return Err(
                        "cannot end a parent, field hold or undeclared local inside an open edit"
                            .into(),
                    );
                }
            }
            Stmt::Drop(Place::Loc(x)) if x != &self.parent && !self.readers.contains_key(x) => {
                locals
                    .get_mut(x)
                    .and_then(|binding| binding.value.take())
                    .ok_or("cannot drop an unavailable local in an open record")?;
            }
            Stmt::Assign(place, crate::RVal::Use(operand)) => {
                let value = self.read(d, locals, operand)?;
                match place {
                    Place::Loc(x) if x != &self.parent && !self.readers.contains_key(x) => {
                        locals
                            .get_mut(x)
                            .ok_or("undeclared local in open record edit")?
                            .value = Some(value);
                    }
                    Place::Field(x, field) => {
                        let i = self.index(x, field)?;
                        if !matches!(self.slots[i].1, Slot::Vacant) {
                            return Err("record field write requires its empty slot".into());
                        }
                        self.slots[i].1 = Slot::Written(value);
                    }
                    _ => return Err("invalid destination inside open record edit".into()),
                }
            }
            Stmt::Pack(x) if x == &self.parent => {
                let value = self.close()?;
                locals
                    .get_mut(x)
                    .ok_or("packing an undeclared local")?
                    .value = Some(value);
                return Ok(None);
            }
            _ => return Err("this statement inside an open record edit is not represented".into()),
        }
        Ok(Some(self))
    }
}
