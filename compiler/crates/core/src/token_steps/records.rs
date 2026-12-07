//! Typed storage for the permission fields of local record places.
use super::*;
use crate::{TokenEquality, TokenRecordStep};

const UNCONSUMED: &str =
    "a linear token record must be consumed before leaving its control-flow region";

struct Field<'a> {
    declared: &'a TokenType,
    held: Option<Owned<'a>>,
    loans: usize,
    exclusively_borrowed: bool,
}

pub(super) struct Record<'a> {
    fields: Vec<(&'a str, Field<'a>)>,
    depth: usize,
    region: usize,
    packed: bool,
    linear: bool,
    loans: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Loan<'a> {
    record: &'a str,
    field: usize,
    mode: Mode,
    pub(super) region: usize,
}

impl<'a> Record<'a> {
    fn owns_linear_value(&self) -> bool {
        self.linear && (self.packed || self.fields.iter().any(|(_, f)| f.held.is_some()))
    }

    fn open(&self, operation: &str) -> Result<()> {
        if self.packed {
            Err(format!("{operation} needs an open token record"))
        } else {
            Ok(())
        }
    }

    fn field(&self, name: &str) -> Result<usize> {
        self.fields
            .iter()
            .position(|(field, _)| *field == name)
            .ok_or_else(|| "unknown token field".into())
    }

    fn require_unborrowed(&self) -> Result<()> {
        if self.loans != 0 {
            return Err("cannot change a token record with an active field loan".into());
        }
        Ok(())
    }
}

impl<'a> State<'a> {
    // Region-local loans must have ended on every edge leaving the region.
    // Rollback restores only releases of inherited loans.
    pub(super) fn require_released(&self, region: usize) -> Result<()> {
        if self.record_loans.values().any(|loan| loan.region >= region) {
            return Err("token record loan must end before leaving its control-flow region".into());
        }
        Ok(())
    }

    pub(super) fn require_consumed(&self, region: usize) -> Result<()> {
        self.require_released(region)?;
        if self.has_linear_records
            && self
                .records
                .values()
                .any(|record| record.region >= region && record.owns_linear_value())
        {
            return Err(UNCONSUMED.into());
        }
        Ok(())
    }

    pub(super) fn restore_record_loan(&mut self, name: &'a str, loan: Loan<'a>) {
        let record = self
            .records
            .get_mut(loan.record)
            .expect("a loan's record is live");
        let field = &mut record.fields[loan.field].1;
        field.loans += 1;
        field.exclusively_borrowed = loan.mode == Mode::Mut;
        record.loans += 1;
        self.record_loans.insert(name, loan);
    }

    pub(super) fn remove_record_loan(&mut self, name: &str) -> Option<Loan<'a>> {
        let loan = self.record_loans.remove(name)?;
        let record = self
            .records
            .get_mut(loan.record)
            .expect("a loan's record is live");
        let field = &mut record.fields[loan.field].1;
        field.loans -= 1;
        field.exclusively_borrowed = false;
        record.loans -= 1;
        Some(loan)
    }

    fn record(&self, name: &str) -> Result<&Record<'a>> {
        let record = self.records.get(name).ok_or("unknown token record")?;
        if self.region != record.region {
            return Err("token record operations cannot cross a control-flow region".into());
        }
        Ok(record)
    }

    fn stored(&self, ty: Token<'a>) -> Owned<'a> {
        Owned {
            ty,
            binder_depth: self.domains.len(),
            mode: Mode::Val,
            // A slot is not a live ledger binding. A take declares a new one.
            introduced_at: 0,
        }
    }

    fn check_field(
        &self,
        cx: &mut Context<'a, '_>,
        actual: Token<'a>,
        expected: &Token<'a>,
        proof: Option<&TokenEquality>,
    ) -> Result<()> {
        if actual.carrier.as_ref() != expected.carrier.as_ref() {
            return Err("primitive token carriers differ".into());
        }
        let loc_proof = proof.and_then(|p| p.location.as_ref());
        let part_proof = proof.and_then(|p| p.contribution.as_ref());
        let check_location = actual.location != expected.location || loc_proof.is_some();
        let check_part = actual.contribution != expected.contribution || part_proof.is_some();
        if check_location || check_part {
            let (domains, model, loc) =
                token_domains(cx.program, cx.scope, &self.domains, actual.carrier.as_ref())?;
            if check_location {
                index_equality(
                    cx.env,
                    &domains,
                    loc,
                    actual.location,
                    expected.location.clone(),
                    loc_proof,
                )?;
            }
            if check_part {
                index_equality(
                    cx.env,
                    &domains,
                    model,
                    actual.contribution,
                    expected.contribution.clone(),
                    part_proof,
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn record_step(
        &mut self,
        cx: &mut Context<'a, '_>,
        operation: &'a TokenRecordStep,
    ) -> Result<()> {
        match operation {
            TokenRecordStep::Declare(name, fields)
            | TokenRecordStep::DeclareLinear(name, fields) => {
                let mut names = HashSet::with_capacity(fields.len());
                if fields.is_empty() || !fields.iter().all(|(n, _)| names.insert(n)) {
                    return Err("token record needs distinct fields".into());
                }
                for (_, ty) in fields {
                    self.check_type(cx, ty)?;
                }
                self.declare(name)?;
                let linear = matches!(operation, TokenRecordStep::DeclareLinear(..));
                self.has_linear_records |= linear;
                let record = Record {
                    fields: fields
                        .iter()
                        .map(|(field, ty)| {
                            (
                                field.as_str(),
                                Field {
                                    declared: ty,
                                    held: None,
                                    loans: 0,
                                    exclusively_borrowed: false,
                                },
                            )
                        })
                        .collect(),
                    depth: self.domains.len(),
                    region: self.region,
                    packed: false,
                    linear,
                    loans: 0,
                };
                self.records.insert(name, record);
                if self.recording {
                    self.changes.push(Change::Record(name));
                }
            }
            TokenRecordStep::End(name) => {
                if self
                    .records
                    .get(name.as_str())
                    .is_some_and(Record::owns_linear_value)
                {
                    return Err(UNCONSUMED.into());
                }
            }
            TokenRecordStep::Put(name, field, source) => {
                let record = self.record(name)?;
                record.open("put")?;
                let field = record.field(field)?;
                if record.fields[field].1.held.is_some() {
                    return Err("put needs an empty token field".into());
                }
                let held = self
                    .tokens
                    .get(source.as_str())
                    .ok_or("put needs a live resource token")?;
                if held.borrowed() {
                    return Err("put cannot consume a borrowed token".into());
                }
                let held = self.stored(self.type_in(held)?);
                self.consume(source);
                self.records.get_mut(name.as_str()).unwrap().fields[field]
                    .1
                    .held = Some(held);
            }
            TokenRecordStep::Take(name, field, destination) => {
                let record = self.record(name)?;
                record.open("take")?;
                let field = record.field(field)?;
                let held = record.fields[field]
                    .1
                    .held
                    .as_ref()
                    .ok_or("take needs an occupied token field")?;
                let ty = self.type_in(held)?;
                self.declare(destination)?;
                self.records.get_mut(name.as_str()).unwrap().fields[field]
                    .1
                    .held = None;
                self.bind(destination, ty, Mode::Val);
            }
            TokenRecordStep::Pack(name, proofs) => {
                let record = self.record(name)?;
                record.open("pack")?;
                let mut by_field = FxMap::default();
                for (field, proof) in proofs {
                    if by_field.insert(record.field(field)?, proof).is_some() {
                        return Err("pack proof names must identify distinct token fields".into());
                    }
                }
                let shift = self.domains.len() - record.depth;
                let mut contents = Vec::with_capacity(record.fields.len());
                for (i, (_, field)) in record.fields.iter().enumerate() {
                    let held = field
                        .held
                        .as_ref()
                        .ok_or("pack needs every token field to be occupied")?;
                    let declared = field.declared;
                    let expected = Token {
                        carrier: Carrier::Declared(&declared.carrier),
                        location: shifted_by(&declared.location, shift)?,
                        contribution: shifted_by(&declared.contribution, shift)?,
                    };
                    self.check_field(
                        cx,
                        self.type_in(held)?,
                        &expected,
                        by_field.get(&i).copied(),
                    )?;
                    contents.push(self.stored(expected));
                }
                let record = self.records.get_mut(name.as_str()).unwrap();
                for ((_, field), held) in record.fields.iter_mut().zip(contents) {
                    field.held = Some(held);
                }
                record.packed = true;
            }
            TokenRecordStep::Unpack(name) => {
                let record = self.record(name)?;
                if !record.packed {
                    return Err("unpack needs a packed token record".into());
                }
                record.require_unborrowed()?;
                self.records.get_mut(name.as_str()).unwrap().packed = false;
            }
            TokenRecordStep::Move(source, destination) => {
                let record = self.record(source)?;
                if !record.packed {
                    return Err("move needs a packed token record".into());
                }
                record.require_unborrowed()?;
                self.declare(destination)?;
                let record = self.records.remove(source.as_str()).unwrap();
                self.records.insert(destination, record);
                if self.recording {
                    // The source belongs to this region. Its declaration is
                    // already logged, so rollback drops both bindings.
                    self.changes.push(Change::Record(destination));
                }
            }
            TokenRecordStep::Borrow(name, label, destination)
            | TokenRecordStep::BorrowMut(name, label, destination) => {
                let mode = if matches!(operation, TokenRecordStep::BorrowMut(..)) {
                    Mode::Mut
                } else {
                    Mode::Shr
                };
                let record = self
                    .records
                    .get(name.as_str())
                    .ok_or("unknown token record")?;
                if !record.packed {
                    return Err("borrow needs a packed token record".into());
                }
                let field = record.field(label)?;
                let storage = &record.fields[field].1;
                if storage.exclusively_borrowed || (mode == Mode::Mut && storage.loans != 0) {
                    return Err("token field already has an overlapping loan".into());
                }
                let held = storage
                    .held
                    .as_ref()
                    .ok_or("borrow needs an occupied token field")?;
                let ty = self.type_in(held)?;
                self.declare(destination)?;
                self.bind(destination, ty, mode);
                self.restore_record_loan(
                    destination,
                    Loan {
                        record: name,
                        field,
                        mode,
                        region: self.region,
                    },
                );
            }
            TokenRecordStep::Release(name) => {
                let loan = *self
                    .record_loans
                    .get(name.as_str())
                    .ok_or("release needs a live token record loan")?;
                if !self.tokens.contains_key(name.as_str()) {
                    return Err("release needs a live token record loan".into());
                }
                if !self.records.contains_key(loan.record) {
                    return Err("release needs the loan's token record".into());
                }
                self.consume(name);
            }
        }
        Ok(())
    }
}
