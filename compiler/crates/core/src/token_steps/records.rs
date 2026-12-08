//! Typed storage for the permission fields of local record places.
use super::*;
use crate::{PermissionRecordLayout, TokenEquality, TokenParam, TokenRecordStep};

const UNCONSUMED: &str =
    "a linear token record must be consumed before leaving its control-flow region";

struct Field<'a> {
    declared: FieldType<'a>,
    held: Option<Owned<'a>>,
    loans: usize,
    exclusively_borrowed: bool,
}

enum FieldType<'a> {
    Declared(&'a TokenType),
    Instantiated(Box<Token<'a>>),
    Borrowed,
}

struct PermissionInstance {
    head: Ty,
    indices: Vec<Term>,
    values: Vec<Term>,
    depth: usize,
}

pub(super) struct Record<'a> {
    fields: Vec<(&'a str, Field<'a>)>,
    depth: usize,
    pub(super) region: usize,
    packed: bool,
    linear: bool,
    mode: Mode,
    loans: usize,
    permission: Option<PermissionInstance>,
}

struct AppliedPermission<'a, 's> {
    head: Ty,
    discard: bool,
    layout: &'a PermissionRecordLayout,
    substitution: Substitution,
    arguments: Vec<Term>,
    images: Vec<Term>,
    domains: Cow<'s, [Term]>,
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
        self.require_consumed_except(region, &[])
    }

    pub(super) fn require_consumed_except(&self, region: usize, results: &[String]) -> Result<()> {
        self.require_released(region)?;
        if self.has_linear_records
            && self.records.iter().any(|(name, record)| {
                record.region >= region
                    && record.owns_linear_value()
                    && results.iter().all(|returned| returned != *name)
            })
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

    pub(super) fn consume_record(&mut self, name: &'a str) {
        let record = self
            .records
            .remove(name)
            .expect("checked live permission record");
        if self.recording && record.region < self.region {
            self.changes
                .push(Change::ConsumeRecord(name, Box::new(record)));
        }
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

    fn pack(
        &mut self,
        cx: &mut Context<'a, '_>,
        name: &str,
        proofs: &[(String, TokenEquality)],
    ) -> Result<()> {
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
            let expected = self.declared_type(field, shift)?;
            self.check_field(
                cx,
                self.type_in(held)?,
                &expected,
                by_field.get(&i).copied(),
            )?;
            contents.push(self.stored(expected));
        }
        let record = self.records.get_mut(name).unwrap();
        for ((_, field), held) in record.fields.iter_mut().zip(contents) {
            field.held = Some(held);
        }
        record.packed = true;
        Ok(())
    }

    fn declared_type(&self, field: &Field<'a>, shift: usize) -> Result<Token<'a>> {
        let (carrier, location, contribution) = match &field.declared {
            FieldType::Declared(ty) => (
                Carrier::Declared(&ty.carrier),
                &ty.location,
                &ty.contribution,
            ),
            FieldType::Instantiated(ty) => (ty.carrier.clone(), &ty.location, &ty.contribution),
            FieldType::Borrowed => return Err("cannot open a borrowed permission field".into()),
        };
        Ok(Token {
            carrier,
            location: shifted_by(location, shift)?,
            contribution: shifted_by(contribution, shift)?,
        })
    }

    fn borrow_field(
        &mut self,
        name: &'a str,
        label: &str,
        destination: &'a str,
        mode: Mode,
    ) -> Result<()> {
        let record = self.records.get(name).ok_or("unknown token record")?;
        if !record.packed {
            return Err("borrow needs a packed token record".into());
        }
        if record.mode == Mode::Shr && mode != Mode::Shr {
            return Err("a shared permission only lends shared fields".into());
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
        Ok(())
    }

    fn permission_application<'s>(
        &'s self,
        cx: &mut Context<'a, '_>,
        permission: &Ty,
        result_indices: &[(&str, Term)],
    ) -> Result<AppliedPermission<'a, 's>> {
        let mut environment = Environment::new(cx.program);
        environment.well_formed(cx.scope, permission)?;
        let Ty::Apply(name, types, keys) = environment.normalize(cx.scope, permission)? else {
            return Err("a record operation requires a nominal permission application".into());
        };
        let declaration = cx
            .program
            .generics
            .permissions
            .iter()
            .find(|decl| decl.name == name)
            .ok_or("a record operation requires a declared nominal permission")?;
        let layout = declaration
            .layout
            .as_ref()
            .ok_or("the permission has no checked record layout")?;
        let substitution = Substitution {
            types: declaration
                .parameters
                .iter()
                .map(|p| p.name.clone())
                .zip(types.iter().cloned())
                .collect(),
            indices: declaration
                .indices
                .iter()
                .cloned()
                .zip(keys.iter().cloned())
                .collect(),
        };
        let mut images = witness_arguments(
            &mut environment,
            cx.scope,
            &declaration.parameters,
            &declaration.bounds,
            &substitution,
            self.domains.len(),
        )?;
        let witnesses = cx.witnesses()?;
        let domains = self.with_witnesses(&witnesses.domains);
        let mut arguments = Vec::with_capacity(keys.len());
        for (domain, key) in layout.indices.iter().zip(keys) {
            let crate::Term::Var(key) = key else {
                return Err("a permission index must name a live logical binder".into());
            };
            let value =
                if let Some((_, value)) = result_indices.iter().find(|(name, _)| *name == key) {
                    value.clone()
                } else {
                    let position = self
                        .index_values
                        .get(key.as_str())
                        .ok_or("a permission index must be live")?;
                    bound(self.domains.len() - position - 1)?
                };
            let expected = substitute(&images, domain)?;
            cx.env.check_in_context(domains.iter(), &value, &expected)?;
            images.push(value.clone());
            arguments.push(value);
        }
        Ok(AppliedPermission {
            head: Ty::Apply(name, types, vec![]),
            discard: declaration.discard,
            layout,
            substitution,
            arguments,
            images,
            domains,
        })
    }

    fn pack_permission(
        &mut self,
        cx: &mut Context<'a, '_>,
        name: &str,
        permission: &Ty,
        values: &[Term],
        proofs: &[(String, TokenEquality)],
    ) -> Result<()> {
        let mut application = self.permission_application(cx, permission, &[])?;
        let record = self.record(name)?;
        record.open("pack")?;
        if !record.fields.iter().map(|(name, _)| *name).eq(application
            .layout
            .fields
            .iter()
            .map(|(name, _)| name.as_str()))
        {
            return Err("packed permission fields do not match its declaration".into());
        }
        if values.len() != application.layout.values.len() {
            return Err("packed permission has the wrong number of logical fields".into());
        }
        let mut value_types = Vec::with_capacity(values.len());
        for ((_, domain), value) in application.layout.values.iter().zip(values) {
            let expected = substitute(&application.images, domain)?;
            value_types.push(expected);
            application.images.push(value.clone());
        }
        if !values.is_empty() {
            cx.env.check_terms_in_context(
                application.domains.iter(),
                values.iter().zip(&value_types),
            )?;
        }
        let mut environment = Environment::new(cx.program);
        let shift = self.domains.len() - record.depth;
        for ((_, field), (_, schema)) in record.fields.iter().zip(&application.layout.fields) {
            let declared = self.declared_type(field, shift)?;
            let expected = Token::instantiate_in(
                schema,
                &application.images,
                &mut environment,
                cx.scope,
                Some(&application.substitution),
            )?;
            self.check_field(cx, declared, &expected, None)?;
        }
        let identity = PermissionInstance {
            head: application.head,
            indices: application.arguments,
            values: values.to_vec(),
            depth: self.domains.len(),
        };
        let linear = !application.discard;
        self.pack(cx, name, proofs)?;
        let record = self.records.get_mut(name).unwrap();
        record.permission = Some(identity);
        record.linear |= linear;
        self.has_linear_records |= linear;
        Ok(())
    }

    fn borrow_permission(
        &mut self,
        cx: &mut Context<'a, '_>,
        name: &'a str,
        expected: &Ty,
        label: &str,
        destination: &'a str,
        mode: Mode,
    ) -> Result<()> {
        if mode == Mode::Val {
            return Err("a field loan must borrow the permission".into());
        }
        let record = self.records.get(name).ok_or("unknown token record")?;
        let actual = record
            .permission
            .as_ref()
            .ok_or("typed borrow needs a packed nominal permission")?;
        self.match_permission(cx, actual, expected, &[])?;
        self.borrow_field(name, label, destination, mode)
    }

    fn match_permission(
        &self,
        cx: &mut Context<'a, '_>,
        actual: &PermissionInstance,
        expected: &Ty,
        result_indices: &[(&str, Term)],
    ) -> Result<()> {
        // Packing already checked this application. Reborrowing the same
        // nominal head at the same live binders needs no new proof context.
        if result_indices.is_empty()
            && let (Ty::Apply(name, types, keys), Ty::Apply(head, arguments, _)) =
                (expected, &actual.head)
            && name == head
            && types == arguments
            && keys.len() == actual.indices.len()
            && keys.iter().zip(&actual.indices).all(|(key, given)| {
                let (crate::Term::Var(name), Term::Bound { index }) = (key, given) else {
                    return false;
                };
                self.index_values
                    .get(name.as_str())
                    .is_some_and(|&position| {
                        actual.depth.checked_sub(*index as usize + 1) == Some(position)
                    })
            })
        {
            return Ok(());
        }
        let application = self.permission_application(cx, expected, result_indices)?;
        if actual.head != application.head {
            return Err("borrowed permission has a different nominal type".into());
        }
        let shift = self.domains.len() - actual.depth;
        for (given, expected) in actual.indices.iter().zip(&application.arguments) {
            let given = shifted_by(given, shift)?;
            if &given != expected
                && !cx
                    .env
                    .equal_in_context(&application.domains, &given, expected)?
            {
                return Err("borrowed permission has a different logical index".into());
            }
        }
        Ok(())
    }

    pub(super) fn permission_values(
        &self,
        cx: &mut Context<'a, '_>,
        name: &str,
        expected: &Ty,
        mode: Mode,
        result_indices: &[(&str, Term)],
    ) -> Result<Vec<Term>> {
        let record = self
            .records
            .get(name)
            .ok_or("unknown permission record argument")?;
        let actual = record
            .permission
            .as_ref()
            .ok_or("a record port needs a packed nominal permission")?;
        self.match_permission(cx, actual, expected, result_indices)?;
        match mode {
            Mode::Val => {
                if record.mode != Mode::Val {
                    return Err("cannot transfer a borrowed permission".into());
                }
                record.require_unborrowed()?;
            }
            Mode::Mut => {
                if record.mode == Mode::Shr {
                    return Err("cannot borrow a shared permission exclusively".into());
                }
                record.require_unborrowed()?;
            }
            Mode::Shr => {
                if record
                    .fields
                    .iter()
                    .any(|(_, field)| field.exclusively_borrowed)
                {
                    return Err("cannot share a permission with an exclusive field loan".into());
                }
            }
        }
        let shift = self.domains.len() - actual.depth;
        actual
            .values
            .iter()
            .map(|value| shifted_by(value, shift))
            .collect()
    }

    pub(super) fn seed_permission(
        &mut self,
        cx: &mut Context<'a, '_>,
        name: &'a str,
        ty: &Ty,
        mode: Mode,
    ) -> Result<()> {
        let AppliedPermission {
            head,
            discard,
            layout,
            substitution,
            arguments,
            images,
            ..
        } = self.permission_application(cx, ty, &[])?;
        let witness = cx.witnesses()?;
        self.declare(name)?;
        for (index, (_, domain)) in layout.values.iter().enumerate() {
            let domain = result_domain(&images, index, domain)?;
            self.domains.push(domain);
        }
        if !layout.values.is_empty() {
            cx.env
                .check_telescope(&self.with_witnesses(&witness.domains))?;
        }
        let count = layout.values.len();
        let values = (0..count).rev().map(bound).collect::<Result<_>>()?;
        let indices = arguments
            .iter()
            .map(|index| shifted_by(index, count))
            .collect::<Result<_>>()?;
        let images = result_images(&images, count)?;
        let depth = self.domains.len();
        let mut environment = Environment::new(cx.program);
        let fields = layout
            .fields
            .iter()
            .map(|(field, schema)| {
                let ty = Token::instantiate_in(
                    schema,
                    &images,
                    &mut environment,
                    cx.scope,
                    Some(&substitution),
                )?;
                let (domains, model, loc) =
                    token_domains(cx.program, cx.scope, &self.domains, ty.carrier.as_ref())?;
                cx.env.check_in_context(&domains, &ty.location, &loc)?;
                cx.env
                    .check_in_context(&domains, &ty.contribution, &model)?;
                Ok((
                    field.as_str(),
                    Field {
                        declared: if mode == Mode::Val {
                            FieldType::Instantiated(Box::new(ty.clone()))
                        } else {
                            FieldType::Borrowed
                        },
                        held: Some(Owned {
                            ty,
                            mode,
                            binder_depth: depth,
                            introduced_at: 0,
                        }),
                        loans: 0,
                        exclusively_borrowed: false,
                    },
                ))
            })
            .collect::<Result<_>>()?;
        let linear = mode == Mode::Val && !discard;
        self.has_linear_records |= linear;
        self.records.insert(
            name,
            Record {
                fields,
                depth,
                region: self.region,
                packed: true,
                linear,
                mode,
                loans: 0,
                permission: Some(PermissionInstance {
                    head,
                    indices,
                    values,
                    depth,
                }),
            },
        );
        if self.recording {
            self.changes.push(Change::Record(name));
        }
        Ok(())
    }

    pub(super) fn check_record_outputs(
        &self,
        cx: &mut Context<'a, '_>,
        permissions: &[Ty],
        result_indices: &[(&str, Term)],
    ) -> Result<()> {
        for permission in permissions {
            self.permission_application(cx, permission, result_indices)?;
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
                                    declared: FieldType::Declared(ty),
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
                    mode: Mode::Val,
                    loans: 0,
                    permission: None,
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
                self.pack(cx, name, proofs)?;
            }
            TokenRecordStep::PackAs(name, permission, values, proofs) => {
                self.pack_permission(cx, name, permission, values, proofs)?;
            }
            TokenRecordStep::Unpack(name) => {
                let record = self.record(name)?;
                if !record.packed {
                    return Err("unpack needs a packed token record".into());
                }
                if record.mode != Mode::Val {
                    return Err("cannot unpack a borrowed permission".into());
                }
                record.require_unborrowed()?;
                let record = self.records.get_mut(name.as_str()).unwrap();
                record.packed = false;
                record.permission = None;
            }
            TokenRecordStep::Move(source, destination) => {
                let record = self.record(source)?;
                if !record.packed {
                    return Err("move needs a packed token record".into());
                }
                if record.mode != Mode::Val {
                    return Err("cannot move a borrowed permission".into());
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
            TokenRecordStep::Borrow(name, label, destination) => {
                self.borrow_field(name, label, destination, Mode::Shr)?;
            }
            TokenRecordStep::BorrowMut(name, label, destination) => {
                self.borrow_field(name, label, destination, Mode::Mut)?;
            }
            TokenRecordStep::BorrowAs(name, permission, label, destination, mode) => {
                self.borrow_permission(cx, name, permission, label, destination, *mode)?;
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

pub(super) fn check_layouts(env: &mut CheckedLogicEnv, program: &Program) -> Result<()> {
    let contracts = FxMap::default();
    let templates = FxMap::default();
    for declaration in &program.generics.permissions {
        let Some(layout) = &declaration.layout else {
            continue;
        };
        if layout.indices.len() != declaration.indices.len() || layout.fields.is_empty() {
            return Err(
                "a permission record layout must describe its declared indices and token fields"
                    .into(),
            );
        }
        let mut names = HashSet::new();
        if !layout
            .values
            .iter()
            .map(|(name, _)| name)
            .chain(layout.fields.iter().map(|(name, _)| name))
            .all(|name| names.insert(name))
        {
            return Err("duplicate permission record field".into());
        }
        let scope = Scope {
            parameters: declaration.parameters.clone(),
            bounds: declaration.bounds.clone(),
            ..Scope::default()
        };
        let signature = TokenContract {
            index_inputs: declaration.indices.clone(),
            shared_records: vec![],
            owned_records: vec![],
            mutable_records: vec![],
            post_record_domains: vec![],
            domains: layout
                .indices
                .iter()
                .chain(layout.values.iter().map(|(_, domain)| domain))
                .cloned()
                .collect(),
            needs: layout
                .fields
                .iter()
                .map(|(name, ty)| TokenParam {
                    name: name.clone(),
                    ty: ty.clone(),
                    mode: Mode::Val,
                })
                .collect(),
            results: vec![],
            gives: vec![],
            record_gives: vec![],
            record_result_indices: vec![],
        };
        let mut context = Context {
            program,
            env,
            scope: &scope,
            contracts: &contracts,
            templates: &templates,
            contract: None,
            certified: false,
            resource_step: true,
            runtime_calls: false,
        };
        State::default().seed(&mut context, &signature)?;
    }
    Ok(())
}
