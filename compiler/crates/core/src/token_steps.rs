//! Typed primitive token bindings, checked before removing ghost operations
//! from the executable body. Signatures move or borrow existing token
//! contributions at typed resource calls.
mod members;
mod records;

use crate::generics::{
    calls::{instantiate, member_scope},
    declarations::{impl_scope, trait_scope},
    environment::{Environment, Scope},
    substitute::Substitution,
};
use crate::intern::FxMap;
use crate::logical_witness::{
    Scope as WitnessScope, borrowed_validation, create_requirement, create_result_types,
    joined_contribution, selected, shifted_by, token_domains, update_requirement,
};
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::source_fact_scope::Declaration;
use crate::typed_postcondition::join::substitute;
use crate::{
    CallTarget, FnDecl, GenericFnDecl, LArg, Mode, Program, Stmt, TokenContract, TokenFamily,
    TokenInput, TokenProof, TokenStep, TokenType, TraitApplication, Ty, TypeParameter,
};
use std::borrow::Cow;
use std::collections::HashSet;
use std::rc::Rc;

use records::Record;

type Result<T> = std::result::Result<T, String>;

fn call_argument(argument: &LArg) -> (&str, Mode) {
    match argument {
        LArg::Own(name) => (name, Mode::Val),
        LArg::Shr(name) => (name, Mode::Shr),
        LArg::Mut(name) => (name, Mode::Mut),
    }
}

fn result_indices<T>(
    contract: &TokenContract,
    value: impl Fn(usize) -> Result<T>,
) -> Result<Vec<(&str, T)>> {
    if contract.record_result_indices.is_empty() {
        return Ok(vec![]);
    }
    let mut names: HashSet<_> = contract.index_inputs.iter().map(String::as_str).collect();
    let mut positions = HashSet::new();
    contract
        .record_result_indices
        .iter()
        .map(|(name, position)| {
            if !names.insert(name.as_str()) || !positions.insert(*position) {
                return Err("logical result index declarations must be distinct".into());
            }
            if *position >= contract.results.len() {
                return Err("logical result index needs a declared result".into());
            }
            Ok((name.as_str(), value(*position)?))
        })
        .collect()
}

#[derive(Clone)]
struct Token<'a> {
    carrier: Carrier<'a>,
    location: Term,
    contribution: Term,
}

#[derive(Clone)]
enum Carrier<'a> {
    Declared(&'a Ty),
    Applied(Rc<Ty>),
}

impl AsRef<Ty> for Carrier<'_> {
    fn as_ref(&self) -> &Ty {
        match self {
            Self::Declared(ty) => ty,
            Self::Applied(ty) => ty,
        }
    }
}

impl<'a> Token<'a> {
    fn instantiate(ty: &'a TokenType, args: &[Term]) -> Result<Self> {
        Ok(Self {
            carrier: Carrier::Declared(&ty.carrier),
            location: substitute(args, &ty.location)?,
            contribution: substitute(args, &ty.contribution)?,
        })
    }

    fn instantiate_in(
        ty: &'a TokenType,
        images: &[Term],
        generics: &mut Environment<'_>,
        scope: &Scope,
        substitution: Option<&Substitution>,
    ) -> Result<Self> {
        let mut token = Self::instantiate(ty, images)?;
        if let Some(substitution) = substitution {
            let carrier = generics.normalize(scope, &substitution.ty(&ty.carrier))?;
            if carrier != ty.carrier {
                token.carrier = Carrier::Applied(Rc::new(carrier));
            }
        }
        Ok(token)
    }

    fn into_type(self) -> TokenType {
        TokenType {
            carrier: self.carrier.as_ref().clone(),
            location: self.location,
            contribution: self.contribution,
        }
    }
}

struct Owned<'a> {
    ty: Token<'a>,
    mode: Mode,
    binder_depth: usize,
    introduced_at: usize,
}

impl Owned<'_> {
    fn borrowed(&self) -> bool {
        self.mode != Mode::Val
    }
}

struct Context<'a, 'e> {
    program: &'a Program,
    env: &'e mut CheckedLogicEnv,
    scope: &'e Scope,
    contracts: &'e FxMap<&'a str, &'a FnDecl>,
    templates: &'e FxMap<&'a str, &'a GenericFnDecl>,
    contract: Option<&'a TokenContract>,
    certified: bool,
    resource_step: bool,
    runtime_calls: bool,
}

impl Context<'_, '_> {
    fn witnesses(&self) -> Result<WitnessScope> {
        WitnessScope::new_in(
            &self.program.generics.traits,
            &self.scope.parameters,
            &self.scope.bounds,
            Some(self.program),
        )
    }
}

struct CallContract<'a, 't> {
    contract: &'a TokenContract,
    witness_arguments: &'t [Term],
    substitution: Option<&'t Substitution>,
}

fn instance_witnesses(
    program: &Program,
    scope: &Scope,
    template: &GenericFnDecl,
    types: &[Ty],
    indices: &[crate::Term],
    depth: usize,
) -> Result<(Vec<Term>, Substitution)> {
    let mut environment = Environment::new(program);
    instantiate(&mut environment, scope, template, types, indices)?;
    let substitution = Substitution {
        types: template
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .zip(types.iter().cloned())
            .collect(),
        indices: template
            .definition
            .lparams
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .collect(),
    };
    let witnesses = witness_arguments(
        &mut environment,
        scope,
        &template.parameters,
        &template.bounds,
        &substitution,
        depth,
    )?;
    Ok((witnesses, substitution))
}

fn witness_arguments(
    environment: &mut Environment<'_>,
    scope: &Scope,
    parameters: &[TypeParameter],
    bounds: &[TraitApplication],
    substitution: &Substitution,
    depth: usize,
) -> Result<Vec<Term>> {
    let program = environment.program;
    let caller = WitnessScope::new_in(
        &program.generics.traits,
        &scope.parameters,
        &scope.bounds,
        Some(program),
    )?;
    let declaration =
        WitnessScope::new_in(&program.generics.traits, parameters, bounds, Some(program))?;
    let mut witnesses = Vec::with_capacity(parameters.len() + declaration.evidence.len());
    for parameter in parameters {
        let ty = substitution
            .types
            .get(&parameter.name)
            .ok_or("missing type argument for resource signature")?;
        let ty = environment.normalize(scope, ty)?;
        let model = crate::runtime_model::model_type(Some(program), &caller.models, &ty)?;
        witnesses.push(shifted_by(&model, depth)?);
    }
    for (bound, _) in declaration.evidence {
        let witness = selected(
            program,
            scope,
            &caller.models,
            &caller.evidence,
            &substitution.application(&bound),
        )?;
        witnesses.push(shifted_by(&witness, depth)?);
    }
    Ok(witnesses)
}

/// Result types in the caller's telescope, before admitting the call.
/// Token indices are scoped after all of the logical result binders.
pub struct TokenCallResults {
    pub logical: Vec<Term>,
    pub tokens: Vec<TokenType>,
}

pub struct RecordCallResult {
    pub permission: Ty,
    pub fields: TokenCallResults,
}

pub struct TokenCallInputs<'a> {
    pub types: &'a [Ty],
    pub indices: &'a [crate::Term],
    pub logical: &'a [Term],
    /// Elaboration's view of the shared record fields. Core derives these
    /// from its own checked records when it checks the call.
    pub record_fields: &'a [Term],
    pub depth: usize,
}

/// Derive one logical formal's type at the caller's preceding arguments.
pub fn token_call_argument_type(
    program: &Program,
    scope: &Scope,
    callee: &GenericFnDecl,
    arguments: TokenCallInputs<'_>,
) -> Result<Term> {
    let contract = callee
        .definition
        .token_contract
        .as_ref()
        .ok_or("typed resource call needs a typed token signature")?;
    let position = arguments.logical.len();
    let domain = contract
        .domains
        .get(position)
        .or_else(|| {
            contract
                .post_record_domains
                .get(position - contract.domains.len())
        })
        .ok_or("typed resource call has no such logical formal")?;
    let (images, _) = token_call_images(program, scope, callee, contract, arguments)?;
    substitute(&images, domain)
}

fn token_call_images<'a>(
    program: &Program,
    scope: &Scope,
    callee: &GenericFnDecl,
    contract: &TokenContract,
    arguments: TokenCallInputs<'a>,
) -> Result<(Cow<'a, [Term]>, Option<Substitution>)> {
    let (before, after) = arguments
        .logical
        .split_at(arguments.logical.len().min(contract.domains.len()));
    let inputs = [before, arguments.record_fields, after];
    if callee.parameters.is_empty() && callee.bounds.is_empty() && arguments.indices.is_empty() {
        let inputs = if arguments.record_fields.is_empty() {
            Cow::Borrowed(arguments.logical)
        } else {
            Cow::Owned(inputs.concat())
        };
        return Ok((inputs, None));
    }
    let (mut witnesses, substitution) = instance_witnesses(
        program,
        scope,
        callee,
        arguments.types,
        arguments.indices,
        arguments.depth,
    )?;
    for input in inputs {
        witnesses.extend_from_slice(input);
    }
    Ok((Cow::Owned(witnesses), Some(substitution)))
}

/// Instantiate the permission slots an elaborator must supply with existing tokens.
pub fn token_call_needs(
    program: &Program,
    scope: &Scope,
    callee: &GenericFnDecl,
    arguments: TokenCallInputs<'_>,
    slots: std::ops::Range<usize>,
) -> Result<Vec<TokenType>> {
    let contract = callee
        .definition
        .token_contract
        .as_ref()
        .ok_or("typed resource call needs a typed token signature")?;
    if arguments.logical.len() != contract.logical_arity() {
        return Err("typed resource call has the wrong logical arity".into());
    }
    let needs = contract
        .needs
        .get(slots)
        .ok_or("typed resource call has no such permission formals")?;
    let (images, substitution) = token_call_images(program, scope, callee, contract, arguments)?;
    let mut environment = Environment::new(program);
    needs
        .iter()
        .map(|p| {
            Token::instantiate_in(
                &p.ty,
                &images,
                &mut environment,
                scope,
                substitution.as_ref(),
            )
            .map(Token::into_type)
        })
        .collect()
}

/// Derive result types for elaboration. Core independently checks the logical
/// inputs and ledger transfers before admitting any result.
pub fn token_call_results(
    program: &Program,
    scope: &Scope,
    callee: &GenericFnDecl,
    arguments: TokenCallInputs<'_>,
    bind_tokens: bool,
    record_shapes: &[TokenCallResults],
) -> Result<(TokenCallResults, Vec<RecordCallResult>)> {
    let contract = callee
        .definition
        .token_contract
        .as_ref()
        .ok_or("typed resource call needs a typed token signature")?;
    if arguments.logical.len() != contract.logical_arity() {
        return Err("typed resource call has the wrong logical arity".into());
    }
    if record_shapes.len() != contract.record_gives.len() {
        return Err("typed resource call has the wrong record output shape".into());
    }
    let (inputs, substitution) = token_call_images(program, scope, callee, contract, arguments)?;
    let mut result_environment = None;
    let mut instantiate = |domains: &[Term], outputs: &[TokenType], offset| {
        let logical = domains
            .iter()
            .enumerate()
            .map(|(count, domain)| result_domain(&inputs, offset + count, domain))
            .collect::<Result<Vec<_>>>()?;
        let mut tokens = Vec::with_capacity(outputs.len());
        if !outputs.is_empty() {
            let images = result_images(&inputs, offset + logical.len())?;
            let environment = result_environment.get_or_insert_with(|| Environment::new(program));
            for ty in outputs {
                let token =
                    Token::instantiate_in(ty, &images, environment, scope, substitution.as_ref())?;
                tokens.push(token.into_type());
            }
        }
        Ok::<_, String>(TokenCallResults { logical, tokens })
    };
    let ordinary = instantiate(
        &contract.results,
        if bind_tokens { &contract.gives } else { &[] },
        0,
    )?;
    let mut offset = ordinary.logical.len();
    let mut records = Vec::with_capacity(record_shapes.len());
    for (ty, shape) in contract.record_gives.iter().zip(record_shapes) {
        let fields = instantiate(&shape.logical, &shape.tokens, offset)?;
        offset += fields.logical.len();
        let permission = substitution
            .as_ref()
            .map_or_else(|| ty.clone(), |subst| subst.ty(ty));
        records.push(RecordCallResult { permission, fields });
    }
    Ok((ordinary, records))
}

fn equality(env: &mut CheckedLogicEnv, domains: &[Term], ty: Term, a: Term, b: Term) -> Result<()> {
    index_equality(env, domains, ty, a, b, None)
}

fn index_equality(
    env: &mut CheckedLogicEnv,
    domains: &[Term],
    ty: Term,
    a: Term,
    b: Term,
    evidence: Option<&Term>,
) -> Result<()> {
    let apply = |name: &str, args: Vec<Term>| {
        args.into_iter().fold(
            Term::Constant {
                name: name.into(),
                levels: vec![1],
            },
            |function, arg| Term::App {
                r#fn: Box::new(function),
                arg: Box::new(arg),
            },
        )
    };
    let proof = match evidence {
        Some(proof) => Cow::Borrowed(proof),
        None => Cow::Owned(apply("Eq.refl", vec![ty.clone(), a.clone()])),
    };
    let goal = apply("Eq", vec![ty, a, b]);
    env.check_in_context(domains, &proof, &goal)
}

fn bound(index: usize) -> Result<Term> {
    Ok(Term::Bound {
        index: u32::try_from(index).map_err(|_| "typed resource binder overflow")?,
    })
}

fn result_images(arguments: &[Term], output_count: usize) -> Result<Vec<Term>> {
    arguments
        .iter()
        .map(|argument| shifted_by(argument, output_count))
        .chain((0..output_count).rev().map(bound))
        .collect()
}

fn result_domain(arguments: &[Term], count: usize, domain: &Term) -> Result<Term> {
    substitute(&result_images(arguments, count)?, domain)
}

#[derive(Default)]
struct State<'a> {
    tokens: FxMap<&'a str, Owned<'a>>,
    records: FxMap<&'a str, Record<'a>>,
    has_linear_records: bool,
    record_loans: FxMap<&'a str, records::Loan<'a>>,
    region: usize,
    names: HashSet<&'a str>,
    domains: Vec<Term>,
    input_depth: usize,
    index_values: FxMap<&'a str, usize>,
    captures: FxMap<&'a str, usize>,
    changes: Vec<Change<'a>>,
    recording: bool,
}

enum Change<'a> {
    Declare(&'a str),
    Record(&'a str),
    Consume(&'a str, Owned<'a>),
    ConsumeRecord(&'a str, Box<Record<'a>>),
    ReleaseLoan(&'a str, records::Loan<'a>),
}

#[derive(Clone, Copy)]
struct Entry {
    domains: usize,
    changes: usize,
    region: usize,
    was_recording: bool,
}

struct LoopEdges<'a> {
    label: &'a str,
    entry: Entry,
    exit: Option<ConsumedPermissions<'a>>,
}

#[derive(Default)]
struct ConsumedPermissions<'a> {
    tokens: Vec<&'a str>,
    records: Vec<&'a str>,
}

fn contains_step(statement: &Stmt) -> bool {
    match statement {
        Stmt::TokenStep(_) | Stmt::LogicalIf(..) => true,
        Stmt::Block(statements) => statements.iter().any(contains_step),
        Stmt::Ite(_, yes, no) => contains_step(yes) || contains_step(no),
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            arms.iter().any(|arm| contains_step(&arm.body))
        }
        Stmt::Loop(_, body) => contains_step(body),
        _ => false,
    }
}

fn is_closed(term: &Term) -> bool {
    let mut pending = vec![(term, 0)];
    while let Some((term, depth)) = pending.pop() {
        match term {
            Term::Bound { index } if *index >= depth => return false,
            Term::App { r#fn, arg } => pending.extend([(r#fn.as_ref(), depth), (arg, depth)]),
            Term::Lam { domain, body } | Term::Pi { domain, body } => {
                pending.extend([(domain.as_ref(), depth), (body, depth + 1)]);
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => {
                pending.extend([(r#type.as_ref(), depth), (value, depth), (body, depth + 1)]);
            }
            _ => {}
        }
    }
    true
}

impl<'a> State<'a> {
    fn index_result(&mut self, scope: &Scope, name: &'a str) {
        // A freshly introduced value cannot stand for an index in a
        // caller's declared abstract bound.
        if !scope.bounds.iter().any(|bound| {
            bound
                .indices
                .iter()
                .any(|index| matches!(index, crate::Term::Var(key) if key == name))
        }) {
            self.index_values.insert(name, self.domains.len());
        }
    }

    fn applied_family(&self, witnesses: usize, family: &TokenFamily) -> Result<Term> {
        let (family, captures) = family.parts();
        // The two contexts have different binders. Only explicit arguments
        // may connect the ledger and the ordinary certificate.
        if !is_closed(family) {
            return Err("resource export family must be closed".into());
        }
        let mut exported = family.clone();
        for index in (0..witnesses).rev() {
            exported = Term::App {
                r#fn: Box::new(exported),
                arg: Box::new(bound(self.domains.len() + index)?),
            };
        }
        for capture in captures {
            let index = self
                .captures
                .get(capture.as_str())
                .copied()
                .ok_or("resource proof needs a recorded snapshot")?;
            exported = Term::App {
                r#fn: Box::new(exported),
                arg: Box::new(bound(self.domains.len() - index - 1)?),
            };
        }
        Ok(exported)
    }

    fn applied_predicate(&self, cx: &mut Context<'a, '_>, proof: &TokenProof) -> Result<Term> {
        let witnesses = cx.witnesses()?;
        let applied = self.applied_family(witnesses.domains.len(), proof)?;
        let domains = self.with_witnesses(&witnesses.domains);
        cx.env
            .check_in_context(domains.iter(), &applied, &Term::Sort { level: 0 })?;
        Ok(applied)
    }

    fn check_export(
        &self,
        cx: &mut Context<'a, '_>,
        domains: &[Term],
        proposition: &Term,
        step: &TokenStep,
    ) -> Result<()> {
        let Some((_, proof)) = step.exported_proof() else {
            return Ok(());
        };
        let exported = self.applied_predicate(cx, proof)?;
        equality(
            cx.env,
            domains,
            Term::Sort { level: 0 },
            proposition.clone(),
            exported,
        )
        .map_err(|_| "exported token proof does not match the current contribution".into())
    }

    fn check_input(
        &self,
        cx: &mut Context<'a, '_>,
        domains: &[Term],
        proposition: &Term,
        input: &TokenInput,
    ) -> Result<()> {
        match input {
            TokenInput::Term(proof) => cx.env.check_in_context(domains, proof, proposition),
            TokenInput::Required { proof, .. } => {
                if !cx.certified {
                    return Err(
                        "resource proof requirement needs a checked runtime certificate".into(),
                    );
                }
                let predicate = self.applied_predicate(cx, proof)?;
                equality(
                    cx.env,
                    domains,
                    Term::Sort { level: 0 },
                    proposition.clone(),
                    predicate,
                )
                .map_err(|_| "runtime resource proof does not match the ledger requirement".into())
            }
        }
    }

    fn declare(&mut self, name: &'a str) -> Result<()> {
        if self.names.insert(name) {
            if self.recording {
                self.changes.push(Change::Declare(name));
            }
            Ok(())
        } else {
            Err("token step result name is already bound".into())
        }
    }

    fn bind(&mut self, name: &'a str, ty: Token<'a>, mode: Mode) {
        self.tokens.insert(
            name,
            Owned {
                ty,
                mode,
                binder_depth: self.domains.len(),
                // This binding's declaration has already been logged if a
                // region is active. A later entry at this position sees it.
                introduced_at: self.changes.len(),
            },
        );
    }

    fn consume(&mut self, name: &'a str) {
        let owned = self.tokens.remove(name).expect("checked live token");
        if owned.borrowed()
            && let Some(loan) = self.remove_record_loan(name)
            && self.recording
        {
            self.changes.push(Change::ReleaseLoan(name, loan));
        }
        if self.recording {
            self.changes.push(Change::Consume(name, owned));
        }
    }

    fn enter_region(&mut self) -> Entry {
        self.region += 1;
        Entry {
            domains: self.domains.len(),
            changes: self.changes.len(),
            region: self.region,
            was_recording: std::mem::replace(&mut self.recording, true),
        }
    }

    fn rollback(&mut self, entry: Entry) {
        while self.changes.len() > entry.changes {
            match self.changes.pop().expect("an outstanding change") {
                Change::Declare(name) => {
                    if self
                        .tokens
                        .remove(name)
                        .is_some_and(|token| token.borrowed())
                    {
                        self.remove_record_loan(name);
                    }
                    self.names.remove(name);
                    if !self.index_values.is_empty() {
                        self.index_values.remove(name);
                    }
                    if !self.captures.is_empty() {
                        self.captures.remove(name);
                    }
                }
                Change::Consume(name, owned) => {
                    self.tokens.insert(name, owned);
                }
                Change::ConsumeRecord(name, record) => {
                    self.records.insert(name, *record);
                }
                Change::Record(name) => {
                    self.records.remove(name);
                }
                Change::ReleaseLoan(name, loan) if loan.region < entry.region => {
                    self.restore_record_loan(name, loan);
                }
                Change::ReleaseLoan(..) => {}
            }
        }
        self.domains.truncate(entry.domains);
    }

    fn leave_region(&mut self, entry: Entry, joined: Option<ConsumedPermissions<'a>>) -> bool {
        self.region -= 1;
        self.recording = entry.was_recording;
        let Some(consumed) = joined else { return false };
        for name in consumed.tokens {
            self.consume(name);
        }
        for name in consumed.records {
            self.consume_record(name);
        }
        true
    }

    /// An edge records which inherited permissions were consumed.
    fn consumed(&self, entry: Entry) -> ConsumedPermissions<'a> {
        let mut consumed = ConsumedPermissions::default();
        for change in &self.changes[entry.changes..] {
            match change {
                Change::Consume(name, owned) if owned.introduced_at <= entry.changes => {
                    consumed.tokens.push(*name);
                }
                Change::ConsumeRecord(name, record) if record.region < entry.region => {
                    consumed.records.push(*name);
                }
                _ => {}
            }
        }
        consumed
    }

    fn merge_edge(&self, entry: Entry, joined: &mut Option<ConsumedPermissions<'a>>) -> Result<()> {
        self.require_consumed(entry.region)?;
        let mut consumed = self.consumed(entry);
        consumed.tokens.sort_unstable();
        consumed.records.sort_unstable();
        if let Some(previous) = joined {
            if previous.tokens != consumed.tokens {
                return Err("paths disagree on live primitive tokens".into());
            }
            if previous.records != consumed.records {
                return Err("paths disagree on live permission records".into());
            }
        } else {
            *joined = Some(consumed);
        }
        Ok(())
    }

    fn check_backedge(&self, entry: Entry) -> Result<()> {
        self.require_consumed(entry.region)?;
        let consumed = self.consumed(entry);
        if !consumed.tokens.is_empty() {
            return Err("loop backedge changes live primitive tokens".into());
        }
        if !consumed.records.is_empty() {
            return Err("loop backedge changes live permission records".into());
        }
        Ok(())
    }

    fn type_in(&self, owned: &Owned<'a>) -> Result<Token<'a>> {
        let count = self.domains.len() - owned.binder_depth;
        Ok(Token {
            carrier: owned.ty.carrier.clone(),
            location: shifted_by(&owned.ty.location, count)?,
            contribution: shifted_by(&owned.ty.contribution, count)?,
        })
    }

    fn same_location(&self, cx: &mut Context<'a, '_>, a: &Token<'a>, b: &Token<'a>) -> Result<()> {
        if a.carrier.as_ref() != b.carrier.as_ref() {
            return Err("primitive token carriers differ".into());
        }
        if a.location != b.location {
            let (domains, _, loc) =
                token_domains(cx.program, cx.scope, &self.domains, a.carrier.as_ref())?;
            equality(
                cx.env,
                &domains,
                loc,
                a.location.clone(),
                b.location.clone(),
            )?;
        }
        Ok(())
    }

    fn match_type(
        &self,
        cx: &mut Context<'a, '_>,
        actual: Token<'a>,
        expected: Token<'a>,
    ) -> Result<()> {
        self.same_location(cx, &actual, &expected)?;
        if actual.contribution != expected.contribution {
            let (domains, model, _) =
                token_domains(cx.program, cx.scope, &self.domains, actual.carrier.as_ref())?;
            equality(
                cx.env,
                &domains,
                model,
                actual.contribution,
                expected.contribution,
            )?;
        }
        Ok(())
    }

    fn check_type(&self, cx: &mut Context<'a, '_>, ty: &TokenType) -> Result<()> {
        let (domains, model, loc) =
            token_domains(cx.program, cx.scope, &self.domains, &ty.carrier)?;
        cx.env.check_in_context(&domains, &ty.location, &loc)?;
        cx.env.check_in_context(&domains, &ty.contribution, &model)
    }

    fn with_witnesses<'s>(&'s self, witness_domains: &[Term]) -> Cow<'s, [Term]> {
        if witness_domains.is_empty() {
            Cow::Borrowed(&self.domains)
        } else {
            Cow::Owned([witness_domains, self.domains.as_slice()].concat())
        }
    }

    fn seed(&mut self, cx: &mut Context<'a, '_>, signature: &'a TokenContract) -> Result<()> {
        if !signature.post_record_domains.is_empty() && !signature.has_record_inputs() {
            return Err("post-record inputs need a record port".into());
        }
        let witness = cx.witnesses()?;
        self.domains.extend_from_slice(&signature.domains);
        cx.env
            .check_telescope(&self.with_witnesses(&witness.domains))?;
        if signature.index_inputs.len() > signature.domains.len() {
            return Err("typed token signature lacks index input domains".into());
        }
        for (position, name) in signature.index_inputs.iter().enumerate() {
            self.declare(name)?;
            self.index_values.insert(name, position);
        }
        for (name, ty) in &signature.shared_records {
            self.seed_permission(cx, name, ty, Mode::Shr)?;
        }
        for (name, ty) in &signature.owned_records {
            self.seed_permission(cx, name, ty, Mode::Val)?;
        }
        for (name, ty) in &signature.mutable_records {
            self.seed_permission(cx, name, ty, Mode::Mut)?;
        }
        if !signature.post_record_domains.is_empty() {
            self.domains
                .extend_from_slice(&signature.post_record_domains);
            cx.env
                .check_telescope(&self.with_witnesses(&witness.domains))?;
        }
        self.input_depth = self.domains.len();
        for param in &signature.needs {
            self.check_type(cx, &param.ty)?;
            self.declare(&param.name)?;
            self.bind(
                &param.name,
                Token {
                    carrier: Carrier::Declared(&param.ty.carrier),
                    location: param.ty.location.clone(),
                    contribution: param.ty.contribution.clone(),
                },
                param.mode,
            );
        }
        let entry_depth = self.domains.len();
        if !signature.results.is_empty() {
            self.domains.extend_from_slice(&signature.results);
            cx.env
                .check_telescope(&self.with_witnesses(&witness.domains))?;
        }
        for ty in &signature.gives {
            self.check_type(cx, ty)?;
        }
        let indices = result_indices(signature, |position| {
            bound(signature.results.len() - position - 1)
        })?;
        self.check_record_outputs(cx, &signature.record_gives, &indices)?;
        self.domains.truncate(entry_depth);
        Ok(())
    }

    fn call(
        &mut self,
        cx: &mut Context<'a, '_>,
        callee: CallContract<'a, '_>,
        arguments: &[Term],
        tokens: &'a [LArg],
        results: &'a [String],
    ) -> Result<()> {
        let signature = callee.contract;
        if arguments.len() != signature.logical_arity()
            || tokens.len()
                != signature.needs.len()
                    + signature.shared_records.len()
                    + signature.owned_records.len()
                    + signature.mutable_records.len()
            || results.len()
                != signature.results.len() + signature.gives.len() + signature.record_gives.len()
        {
            return Err("typed resource call has the wrong arity".into());
        }
        let witness = cx.witnesses()?;
        let domains = self.with_witnesses(&witness.domains);
        let witness_count = callee.witness_arguments.len();
        let (before, after) = arguments.split_at(signature.domains.len());
        let mut inputs = if witness_count == 0 {
            Cow::Borrowed(before)
        } else {
            Cow::Owned([callee.witness_arguments, before].concat())
        };
        for (i, (argument, domain)) in before.iter().zip(&signature.domains).enumerate() {
            cx.env.check_in_context(
                domains.iter(),
                argument,
                &substitute(&inputs[..witness_count + i], domain)?,
            )?;
        }
        let records = signature
            .shared_records
            .iter()
            .map(|record| (record, Mode::Shr))
            .chain(
                signature
                    .owned_records
                    .iter()
                    .map(|record| (record, Mode::Val)),
            )
            .chain(
                signature
                    .mutable_records
                    .iter()
                    .map(|record| (record, Mode::Mut)),
            );
        let mut supplied = (!signature.owned_records.is_empty()
            || !signature.mutable_records.is_empty())
        .then(FxMap::default);
        for (((_, permission), expected_mode), argument) in
            records.zip(&tokens[signature.needs.len()..])
        {
            let (name, mode) = call_argument(argument);
            if mode != expected_mode {
                return Err("permission record argument has the wrong mode".into());
            }
            if let Some(supplied) = &mut supplied
                && supplied
                    .insert(name, mode)
                    .is_some_and(|previous| mode != Mode::Shr || previous != Mode::Shr)
            {
                return Err("typed resource call has overlapping permission records".into());
            }
            let permission = callee
                .substitution
                .map_or(Cow::Borrowed(permission), |subst| {
                    Cow::Owned(subst.ty(permission))
                });
            let values = self.permission_values(cx, name, &permission, mode, &[])?;
            inputs.to_mut().extend(values);
        }
        for (argument, domain) in after.iter().zip(&signature.post_record_domains) {
            cx.env
                .check_in_context(domains.iter(), argument, &substitute(&inputs, domain)?)?;
            inputs.to_mut().push(argument.clone());
        }
        let scope = cx.scope;
        let mut generics = Environment::new(cx.program);
        let mut instantiate_type = |ty: &'a TokenType, images: &[Term]| {
            Token::instantiate_in(ty, images, &mut generics, scope, callee.substitution)
        };
        let mut used = FxMap::default();
        for (argument, param) in tokens.iter().zip(&signature.needs) {
            let (name, mode) = call_argument(argument);
            if mode != param.mode {
                return Err("typed resource call uses the wrong permission mode".into());
            }
            let binding = self
                .tokens
                .get(name)
                .ok_or("typed resource call needs a live token")?;
            if mode == Mode::Val && binding.borrowed() {
                return Err("typed resource call cannot consume a borrowed token".into());
            }
            if mode == Mode::Mut && binding.mode == Mode::Shr {
                return Err(
                    "typed resource call cannot reborrow a shared token exclusively".into(),
                );
            }
            if used
                .get(name)
                .is_some_and(|previous| mode != Mode::Shr || *previous != Mode::Shr)
            {
                return Err("typed resource call has overlapping token arguments".into());
            }
            self.match_type(
                cx,
                self.type_in(binding)?,
                instantiate_type(&param.ty, &inputs)?,
            )?;
            used.insert(name, mode);
        }
        // A borrow's signature fixes its input contribution. Only owned
        // arguments can leave the caller's ledger.
        for (name, mode) in used {
            if mode == Mode::Val {
                self.consume(name);
            }
        }
        for (name, mode) in supplied.into_iter().flatten() {
            if mode == Mode::Val {
                self.consume_record(name);
            }
        }
        let (logical, permissions) = results.split_at(signature.results.len());
        let (permissions, records) = permissions.split_at(signature.gives.len());
        let instantiated;
        let images = if logical.is_empty() {
            inputs.as_ref()
        } else {
            for (count, (name, domain)) in logical.iter().zip(&signature.results).enumerate() {
                self.declare(name)?;
                self.index_result(scope, name);
                self.domains.push(result_domain(&inputs, count, domain)?);
            }
            instantiated = result_images(&inputs, logical.len())?;
            &instantiated
        };
        for (name, ty) in permissions.iter().zip(&signature.gives) {
            self.declare(name)?;
            self.bind(name, instantiate_type(ty, images)?, Mode::Val);
        }
        let indices = result_indices(signature, |position| {
            Ok(crate::Term::Var(logical[position].clone()))
        })?;
        let combined;
        let substitution = if indices.is_empty() {
            callee.substitution
        } else {
            let mut output = callee.substitution.cloned().unwrap_or_default();
            output.indices.extend(
                indices
                    .into_iter()
                    .map(|(name, term)| (name.to_owned(), term)),
            );
            combined = output;
            Some(&combined)
        };
        for (name, ty) in records.iter().zip(&signature.record_gives) {
            let ty = substitution.map_or(Cow::Borrowed(ty), |subst| Cow::Owned(subst.ty(ty)));
            self.seed_permission(cx, name, &ty, Mode::Val)?;
        }
        Ok(())
    }

    fn call_instance(
        &mut self,
        cx: &mut Context<'a, '_>,
        target: &CallTarget,
        runtime: bool,
        arguments: &[Term],
        tokens: &'a [LArg],
        results: &'a [String],
    ) -> Result<()> {
        let (contract, witness_arguments, substitution) = match target {
            CallTarget::Function(name, types, indices) => {
                let template = cx
                    .templates
                    .get(name.as_str())
                    .ok_or("typed resource call needs a typed token signature")?;
                if template.definition.resource_step == runtime {
                    return Err("a typed call must match the callee's execution kind".into());
                }
                let contract = template
                    .definition
                    .token_contract
                    .as_ref()
                    .expect("indexed typed templates");
                let (witnesses, substitution) = instance_witnesses(
                    cx.program,
                    cx.scope,
                    template,
                    types,
                    indices,
                    self.domains.len(),
                )?;
                (contract, witnesses, substitution)
            }
            CallTarget::Member(..) => {
                members::resolve_call(cx.program, cx.scope, target, self.domains.len(), runtime)?
            }
        };
        let indices = match target {
            CallTarget::Function(_, _, indices) => indices,
            CallTarget::Member(application, ..) => &application.indices,
        };
        let arguments = if !indices.is_empty() {
            let mut inputs = Vec::with_capacity(indices.len() + arguments.len());
            for term in indices {
                let crate::Term::Var(name) = term else {
                    return Err("typed resource trait index needs a live logical binder".into());
                };
                let position = self
                    .index_values
                    .get(name.as_str())
                    .ok_or("typed resource trait index needs a live logical value")?;
                inputs.push(bound(self.domains.len() - position - 1)?);
            }
            inputs.extend_from_slice(arguments);
            Cow::Owned(inputs)
        } else {
            Cow::Borrowed(arguments)
        };
        self.call(
            cx,
            CallContract {
                contract,
                witness_arguments: &witness_arguments,
                substitution: Some(&substitution),
            },
            &arguments,
            tokens,
            results,
        )
    }

    fn return_tokens(
        &self,
        cx: &mut Context<'a, '_>,
        signature: &'a TokenContract,
        values: &[Term],
        names: &[String],
    ) -> Result<()> {
        let count = self.domains.len() - self.input_depth;
        let mut used = HashSet::new();
        if names.len() != signature.gives.len() + signature.record_gives.len() {
            return Err("typed resource return has the wrong arity".into());
        }
        if values.len() != signature.results.len() {
            return Err("typed resource return has the wrong logical result arity".into());
        }
        let images = if values.is_empty() {
            None
        } else {
            let witnesses = cx.witnesses()?;
            let domains = self.with_witnesses(&witnesses.domains);
            let mut images = (count..domains.len())
                .rev()
                .map(bound)
                .collect::<Result<Vec<_>>>()?;
            for (value, domain) in values.iter().zip(&signature.results) {
                cx.env
                    .check_in_context(domains.iter(), value, &substitute(&images, domain)?)?;
                images.push(value.clone());
            }
            Some(images)
        };
        for (name, expected) in names.iter().zip(&signature.gives) {
            let binding = self
                .tokens
                .get(name.as_str())
                .ok_or("return needs a live token")?;
            if binding.borrowed() || !used.insert(name) {
                return Err(
                    "typed resource return needs distinct owned tokens for every result".into(),
                );
            }
            let expected = match &images {
                Some(images) => Token::instantiate(expected, images)?,
                None => Token {
                    carrier: Carrier::Declared(&expected.carrier),
                    location: shifted_by(&expected.location, count)?,
                    contribution: shifted_by(&expected.contribution, count)?,
                },
            };
            self.match_type(cx, self.type_in(binding)?, expected)?;
        }
        let returned = &names[signature.gives.len()..];
        let indices = result_indices(signature, |position| Ok(values[position].clone()))?;
        for (name, expected) in returned.iter().zip(&signature.record_gives) {
            if !used.insert(name) {
                return Err("typed resource return needs distinct owned permissions".into());
            }
            self.permission_values(cx, name, expected, Mode::Val, &indices)?;
        }
        self.require_consumed_except(0, returned)
    }

    fn step(&mut self, cx: &mut Context<'a, '_>, step: &'a TokenStep) -> Result<()> {
        let program = cx.program;
        let scope = cx.scope;
        match step {
            TokenStep::Snapshot(_, ty) => {
                // The ownership checker validates the read. Here, the
                // continuation must hold for any snapshot of the exact type.
                self.domains
                    .push(crate::runtime_model::scalar_snapshot(ty)?);
            }
            TokenStep::CaptureSnapshot(_, ty, capture) => {
                self.declare(capture)?;
                self.captures.insert(capture, self.domains.len());
                self.domains
                    .push(crate::runtime_model::scalar_snapshot(ty)?);
            }
            TokenStep::Create(carrier, value, validity, location, token) => {
                self.declare(location)?;
                self.declare(token)?;
                let (domains, required, loc_type) =
                    create_result_types(program, scope, &self.domains, carrier, value)?;
                self.check_input(cx, &domains, &required, validity)?;
                self.index_result(scope, location);
                self.domains.push(loc_type);
                self.bind(
                    token,
                    Token {
                        carrier: Carrier::Declared(carrier),
                        location: Term::Bound { index: 0 },
                        contribution: shifted_by(value, 1)?,
                    },
                    Mode::Val,
                );
            }
            TokenStep::Split(token, left, right, first, second) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Split needs a live resource token")?;
                if owned.borrowed() {
                    return Err("Split cannot consume a borrowed token".into());
                }
                let Token {
                    carrier,
                    location,
                    contribution,
                } = self.type_in(owned)?;
                let (domains, model, joined) = joined_contribution(
                    program,
                    scope,
                    &self.domains,
                    carrier.as_ref(),
                    left.clone(),
                    right.clone(),
                )?;
                equality(cx.env, &domains, model, contribution, joined)?;
                self.declare(first)?;
                self.declare(second)?;
                self.consume(token);
                self.bind(
                    first,
                    Token {
                        carrier: carrier.clone(),
                        location: location.clone(),
                        contribution: left.clone(),
                    },
                    Mode::Val,
                );
                self.bind(
                    second,
                    Token {
                        carrier,
                        location,
                        contribution: right.clone(),
                    },
                    Mode::Val,
                );
            }
            TokenStep::Join(first, second, result) => {
                let missing = "Join needs two owned resource tokens";
                if first == second {
                    return Err(missing.into());
                }
                let a = self.tokens.get(first.as_str()).ok_or(missing)?;
                let b = self.tokens.get(second.as_str()).ok_or(missing)?;
                if a.borrowed() || b.borrowed() {
                    return Err(missing.into());
                }
                let a = self.type_in(a)?;
                let b = self.type_in(b)?;
                self.same_location(cx, &a, &b)
                    .map_err(|_| "Join needs tokens of the same location")?;
                let (_, _, joined) = joined_contribution(
                    program,
                    scope,
                    &self.domains,
                    a.carrier.as_ref(),
                    a.contribution,
                    b.contribution,
                )?;
                self.declare(result)?;
                self.consume(first);
                self.consume(second);
                self.bind(
                    result,
                    Token {
                        contribution: joined,
                        ..a
                    },
                    Mode::Val,
                );
            }
            TokenStep::Transfer(source, indices, destination) => {
                let owned = self
                    .tokens
                    .get(source.as_str())
                    .ok_or("transfer needs a live resource token")?;
                if owned.borrowed() {
                    return Err("transfer cannot consume a borrowed token".into());
                }
                let mut next = self.type_in(owned)?;
                if let Some(indices) = indices {
                    let (location, contribution) = indices.as_ref();
                    let (domains, model, loc) =
                        token_domains(program, scope, &self.domains, next.carrier.as_ref())?;
                    index_equality(
                        cx.env,
                        &domains,
                        loc,
                        next.location,
                        location.value.clone(),
                        location.equality.as_ref(),
                    )?;
                    index_equality(
                        cx.env,
                        &domains,
                        model,
                        next.contribution,
                        contribution.value.clone(),
                        contribution.equality.as_ref(),
                    )?;
                    next.location = location.value.clone();
                    next.contribution = contribution.value.clone();
                }
                self.declare(destination)?;
                self.consume(source);
                self.bind(destination, next, Mode::Val);
            }
            TokenStep::Record(operation) => self.record_step(cx, operation)?,
            TokenStep::Validate(token, proof) | TokenStep::ValidateProof(token, proof, _) => {
                self.declare(proof)?;
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Validate needs a live resource token")?;
                let value = shifted_by(
                    &owned.ty.contribution,
                    self.domains.len() - owned.binder_depth,
                )?;
                let (domains, required) = create_requirement(
                    program,
                    scope,
                    &self.domains,
                    owned.ty.carrier.as_ref(),
                    &value,
                )?;
                self.check_export(cx, &domains, &required, step)?;
                self.domains.push(required);
            }
            TokenStep::ExportProof(name, evidence, predicate) => {
                let required = self.applied_predicate(cx, predicate)?;
                let witnesses = cx.witnesses()?;
                let domains = self.with_witnesses(&witnesses.domains);
                cx.env
                    .check_in_context(domains.iter(), evidence, &required)
                    .map_err(
                        |_| "exported resource evidence does not prove the requested proposition",
                    )?;
                self.declare(name)?;
            }
            TokenStep::ExportValue(name, index, family) => {
                if *index >= self.domains.len() {
                    return Err("exported resource value needs a live logical binder".into());
                }
                let witnesses = cx.witnesses()?;
                let required = self.applied_family(witnesses.domains.len(), family)?;
                let domains = self.with_witnesses(&witnesses.domains);
                cx.env
                    .check_in_context(domains.iter(), &bound(*index)?, &required)
                    .map_err(|_| "exported resource value does not have the requested type")?;
                self.declare(name)?;
                self.captures.insert(name, self.domains.len() - index - 1);
            }
            TokenStep::ImportProof(_, name, predicate) => {
                if !cx.certified {
                    return Err(
                        "a resource proof import needs a checked runtime certificate".into(),
                    );
                }
                let domain = self.applied_predicate(cx, predicate)?;
                self.declare(name)?;
                self.domains.push(domain);
            }
            TokenStep::Update(token, value, frame, result) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Update needs a live resource token")?;
                if owned.borrowed() {
                    return Err("Update cannot consume a borrowed token".into());
                }
                let current = self.type_in(owned)?;
                let (domains, required) = update_requirement(
                    program,
                    scope,
                    &self.domains,
                    current.carrier.as_ref(),
                    &current.contribution,
                    value,
                )?;
                self.check_input(cx, &domains, &required, frame)?;
                self.declare(result)?;
                self.consume(token);
                self.bind(
                    result,
                    Token {
                        contribution: value.clone(),
                        ..current
                    },
                    Mode::Val,
                );
            }
            TokenStep::ValidateTwo(first, second, distinct, proof)
            | TokenStep::ValidateTwoProof(first, second, distinct, proof, _) => {
                let missing = "Validate-two needs two live resource tokens";
                let a = self.type_in(self.tokens.get(first.as_str()).ok_or(missing)?)?;
                let b = self.type_in(self.tokens.get(second.as_str()).ok_or(missing)?)?;
                self.same_location(cx, &a, &b)
                    .map_err(|_| "Validate-two needs tokens of the same location")?;
                let (domains, required, conclusion) = borrowed_validation(
                    program,
                    scope,
                    &self.domains,
                    a.carrier.as_ref(),
                    a.contribution,
                    b.contribution,
                )?;
                self.check_input(cx, &domains, &required, distinct)?;
                self.declare(proof)?;
                self.check_export(cx, &domains, &conclusion, step)?;
                self.domains.push(conclusion);
            }
            TokenStep::Call(name, arguments, tokens, results)
            | TokenStep::RuntimeCall(_, name, _, arguments, tokens, results) => {
                let runtime = matches!(step, TokenStep::RuntimeCall(..));
                if runtime && !cx.runtime_calls {
                    return Err("this body needs an ordinary token-call context".into());
                }
                let declaration = cx
                    .contracts
                    .get(name.as_str())
                    .ok_or("typed resource call needs a typed token signature")?;
                if declaration.resource_step == runtime {
                    return Err("a typed call must match the callee's execution kind".into());
                }
                let callee = CallContract {
                    contract: declaration
                        .token_contract
                        .as_ref()
                        .expect("indexed contracts"),
                    witness_arguments: &[],
                    substitution: None,
                };
                self.call(cx, callee, arguments, tokens, results)?;
            }
            TokenStep::CallInstance(target, arguments, tokens, results)
            | TokenStep::RuntimeCallInstance(_, target, _, arguments, tokens, results) => {
                let runtime = matches!(step, TokenStep::RuntimeCallInstance(..));
                if runtime && !cx.runtime_calls {
                    return Err("this body needs an ordinary token-call context".into());
                }
                self.call_instance(cx, target, runtime, arguments, tokens, results)?;
            }
            TokenStep::Return(..) | TokenStep::RuntimeReturn(..) => {
                return Err("typed token returns must end the body".into());
            }
        }
        Ok(())
    }

    fn case(
        &mut self,
        cx: &mut Context<'a, '_>,
        loops: &mut Vec<LoopEdges<'a>>,
        arms: impl IntoIterator<Item = &'a Stmt>,
    ) -> Result<bool> {
        let entry = self.enter_region();
        let mut merged = None;
        for arm in arms {
            if self.visit(cx, loops, arm)? {
                self.merge_edge(entry, &mut merged)?;
            }
            self.rollback(entry);
        }
        Ok(self.leave_region(entry, merged))
    }

    /// True if control reaches the statement following this one. Labelled
    /// transfers are checked against the nearest matching enclosing loop.
    fn visit(
        &mut self,
        cx: &mut Context<'a, '_>,
        loops: &mut Vec<LoopEdges<'a>>,
        statement: &'a Stmt,
    ) -> Result<bool> {
        match statement {
            Stmt::TokenStep(step) => {
                if let TokenStep::Return(values, names)
                | TokenStep::RuntimeReturn(_, values, names) = step.as_ref()
                {
                    let erased = matches!(step.as_ref(), TokenStep::Return(..));
                    if erased != cx.resource_step {
                        return Err(
                            "a typed token return must match the body's execution kind".into()
                        );
                    }
                    let signature = cx
                        .contract
                        .ok_or("typed token return needs a typed token signature")?;
                    self.return_tokens(cx, signature, values, names)?;
                    return Ok(false);
                }
                self.step(cx, step)?;
            }
            Stmt::Block(statements) => {
                for statement in statements {
                    if !self.visit(cx, loops, statement)? {
                        return Ok(false);
                    }
                }
            }
            Stmt::LogicalIf(condition, yes, no) => {
                if !cx.resource_step || cx.contract.is_none() {
                    return Err("a logical condition requires a typed erased resource body".into());
                }
                let bool_type = Term::Constant {
                    name: "Bool".into(),
                    levels: vec![],
                };
                let witnesses = cx.witnesses()?;
                cx.env
                    .check_in_context(
                        self.with_witnesses(&witnesses.domains).iter(),
                        condition,
                        &bool_type,
                    )
                    .map_err(|_| "an erased resource condition must be Boolean")?;
                let entry = self.enter_region();
                for (tag, branch) in [("Bool.true", yes), ("Bool.false", no)] {
                    let tag = Term::Constant {
                        name: tag.into(),
                        levels: vec![],
                    };
                    let equality = Term::Constant {
                        name: "Eq".into(),
                        levels: vec![1],
                    };
                    let guard = [bool_type.clone(), condition.clone(), tag]
                        .into_iter()
                        .fold(equality, |function, argument| Term::App {
                            r#fn: Box::new(function),
                            arg: Box::new(argument),
                        });
                    self.domains.push(guard);
                    if self.visit(cx, loops, branch)? {
                        return Err(
                            "a terminal logical resource condition must return on both branches"
                                .into(),
                        );
                    }
                    self.rollback(entry);
                }
                return Ok(self.leave_region(entry, None));
            }
            Stmt::Ite(_, yes, no) => {
                return self.case(cx, loops, [yes.as_ref(), no.as_ref()]);
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                return self.case(cx, loops, arms.iter().map(|arm| &arm.body));
            }
            Stmt::Loop(label, body) => {
                let entry = self.enter_region();
                loops.push(LoopEdges {
                    label,
                    entry,
                    exit: None,
                });
                if self.visit(cx, loops, body)? {
                    self.check_backedge(entry)?;
                }
                let frame = loops.pop().expect("just checked the innermost loop");
                self.rollback(entry);
                return Ok(self.leave_region(entry, frame.exit));
            }
            Stmt::Brk(label) | Stmt::Cont(label) => {
                let is_continue = matches!(statement, Stmt::Cont(_));
                let frame = loops
                    .iter_mut()
                    .rfind(|frame| frame.label == label)
                    .ok_or_else(|| format!("no enclosing loop {label}"))?;
                if is_continue {
                    self.check_backedge(frame.entry)?;
                } else {
                    self.merge_edge(frame.entry, &mut frame.exit)?;
                }
                return Ok(false);
            }
            Stmt::Ret(_, names) => {
                if let Some(signature) = cx.contract {
                    self.return_tokens(cx, signature, &[], names)?;
                } else {
                    self.require_consumed(0)?;
                }
                return Ok(false);
            }
            // Process abort has no continuation and runs no cleanup.
            Stmt::Abort => return Ok(false),
            Stmt::ReturnPlace(..) => {
                self.require_consumed(0)?;
                return Ok(false);
            }
            Stmt::EliminateFalse => {
                self.require_released(0)?;
                return Ok(false);
            }
            _ => {}
        }
        Ok(true)
    }
}

pub(crate) fn check(env: &mut CheckedLogicEnv, program: &Program) -> Result<()> {
    check_selected(env, program, false).map_err(|error| {
        match error.declaration.and_then(|d| d.definition(program).ok()) {
            Some(f) => format!("{}: {}", f.name, error.message),
            None => error.message,
        }
    })
}

pub struct TokenCheckError {
    pub declaration: Option<Declaration>,
    pub message: String,
}

pub(crate) fn check_selected(
    env: &mut CheckedLogicEnv,
    program: &Program,
    helpers_only: bool,
) -> std::result::Result<(), TokenCheckError> {
    records::check_layouts(env, program).map_err(|message| TokenCheckError {
        declaration: None,
        message,
    })?;
    members::check_contracts(program).map_err(|message| TokenCheckError {
        declaration: None,
        message,
    })?;
    let contracts: FxMap<_, _> = program
        .fns
        .iter()
        .filter(|f| f.token_contract.is_some())
        .map(|f| (f.name.as_str(), f))
        .collect();
    let templates: FxMap<_, _> = program
        .generics
        .functions
        .iter()
        .filter(|f| f.definition.token_contract.is_some())
        .map(|f| (f.definition.name.as_str(), f))
        .collect();
    if !contracts.is_empty() || !templates.is_empty() {
        let mut seen = HashSet::new();
        for name in program.fns.iter().map(|f| f.name.as_str()).chain(
            program
                .generics
                .functions
                .iter()
                .map(|f| f.definition.name.as_str()),
        ) {
            if (contracts.contains_key(name) || templates.contains_key(name)) && !seen.insert(name)
            {
                return Err(TokenCheckError {
                    declaration: None,
                    message: "typed resource call needs a unique free function".into(),
                });
            }
        }
    }
    let mut body = |at, decl: &FnDecl, scope: &Scope| {
        let body = decl.body.as_ref();
        let contract = decl.token_contract.as_ref();
        if contract.is_none() && (helpers_only || body.is_none_or(|body| !contains_step(body))) {
            return Ok(());
        }
        let mut context = Context {
            program,
            env,
            scope,
            contracts: &contracts,
            templates: &templates,
            contract,
            resource_step: decl.resource_step,
            runtime_calls: !decl.resource_step,
            certified: decl.typed_postcondition.is_some()
                && decl.trusted.is_none()
                && decl.intrinsic.is_none()
                && !decl.resource_step
                && !program.is_enter(&decl.name)
                && !program.is_exit(&decl.name),
        };
        let mut check = || -> Result<()> {
            let mut state = State::default();
            if let Some(signature) = contract {
                state.seed(&mut context, signature)?;
            }
            if let Some(body) = body
                && state.visit(&mut context, &mut Vec::new(), body)?
            {
                state.require_consumed(0)?;
                if contract.is_some() {
                    return Err("typed resource step reaches the end without a return".into());
                }
            }
            Ok(())
        };
        check().map_err(|message| TokenCheckError {
            declaration: Some(at),
            message,
        })
    };
    let empty = Scope::default();
    for (i, declaration) in program.fns.iter().enumerate() {
        body(Declaration::Ordinary(i), declaration, &empty)?;
    }
    for (i, function) in program.generics.functions.iter().enumerate() {
        body(
            Declaration::Function(i),
            &function.definition,
            &member_scope(&empty, function),
        )?;
    }
    for (i, declaration) in program.generics.traits.iter().enumerate() {
        for (j, member) in declaration.members.iter().enumerate() {
            body(
                Declaration::TraitMember {
                    declaration: i,
                    member: j,
                },
                &member.definition,
                &member_scope(&trait_scope(declaration), member),
            )?;
        }
    }
    for (i, implementation) in program.generics.impls.iter().enumerate() {
        for (j, member) in implementation.members.iter().enumerate() {
            body(
                Declaration::ImplMember {
                    declaration: i,
                    member: j,
                },
                &member.definition,
                &member_scope(&impl_scope(implementation), member),
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::check_memo::CheckMemo;
    use crate::{Fixture, check::check_program_with_memo};

    #[test]
    fn cached_runtime_checks_do_not_grant_token_step_admission() {
        let fixture = Fixture::from_json(include_str!(
            "../../../../litmus-core/token-creation-can-use-the-typed-result-of-validation.accept.json"
        )).unwrap();
        let mut program = fixture.program;
        let mut memo = CheckMemo::new([0; 32], Vec::new());
        check_program_with_memo(&program, 1, &mut memo).unwrap();
        program.generics = Default::default();
        let error = check_program_with_memo(&program, 1, &mut memo).unwrap_err();
        assert!(
            error.contains("checked Resource interface and body"),
            "{error}"
        );
    }
}
