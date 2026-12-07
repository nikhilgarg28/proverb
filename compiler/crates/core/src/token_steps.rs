//! Typed primitive token bindings, checked before removing ghost operations
//! from the executable body. Signatures move or borrow existing token
//! contributions at typed resource calls.
use crate::generics::{
    calls::member_scope,
    declarations::{impl_scope, trait_scope},
    environment::Scope,
};
use crate::intern::FxMap;
use crate::logical_witness::{
    Scope as WitnessScope, borrowed_validation, check_create_result, create_requirement,
    joined_contribution, shifted_by, token_domains, update_requirement,
};
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::typed_postcondition::join::substitute;
use crate::{FnDecl, LArg, Mode, Program, Stmt, TokenContract, TokenStep, TokenType, Ty};
use std::collections::HashSet;

type Result<T> = std::result::Result<T, String>;

struct Token<'a> {
    carrier: &'a Ty,
    location: Term,
    contribution: Term,
}

impl<'a> Token<'a> {
    fn instantiate(ty: &'a TokenType, args: &[Term]) -> Result<Self> {
        Ok(Self {
            carrier: &ty.carrier,
            location: substitute(args, &ty.location)?,
            contribution: substitute(args, &ty.contribution)?,
        })
    }
}

struct Owned<'a> {
    ty: Token<'a>,
    borrowed: bool,
    binder_depth: usize,
    introduced_at: usize,
}

struct Context<'a, 'e> {
    program: &'a Program,
    env: &'e mut CheckedLogicEnv,
    scope: &'e Scope,
    contracts: &'e FxMap<&'a str, &'a TokenContract>,
    contract: Option<&'a TokenContract>,
}

fn equality(env: &mut CheckedLogicEnv, domains: &[Term], ty: Term, a: Term, b: Term) -> Result<()> {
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
    let refl = apply("Eq.refl", vec![ty.clone(), a.clone()]);
    let goal = apply("Eq", vec![ty, a, b]);
    env.check_in_context(domains, &refl, &goal)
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

#[derive(Default)]
struct State<'a> {
    tokens: FxMap<&'a str, Owned<'a>>,
    names: HashSet<&'a str>,
    domains: Vec<Term>,
    changes: Vec<Change<'a>>,
    recording: bool,
}

enum Change<'a> {
    Declare(&'a str),
    Consume(&'a str, Owned<'a>),
}

#[derive(Clone, Copy)]
struct Entry {
    domains: usize,
    changes: usize,
    was_recording: bool,
}

struct LoopEdges<'a> {
    label: &'a str,
    entry: Entry,
    exit: Option<Vec<&'a str>>,
}

fn contains_step(statement: &Stmt) -> bool {
    match statement {
        Stmt::TokenStep(_) => true,
        Stmt::Block(statements) => statements.iter().any(contains_step),
        Stmt::Ite(_, yes, no) => contains_step(yes) || contains_step(no),
        Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
            arms.iter().any(|arm| contains_step(&arm.body))
        }
        Stmt::Loop(_, body) => contains_step(body),
        _ => false,
    }
}

impl<'a> State<'a> {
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

    fn bind(&mut self, name: &'a str, ty: Token<'a>, borrowed: bool) {
        self.tokens.insert(
            name,
            Owned {
                ty,
                borrowed,
                binder_depth: self.domains.len(),
                // This binding's declaration has already been logged if a
                // region is active. A later entry at this position sees it.
                introduced_at: self.changes.len(),
            },
        );
    }

    fn consume(&mut self, name: &'a str) {
        let owned = self.tokens.remove(name).expect("checked live token");
        if self.recording {
            self.changes.push(Change::Consume(name, owned));
        }
    }

    fn enter_region(&mut self) -> Entry {
        Entry {
            domains: self.domains.len(),
            changes: self.changes.len(),
            was_recording: std::mem::replace(&mut self.recording, true),
        }
    }

    fn rollback(&mut self, entry: Entry) {
        while self.changes.len() > entry.changes {
            match self.changes.pop().expect("an outstanding change") {
                Change::Declare(name) => {
                    self.tokens.remove(name);
                    self.names.remove(name);
                }
                Change::Consume(name, owned) => {
                    self.tokens.insert(name, owned);
                }
            }
        }
        self.domains.truncate(entry.domains);
    }

    fn leave_region(&mut self, entry: Entry, joined: Option<Vec<&'a str>>) -> bool {
        self.recording = entry.was_recording;
        let Some(consumed) = joined else { return false };
        for name in consumed {
            self.consume(name);
        }
        true
    }

    /// Entry tokens are immutable while live. An edge is described by the
    /// entry tokens it consumed, independent of its new local bindings.
    fn consumed(&self, entry: Entry) -> impl Iterator<Item = &'a str> + '_ {
        self.changes[entry.changes..]
            .iter()
            .filter_map(move |change| match change {
                Change::Consume(name, owned) if owned.introduced_at <= entry.changes => Some(*name),
                _ => None,
            })
    }

    fn merge_edge(&self, entry: Entry, joined: &mut Option<Vec<&'a str>>) -> Result<()> {
        let mut consumed: Vec<_> = self.consumed(entry).collect();
        consumed.sort_unstable();
        if let Some(previous) = joined {
            if *previous != consumed {
                return Err("paths disagree on live primitive tokens".into());
            }
        } else {
            *joined = Some(consumed);
        }
        Ok(())
    }

    fn check_backedge(&self, entry: Entry) -> Result<()> {
        if self.consumed(entry).next().is_some() {
            Err("loop backedge changes live primitive tokens".into())
        } else {
            Ok(())
        }
    }

    fn type_in(&self, owned: &Owned<'a>) -> Result<Token<'a>> {
        let count = self.domains.len() - owned.binder_depth;
        Ok(Token {
            carrier: owned.ty.carrier,
            location: shifted_by(&owned.ty.location, count)?,
            contribution: shifted_by(&owned.ty.contribution, count)?,
        })
    }

    fn same_location(&self, cx: &mut Context<'a, '_>, a: &Token<'a>, b: &Token<'a>) -> Result<()> {
        if a.carrier != b.carrier {
            return Err("primitive token carriers differ".into());
        }
        if a.location != b.location {
            let (domains, _, loc) = token_domains(cx.program, cx.scope, &self.domains, a.carrier)?;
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
                token_domains(cx.program, cx.scope, &self.domains, actual.carrier)?;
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

    fn check_domain(&mut self, env: &mut CheckedLogicEnv, domain: &Term) -> Result<()> {
        let body = |name: &str| {
            Box::new(Term::Constant {
                name: name.into(),
                levels: vec![],
            })
        };
        let inhabitant = Term::Lam {
            domain: Box::new(domain.clone()),
            body: body("True.intro"),
        };
        let ty = Term::Pi {
            domain: Box::new(domain.clone()),
            body: body("True"),
        };
        env.check_in_context(&self.domains, &inhabitant, &ty)?;
        self.domains.push(domain.clone());
        Ok(())
    }

    fn seed(&mut self, cx: &mut Context<'a, '_>, signature: &'a TokenContract) -> Result<()> {
        if !cx.scope.parameters.is_empty() || !cx.scope.bounds.is_empty() {
            return Err(
                "typed token signatures with generic witnesses are not represented yet".into(),
            );
        }
        for domain in &signature.domains {
            self.check_domain(cx.env, domain)?;
        }
        for param in &signature.needs {
            self.check_type(cx, &param.ty)?;
            self.declare(&param.name)?;
            self.bind(
                &param.name,
                Token {
                    carrier: &param.ty.carrier,
                    location: param.ty.location.clone(),
                    contribution: param.ty.contribution.clone(),
                },
                param.mode == Mode::Shr,
            );
        }
        let entry_depth = self.domains.len();
        for result in &signature.results {
            self.check_domain(cx.env, result)?;
        }
        for ty in &signature.gives {
            self.check_type(cx, ty)?;
        }
        self.domains.truncate(entry_depth);
        Ok(())
    }

    fn call(
        &mut self,
        cx: &mut Context<'a, '_>,
        callee: &str,
        arguments: &[Term],
        tokens: &'a [LArg],
        results: &'a [String],
    ) -> Result<()> {
        let signature = cx
            .contracts
            .get(callee)
            .ok_or("typed resource call needs a typed token signature")?;
        if arguments.len() != signature.domains.len()
            || tokens.len() != signature.needs.len()
            || results.len() != signature.results.len() + signature.gives.len()
        {
            return Err("typed resource call has the wrong arity".into());
        }
        let mut domains = WitnessScope::new_in(
            &cx.program.generics.traits,
            &cx.scope.parameters,
            &cx.scope.bounds,
            Some(cx.program),
        )?
        .domains;
        domains.extend_from_slice(&self.domains);
        for (i, (argument, domain)) in arguments.iter().zip(&signature.domains).enumerate() {
            cx.env
                .check_in_context(&domains, argument, &substitute(&arguments[..i], domain)?)?;
        }
        let mut used = FxMap::default();
        for (argument, param) in tokens.iter().zip(&signature.needs) {
            let (name, owned) = match (argument, param.mode) {
                (LArg::Own(name), Mode::Val) => (name.as_str(), true),
                (LArg::Shr(name), Mode::Shr) => (name.as_str(), false),
                _ => return Err("typed resource call uses the wrong permission mode".into()),
            };
            let binding = self
                .tokens
                .get(name)
                .ok_or("typed resource call needs a live token")?;
            if used.get(name) == Some(&true)
                || (owned && (binding.borrowed || used.contains_key(name)))
            {
                return Err(
                    "typed resource call cannot consume an aliased or borrowed token".into(),
                );
            }
            self.match_type(
                cx,
                self.type_in(binding)?,
                Token::instantiate(&param.ty, arguments)?,
            )?;
            used.insert(name, owned);
        }
        for (name, owned) in used {
            if owned {
                self.consume(name);
            }
        }
        let (logical, permissions) = results.split_at(signature.results.len());
        let instantiated;
        let images = if logical.is_empty() {
            arguments
        } else {
            for (count, (name, domain)) in logical.iter().zip(&signature.results).enumerate() {
                self.declare(name)?;
                self.domains
                    .push(substitute(&result_images(arguments, count)?, domain)?);
            }
            instantiated = result_images(arguments, logical.len())?;
            &instantiated
        };
        for (name, ty) in permissions.iter().zip(&signature.gives) {
            self.declare(name)?;
            self.bind(name, Token::instantiate(ty, images)?, false);
        }
        Ok(())
    }

    fn return_tokens(
        &self,
        cx: &mut Context<'a, '_>,
        signature: &'a TokenContract,
        values: &[Term],
        names: &[String],
    ) -> Result<()> {
        let count = self.domains.len() - signature.domains.len();
        let mut used = HashSet::new();
        if names.len() != signature.gives.len() {
            return Err("typed resource return has the wrong arity".into());
        }
        if values.len() != signature.results.len() {
            return Err("typed resource return has the wrong logical result arity".into());
        }
        let images = if values.is_empty() {
            None
        } else {
            let mut images = (count..self.domains.len())
                .rev()
                .map(bound)
                .collect::<Result<Vec<_>>>()?;
            for (value, domain) in values.iter().zip(&signature.results) {
                cx.env
                    .check_in_context(&self.domains, value, &substitute(&images, domain)?)?;
                images.push(value.clone());
            }
            Some(images)
        };
        for (name, expected) in names.iter().zip(&signature.gives) {
            let binding = self
                .tokens
                .get(name.as_str())
                .ok_or("return needs a live token")?;
            if binding.borrowed || !used.insert(name) {
                return Err(
                    "typed resource return needs distinct owned tokens for every result".into(),
                );
            }
            let expected = match &images {
                Some(images) => Token::instantiate(expected, images)?,
                None => Token {
                    carrier: &expected.carrier,
                    location: shifted_by(&expected.location, count)?,
                    contribution: shifted_by(&expected.contribution, count)?,
                },
            };
            self.match_type(cx, self.type_in(binding)?, expected)?;
        }
        Ok(())
    }

    fn step(&mut self, cx: &mut Context<'a, '_>, step: &'a TokenStep) -> Result<()> {
        let program = cx.program;
        let scope = cx.scope;
        match step {
            TokenStep::Create(carrier, value, validity, location, token) => {
                self.declare(location)?;
                self.declare(token)?;
                let loc_type = check_create_result(
                    cx.env,
                    program,
                    scope,
                    &self.domains,
                    carrier,
                    value,
                    validity,
                )?;
                self.domains.push(loc_type);
                self.bind(
                    token,
                    Token {
                        carrier,
                        location: Term::Bound { index: 0 },
                        contribution: shifted_by(value, 1)?,
                    },
                    false,
                );
            }
            TokenStep::Split(token, left, right, first, second) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Split needs a live resource token")?;
                if owned.borrowed {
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
                    carrier,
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
                        carrier,
                        location: location.clone(),
                        contribution: left.clone(),
                    },
                    false,
                );
                self.bind(
                    second,
                    Token {
                        carrier,
                        location,
                        contribution: right.clone(),
                    },
                    false,
                );
            }
            TokenStep::Join(first, second, result) => {
                let missing = "Join needs two owned resource tokens";
                if first == second {
                    return Err(missing.into());
                }
                let a = self.tokens.get(first.as_str()).ok_or(missing)?;
                let b = self.tokens.get(second.as_str()).ok_or(missing)?;
                if a.borrowed || b.borrowed {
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
                    a.carrier,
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
                    false,
                );
            }
            TokenStep::Validate(token, proof) => {
                self.declare(proof)?;
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Validate needs a live resource token")?;
                let value = shifted_by(
                    &owned.ty.contribution,
                    self.domains.len() - owned.binder_depth,
                )?;
                let (_, required) =
                    create_requirement(program, scope, &self.domains, owned.ty.carrier, &value)?;
                self.domains.push(required);
            }
            TokenStep::Update(token, value, frame, result) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Update needs a live resource token")?;
                if owned.borrowed {
                    return Err("Update cannot consume a borrowed token".into());
                }
                let current = self.type_in(owned)?;
                let (domains, required) = update_requirement(
                    program,
                    scope,
                    &self.domains,
                    current.carrier,
                    &current.contribution,
                    value,
                )?;
                cx.env.check_in_context(&domains, frame, &required)?;
                self.declare(result)?;
                self.consume(token);
                self.bind(
                    result,
                    Token {
                        contribution: value.clone(),
                        ..current
                    },
                    false,
                );
            }
            TokenStep::ValidateTwo(first, second, distinct, proof) => {
                let missing = "Validate-two needs two live resource tokens";
                let a = self.type_in(self.tokens.get(first.as_str()).ok_or(missing)?)?;
                let b = self.type_in(self.tokens.get(second.as_str()).ok_or(missing)?)?;
                self.same_location(cx, &a, &b)
                    .map_err(|_| "Validate-two needs tokens of the same location")?;
                let (domains, required, conclusion) = borrowed_validation(
                    program,
                    scope,
                    &self.domains,
                    a.carrier,
                    a.contribution,
                    b.contribution,
                )?;
                cx.env.check_in_context(&domains, distinct, &required)?;
                self.declare(proof)?;
                self.domains.push(conclusion);
            }
            TokenStep::Call(name, arguments, tokens, results) => {
                self.call(cx, name, arguments, tokens, results)?;
            }
            TokenStep::Return(..) => {
                return Err("typed token returns must end a resource step".into());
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
                if let TokenStep::Return(values, names) = step.as_ref() {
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
                }
                return Ok(false);
            }
            Stmt::ReturnPlace(..) | Stmt::Abort | Stmt::EliminateFalse => {
                return Ok(false);
            }
            _ => {}
        }
        Ok(true)
    }
}

pub(crate) fn check(env: &mut CheckedLogicEnv, program: &Program) -> Result<()> {
    let contracts: FxMap<_, _> = program
        .fns
        .iter()
        .filter_map(|f| {
            f.token_contract
                .as_ref()
                .map(|signature| (f.name.as_str(), signature))
        })
        .collect();
    if !contracts.is_empty() {
        let mut seen = HashSet::new();
        for name in program.fns.iter().map(|f| f.name.as_str()).chain(
            program
                .generics
                .functions
                .iter()
                .map(|f| f.definition.name.as_str()),
        ) {
            if contracts.contains_key(name) && !seen.insert(name) {
                return Err("typed resource call needs a unique free function".into());
            }
        }
    }
    let mut body = |decl: &FnDecl, scope: &Scope| {
        let Some(body) = decl.body.as_ref() else {
            return Ok(());
        };
        let contract = decl.token_contract.as_ref();
        if contract.is_none() && !contains_step(body) {
            return Ok(());
        }
        let mut context = Context {
            program,
            env,
            scope,
            contracts: &contracts,
            contract,
        };
        let mut check = || -> Result<()> {
            let mut state = State::default();
            if let Some(signature) = contract {
                state.seed(&mut context, signature)?;
            }
            if state.visit(&mut context, &mut Vec::new(), body)? && contract.is_some() {
                return Err("typed resource step reaches the end without a return".into());
            }
            Ok(())
        };
        check().map_err(|e| format!("{}: {e}", decl.name))
    };
    let empty = Scope::default();
    for declaration in &program.fns {
        body(declaration, &empty)?;
    }
    for function in &program.generics.functions {
        body(&function.definition, &member_scope(&empty, function))?;
    }
    for declaration in &program.generics.traits {
        for member in &declaration.members {
            body(
                &member.definition,
                &member_scope(&trait_scope(declaration), member),
            )?;
        }
    }
    for implementation in &program.generics.impls {
        for member in &implementation.members {
            body(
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
