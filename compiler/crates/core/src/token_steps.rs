//! Typed primitive token bindings, checked before removing ghost operations
//! from the executable body. Until permissions can cross this boundary, the
//! only token inputs here are the capabilities created in this function.
use crate::generics::{
    calls::member_scope,
    declarations::{impl_scope, trait_scope},
    environment::Scope,
};
use crate::intern::FxMap;
use crate::logical_witness::{
    borrowed_validation, check_create_result, create_requirement, joined_contribution, shifted_by,
    update_requirement,
};
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::{FnDecl, Program, Stmt, TokenStep, Ty};
use std::collections::HashSet;

type Result<T> = std::result::Result<T, String>;

struct Owned {
    location: usize,
    value: Term,
    binder_depth: usize,
    introduced_at: usize,
}

#[derive(Default)]
struct State<'a> {
    locations: Vec<&'a Ty>,
    tokens: FxMap<&'a str, Owned>,
    names: HashSet<&'a str>,
    domains: Vec<Term>,
    changes: Vec<Change<'a>>,
    recording: bool,
}

enum Change<'a> {
    Declare(&'a str),
    Consume(&'a str, Owned),
}

#[derive(Clone, Copy)]
struct Entry {
    locations: usize,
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

    fn bind(&mut self, name: &'a str, location: usize, value: Term) {
        self.tokens.insert(
            name,
            Owned {
                location,
                value,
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
            locations: self.locations.len(),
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
        self.locations.truncate(entry.locations);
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

    fn value(&self, owned: &Owned) -> Result<Term> {
        shifted_by(&owned.value, self.domains.len() - owned.binder_depth)
    }

    fn step(
        &mut self,
        env: &mut CheckedLogicEnv,
        program: &Program,
        scope: &Scope,
        step: &'a TokenStep,
    ) -> Result<()> {
        match step {
            TokenStep::Create(carrier, value, validity, location, token) => {
                self.declare(location)?;
                self.declare(token)?;
                let loc_type = check_create_result(
                    env,
                    program,
                    scope,
                    &self.domains,
                    carrier,
                    value,
                    validity,
                )?;
                self.bind(token, self.locations.len(), value.clone());
                self.locations.push(carrier);
                self.domains.push(loc_type);
            }
            TokenStep::Split(token, left, right, first, second) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Split needs a live resource token")?;
                let location = owned.location;
                let value = self.value(owned)?;
                let carrier = self.locations[location];
                let (domains, model, joined) = joined_contribution(
                    program,
                    scope,
                    &self.domains,
                    carrier,
                    left.clone(),
                    right.clone(),
                )?;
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
                let refl = apply("Eq.refl", vec![model.clone(), value.clone()]);
                let equality = apply("Eq", vec![model, value, joined]);
                env.check_in_context(&domains, &refl, &equality)?;
                self.declare(first)?;
                self.declare(second)?;
                self.consume(token);
                self.bind(first, location, left.clone());
                self.bind(second, location, right.clone());
            }
            TokenStep::Join(first, second, result) => {
                let missing = "Join needs two owned resource tokens";
                if first == second {
                    return Err(missing.into());
                }
                let a = self.tokens.get(first.as_str()).ok_or(missing)?;
                let b = self.tokens.get(second.as_str()).ok_or(missing)?;
                if a.location != b.location {
                    return Err("Join needs tokens of the same location".into());
                }
                let location = a.location;
                let (_, _, joined) = joined_contribution(
                    program,
                    scope,
                    &self.domains,
                    self.locations[location],
                    self.value(a)?,
                    self.value(b)?,
                )?;
                self.declare(result)?;
                self.consume(first);
                self.consume(second);
                self.bind(result, location, joined);
            }
            TokenStep::Validate(token, proof) => {
                self.declare(proof)?;
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Validate needs a live resource token")?;
                let carrier = self.locations[owned.location];
                let value = self.value(owned)?;
                let (_, required) =
                    create_requirement(program, scope, &self.domains, carrier, &value)?;
                self.domains.push(required);
            }
            TokenStep::Update(token, value, frame, result) => {
                let owned = self
                    .tokens
                    .get(token.as_str())
                    .ok_or("Update needs a live resource token")?;
                let location = owned.location;
                let (domains, required) = update_requirement(
                    program,
                    scope,
                    &self.domains,
                    self.locations[location],
                    &self.value(owned)?,
                    value,
                )?;
                env.check_in_context(&domains, frame, &required)?;
                self.declare(result)?;
                self.consume(token);
                self.bind(result, location, value.clone());
            }
            TokenStep::ValidateTwo(first, second, distinct, proof) => {
                let missing = "Validate-two needs two live resource tokens";
                let a = self.tokens.get(first.as_str()).ok_or(missing)?;
                let b = self.tokens.get(second.as_str()).ok_or(missing)?;
                if a.location != b.location {
                    return Err("Validate-two needs tokens of the same location".into());
                }
                let (domains, required, conclusion) = borrowed_validation(
                    program,
                    scope,
                    &self.domains,
                    self.locations[a.location],
                    self.value(a)?,
                    self.value(b)?,
                )?;
                env.check_in_context(&domains, distinct, &required)?;
                self.declare(proof)?;
                self.domains.push(conclusion);
            }
        }
        Ok(())
    }

    fn case(
        &mut self,
        env: &mut CheckedLogicEnv,
        program: &Program,
        scope: &Scope,
        loops: &mut Vec<LoopEdges<'a>>,
        arms: impl IntoIterator<Item = &'a Stmt>,
    ) -> Result<bool> {
        let entry = self.enter_region();
        let mut merged = None;
        for arm in arms {
            if self.visit(env, program, scope, loops, arm)? {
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
        env: &mut CheckedLogicEnv,
        program: &Program,
        scope: &Scope,
        loops: &mut Vec<LoopEdges<'a>>,
        statement: &'a Stmt,
    ) -> Result<bool> {
        match statement {
            Stmt::TokenStep(step) => self.step(env, program, scope, step)?,
            Stmt::Block(statements) => {
                for statement in statements {
                    if !self.visit(env, program, scope, loops, statement)? {
                        return Ok(false);
                    }
                }
            }
            Stmt::Ite(_, yes, no) => {
                return self.case(env, program, scope, loops, [yes.as_ref(), no.as_ref()]);
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                return self.case(env, program, scope, loops, arms.iter().map(|arm| &arm.body));
            }
            Stmt::Loop(label, body) => {
                let entry = self.enter_region();
                loops.push(LoopEdges {
                    label,
                    entry,
                    exit: None,
                });
                if self.visit(env, program, scope, loops, body)? {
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
            Stmt::Ret(..) | Stmt::ReturnPlace(..) | Stmt::Abort | Stmt::EliminateFalse => {
                return Ok(false);
            }
            _ => {}
        }
        Ok(true)
    }
}

pub(crate) fn check(env: &mut CheckedLogicEnv, program: &Program) -> Result<()> {
    let mut body = |decl: &FnDecl, scope: &Scope| {
        decl.body
            .as_ref()
            .filter(|body| contains_step(body))
            .map_or(Ok(()), |body| {
                State::default()
                    .visit(env, program, scope, &mut Vec::new(), body)
                    .map(|_| ())
            })
            .map_err(|e| format!("{}: {e}", decl.name))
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
