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
    borrowed_validation, check_create_inputs, create_requirement, joined_contribution, shifted_by,
    update_requirement,
};
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::{FnDecl, Program, Stmt, TokenStep, Ty};
use std::collections::HashSet;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone)]
struct Owned {
    location: usize,
    value: Term,
    proof_depth: usize,
}

#[derive(Clone, Default)]
struct State<'a> {
    locations: Vec<&'a Ty>,
    tokens: FxMap<&'a str, Owned>,
    names: HashSet<&'a str>,
    proofs: Vec<Term>,
}

struct LoopEdges<'a> {
    label: &'a str,
    entry: State<'a>,
    exit: Option<State<'a>>,
}

impl<'a> LoopEdges<'a> {
    fn check_backedge(&self, state: &State<'a>) -> Result<()> {
        if self
            .entry
            .tokens
            .keys()
            .all(|name| state.tokens.contains_key(name))
        {
            Ok(())
        } else {
            Err("loop backedge changes live primitive tokens".into())
        }
    }
}

fn merge_edge<'a>(
    entry: &State<'a>,
    joined: &mut Option<State<'a>>,
    incoming: &State<'a>,
) -> Result<()> {
    let live = |name: &&str| incoming.tokens.contains_key(name);
    if let Some(previous) = joined {
        if entry
            .tokens
            .keys()
            .any(|name| live(name) != previous.tokens.contains_key(name))
        {
            return Err("paths disagree on live primitive tokens".into());
        }
    } else {
        // Incoming token values cannot have changed in place. Declarations
        // reserve their names even after consumption, so an edge can only
        // remove these bindings. New tokens and proofs belong to the region.
        let mut projected = entry.clone();
        projected.tokens.retain(|name, _| live(name));
        *joined = Some(projected);
    }
    Ok(())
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
                proof_depth: self.proofs.len(),
            },
        );
    }

    fn value(&self, owned: &Owned) -> Result<Term> {
        shifted_by(&owned.value, self.proofs.len() - owned.proof_depth)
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
                check_create_inputs(env, program, scope, &self.proofs, carrier, value, validity)?;
                self.bind(token, self.locations.len(), value.clone());
                self.locations.push(carrier);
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
                    &self.proofs,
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
                self.tokens.remove(token.as_str());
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
                    &self.proofs,
                    self.locations[location],
                    self.value(a)?,
                    self.value(b)?,
                )?;
                self.declare(result)?;
                self.tokens.remove(first.as_str());
                self.tokens.remove(second.as_str());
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
                    create_requirement(program, scope, &self.proofs, carrier, &value)?;
                self.proofs.push(required);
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
                    &self.proofs,
                    self.locations[location],
                    &self.value(owned)?,
                    value,
                )?;
                env.check_in_context(&domains, frame, &required)?;
                self.declare(result)?;
                self.tokens.remove(token.as_str());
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
                    &self.proofs,
                    self.locations[a.location],
                    self.value(a)?,
                    self.value(b)?,
                )?;
                env.check_in_context(&domains, distinct, &required)?;
                self.declare(proof)?;
                self.proofs.push(conclusion);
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
        let mut merged = None;
        for arm in arms {
            let mut path = self.clone();
            if path.visit(env, program, scope, loops, arm)? {
                merge_edge(self, &mut merged, &path)?;
            }
        }
        let Some(continuation) = merged else {
            return Ok(false);
        };
        *self = continuation;
        Ok(true)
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
                loops.push(LoopEdges {
                    label,
                    entry: self.clone(),
                    exit: None,
                });
                let mut path = self.clone();
                let continues = path.visit(env, program, scope, loops, body)?;
                let frame = loops.pop().expect("just checked the innermost loop");
                if continues {
                    frame.check_backedge(&path)?;
                }
                let Some(exit) = frame.exit else {
                    return Ok(false);
                };
                *self = exit;
            }
            Stmt::Brk(label) | Stmt::Cont(label) => {
                let is_continue = matches!(statement, Stmt::Cont(_));
                let frame = loops
                    .iter_mut()
                    .rfind(|frame| frame.label == label)
                    .ok_or_else(|| format!("no enclosing loop {label}"))?;
                if is_continue {
                    frame.check_backedge(self)?;
                } else {
                    merge_edge(&frame.entry, &mut frame.exit, self)?;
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
