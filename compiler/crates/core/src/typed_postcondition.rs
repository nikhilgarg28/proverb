//! Derive typed obligations from actual runtime code, then check explicit
//! certificates. Branches and typed direct calls bind only their actual facts.
//! This fragment is deliberately separate from boolean search.
//! It complements normal ownership/type checks; unsupported bodies fail closed.
use crate::logical_witness::Scope;
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::syntax::{FnDecl, Mode, Operand, Place, Stmt, Ty, TypeParameter, TypedPostcondition};
use std::collections::HashMap;
pub mod control;
mod enum_branches;
pub mod join;
pub mod loops;
pub mod plan;

type Result<T> = std::result::Result<T, String>;
type Models = HashMap<String, Term>;
#[derive(Clone)]
struct Local {
    ty: Ty,
    value: Option<Term>,
}
type Locals = HashMap<String, Local>;
type Evidence = Vec<(crate::TraitApplication, Term)>;

#[derive(Clone, Copy, Default)]
struct Declarations<'a> {
    traits: &'a [crate::TraitDecl],
    program: Option<&'a crate::Program>,
    parameters: &'a [TypeParameter],
    bounds: &'a [crate::TraitApplication],
}
impl<'a> From<&'a crate::Program> for Declarations<'a> {
    fn from(p: &'a crate::Program) -> Self {
        Self {
            traits: &p.generics.traits,
            program: Some(p),
            parameters: &[],
            bounds: &[],
        }
    }
}
impl Declarations<'_> {
    fn model(&self, models: &Models, ty: &Ty) -> Result<Term> {
        crate::runtime_model::model_type(self.program, models, ty)
    }
    fn witness(
        &self,
        models: &Models,
        evidence: &Evidence,
        application: &crate::TraitApplication,
    ) -> Result<Term> {
        if let Some((_, value)) = evidence.iter().find(|(a, _)| a == application) {
            return Ok(value.clone());
        }
        let p = self
            .program
            .ok_or("no program for logical witness selection")?;
        let scope = crate::generics::environment::Scope {
            parameters: self.parameters.to_vec(),
            bounds: self.bounds.to_vec(),
            ..Default::default()
        };
        crate::logical_witness::selected(p, &scope, models, evidence, application)
    }
    fn apply(
        &self,
        models: &Models,
        evidence: &Evidence,
        post: &TypedPostcondition,
        term: &Term,
    ) -> Result<Term> {
        self.apply_arguments(models, evidence, &post.models, &post.evidence, term)
    }
    fn requirement(
        &self,
        models: &Models,
        evidence: &Evidence,
        post: &TypedPostcondition,
        inputs: &[Term],
    ) -> Result<Option<Term>> {
        post.requirement
            .as_ref()
            .map(|predicate| {
                let predicate = self.apply(models, evidence, post, predicate)?;
                Ok(inputs.iter().cloned().fold(predicate, app))
            })
            .transpose()
    }
    fn apply_arguments(
        &self,
        models: &Models,
        evidence: &Evidence,
        arguments: &[Ty],
        bounds: &[crate::TraitApplication],
        term: &Term,
    ) -> Result<Term> {
        let initial = arguments.iter().try_fold(term.clone(), |f, ty| {
            Ok::<_, String>(app(f, self.model(models, ty)?))
        })?;
        bounds.iter().try_fold(initial, |term, a| {
            Ok(app(term, self.witness(models, evidence, a)?))
        })
    }
}
fn shift_evidence(evidence: &Evidence) -> Result<Evidence> {
    evidence
        .iter()
        .map(|(a, t)| Ok((a.clone(), shift(t, 0)?)))
        .collect()
}
fn c(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
#[cfg(test)]
fn model_type(models: &Models, ty: &Ty) -> Result<Term> {
    crate::runtime_model::model_type(None, models, ty)
}

fn value_in(
    program: Option<&crate::Program>,
    models: &Models,
    locals: &Locals,
    operand: &Operand,
) -> Result<Term> {
    match operand {
        Operand::Unit => Ok(Term::Constant {
            name: "PUnit.unit".into(),
            levels: vec![1],
        }),
        Operand::Copy(Place::Loc(x)) | Operand::Move(Place::Loc(x)) => locals
            .get(x)
            .and_then(|local| local.value.clone())
            .ok_or_else(|| format!("typed postcondition: {x} has no model value")),
        Operand::Copy(Place::Field(parent, field)) | Operand::Move(Place::Field(parent, field)) => {
            let local = locals
                .get(parent)
                .ok_or("typed postcondition: missing field parent")?;
            let value = local
                .value
                .clone()
                .ok_or("typed postcondition: field parent has no model value")?;
            let program = program.ok_or("typed postcondition: field model needs declarations")?;
            let (shape, types) = crate::runtime_model::struct_model(program, models, &local.ty)?;
            let index = shape
                .fields
                .iter()
                .position(|(name, _)| name == field)
                .ok_or("typed postcondition: unknown field")?;
            crate::runtime_model::project(
                &types,
                &crate::runtime_model::marker(&shape.origin)?.0,
                value,
                index,
            )
        }
        Operand::Nat(n) => Ok(Term::Nat {
            value: n.to_string(),
        }),
        Operand::Integer(_, false, n) | Operand::TargetInteger(_, false, n) => {
            if n.starts_with('-') {
                Err("typed postcondition: negative unsigned literal".into())
            } else {
                Ok(Term::Nat { value: n.clone() })
            }
        }
        Operand::Integer(_, true, n) | Operand::TargetInteger(_, true, n) => {
            use num_bigint::{BigInt, Sign};
            let integer = n
                .parse::<BigInt>()
                .map_err(|_| "typed postcondition: invalid signed literal")?;
            let (constructor, magnitude) = if integer.sign() == Sign::Minus {
                ("Int.negSucc", -integer - 1u8)
            } else {
                ("Int.ofNat", integer)
            };
            Ok(app(
                c(constructor),
                Term::Nat {
                    value: magnitude.to_string(),
                },
            ))
        }
        Operand::Bool(b) => Ok(c(if *b { "Bool.true" } else { "Bool.false" })),
        _ => Err("typed postcondition: this operand is not represented".into()),
    }
}

fn app(f: Term, arg: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    }
}
fn shift(t: &Term, depth: u32) -> Result<Term> {
    Ok(match t {
        Term::Bound { index } if *index >= depth => Term::Bound {
            index: index
                .checked_add(1)
                .ok_or("typed postcondition: binder overflow")?,
        },
        Term::App { r#fn, arg } => app(shift(r#fn, depth)?, shift(arg, depth)?),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(shift(domain, depth)?),
            body: Box::new(shift(body, depth + 1)?),
        },
        Term::Pi { domain, body } => pi(shift(domain, depth)?, shift(body, depth + 1)?),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(shift(r#type, depth)?),
            value: Box::new(shift(value, depth)?),
            body: Box::new(shift(body, depth + 1)?),
        },
        _ => t.clone(),
    })
}
fn shifted(locals: &Locals) -> Result<Locals> {
    locals
        .iter()
        .map(|(n, local)| {
            Ok((
                n.clone(),
                Local {
                    ty: local.ty.clone(),
                    value: local.value.as_ref().map(|t| shift(t, 0)).transpose()?,
                },
            ))
        })
        .collect()
}
fn operand_type(locals: &Locals, operand: &Operand) -> Result<Ty> {
    match operand {
        Operand::Copy(Place::Loc(name)) | Operand::Move(Place::Loc(name)) => locals
            .get(name)
            .map(|local| local.ty.clone())
            .ok_or("typed postcondition: undeclared comparison operand".into()),
        Operand::Nat(_) => Ok(Ty::Int(32)),
        Operand::Integer(width, signed, _) => Ok(if *signed {
            Ty::SInt(*width)
        } else {
            Ty::Int(*width)
        }),
        Operand::TargetInteger(width, signed, _) => Ok(Ty::TargetInt(*width, *signed)),
        Operand::Bool(_) => Ok(Ty::Bool),
        _ => Err("typed postcondition: this comparison operand is not represented".into()),
    }
}
fn equality(model: Term, left: Term, right: Term) -> Term {
    [model, left, right].into_iter().fold(
        Term::Constant {
            name: "Eq".into(),
            levels: vec![1],
        },
        app,
    )
}
fn implies(premise: Term, conclusion: Term) -> Result<Term> {
    Ok(pi(premise, shift(&conclusion, 0)?))
}
fn conjunction(left: Term, right: Term) -> Term {
    app(app(c("And"), left), right)
}
fn less_equal(left: Term, right: Term) -> Term {
    app(app(c("Nat.le"), left), right)
}
/// The relation comes from the represented primitive and its actual operands.
/// Result and relation binders are erased; they are not runtime proof objects.
fn comparison_facts(op: &str, ty: &Ty, left: Term, right: Term, result: Term) -> Result<Term> {
    let model = match ty {
        Ty::Int(32) => c("Nat"),
        Ty::Bool => c("Bool"),
        _ => {
            return Err(
                "typed postcondition: this primitive comparison type is not represented".into(),
            );
        }
    };
    let equal = equality(model, left.clone(), right.clone());
    let (positive, negative) = match op {
        "eq" => (equal.clone(), implies(equal, c("False"))?),
        "ne" => (implies(equal.clone(), c("False"))?, equal),
        "lt" if *ty == Ty::Bool => {
            let relation = conjunction(
                equality(c("Bool"), left, c("Bool.false")),
                equality(c("Bool"), right, c("Bool.true")),
            );
            (relation.clone(), implies(relation, c("False"))?)
        }
        "lt" => (
            less_equal(app(c("Nat.succ"), left.clone()), right.clone()),
            less_equal(right, left),
        ),
        _ => return Err("typed postcondition: this primitive is not represented".into()),
    };
    Ok(conjunction(
        implies(
            equality(c("Bool"), result.clone(), c("Bool.true")),
            positive,
        )?,
        implies(equality(c("Bool"), result, c("Bool.false")), negative)?,
    ))
}

#[derive(Clone)]
struct Derivation<'a> {
    functions: &'a [FnDecl],
    generic_functions: &'a [crate::GenericFnDecl],
    post: Term,
    models: Models,
    evidence: Evidence,
    declarations: Declarations<'a>,
}

impl Derivation<'_> {
    fn value(&self, locals: &Locals, operand: &Operand) -> Result<Term> {
        value_in(self.declarations.program, &self.models, locals, operand)
    }
    fn operand_type(&self, locals: &Locals, operand: &Operand) -> Result<Ty> {
        if let Operand::Copy(Place::Field(parent, field))
        | Operand::Move(Place::Field(parent, field)) = operand
        {
            let ty = &locals
                .get(parent)
                .ok_or("typed postcondition: missing field parent")?
                .ty;
            let program = self
                .declarations
                .program
                .ok_or("typed postcondition: field type needs declarations")?;
            let (shape, _) = crate::runtime_model::struct_model(program, &self.models, ty)?;
            return shape
                .fields
                .into_iter()
                .find(|(n, _)| n == field)
                .map(|(_, ty)| ty)
                .ok_or("typed postcondition: unknown field".into());
        }
        if *operand == Operand::Unit {
            return Ok(Ty::Unit);
        }
        operand_type(locals, operand)
    }
    fn construct(&self, locals: &Locals, ty: &Ty, fields: &[(String, Operand)]) -> Result<Term> {
        let program = self
            .declarations
            .program
            .ok_or("typed postcondition: constructor needs declarations")?;
        let (shape, types) = crate::runtime_model::struct_model(program, &self.models, ty)?;
        let names = fields
            .iter()
            .map(|(name, _)| name)
            .collect::<std::collections::HashSet<_>>();
        if fields.len() != shape.fields.len() || names.len() != fields.len() {
            return Err("typed postcondition: wrong constructor fields".into());
        }
        let values = shape
            .fields
            .iter()
            .map(|(name, _)| {
                let operand = fields
                    .iter()
                    .find(|(field, _)| field == name)
                    .ok_or("typed postcondition: missing constructor field")?;
                self.value(locals, &operand.1)
            })
            .collect::<Result<Vec<_>>>()?;
        let (tail, marker) = crate::runtime_model::marker(&shape.origin)?;
        crate::runtime_model::product_value(&types, tail, &values, marker)
    }
    fn variant(&self, locals: &Locals, ty: &Ty, name: &str, arguments: &[Operand]) -> Result<Term> {
        let program = self
            .declarations
            .program
            .ok_or("typed postcondition: enum needs declarations")?;
        let values = arguments
            .iter()
            .map(|o| self.value(locals, o))
            .collect::<Result<Vec<_>>>()?;
        crate::runtime_model::variant_value(program, &self.models, ty, name, &values)
    }
    fn callee<'b>(
        &'b self,
        call: &'b crate::RVal,
    ) -> Result<(std::borrow::Cow<'b, FnDecl>, &'b [crate::Arg])> {
        Ok(match call {
            crate::RVal::Call(callee, arguments, logical, results)
                if logical.is_empty() && results.is_empty() =>
            {
                (
                    std::borrow::Cow::Borrowed(
                        self.functions
                            .iter()
                            .find(|f| &f.name == callee)
                            .ok_or("typed postcondition: unknown callee")?,
                    ),
                    arguments,
                )
            }
            crate::RVal::Instance(
                crate::CallTarget::Function(name, types, indices),
                arguments,
                logical,
                results,
            ) if indices.is_empty() && logical.is_empty() && results.is_empty() => {
                let template = self
                    .generic_functions
                    .iter()
                    .find(|g| &g.definition.name == name)
                    .ok_or("typed postcondition: unknown generic callee")?;
                if template.parameters.len() != types.len() {
                    return Err("typed postcondition: wrong type argument count".into());
                }
                let substitution = crate::generics::substitute::Substitution {
                    types: template
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(types.iter().cloned())
                        .collect(),
                    ..Default::default()
                };
                (
                    std::borrow::Cow::Owned(substitution.signature(&template.definition)),
                    arguments,
                )
            }
            crate::RVal::Instance(
                crate::CallTarget::Member(application, name, types, indices),
                arguments,
                logical,
                results,
            ) if indices.is_empty() && logical.is_empty() && results.is_empty() => {
                let declaration = self
                    .declarations
                    .traits
                    .iter()
                    .find(|t| t.name == application.name)
                    .ok_or("typed postcondition: unknown trait")?;
                if application.types.len() != declaration.parameters.len()
                    || !application.indices.is_empty()
                    || !declaration.indices.is_empty()
                {
                    return Err(
                        "typed postcondition: this trait application is not represented".into(),
                    );
                }
                let declared = declaration
                    .members
                    .iter()
                    .find(|m| &m.definition.name == name)
                    .ok_or("typed postcondition: unknown trait member")?;
                let member = crate::generics::calls::member_at(declaration, application, declared);
                if member.parameters.len() != types.len() || !member.definition.lparams.is_empty() {
                    return Err("typed postcondition: wrong member argument count".into());
                }
                let substitution = crate::generics::substitute::Substitution {
                    types: member
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(types.iter().cloned())
                        .collect(),
                    ..Default::default()
                };
                (
                    std::borrow::Cow::Owned(substitution.signature(&member.definition)),
                    arguments,
                )
            }
            _ => return Err("typed postcondition: this call is not represented".into()),
        })
    }
    fn shifted(&self) -> Result<Self> {
        Ok(Self {
            functions: self.functions,
            generic_functions: self.generic_functions,
            post: shift(&self.post, 0)?,
            models: shift_models(&self.models)?,
            evidence: shift_evidence(&self.evidence)?,
            declarations: self.declarations,
        })
    }
    fn body<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        code: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let Some((statement, rest)) = code.split_first() else {
            return Err("typed postcondition: the body does not return a value".into());
        };
        if TRACE {
            trace.as_mut().expect("trace enabled").point(
                locals,
                statement,
                &self.models,
                &self.evidence,
                inputs,
            )?;
        }
        match statement {
            Stmt::Skip => {}
            Stmt::Block(statements) => {
                if TRACE {
                    trace
                        .as_mut()
                        .expect("trace enabled")
                        .block(statements.len())?;
                }
                let mut code = statements.iter().collect::<Vec<_>>();
                code.extend_from_slice(rest);
                return self.body::<TRACE>(locals, inputs, &code, trace);
            }
            Stmt::Var(name, ty) => {
                self.declarations.model(&self.models, ty)?;
                if locals.contains_key(name) {
                    return Err(format!("typed postcondition: duplicate local {name}"));
                }
                locals.insert(
                    name.clone(),
                    Local {
                        ty: ty.clone(),
                        value: None,
                    },
                );
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Use(operand)) => {
                if !locals.contains_key(name) {
                    return Err(format!("typed postcondition: undeclared local {name}"));
                }
                let value = self.value(locals, operand)?;
                locals.get_mut(name).unwrap().value = Some(value);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Construct(ty, fields)) => {
                if !locals.contains_key(name) {
                    return Err("typed postcondition: undeclared constructor destination".into());
                }
                let value = self.construct(locals, ty, fields)?;
                locals.get_mut(name).unwrap().value = Some(value);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Struct(ty, fields)) => {
                if !locals.contains_key(name) {
                    return Err("typed postcondition: undeclared constructor destination".into());
                }
                let value = self.construct(locals, &Ty::Named(ty.clone()), fields)?;
                locals.get_mut(name).unwrap().value = Some(value);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Variant(ty, tag, arguments)) => {
                if !locals.contains_key(name) {
                    return Err("typed postcondition: undeclared enum destination".into());
                }
                let value = self.variant(locals, ty, tag, arguments)?;
                locals.get_mut(name).unwrap().value = Some(value);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Enum(ty, tag, arguments)) => {
                if !locals.contains_key(name) {
                    return Err("typed postcondition: undeclared enum destination".into());
                }
                let value = self.variant(locals, &Ty::Named(ty.clone()), tag, arguments)?;
                locals.get_mut(name).unwrap().value = Some(value);
            }
            Stmt::Assign(Place::Loc(name), crate::RVal::Prim(op, left, right)) => {
                if locals.get(name).is_none_or(|local| local.ty != Ty::Bool) {
                    return Err("typed postcondition: comparison destination must be bool".into());
                }
                let ty = self.operand_type(locals, left)?;
                if ty != self.operand_type(locals, right)? {
                    return Err("typed postcondition: comparison operand types differ".into());
                }
                let facts = comparison_facts(
                    op,
                    &ty,
                    shift(&self.value(locals, left)?, 0)?,
                    shift(&self.value(locals, right)?, 0)?,
                    Term::Bound { index: 0 },
                )?;
                let mut next = shifted(locals)?;
                next.get_mut(name).unwrap().value = Some(Term::Bound { index: 0 });
                let inputs = inputs
                    .iter()
                    .map(|t| shift(&shift(t, 0)?, 0))
                    .collect::<Result<Vec<_>>>()?;
                if TRACE {
                    let trace = trace.as_mut().expect("trace enabled");
                    trace.intro(c("Bool"), control::Origin::ComparisonResult(name.clone()));
                    trace.intro(facts.clone(), control::Origin::ComparisonFacts);
                }
                let goal = self.shifted()?.shifted()?.body::<TRACE>(
                    &mut shifted(&next)?,
                    &inputs,
                    rest,
                    trace,
                )?;
                return Ok(pi(c("Bool"), pi(facts, goal)));
            }
            Stmt::Assign(Place::Loc(name), call) => {
                let (callee, arguments) = self.callee(call)?;
                if !locals.contains_key(name) {
                    return Err(format!("typed postcondition: undeclared local {name}"));
                }
                contract_shape(&callee)?;
                let contract = callee.typed_postcondition.as_ref();
                if callee.params.len() != arguments.len() {
                    return Err("typed postcondition: wrong call arity".into());
                }
                let arguments = arguments
                    .iter()
                    .map(|arg| match arg {
                        crate::Arg::Val(o) => self.value(locals, o),
                        crate::Arg::Shr(Place::Loc(x)) => {
                            self.value(locals, &Operand::Copy(Place::Loc(x.clone())))
                        }
                        _ => Err("typed postcondition: mutable or projected call argument".into()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                let result_type = self.declarations.model(&self.models, &callee.ret)?;
                if contract.is_none() {
                    // The signature guarantees a result of this type, but no
                    // proposition about it. In particular, do not inspect the
                    // implementation body or invent an equality with an input.
                    let mut next = shifted(locals)?;
                    next.get_mut(name).unwrap().value = Some(Term::Bound { index: 0 });
                    let inputs = inputs
                        .iter()
                        .map(|t| shift(t, 0))
                        .collect::<Result<Vec<_>>>()?;
                    if TRACE {
                        trace.as_mut().expect("trace enabled").intro(
                            result_type.clone(),
                            control::Origin::CallResult(name.clone()),
                        );
                    }
                    let goal = self
                        .shifted()?
                        .body::<TRACE>(&mut next, &inputs, rest, trace)?;
                    return Ok(pi(result_type, goal));
                }
                let contract = contract.unwrap();
                let required = self.declarations.requirement(
                    &self.models,
                    &self.evidence,
                    contract,
                    &arguments,
                )?;
                // A call's own result and guarantee enter only the right side
                // of the conjunction. The requirement is proved in the caller.
                let call_start = if TRACE && required.is_some() {
                    let control = trace
                        .as_ref()
                        .and_then(|t| t.control.as_ref())
                        .ok_or("typed call requirements need a conjunction in the proof plan")?;
                    Some(control.steps.len())
                } else {
                    None
                };
                let arguments = arguments
                    .iter()
                    .map(|t| shift(t, 0))
                    .collect::<Result<Vec<_>>>()?;
                let guarantee = app(
                    arguments.into_iter().fold(
                        shift(
                            &self.declarations.apply(
                                &self.models,
                                &self.evidence,
                                contract,
                                &contract.condition,
                            )?,
                            0,
                        )?,
                        app,
                    ),
                    Term::Bound { index: 0 },
                );
                let mut next = shifted(locals)?;
                next.get_mut(name)
                    .ok_or("typed postcondition: undeclared call destination")?
                    .value = Some(Term::Bound { index: 0 });
                let inputs = inputs
                    .iter()
                    .map(|t| shift(&shift(t, 0)?, 0))
                    .collect::<Result<Vec<_>>>()?;
                if TRACE {
                    let trace = trace.as_mut().expect("trace enabled");
                    trace.intro(
                        result_type.clone(),
                        control::Origin::CallResult(name.clone()),
                    );
                    trace.intro(guarantee.clone(), control::Origin::CallGuarantee);
                }
                let goal = self.shifted()?.shifted()?.body::<TRACE>(
                    &mut shifted(&next)?,
                    &inputs,
                    rest,
                    trace.as_deref_mut(),
                )?;
                if let (Some(start), Some(premise)) = (call_start, &required) {
                    let control = trace.unwrap().control.as_mut().unwrap();
                    let continuation = control.steps.split_off(start);
                    control.steps.push(control::Step::Split(
                        vec![control::Step::Goal(premise.clone())],
                        continuation,
                    ));
                }
                let continuation = pi(result_type, pi(guarantee, goal));
                return Ok(match required {
                    Some(premise) => conjunction(premise, continuation),
                    None => continuation,
                });
            }
            Stmt::Drop(Place::Loc(name)) => {
                locals
                    .get_mut(name)
                    .ok_or("typed postcondition: undeclared disposed local")?
                    .value = None;
            }
            Stmt::End(name) => {
                locals.remove(name);
            }
            Stmt::Ret(operand, permissions) if permissions.is_empty() => {
                let goal = app(
                    inputs.iter().cloned().fold(self.post.clone(), app),
                    self.value(locals, operand)?,
                );
                if TRACE {
                    trace.as_mut().expect("trace enabled").goal(goal.clone());
                }
                return Ok(goal);
            }
            Stmt::Ite(test, yes, no) => {
                return self.branches::<TRACE>(
                    locals,
                    inputs,
                    test,
                    [(0, yes), (1, no)],
                    rest,
                    trace,
                );
            }
            Stmt::CaseE(test, arms) => {
                if self.operand_type(locals, test)? != Ty::Bool {
                    return self.enum_branches::<TRACE>(locals, inputs, test, arms, rest, trace);
                }
                let yes = arms.iter().enumerate().find(|(_, a)| a.variant == "true");
                let no = arms.iter().enumerate().find(|(_, a)| a.variant == "false");
                if arms.len() != 2 || arms.iter().any(|a| !a.binds.is_empty()) {
                    return Err(
                        "typed postcondition: only complete boolean branches are represented"
                            .into(),
                    );
                }
                let (Some((yes_index, yes)), Some((no_index, no))) = (yes, no) else {
                    return Err(
                        "typed postcondition: only complete boolean branches are represented"
                            .into(),
                    );
                };
                return self.branches::<TRACE>(
                    locals,
                    inputs,
                    test,
                    [(yes_index, &yes.body), (no_index, &no.body)],
                    rest,
                    trace,
                );
            }
            _ => {
                return Err(
                    "typed postcondition: this runtime statement is not represented".into(),
                );
            }
        }
        self.body::<TRACE>(locals, inputs, rest, trace)
    }
    fn enum_branches<const TRACE: bool>(
        &self,
        locals: &Locals,
        inputs: &[Term],
        test: &Operand,
        arms: &[crate::Arm],
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let program = self
            .declarations
            .program
            .ok_or("typed enum match: missing declarations")?;
        let ty = self.operand_type(locals, test)?;
        let branches =
            enum_branches::derive(program, &self.models, &ty, &self.value(locals, test)?, arms)?;
        let mut goals = Vec::new();
        let mut traces = Vec::new();
        for branch in branches {
            if branch
                .arm
                .binds
                .iter()
                .any(|name| locals.contains_key(name))
            {
                return Err("typed enum match: payload binding shadows an existing place".into());
            }
            let mut next = self.clone();
            let mut locals = locals.clone();
            let mut inputs = inputs.to_vec();
            let mut child = if TRACE {
                Some(trace.as_ref().expect("trace enabled").fork(branch.index)?)
            } else {
                None
            };
            for ((name, ty), domain) in branch
                .arm
                .binds
                .iter()
                .zip(&branch.types)
                .zip(&branch.domains)
            {
                next = next.shifted()?;
                locals = shifted(&locals)?;
                inputs = inputs
                    .iter()
                    .map(|term| shift(term, 0))
                    .collect::<Result<_>>()?;
                locals.insert(
                    name.clone(),
                    Local {
                        ty: ty.clone(),
                        value: Some(Term::Bound { index: 0 }),
                    },
                );
                if let Some(child) = &mut child {
                    child.intro(
                        domain.clone(),
                        control::Origin::EnumPayload {
                            variant: branch.arm.variant.clone(),
                            name: name.clone(),
                            ty: ty.clone(),
                        },
                    );
                    child.bind(name);
                }
            }
            if let Some(child) = &mut child {
                child.intro(
                    branch.equation.clone(),
                    control::Origin::EnumGuard(branch.arm.variant.clone()),
                );
            }
            next = next.shifted()?;
            locals = shifted(&locals)?;
            inputs = inputs
                .iter()
                .map(|term| shift(term, 0))
                .collect::<Result<_>>()?;
            let mut code = vec![&branch.arm.body];
            code.extend_from_slice(rest);
            let goal = next.body::<TRACE>(&mut locals, &inputs, &code, child.as_mut())?;
            goals.push(
                branch
                    .domains
                    .iter()
                    .rev()
                    .fold(pi(branch.equation, goal), |goal, domain| {
                        pi(domain.clone(), goal)
                    }),
            );
            if let Some(child) = child {
                traces.push(child);
            }
        }
        if let Some(trace) = &mut trace {
            trace.choices(traces);
        }
        Ok(goals
            .into_iter()
            .rev()
            .reduce(|rest, goal| app(app(c("And"), goal), rest))
            .unwrap_or_else(|| c("True")))
    }
    fn branches<const TRACE: bool>(
        &self,
        locals: &Locals,
        inputs: &[Term],
        test: &Operand,
        branches: [(usize, &Stmt); 2],
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let [yes, no] = branches;
        let test = self.value(locals, test)?;
        let mut branch_traces = Vec::new();
        let mut branch = |truth, (arm_index, statement)| -> Result<Term> {
            let premise = [
                c("Bool"),
                test.clone(),
                c(if truth { "Bool.true" } else { "Bool.false" }),
            ]
            .into_iter()
            .fold(
                Term::Constant {
                    name: "Eq".into(),
                    levels: vec![1],
                },
                app,
            );
            let inputs = inputs
                .iter()
                .map(|t| shift(t, 0))
                .collect::<Result<Vec<_>>>()?;
            let mut code = vec![statement];
            code.extend_from_slice(rest);
            let mut child = if TRACE {
                let mut child = trace.as_ref().expect("trace enabled").fork(arm_index)?;
                child.intro(premise.clone(), control::Origin::BranchGuard(truth));
                Some(child)
            } else {
                None
            };
            let goal = self.shifted()?.body::<TRACE>(
                &mut shifted(locals)?,
                &inputs,
                &code,
                child.as_mut(),
            )?;
            if let Some(child) = child {
                branch_traces.push(child);
            }
            Ok(pi(premise, goal))
        };
        let goal = app(app(c("And"), branch(true, yes)?), branch(false, no)?);
        if TRACE {
            let no = branch_traces.pop().expect("false branch");
            let yes = branch_traces.pop().expect("true branch");
            trace.as_mut().expect("trace enabled").split(yes, no);
        }
        Ok(goal)
    }
}

fn shift_models(models: &Models) -> Result<Models> {
    models
        .iter()
        .map(|(n, t)| Ok((n.clone(), shift(t, 0)?)))
        .collect()
}

/// Apply explicit model/evidence arguments under exactly the declared scope.
/// These remain candidate terms; checking the resulting certificate is required.
pub fn instantiated_terms(
    parameters: &[TypeParameter],
    post: &TypedPostcondition,
) -> Result<(Term, Term)> {
    instantiated_terms_scoped(Declarations::default(), parameters, &[], post)
}
pub fn instantiated_terms_in(
    program: &crate::Program,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    post: &TypedPostcondition,
) -> Result<(Term, Term)> {
    instantiated_terms_scoped(program.into(), parameters, bounds, post)
}
/// Instantiate a declaration's predicate without requesting a body certificate.
pub fn instantiated_condition_in(
    program: &crate::Program,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    post: &TypedPostcondition,
) -> Result<Term> {
    let declarations = Declarations {
        parameters,
        bounds,
        ..program.into()
    };
    let scope = Scope::new_in(
        declarations.traits,
        parameters,
        bounds,
        declarations.program,
    )?;
    Ok(scope.close(
        declarations.apply(&scope.models, &scope.evidence, post, &post.condition)?,
        true,
    ))
}

fn instantiated_terms_scoped(
    declarations: Declarations<'_>,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    post: &TypedPostcondition,
) -> Result<(Term, Term)> {
    let declarations = Declarations {
        parameters,
        bounds,
        ..declarations
    };
    let scope = Scope::new_in(
        declarations.traits,
        parameters,
        bounds,
        declarations.program,
    )?;
    Ok((
        scope.close(
            declarations.apply(&scope.models, &scope.evidence, post, &post.condition)?,
            true,
        ),
        scope.close(
            declarations.apply_arguments(
                &scope.models,
                &scope.evidence,
                post.proof_arguments
                    .as_ref()
                    .map_or(&post.models, |a| &a.models),
                post.proof_arguments
                    .as_ref()
                    .map_or(&post.evidence, |a| &a.evidence),
                &post.proof,
            )?,
            true,
        ),
    ))
}

/// Construct the required predicate type and exact certificate obligation.
/// Entry values retain their identity when a runtime local is overwritten.
pub fn obligation(
    functions: &[FnDecl],
    function: &FnDecl,
    post: &TypedPostcondition,
) -> Result<(Term, Term)> {
    obligation_with_parameters(functions, function, post, &[], &[])
}
pub fn obligation_with_parameters(
    functions: &[FnDecl],
    function: &FnDecl,
    post: &TypedPostcondition,
    parameters: &[TypeParameter],
    generic_functions: &[crate::GenericFnDecl],
) -> Result<(Term, Term)> {
    obligation_scoped(
        functions,
        function,
        post,
        generic_functions,
        Declarations {
            parameters,
            ..Declarations::default()
        },
        None,
    )
}
pub fn obligation_in(
    program: &crate::Program,
    function: &FnDecl,
    post: &TypedPostcondition,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<(Term, Term)> {
    obligation_scoped(
        &program.fns,
        function,
        post,
        &program.generics.functions,
        Declarations {
            parameters,
            bounds,
            ..program.into()
        },
        None,
    )
}
fn contract_scope(
    declarations: Declarations<'_>,
    function: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<(Scope, Vec<Term>, Term, Models)> {
    contract_shape(function)?;
    let scope = Scope::new_in(
        declarations.traits,
        parameters,
        bounds,
        declarations.program,
    )?;
    let mut models = scope.models.clone();
    let mut domains = Vec::new();
    for p in &function.params {
        domains.push(declarations.model(&models, &p.ty)?);
        models = shift_models(&models)?;
    }
    let result_type = declarations.model(&models, &function.ret)?;
    let mut names = std::collections::HashSet::new();
    if function.params.iter().any(|p| !names.insert(&p.name)) {
        return Err("typed postcondition: duplicate parameter".into());
    }
    Ok((scope, domains, result_type, models))
}

fn contract_shape(function: &FnDecl) -> Result<()> {
    if !function.lparams.is_empty()
        || !function.lresults.is_empty()
        || !function.needs.is_empty()
        || !function.needs_p.is_empty()
        || !function.gives.is_empty()
        || !function.gives_p.is_empty()
        || function.ret_mode != Mode::Val
        || function.params.iter().any(|p| p.mode == Mode::Mut)
    {
        return Err("typed postcondition: resources, mutable parameters or mixed contracts are not represented".into());
    }
    Ok(())
}

/// Required trait declarations provide a checked predicate type, not a proof
/// of an absent body. Supplied implementations and defaults are checked below.
pub(crate) fn check_declaration(
    environment: &mut CheckedLogicEnv,
    program: &crate::Program,
    function: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<()> {
    if function.typed_postcondition.is_none() {
        return Ok(());
    }
    let (condition, type_) = declaration_terms_in(program, function, parameters, bounds)?;
    environment.check(condition, type_).map(|_| ())
}

/// Export the exact predicate judgement for independent kernel comparison;
/// a required declaration has no body certificate to manufacture or compare.
pub fn declaration_terms_in(
    program: &crate::Program,
    function: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<(Term, Term)> {
    let post = function
        .typed_postcondition
        .as_ref()
        .ok_or("no typed predicate")?;
    let declarations = Declarations {
        parameters,
        bounds,
        ..program.into()
    };
    let (scope, domains, result_type, _) =
        contract_scope(declarations, function, parameters, bounds)?;
    let type_ = scope.close(
        domains
            .iter()
            .rev()
            .fold(pi(result_type, Term::Sort { level: 0 }), |body, domain| {
                pi(domain.clone(), body)
            }),
        false,
    );
    let condition = declarations.apply(&scope.models, &scope.evidence, post, &post.condition)?;
    Ok((scope.close(condition, true), type_))
}

fn obligation_scoped(
    functions: &[FnDecl],
    function: &FnDecl,
    post: &TypedPostcondition,
    generic_functions: &[crate::GenericFnDecl],
    declarations: Declarations<'_>,
    mut trace: Option<&mut plan::Trace>,
) -> Result<(Term, Term)> {
    let parameters = declarations.parameters;
    let bounds = declarations.bounds;
    let (scope, domains, result_type, models) =
        contract_scope(declarations, function, parameters, bounds)?;
    let mut evidence = scope.evidence.clone();
    for _ in &function.params {
        evidence = shift_evidence(&evidence)?;
    }
    let code = function
        .body
        .as_ref()
        .ok_or("typed postcondition: a checked body is required")?;
    let mut locals = Locals::new();
    let mut inputs = vec![];
    for (i, p) in function.params.iter().enumerate() {
        let index = u32::try_from(function.params.len() - 1 - i)
            .map_err(|_| "too many runtime parameters")?;
        let term = Term::Bound { index };
        if locals
            .insert(
                p.name.clone(),
                Local {
                    ty: p.ty.clone(),
                    value: Some(term.clone()),
                },
            )
            .is_some()
        {
            return Err(format!("typed postcondition: duplicate local {}", p.name));
        }
        inputs.push(term);
    }
    let derivation = Derivation {
        functions,
        generic_functions,
        post: declarations.apply(&models, &evidence, post, &post.condition)?,
        models,
        evidence,
        declarations,
    };
    let entry_premise =
        declarations.requirement(&derivation.models, &derivation.evidence, post, &inputs)?;
    let goal = if let Some(trace) = trace.as_mut() {
        trace.start(scope.domains.iter().chain(&domains).cloned().collect());
        let code = match code {
            Stmt::Block(statements) => statements.iter().collect::<Vec<_>>(),
            _ => vec![code],
        };
        if let Some(premise) = entry_premise {
            trace.intro(premise.clone(), control::Origin::EntryRequirement);
            let inner_inputs = inputs
                .iter()
                .map(|t| shift(t, 0))
                .collect::<Result<Vec<_>>>()?;
            let goal = derivation.shifted()?.body::<true>(
                &mut shifted(&locals)?,
                &inner_inputs,
                &code,
                Some(trace),
            )?;
            pi(premise, goal)
        } else {
            derivation.body::<true>(&mut locals, &inputs, &code, Some(trace))?
        }
    } else {
        let goal = if loops::contains_loop(code) {
            loops::body(&derivation, function, locals, inputs, code)?
        } else {
            derivation.body::<false>(&mut locals, &inputs, &[code], None)?
        };
        match entry_premise {
            Some(premise) => implies(premise, goal)?,
            None => goal,
        }
    };
    let close = |term| {
        scope.close(
            domains
                .iter()
                .rev()
                .fold(term, |body, domain| pi(domain.clone(), body)),
            false,
        )
    };
    Ok((close(pi(result_type, Term::Sort { level: 0 })), close(goal)))
}

pub(crate) fn check(
    environment: &mut CheckedLogicEnv,
    program: &crate::Program,
    function: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<()> {
    let Some(post) = &function.typed_postcondition else {
        return Ok(());
    };
    if let Some(requirement) = &post.requirement {
        let declarations = Declarations {
            parameters,
            bounds,
            ..program.into()
        };
        let (scope, domains, _, _) = contract_scope(declarations, function, parameters, bounds)?;
        let signature = domains
            .into_iter()
            .rev()
            .fold(Term::Sort { level: 0 }, |body, domain| pi(domain, body));
        let requirement = declarations.apply(&scope.models, &scope.evidence, post, requirement)?;
        environment.check(
            scope.close(requirement, true),
            scope.close(signature, false),
        )?;
    }
    let (signature, goal) = obligation_in(program, function, post, parameters, bounds)?;
    let (condition, proof) = instantiated_terms_in(program, parameters, bounds, post)?;
    environment.check(condition, signature)?;
    environment.check_proof(proof, goal)?;
    Ok(())
}

/// The direct-call model checks every caller in the group. Keep other
/// invocation paths unavailable until they can discharge the same obligation.
pub(crate) fn check_requirement_coverage(program: &crate::Program) -> Result<()> {
    let has_requirement = |f: &FnDecl| {
        f.typed_postcondition
            .as_ref()
            .is_some_and(|p| p.requirement.is_some())
    };
    let generic = &program.generics;
    if generic
        .traits
        .iter()
        .flat_map(|t| &t.members)
        .chain(generic.impls.iter().flat_map(|i| &i.members))
        .any(|g| has_requirement(&g.definition))
    {
        return Err("typed requirements on trait members are not represented yet".into());
    }
    if program.fns.iter().any(has_requirement) {
        let mut names = std::collections::HashSet::new();
        if program.fns.iter().any(|f| !names.insert(&f.name)) {
            return Err("typed requirements: duplicate function name".into());
        }
    }
    for f in program
        .fns
        .iter()
        .chain(generic.functions.iter().map(|g| &g.definition))
        .filter(|f| has_requirement(f))
    {
        if program.is_enter(&f.name) || program.is_exit(&f.name) {
            return Err(
                "typed requirements on scope entry or exit require a scope certificate".into(),
            );
        }
        if !f.linkage.is_internal()
            || f.body.is_none()
            || f.trusted.is_some()
            || f.intrinsic.is_some()
            || f.resource_step
        {
            return Err(format!(
                "{}: typed requirements need checked internal callers",
                f.name
            ));
        }
        if f.body.as_ref().is_some_and(loops::contains_loop) {
            return Err(
                "typed requirements: loop calls need a requirement-aware certificate".into(),
            );
        }
    }
    Ok(())
}

/// Before release removes generic declarations, close all requested evidence
/// using the original checked implementation identities. The output still
/// undergoes ordinary core certificate validation.
pub(crate) fn discharge_evidence(
    program: &crate::Program,
    post: &TypedPostcondition,
) -> Result<TypedPostcondition> {
    if post.models.is_empty() && post.evidence.is_empty() && post.proof_arguments.is_none() {
        return Ok(post.clone());
    }
    let (condition, proof) = instantiated_terms_in(program, &[], &[], post)?;
    Ok(TypedPostcondition {
        requirement: Declarations::from(program).requirement(
            &Models::new(),
            &Evidence::new(),
            post,
            &[],
        )?,
        models: vec![],
        evidence: vec![],
        proof_arguments: None,
        condition,
        proof,
    })
}

#[cfg(test)]
mod join_tests;

#[cfg(test)]
mod loop_tests;
