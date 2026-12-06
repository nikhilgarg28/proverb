//! Derive typed obligations from actual runtime code, then check explicit
//! certificates. Branches and typed direct calls bind only their actual facts.
//! This fragment is deliberately separate from boolean search.
//! It complements normal ownership/type checks; unsupported bodies fail closed.
use crate::logical_witness::Scope;
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::runtime_model::{
    self, conjoin_ranges, enum_range, integer_range_at_path, snapshot_field_type,
};
use crate::syntax::{FnDecl, Mode, Operand, Place, Stmt, Ty, TypeParameter, TypedPostcondition};
use std::collections::HashMap;
mod calls;
pub mod control;
mod enum_branches;
pub mod join;
pub mod loops;
pub mod plan;
mod record_edit;

type Result<T> = std::result::Result<T, String>;
type Models = HashMap<String, Term>;
#[derive(Clone)]
enum LocalOrigin {
    Binding,
    SharedHold,
    Accessor(Box<calls::PendingRelease>),
    Exclusive(std::sync::Arc<str>),
    EnumPayload {
        parent: std::sync::Arc<str>,
        field: usize,
    },
    OpenEnum(Box<OpenEnum>),
}

#[derive(Clone)]
struct OpenEnum {
    original: LocalOrigin,
    variant: std::sync::Arc<str>,
    fields: Vec<Option<Term>>,
    remaining: usize,
}

impl LocalOrigin {
    fn exclusive_parent(&self) -> Option<std::sync::Arc<str>> {
        match self {
            Self::Exclusive(parent) => Some(parent.clone()),
            _ => None,
        }
    }

    fn shifted(&self) -> Result<Self> {
        Ok(match self {
            Self::Accessor(release) => Self::Accessor(Box::new(release.shifted()?)),
            Self::OpenEnum(edit) => Self::OpenEnum(Box::new(OpenEnum {
                original: edit.original.shifted()?,
                variant: edit.variant.clone(),
                fields: edit
                    .fields
                    .iter()
                    .map(|term| term.as_ref().map(|t| shift(t, 0)).transpose())
                    .collect::<Result<_>>()?,
                remaining: edit.remaining,
            })),
            other => other.clone(),
        })
    }
}

#[derive(Clone)]
struct Local {
    origin: LocalOrigin,
    ty: Ty,
    value: Option<Term>,
}
type Locals = HashMap<String, Local>;
#[derive(Clone, Default)]
struct Evidence {
    snapshots: Models,
    witnesses: crate::logical_witness::Evidence,
}

impl From<&Scope> for Evidence {
    fn from(scope: &Scope) -> Self {
        Self {
            snapshots: scope.snapshots.clone(),
            witnesses: scope.evidence.clone(),
        }
    }
}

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
    fn snapshot(&self, evidence: &Evidence, ty: &Ty) -> Result<Term> {
        crate::runtime_model::snapshot_type_in(self.program, &evidence.snapshots, ty)
    }
    fn witness(
        &self,
        models: &Models,
        evidence: &Evidence,
        application: &crate::TraitApplication,
    ) -> Result<Term> {
        if let Some((_, value)) = evidence.witnesses.iter().find(|(a, _)| a == application) {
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
        crate::logical_witness::selected(
            p,
            &scope,
            models,
            &evidence.snapshots,
            &evidence.witnesses,
            application,
        )
    }
    fn apply(
        &self,
        models: &Models,
        evidence: &Evidence,
        post: &TypedPostcondition,
        term: &Term,
    ) -> Result<Term> {
        self.apply_arguments(
            models,
            evidence,
            &post.models,
            &post.snapshots,
            &post.evidence,
            term,
        )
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
        snapshots: &[Ty],
        bounds: &[crate::TraitApplication],
        term: &Term,
    ) -> Result<Term> {
        let initial = arguments.iter().try_fold(term.clone(), |f, ty| {
            Ok::<_, String>(app(f, self.model(models, ty)?))
        })?;
        let initial = snapshots.iter().try_fold(initial, |f, ty| {
            Ok::<_, String>(app(f, self.snapshot(evidence, ty)?))
        })?;
        bounds.iter().try_fold(initial, |term, a| {
            Ok(app(term, self.witness(models, evidence, a)?))
        })
    }
}
fn shift_evidence(evidence: &Evidence) -> Result<Evidence> {
    Ok(Evidence {
        snapshots: shift_models(&evidence.snapshots)?,
        witnesses: evidence
            .witnesses
            .iter()
            .map(|(a, t)| Ok((a.clone(), shift(t, 0)?)))
            .collect::<Result<_>>()?,
    })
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
        Operand::Unit | Operand::FnAddr(_) | Operand::FnInstance(_) => Ok(Term::Constant {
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
        Operand::Char(n) => {
            char::from_u32(*n).ok_or("typed postcondition: invalid Unicode scalar value")?;
            Ok(Term::Nat {
                value: n.to_string(),
            })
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
                    origin: local.origin.shifted()?,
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
        Operand::Char(_) => Ok(Ty::Char),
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
        Ty::Int(_) | Ty::TargetInt(_, false) | Ty::Char => c("Nat"),
        Ty::SInt(_) | Ty::TargetInt(_, true) if matches!(op, "eq" | "ne") => c("Int"),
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
    function_params: &'a [crate::Param],
    call_ranges: CallRanges<'a>,
    call_snapshots: CallSnapshots<'a>,
    functions: &'a [FnDecl],
    generic_functions: &'a [crate::GenericFnDecl],
    post: Term,
    models: Models,
    evidence: Evidence,
    declarations: Declarations<'a>,
}

impl Derivation<'_> {
    fn return_goal(&self, locals: &Locals, inputs: &[Term], operand: &Operand) -> Result<Term> {
        let mut predicate = inputs.iter().cloned().fold(self.post.clone(), app);
        for parameter in self.function_params.iter().filter(|p| p.mode == Mode::Mut) {
            let final_value = locals
                .get(&parameter.name)
                .and_then(|l| l.value.clone())
                .ok_or("typed postcondition: mutable parameter has no final model")?;
            predicate = app(predicate, final_value);
        }
        Ok(app(predicate, self.value(locals, operand)?))
    }

    fn place_goal(&self, locals: &Locals, inputs: &[Term], place: &Place) -> Result<Term> {
        let operand = Operand::Copy(place.clone());
        if let Place::Loc(name) = place
            && let Some(Local {
                origin: LocalOrigin::EnumPayload { parent, .. },
                ty,
                ..
            }) = locals.get(name)
        {
            let mut borrowed = self.function_params.iter().filter(|p| p.mode != Mode::Val);
            let (Some(formal), None) = (borrowed.next(), borrowed.next()) else {
                return Err("typed exclusive return requires one mutable parent".into());
            };
            if formal.name != parent.as_ref() || formal.mode != Mode::Mut {
                return Err("typed exclusive return: unexpected parent".into());
            }
            let Some(LocalOrigin::OpenEnum(edit)) = locals.get(parent.as_ref()).map(|l| &l.origin)
            else {
                return Err("typed exclusive return: missing open enum parent".into());
            };
            if edit.fields.len() != 1 {
                return Err(
                    "typed exclusive return: expected one payload of the mutable parent".into(),
                );
            }
            let program = self
                .declarations
                .program
                .ok_or("typed exclusive return: missing declarations")?;
            let final_value = Term::Bound { index: 0 };
            let restored = crate::runtime_model::variant_value(
                program,
                &shift_models(&self.models)?,
                &formal.ty,
                &edit.variant,
                std::slice::from_ref(&final_value),
            )?;
            let predicate = inputs.iter().cloned().fold(self.post.clone(), app);
            let at_yield = self.value(locals, &operand)?;
            let goal = [restored, shift(&at_yield, 0)?, final_value]
                .into_iter()
                .fold(shift(&predicate, 0)?, app);
            return Ok(pi(self.declarations.model(&self.models, ty)?, goal));
        }
        self.return_goal(locals, inputs, &operand)
    }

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
        let address_call = match operand {
            Operand::FnAddr(name) => Some(crate::RVal::Call(name.clone(), vec![], vec![], vec![])),
            Operand::FnInstance(target) => Some(crate::RVal::Instance(
                target.clone(),
                vec![],
                vec![],
                vec![],
            )),
            _ => None,
        };
        if let Some(call) = address_call {
            let (signature, _) = self.callee(locals, &call)?;
            let result = Box::new(signature.ret.clone());
            return if signature.linkage.is_internal() {
                Ok(Ty::FnPtr(
                    signature
                        .params
                        .iter()
                        .map(|p| (p.mode, p.ty.clone()))
                        .collect(),
                    result,
                ))
            } else {
                Ok(Ty::ExternFn(
                    signature.params.iter().map(|p| p.ty.clone()).collect(),
                    result,
                ))
            };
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
        locals: &Locals,
        call: &'b crate::RVal,
    ) -> Result<(std::borrow::Cow<'b, FnDecl>, &'b [crate::Arg])> {
        let borrowed = |args: &[crate::LArg]| args.iter().all(|a| matches!(a, crate::LArg::Shr(_)));
        Ok(match call {
            crate::RVal::Call(callee, arguments, logical, results)
                if borrowed(logical) && results.is_empty() =>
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
            ) if borrowed(logical) && results.is_empty() => {
                let template = self
                    .generic_functions
                    .iter()
                    .find(|g| &g.definition.name == name)
                    .ok_or("typed postcondition: unknown generic callee")?;
                if template.parameters.len() != types.len()
                    || template.definition.lparams.len() != indices.len()
                {
                    return Err("typed postcondition: wrong type argument count".into());
                }
                let substitution = crate::generics::substitute::Substitution {
                    types: template
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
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
            ) if indices.is_empty() && borrowed(logical) && results.is_empty() => {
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
            crate::RVal::CallPtr(pointer, args) => {
                let Ty::FnPtr(params, ret) = self.operand_type(locals, pointer)? else {
                    return Err("typed postcondition: expected an ordinary function pointer".into());
                };
                let params = params
                    .into_iter()
                    .enumerate()
                    .map(|(index, (mode, ty))| crate::Param {
                        name: index.to_string(),
                        mode,
                        ty,
                    })
                    .collect();
                // An indirect call has only its signature. The address
                // operand never selects a contract in the proof model.
                (
                    std::borrow::Cow::Owned(FnDecl {
                        name: String::new(),
                        trusted: None,
                        intrinsic: None,
                        resource_step: false,
                        linkage: crate::Linkage::Internal,
                        params,
                        lparams: vec![],
                        needs: vec![],
                        needs_p: vec![],
                        ret: *ret,
                        gives: vec![],
                        gives_p: vec![],
                        typed_postcondition: None,
                        body: None,
                        lresults: vec![],
                        ret_mode: Mode::Val,
                    }),
                    args,
                )
            }
            _ => return Err("typed postcondition: this call is not represented".into()),
        })
    }
    fn shifted(&self) -> Result<Self> {
        Ok(Self {
            function_params: self.function_params,
            call_ranges: self.call_ranges,
            call_snapshots: self.call_snapshots.shifted(),
            functions: self.functions,
            generic_functions: self.generic_functions,
            post: shift(&self.post, 0)?,
            models: shift_models(&self.models)?,
            evidence: shift_evidence(&self.evidence)?,
            declarations: self.declarations,
        })
    }
    fn release(&self, locals: &mut Locals, name: &str) -> Result<()> {
        let alias = locals
            .remove(name)
            .ok_or("typed release requires an active hold")?;
        match alias.origin {
            LocalOrigin::Binding | LocalOrigin::Accessor(_) | LocalOrigin::OpenEnum(_) => {
                return Err("typed release requires an active hold".into());
            }
            LocalOrigin::SharedHold => {}
            LocalOrigin::EnumPayload { parent, field } => {
                let latest = alias.value.ok_or("typed release: unavailable enum field")?;
                let parent = locals
                    .get_mut(parent.as_ref())
                    .ok_or("typed release: missing enum parent")?;
                let LocalOrigin::OpenEnum(edit) = &mut parent.origin else {
                    return Err("typed release: enum parent has no open payload".into());
                };
                let slot = edit
                    .fields
                    .get_mut(field)
                    .ok_or("typed release: unknown enum field")?;
                if slot.replace(latest).is_some() {
                    return Err("typed release: enum field was already released".into());
                }
                edit.remaining -= 1;
                if edit.remaining != 0 {
                    return Ok(());
                }
                let LocalOrigin::OpenEnum(edit) =
                    std::mem::replace(&mut parent.origin, LocalOrigin::Binding)
                else {
                    unreachable!("the payload edit is still open");
                };
                let fields: Vec<_> = edit
                    .fields
                    .into_iter()
                    .collect::<Option<_>>()
                    .ok_or("typed release: enum payload is incomplete")?;
                let program = self
                    .declarations
                    .program
                    .ok_or("typed release: missing enum declarations")?;
                parent.value = Some(crate::runtime_model::variant_value(
                    program,
                    &self.models,
                    &parent.ty,
                    &edit.variant,
                    &fields,
                )?);
                parent.origin = edit.original;
            }
            LocalOrigin::Exclusive(parent) => {
                let value = alias.value.ok_or("typed release: unavailable held value")?;
                locals
                    .get_mut(parent.as_ref())
                    .ok_or("typed release: missing parent")?
                    .value = Some(value);
            }
        }
        Ok(())
    }
    fn body<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        code: &[&Stmt],
        trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        self.body_with_edit::<TRACE>(locals, inputs, code, trace, None)
    }
    fn body_with_edit<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        code: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
        mut edit: Option<Box<record_edit::OpenRecord>>,
    ) -> Result<Term> {
        // Only proof binders and branches need to keep a continuation on the
        // Rust stack. Walk ordinary statements and lexical blocks in place.
        let mut pending = std::borrow::Cow::Borrowed(code);
        let mut position = 0;
        loop {
            let Some((statement, rest)) = pending[position..].split_first() else {
                return Err("typed postcondition: the body does not return a value".into());
            };
            position += 1;
            edit = edit.filter(|record| record.continues(statement));
            if TRACE {
                trace.as_mut().expect("trace enabled").point(
                    locals,
                    statement,
                    &self.models,
                    &self.evidence,
                    inputs,
                    edit.as_ref().map(|r| r.parent.as_str()),
                )?;
            }
            let boolean_case = edit.is_some()
                && matches!(statement, Stmt::CaseE(test, _) if self.operand_type(locals, test) == Ok(Ty::Bool));
            if !matches!(
                statement,
                Stmt::Block(_) | Stmt::Ite(..) | Stmt::Assign(Place::Loc(_), crate::RVal::Prim(..))
            ) && !boolean_case
            {
                if let Some(record) = edit.take() {
                    edit = record.step(self, locals, statement)?;
                    continue;
                }
                if let Stmt::Unpack(name) | Stmt::Destruct(name) = statement {
                    let record = record_edit::OpenRecord::begin(
                        self,
                        locals,
                        name,
                        matches!(statement, Stmt::Destruct(_)),
                    )?;
                    edit = Some(record);
                    continue;
                }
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
                    pending = std::borrow::Cow::Owned(code);
                    position = 0;
                    continue;
                }
                Stmt::Var(name, ty) => {
                    self.declarations.model(&self.models, ty)?;
                    if locals.contains_key(name) {
                        return Err(format!("typed postcondition: duplicate local {name}"));
                    }
                    locals.insert(
                        name.clone(),
                        Local {
                            origin: LocalOrigin::Binding,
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
                        return Err(
                            "typed postcondition: undeclared constructor destination".into()
                        );
                    }
                    let value = self.construct(locals, ty, fields)?;
                    locals.get_mut(name).unwrap().value = Some(value);
                }
                Stmt::Assign(Place::Loc(name), crate::RVal::Struct(ty, fields)) => {
                    if !locals.contains_key(name) {
                        return Err(
                            "typed postcondition: undeclared constructor destination".into()
                        );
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
                        return Err(
                            "typed postcondition: comparison destination must be bool".into()
                        );
                    }
                    if edit.as_ref().is_some_and(|r| !r.writable_local(name)) {
                        return Err("comparison destination is unavailable in an open edit".into());
                    }
                    let ty = self.operand_type(locals, left)?;
                    if ty != self.operand_type(locals, right)? {
                        return Err("typed postcondition: comparison operand types differ".into());
                    }
                    let facts = comparison_facts(
                        op,
                        &ty,
                        shift(&self.observed_value(locals, left, edit.as_deref_mut())?, 0)?,
                        shift(&self.observed_value(locals, right, edit.as_deref_mut())?, 0)?,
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
                    let goal = self.shifted()?.shifted()?.body_with_edit::<TRACE>(
                        &mut shifted(&next)?,
                        &inputs,
                        rest,
                        trace,
                        edit.as_ref().map(|r| r.under_binders(2)).transpose()?,
                    )?;
                    return Ok(pi(c("Bool"), pi(facts, goal)));
                }
                Stmt::Assign(Place::Loc(name), call) => {
                    return self.check_call::<TRACE>(locals, inputs, name, call, rest, trace);
                }
                Stmt::HoldCall(..) | Stmt::HoldCallInstance(..) => {
                    let (name, call) = statement.held_call().expect("hold call");
                    let (callee, args) = self.callee(locals, &call)?;
                    if callee.ret_mode == Mode::Mut {
                        let transition =
                            self.begin_accessor(locals, name, &callee, args, trace.as_deref_mut())?;
                        return self
                            .continue_call::<TRACE>(locals, inputs, transition, rest, trace);
                    }
                    if callee.ret_mode != Mode::Shr
                        || callee
                            .typed_postcondition
                            .as_ref()
                            .and_then(TypedPostcondition::public_contract)
                            .is_none()
                        || callee.params.iter().any(|p| p.mode == Mode::Mut)
                    {
                        return Err("typed hold-call requires a contracted shared accessor".into());
                    }
                    if locals.contains_key(name) {
                        return Err("typed hold shadows an existing place".into());
                    }
                    locals.insert(
                        name.to_owned(),
                        Local {
                            origin: LocalOrigin::SharedHold,
                            ty: callee.ret.clone(),
                            value: None,
                        },
                    );
                    return self.check_call::<TRACE>(locals, inputs, name, &call, rest, trace);
                }
                Stmt::Drop(Place::Loc(name) | Place::Field(name, _)) => {
                    locals
                        .get_mut(name)
                        .ok_or("typed postcondition: undeclared disposed local")?
                        .value = None;
                }
                Stmt::Hold(alias, crate::Mode::Shr, field @ Place::Field(..)) => {
                    let projection = Operand::Copy(field.clone());
                    let view = Local {
                        origin: LocalOrigin::SharedHold,
                        ty: self.operand_type(locals, &projection)?,
                        value: Some(self.value(locals, &projection)?),
                    };
                    if locals.insert(alias.clone(), view).is_some() {
                        return Err("typed hold shadows an existing place".into());
                    }
                }
                Stmt::Hold(
                    alias,
                    mode @ (crate::Mode::Mut | crate::Mode::Shr),
                    Place::Loc(parent),
                ) => {
                    if locals.contains_key(alias) {
                        return Err("typed hold shadows an existing place".into());
                    }
                    let source = locals.get_mut(parent).ok_or("typed hold: unknown parent")?;
                    let (origin, value) = if *mode == crate::Mode::Mut {
                        (
                            LocalOrigin::Exclusive(parent.as_str().into()),
                            source.value.take(),
                        )
                    } else {
                        (LocalOrigin::SharedHold, source.value.clone())
                    };
                    let held = Local {
                        origin,
                        ty: source.ty.clone(),
                        value: Some(value.ok_or("typed hold: unavailable parent")?),
                    };
                    locals.insert(alias.clone(), held);
                }
                Stmt::Release(name) => {
                    if matches!(
                        locals.get(name).map(|l| &l.origin),
                        Some(LocalOrigin::Accessor(_))
                    ) {
                        let transition = self.end_accessor(locals, name, trace.as_deref_mut())?;
                        return self
                            .continue_call::<TRACE>(locals, inputs, transition, rest, trace);
                    }
                    self.release(locals, name)?;
                }
                Stmt::End(name) => {
                    locals.remove(name);
                }
                Stmt::EliminateFalse => {
                    let goal = c("False");
                    if TRACE {
                        trace.as_mut().expect("trace enabled").goal(goal.clone());
                    }
                    return Ok(goal);
                }
                Stmt::ReturnPlace(place, permissions) if permissions.is_empty() => {
                    let goal = self.place_goal(locals, inputs, place)?;
                    if TRACE {
                        trace.as_mut().expect("trace enabled").goal(goal.clone());
                    }
                    return Ok(goal);
                }
                Stmt::Ret(operand, permissions) if permissions.is_empty() => {
                    let goal = self.return_goal(locals, inputs, operand)?;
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
                        (rest, edit),
                        trace,
                    );
                }
                Stmt::CasePlace(access, place, arms) => {
                    return self.enum_branches::<TRACE>(
                        locals,
                        inputs,
                        enum_branches::Subject::Place(*access, place),
                        arms,
                        rest,
                        trace,
                    );
                }
                Stmt::CaseE(test, arms) => {
                    if self.operand_type(locals, test)? != Ty::Bool {
                        return self.enum_branches::<TRACE>(
                            locals,
                            inputs,
                            enum_branches::Subject::Value(test),
                            arms,
                            rest,
                            trace,
                        );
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
                        (rest, edit),
                        trace,
                    );
                }
                _ => {
                    return Err(
                        "typed postcondition: this runtime statement is not represented".into(),
                    );
                }
            }
            edit = None;
        }
    }
    fn enum_branches<const TRACE: bool>(
        &self,
        locals: &Locals,
        inputs: &[Term],
        subject: enum_branches::Subject<'_>,
        arms: &[crate::Arm],
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let program = self
            .declarations
            .program
            .ok_or("typed enum match: missing declarations")?;
        let test = subject.observation();
        let ty = self.operand_type(locals, &test)?;
        let branches = enum_branches::derive(
            program,
            &self.models,
            &ty,
            &self.value(locals, &test)?,
            arms,
            &subject,
            true,
        )?;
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
            if let Some(child) = &mut child
                && let Some(moved) = subject.arm_move(branch.arm)
            {
                child.operand(&moved)?;
            }
            let payload_parent = match subject {
                enum_branches::Subject::Place(
                    crate::CaseAccess::Borrow(crate::Mode::Mut),
                    Place::Loc(parent),
                ) if !branch.arm.binds.is_empty() => {
                    let local = locals
                        .get_mut(parent)
                        .ok_or("typed enum match: missing parent")?;
                    let original = std::mem::replace(&mut local.origin, LocalOrigin::Binding);
                    let fields = branch.arm.binds.len();
                    local.value = None;
                    local.origin = LocalOrigin::OpenEnum(Box::new(OpenEnum {
                        original,
                        variant: branch.arm.variant.as_str().into(),
                        fields: vec![None; fields],
                        remaining: fields,
                    }));
                    if let Some(trace) = &mut child {
                        trace.remove(parent);
                    }
                    Some(parent.as_str())
                }
                _ => None,
            };
            for (index, (ty, domain)) in branch.types.iter().zip(&branch.domains).enumerate() {
                let name = branch.arm.binds.get(index);
                next = next.shifted()?;
                locals = shifted(&locals)?;
                inputs = inputs
                    .iter()
                    .map(|term| shift(term, 0))
                    .collect::<Result<_>>()?;
                if let Some(name) = name {
                    locals.insert(
                        name.clone(),
                        Local {
                            origin: if let Some(parent) = payload_parent {
                                LocalOrigin::EnumPayload {
                                    parent: parent.into(),
                                    field: index,
                                }
                            } else if matches!(
                                subject,
                                enum_branches::Subject::Place(crate::CaseAccess::ShareBound, _)
                            ) {
                                LocalOrigin::SharedHold
                            } else {
                                LocalOrigin::Binding
                            },
                            ty: ty.clone(),
                            value: Some(Term::Bound { index: 0 }),
                        },
                    );
                }
                if let Some(child) = &mut child {
                    child.intro(
                        domain.clone(),
                        control::Origin::EnumPayload {
                            variant: branch.arm.variant.clone(),
                            name: name.cloned(),
                            ty: ty.clone(),
                        },
                    );
                    if let Some(name) = name {
                        child.bind(name);
                    }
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
    fn observed_value(
        &self,
        locals: &Locals,
        operand: &Operand,
        edit: Option<&mut record_edit::OpenRecord>,
    ) -> Result<Term> {
        if let Some(record) = edit
            && let Some(current) = record.field_operand(operand)?
        {
            return Ok(current);
        }
        self.value(locals, operand)
    }
    fn branches<const TRACE: bool>(
        &self,
        locals: &Locals,
        inputs: &[Term],
        test: &Operand,
        branches: [(usize, &Stmt); 2],
        (rest, mut edit): (&[&Stmt], Option<Box<record_edit::OpenRecord>>),
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let [yes, no] = branches;
        let test = self.observed_value(locals, test, edit.as_deref_mut())?;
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
            let goal = self.shifted()?.body_with_edit::<TRACE>(
                &mut shifted(locals)?,
                &inputs,
                &code,
                child.as_mut(),
                edit.as_deref().map(|r| r.under_binders(1)).transpose()?,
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
pub fn instantiated_predicate_in(
    program: &crate::Program,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    post: &TypedPostcondition,
    predicate: &Term,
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
        declarations.apply(&scope.models, &Evidence::from(&scope), post, predicate)?,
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
    let evidence = Evidence::from(&scope);
    Ok((
        scope.close(
            declarations.apply(&scope.models, &evidence, post, &post.condition)?,
            true,
        ),
        scope.close(
            declarations.apply_arguments(
                &scope.models,
                &evidence,
                post.proof_arguments
                    .as_ref()
                    .map_or(&post.models, |a| &a.models),
                post.proof_arguments
                    .as_ref()
                    .map_or(&post.snapshots, |a| &a.snapshots),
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
    let mut final_models = vec![];
    let mut result_models = std::borrow::Cow::Borrowed(&models);
    for parameter in function.params.iter().filter(|p| p.mode == Mode::Mut) {
        final_models.push(declarations.model(&result_models, &parameter.ty)?);
        result_models = std::borrow::Cow::Owned(shift_models(&result_models)?);
    }
    let result_type = declarations.model(&result_models, &function.ret)?;
    let proposition = if function.ret_mode == Mode::Mut {
        pi(shift(&result_type, 0)?, Term::Sort { level: 0 })
    } else {
        Term::Sort { level: 0 }
    };
    let result_predicate = final_models
        .into_iter()
        .rev()
        .fold(pi(result_type, proposition), |body, domain| {
            pi(domain, body)
        });
    let mut names = std::collections::HashSet::new();
    if function.params.iter().any(|p| !names.insert(&p.name)) {
        return Err("typed postcondition: duplicate parameter".into());
    }
    Ok((scope, domains, result_predicate, models))
}

fn contract_shape(function: &FnDecl) -> Result<()> {
    if !function.lresults.is_empty()
        || function.needs.iter().any(|p| p.mode != Mode::Shr)
        || !function.needs_p.is_empty()
        || !function.gives.is_empty()
        || !function.gives_p.is_empty()
        || !(function.ret_mode == Mode::Val || function.typed_postcondition.is_some())
    {
        return Err("typed postcondition: resources or mixed contracts are not represented".into());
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
    if let Some((term, ty)) = requirement_terms_in(program, function, parameters, bounds)? {
        environment.check(term, ty)?;
    }
    let (condition, type_) = declaration_terms_in(program, function, parameters, bounds)?;
    environment.check(condition, type_).map(|_| ())
}

/// The entry requirement must be a proposition for every argument, even on a
/// required trait member with no implementations or callers.
pub fn requirement_terms_in(
    program: &crate::Program,
    function: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
) -> Result<Option<(Term, Term)>> {
    let Some(post) = function.typed_postcondition.as_ref() else {
        return Ok(None);
    };
    if post.body_only {
        // Specialization applies the closed model arguments. The kernel
        // checks the full type, while this test checks the predicate head.
        let mut conclusion = &post.condition;
        loop {
            conclusion = match conclusion {
                Term::Lam { body, .. } => body,
                Term::App { r#fn, .. } => r#fn,
                _ => break,
            };
        }
        if function.body.is_none() || post.requirement.is_some() || *conclusion != c("True") {
            return Err("a private body certificate cannot supply a public contract".into());
        }
    }
    let Some(predicate) = post.requirement.as_ref() else {
        return Ok(None);
    };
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
    let predicate = declarations.apply(&scope.models, &Evidence::from(&scope), post, predicate)?;
    Ok(Some((
        scope.close(predicate, true),
        scope.close(signature, false),
    )))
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
    let (scope, domains, result_predicate, models) =
        contract_scope(declarations, function, parameters, bounds)?;
    let range = entry_range_premise(Some(program), &models, &function.params, post)?;
    let snapshot_types = if post.known_snapshot_groups.is_empty() {
        Models::new()
    } else {
        scope
            .snapshots
            .iter()
            .map(|(name, term)| {
                Ok((
                    name.clone(),
                    runtime_model::shift(term, function.params.len() as u32, 0)?,
                ))
            })
            .collect::<Result<_>>()?
    };
    entry_snapshot_domains(
        Some(program),
        &models,
        &snapshot_types,
        &function.params,
        post,
        range.is_some(),
    )?;
    let type_ = scope.close(
        domains
            .iter()
            .rev()
            .fold(result_predicate, |body, domain| pi(domain.clone(), body)),
        false,
    );
    let condition = declarations.apply(
        &scope.models,
        &Evidence::from(&scope),
        post,
        &post.condition,
    )?;
    Ok((scope.close(condition, true), type_))
}

/// Derive entry facts from actual runtime parameter types. A certificate
/// can select integer positions but cannot specify their ranges.
pub fn entry_range_premise(
    program: Option<&crate::Program>,
    models: &Models,
    params: &[crate::Param],
    post: &TypedPostcondition,
) -> Result<Option<Term>> {
    let positions = &post.entry_range_parameters;
    let fields = &post.entry_range_fields;
    let variants = &post.entry_range_variants;
    if positions.windows(2).any(|pair| pair[0] >= pair[1])
        || fields.windows(2).any(|pair| pair[0] >= pair[1])
        || variants.windows(2).any(|pair| pair[0].0 >= pair[1].0)
    {
        return Err(
            "typed postcondition: entry range positions must be strictly increasing".into(),
        );
    }
    if fields.iter().any(|(_, path)| path.is_empty()) {
        return Err("typed postcondition: empty entry range field path".into());
    }
    let subjects = positions
        .iter()
        .map(|i| (*i, [].as_slice()))
        .chain(fields.iter().map(|(i, path)| (*i, path.as_slice())));
    let parameter_model = |position: u32| -> Result<(&Ty, Term)> {
        let i = position as usize;
        let parameter = params
            .get(i)
            .ok_or("typed postcondition: unknown entry range parameter")?;
        let index =
            u32::try_from(params.len() - 1 - i).map_err(|_| "too many runtime parameters")?;
        Ok((&parameter.ty, Term::Bound { index }))
    };
    let facts = subjects.map(|(position, path)| {
        let (ty, value) = parameter_model(position)?;
        integer_range_at_path(program, models, ty, value, path)
    });
    conjoin_ranges(facts.chain(variants.iter().map(|(position, fields)| {
        let p = program.ok_or("typed postcondition: an entry range variant needs a declaration")?;
        let (ty, root) = parameter_model(*position)?;
        enum_range(p, models, ty, root, fields)
    })))
}

/// A private certificate must hold for arbitrary entry snapshots. Only
/// selected places and their shared types determine the telescope. A variant
/// field can be observed only under its actual entry constructor equation.
pub fn entry_snapshot_domains(
    program: Option<&crate::Program>,
    models: &Models,
    snapshot_types: &Models,
    params: &[crate::Param],
    post: &TypedPostcondition,
    after_range: bool,
) -> Result<Vec<Term>> {
    Ok(entry_snapshots(program, models, snapshot_types, params, post, after_range)?.0)
}

type SnapshotCarrier = (Ty, Term);

fn snapshot_group_carrier(
    program: Option<&crate::Program>,
    snapshot_types: &Models,
    ty: &Ty,
    known: bool,
    after_range: bool,
    domains: &mut Vec<Term>,
) -> Result<(usize, Term)> {
    if known {
        let ty = runtime_model::snapshot_type_in(program, snapshot_types, ty)?;
        return Ok((0, runtime_model::shift(&ty, u32::from(after_range), 0)?));
    }
    domains.push(Term::Sort { level: 1 });
    Ok((domains.len(), Term::Bound { index: 0 }))
}

fn enum_snapshot_domain(
    program: &crate::Program,
    models: &Models,
    ty: &Ty,
    variant: u32,
    root: Term,
    carrier: Term,
) -> Result<Term> {
    let (shape, variants) = runtime_model::enum_model(program, models, ty)?;
    let field_types = variants
        .get(variant as usize)
        .ok_or("typed postcondition: unknown snapshot variant")?;
    let count = field_types.len() as u32;
    let observed = runtime_model::enum_elimination::Observed::new(&variants, &shape.origin, root)?;
    let fields = (0..count)
        .rev()
        .map(|index| Term::Bound { index })
        .collect::<Vec<_>>();
    let (guard, _) = observed.branch(variant as usize, &fields)?;
    field_types.iter().enumerate().rev().try_fold(
        pi(guard, runtime_model::shift(&carrier, count + 1, 0)?),
        |body, (index, field)| {
            Ok::<_, String>(pi(runtime_model::shift(field, index as u32, 0)?, body))
        },
    )
}

fn valid_snapshot_paths(paths: &crate::CallSnapshotPaths) -> bool {
    !paths.is_empty()
        && paths.iter().all(|(path, _)| !path.is_empty())
        && paths.windows(2).all(|pair| pair[0].0 < pair[1].0)
}

fn entry_snapshots(
    program: Option<&crate::Program>,
    models: &Models,
    snapshot_types: &Models,
    params: &[crate::Param],
    post: &TypedPostcondition,
    after_range: bool,
) -> Result<(Vec<Term>, Vec<SnapshotCarrier>)> {
    let selections = &post.call_result_snapshots;
    let fields = &post.call_result_snapshot_fields;
    let variants = &post.call_result_snapshot_variants;
    let finals = &post.call_final_snapshots;
    if finals.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        return Err(
            "typed postcondition: mutable call snapshot places must be strictly increasing".into(),
        );
    }
    if selections.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        return Err(
            "typed postcondition: call snapshot destinations must be strictly increasing".into(),
        );
    }
    if fields.windows(2).any(|pair| pair[0].0 >= pair[1].0)
        || fields.iter().any(|(_, paths)| !valid_snapshot_paths(paths))
    {
        return Err("typed postcondition: call field snapshots require increasing destinations and nonempty paths".into());
    }
    if variants.windows(2).any(|pair| pair[0].0 >= pair[1].0)
        || variants.iter().any(|(_, tags)| {
            tags.is_empty()
                || tags.windows(2).any(|pair| pair[0].0 >= pair[1].0)
                || tags.iter().any(|(_, paths)| !valid_snapshot_paths(paths))
        })
    {
        return Err("typed postcondition: call payload snapshots require increasing variants and nonempty paths".into());
    }
    let groups = selections
        .iter()
        .chain(finals)
        .map(|(_, group)| group)
        .chain(
            fields
                .iter()
                .flat_map(|(_, paths)| paths.iter().map(|(_, group)| group)),
        )
        .chain(variants.iter().flat_map(|(_, cases)| {
            cases
                .iter()
                .flat_map(|(_, paths)| paths.iter().map(|(_, group)| group))
        }));
    let group_count = post.entry_snapshot_groups.len() + post.call_result_snapshot_types.len();
    if groups
        .into_iter()
        .any(|group| *group as usize >= group_count)
    {
        return Err("typed postcondition: unknown call snapshot group".into());
    }
    let known = &post.known_snapshot_groups;
    if known.windows(2).any(|pair| pair[0] >= pair[1])
        || known.iter().any(|group| *group as usize >= group_count)
    {
        return Err("typed postcondition: invalid known snapshot group positions".into());
    }
    let uses_known = |group| known.binary_search(&(group as u32)).is_ok();
    let mut domains = Vec::new();
    let mut carriers = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut previous = None;
    for (group_index, group) in post.entry_snapshot_groups.iter().enumerate() {
        let first = group
            .first()
            .ok_or("typed postcondition: empty entry snapshot group")?;
        if previous.is_some_and(|position| position >= first.position())
            || group
                .windows(2)
                .any(|pair| pair[0].position() >= pair[1].position())
        {
            return Err("typed postcondition: unordered entry snapshots".into());
        }
        previous = Some(first.position());
        let mut group_carrier: Option<(Ty, usize, Term)> = None;
        for place in group {
            let (position, variant, path) = place.position();
            if !seen.insert(place.position()) {
                return Err("typed postcondition: duplicate entry snapshot".into());
            }
            let parameter = params
                .get(position as usize)
                .ok_or("typed postcondition: unknown entry snapshot parameter")?;
            let field_type;
            let ty = match place {
                crate::EntrySnapshotPlace::Parameter(_) => &parameter.ty,
                crate::EntrySnapshotPlace::Field(..)
                | crate::EntrySnapshotPlace::VariantField(..) => {
                    let (field, rest) = path
                        .split_first()
                        .ok_or("typed postcondition: empty entry snapshot field path")?;
                    let program = program
                        .ok_or("typed postcondition: entry snapshot needs a record declaration")?;
                    let first = match variant {
                        Some(variant) => runtime_model::snapshot_payload_type(
                            program,
                            &parameter.ty,
                            variant,
                            *field,
                        )?,
                        None => snapshot_field_type(program, &parameter.ty, *field)?,
                    };
                    field_type = rest
                        .iter()
                        .try_fold(first, |ty, field| snapshot_field_type(program, &ty, *field))?;
                    &field_type
                }
            };
            if group_carrier.is_none() {
                let (depth, carrier) = snapshot_group_carrier(
                    program,
                    snapshot_types,
                    ty,
                    uses_known(group_index),
                    after_range,
                    &mut domains,
                )?;
                group_carrier = Some((ty.clone(), depth, carrier));
            }
            let (group_type, depth, carrier) = group_carrier.as_ref().expect("group has a carrier");
            if group_type != ty {
                return Err("typed postcondition: entry snapshots have different types".into());
            }
            let carrier = runtime_model::shift(carrier, (domains.len() - depth) as u32, 0)?;
            let domain = if let Some(variant) = variant {
                let program = program
                    .ok_or("typed postcondition: entry snapshot needs an enum declaration")?;
                let depth = (domains.len() + usize::from(after_range)) as u32;
                let models = models
                    .iter()
                    .map(|(name, term)| Ok((name.clone(), runtime_model::shift(term, depth, 0)?)))
                    .collect::<Result<Models>>()?;
                let root = Term::Bound {
                    index: params.len() as u32 - 1 - position + depth,
                };
                enum_snapshot_domain(program, &models, &parameter.ty, variant, root, carrier)?
            } else {
                carrier
            };
            domains.push(domain);
        }
        if !selections.is_empty()
            || !fields.is_empty()
            || !variants.is_empty()
            || !finals.is_empty()
        {
            carriers.push(group_carrier.expect("nonempty group"));
        }
    }
    for (index, ty) in post.call_result_snapshot_types.iter().enumerate() {
        runtime_model::model_type(program, models, ty)?;
        let (depth, carrier) = snapshot_group_carrier(
            program,
            snapshot_types,
            ty,
            uses_known(post.entry_snapshot_groups.len() + index),
            after_range,
            &mut domains,
        )?;
        carriers.push((ty.clone(), depth, carrier));
    }
    let carriers = carriers
        .into_iter()
        .map(|(ty, depth, carrier)| {
            Ok((
                ty,
                runtime_model::shift(&carrier, (domains.len() - depth) as u32, 0)?,
            ))
        })
        .collect::<Result<_>>()?;
    Ok((domains, carriers))
}

#[derive(Clone, Copy, Default)]
struct CallSnapshots<'a> {
    selections: &'a [(String, u32)],
    fields: &'a [(String, crate::CallSnapshotPaths)],
    variants: &'a [(String, crate::CallVariantSnapshotPaths)],
    finals: &'a [(String, u32)],
    carriers: &'a [SnapshotCarrier],
    depth: usize,
}

impl CallSnapshots<'_> {
    fn shifted(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }

    fn domain(self, group: u32, output: &Ty, mode: Mode, bound: usize) -> Result<Term> {
        let (ty, carrier) = &self.carriers[group as usize];
        if output != ty || mode == Mode::Shr {
            return Err(match mode {
                Mode::Mut => "typed postcondition: a mutable call snapshot has the wrong type",
                _ => "typed postcondition: call snapshot has the wrong result type or mode",
            }
            .into());
        }
        let depth = u32::try_from(self.depth + bound)
            .map_err(|_| "typed postcondition: call snapshot binder overflow")?;
        runtime_model::shift(carrier, depth, 0)
    }
}

#[derive(Clone, Copy)]
struct CallOutputRanges<'a> {
    fields: &'a [(String, Vec<Vec<u32>>)],
    variants: &'a [(String, crate::EnumRangePaths)],
}

impl<'a> CallOutputRanges<'a> {
    fn new(
        fields: &'a [(String, Vec<Vec<u32>>)],
        variants: &'a [(String, crate::EnumRangePaths)],
    ) -> Result<Self> {
        if fields.windows(2).any(|pair| pair[0].0 >= pair[1].0)
            || variants.windows(2).any(|pair| pair[0].0 >= pair[1].0)
        {
            return Err(
                "typed postcondition: call range destinations must be strictly increasing".into(),
            );
        }
        if fields
            .iter()
            .any(|(_, paths)| paths.is_empty() || paths.windows(2).any(|pair| pair[0] >= pair[1]))
        {
            return Err(
                "typed postcondition: call range selection must be nonempty with strictly increasing paths"
                    .into(),
            );
        }
        Ok(Self { fields, variants })
    }

    fn is_empty(&self) -> bool {
        self.fields.is_empty() && self.variants.is_empty()
    }

    fn select<T>(entries: &'a [(String, T)], destination: &str) -> Option<&'a T> {
        let position = entries
            .binary_search_by(|(name, _)| name.as_str().cmp(destination))
            .ok()?;
        Some(&entries[position].1)
    }
}

#[derive(Clone, Copy)]
struct CallRanges<'a> {
    result: CallOutputRanges<'a>,
    finals: CallOutputRanges<'a>,
}

impl<'a> CallRanges<'a> {
    fn new(post: &'a TypedPostcondition) -> Result<Self> {
        Ok(Self {
            result: CallOutputRanges::new(
                &post.call_result_range_fields,
                &post.call_result_range_variants,
            )?,
            finals: CallOutputRanges::new(
                &post.call_final_range_fields,
                &post.call_final_range_variants,
            )?,
        })
    }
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
    let (scope, domains, result_predicate, models) =
        contract_scope(declarations, function, parameters, bounds)?;
    let mut evidence = Evidence::from(&scope);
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
                    origin: LocalOrigin::Binding,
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
    let mut derivation = Derivation {
        function_params: &function.params,
        call_ranges: CallRanges::new(post)?,
        call_snapshots: CallSnapshots::default(),
        functions,
        generic_functions,
        post: declarations.apply(&models, &evidence, post, &post.condition)?,
        models,
        evidence,
        declarations,
    };
    let entry_range = entry_range_premise(
        declarations.program,
        &derivation.models,
        &function.params,
        post,
    )?;
    let (snapshots, carriers) = entry_snapshots(
        declarations.program,
        &derivation.models,
        &derivation.evidence.snapshots,
        &function.params,
        post,
        entry_range.is_some(),
    )?;
    for _ in 0..(usize::from(entry_range.is_some()) + snapshots.len()) {
        derivation = derivation.shifted()?;
        locals = shifted(&locals)?;
        inputs = inputs
            .iter()
            .map(|term| shift(term, 0))
            .collect::<Result<_>>()?;
    }
    derivation.call_snapshots = CallSnapshots {
        selections: &post.call_result_snapshots,
        fields: &post.call_result_snapshot_fields,
        variants: &post.call_result_snapshot_variants,
        finals: &post.call_final_snapshots,
        carriers: &carriers,
        depth: 0,
    };
    let entry_premise =
        declarations.requirement(&derivation.models, &derivation.evidence, post, &inputs)?;
    let goal = if let Some(trace) = trace.as_mut() {
        trace.start(
            scope
                .domains
                .iter()
                .chain(&domains)
                .chain(&entry_range)
                .chain(&snapshots)
                .cloned()
                .collect(),
        );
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
    let goal = snapshots
        .into_iter()
        .rev()
        .fold(goal, |body, domain| pi(domain, body));
    let goal = match entry_range {
        Some(premise) => pi(premise, goal),
        None => goal,
    };
    Ok((close(result_predicate), close(goal)))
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
    if let Some((term, ty)) = requirement_terms_in(program, function, parameters, bounds)? {
        environment.check(term, ty)?;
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
    if program.fns.iter().any(has_requirement) {
        let mut names = std::collections::HashSet::new();
        if program.fns.iter().any(|f| !names.insert(&f.name)) {
            return Err("typed requirements: duplicate function name".into());
        }
    }
    let free = program
        .fns
        .iter()
        .chain(generic.functions.iter().map(|g| &g.definition));
    if free
        .clone()
        .filter(|f| has_requirement(f))
        .any(|f| program.is_enter(&f.name) || program.is_exit(&f.name))
    {
        return Err("typed requirements on scope entry or exit require a scope certificate".into());
    }
    let required_members = generic
        .traits
        .iter()
        .flat_map(|t| &t.members)
        .map(|g| (&g.definition, true));
    let supplied_members = generic
        .impls
        .iter()
        .flat_map(|i| &i.members)
        .map(|g| (&g.definition, false));
    for (f, may_omit_body) in free
        .map(|f| (f, false))
        .chain(required_members)
        .chain(supplied_members)
        .filter(|(f, _)| has_requirement(f))
    {
        if !f.linkage.is_internal()
            || (f.body.is_none() && !may_omit_body)
            || f.trusted.is_some()
            || f.intrinsic.is_some()
            || f.resource_step
        {
            return Err(format!(
                "{}: typed requirements need checked internal callers",
                f.name
            ));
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
    if post.models.is_empty()
        && post.snapshots.is_empty()
        && post.evidence.is_empty()
        && post.proof_arguments.is_none()
    {
        return Ok(post.clone());
    }
    let (condition, proof) = instantiated_terms_in(program, &[], &[], post)?;
    Ok(TypedPostcondition {
        body_only: post.body_only,
        entry_range_parameters: post.entry_range_parameters.clone(),
        entry_range_fields: post.entry_range_fields.clone(),
        entry_range_variants: post.entry_range_variants.clone(),
        entry_snapshot_groups: post.entry_snapshot_groups.clone(),
        call_result_snapshot_types: post.call_result_snapshot_types.clone(),
        known_snapshot_groups: post.known_snapshot_groups.clone(),
        call_result_snapshots: post.call_result_snapshots.clone(),
        call_result_snapshot_fields: post.call_result_snapshot_fields.clone(),
        call_result_snapshot_variants: post.call_result_snapshot_variants.clone(),
        call_final_snapshots: post.call_final_snapshots.clone(),
        call_result_range_fields: post.call_result_range_fields.clone(),
        call_result_range_variants: post.call_result_range_variants.clone(),
        call_final_range_fields: post.call_final_range_fields.clone(),
        call_final_range_variants: post.call_final_range_variants.clone(),
        requirement: Declarations::from(program).requirement(
            &Models::new(),
            &Evidence::default(),
            post,
            &[],
        )?,
        models: vec![],
        snapshots: vec![],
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
