//! Lower the sealed standard operations to the ledger's primitive steps.
use super::*;
use proverb_core::logical_witness::{
    borrowed_validation, create_requirement, create_result_types, joined_stake, update_requirement,
};
use proverb_types::{Body, BodyCall};

fn proof_operand(
    cx: &mut Context<'_>,
    source: Node<'_>,
    required: &Term,
    calls: &Calls<'_>,
    inputs: Option<&ProofInputs<'_>>,
) -> Result<DeedInput> {
    if let Some(inputs) = inputs
        && inputs.requested.contains(&source.index())
    {
        return Ok(DeedInput::Required {
            required: source.index().to_string(),
            proof: runtime_body::proof_predicate(
                &cx.parameters,
                calls.witness_depth,
                inputs.captures,
                required,
                source,
            )?,
        });
    }
    // A primitive's witness already determines the required proposition.
    // Reuse the preceding proof when its type matches without reduction.
    let latest = Term::Bound { index: 0 };
    if source.kind() == K::Hole
        && let Some((_, domain)) = cx.parameters.last()
        && cx.visible_proof_parameters().contains(&latest)
        && traits::shifted(domain, 1, 0) == *required
    {
        return Ok(DeedInput::Term(latest));
    }
    cx.logical_value(source, required, source)
        .map(DeedInput::Term)
}

#[derive(Clone, Copy)]
pub(super) enum Primitive {
    Create,
    Split,
    Join,
    Validate,
    Update,
    ValidateTwo,
}

impl Primitive {
    pub(super) fn named(name: &str) -> Option<Self> {
        Some(match name {
            "create" => Self::Create,
            "split" => Self::Split,
            "join" => Self::Join,
            "validate" => Self::Validate,
            "update" => Self::Update,
            "validate_two" => Self::ValidateTwo,
            _ => return None,
        })
    }

    pub(super) fn reads_deed(self) -> bool {
        !matches!(self, Self::Create)
    }

    pub(super) fn of(resolved: &Resolved, checked: &Checked, f: &FnSig) -> Option<Self> {
        let primitive = Self::named(&f.name)?;
        if !f.permission_step
            || f.receiver.is_some()
            || resolved.world.std_module("perm") != Some(resolved.world.file(f.file).module)
        {
            return None;
        }
        let owner = &checked.sigs.impls[f.owner?.0 as usize];
        if owner.interface.is_some() || !deed(checked, owner.self_ty) {
            return None;
        }
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        if decl.child(K::TrustedNote).is_none()
            || [K::Block, K::Extern, K::Needs, K::Gives, K::WhereClause]
                .into_iter()
                .any(|kind| decl.child(kind).is_some())
        {
            return None;
        }
        let (arity, owns, borrows, proofs): (_, &[_], &[_], &[_]) = match primitive {
            Self::Create => (2, &[], &[], &[1]),
            Self::Split => (3, &[2], &[], &[]),
            Self::Join => (2, &[0, 1], &[], &[]),
            Self::Validate => (1, &[], &[0], &[]),
            Self::Update => (3, &[0], &[], &[2]),
            Self::ValidateTwo => (3, &[], &[0, 1], &[2]),
        };
        if f.params.len() != arity {
            return None;
        }
        for (i, param) in f.params.iter().enumerate() {
            let expected_mode = if borrows.contains(&i) {
                Mode::Shr
            } else {
                Mode::Val
            };
            if mode(param.mode) != expected_mode
                || (owns.contains(&i) || borrows.contains(&i)) != deed(checked, param.ty)
                || proofs.contains(&i) != param.proof_type.is_some()
            {
                return None;
            }
            if !owns.contains(&i)
                && !borrows.contains(&i)
                && !proofs.contains(&i)
                && checked.sigs.interner.global_kind(param.ty) != Kind::Param(0)
            {
                return None;
            }
        }
        Some(primitive)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower(
        self,
        calls: &Calls<'_>,
        cx: &mut Context<'_>,
        call: Node<'_>,
        body: &Body,
        target: &BodyCall,
        bound: &mut Bindings,
        destination: Destination<'_>,
        inputs: Option<&ProofInputs<'_>>,
    ) -> Result<PermissionStepCall> {
        let args = call.child(K::Args).map(children).unwrap_or_default();
        let depth = cx.parameters.len();
        let locals = cx.parameters[calls.witness_depth..]
            .iter()
            .map(|(_, domain)| domain.clone())
            .collect::<Vec<_>>();
        let program = calls.program;
        let scope = &calls.scope;
        let mut result_types = DeedCallResults {
            logical: vec![],
            deeds: vec![],
        };
        let (shapes, operands): (&[Output], _) = match (self, args.as_slice()) {
            (Self::Create, [value, proof]) => {
                let [charter, ..] = target.arguments.as_slice() else {
                    return Err(unsupported(
                        call,
                        "a deed creation without a selected charter type",
                    ));
                };
                let types = crate::lower::Types {
                    sigs: &cx.checked.sigs,
                    names: cx.names,
                    local: Some(&body.local),
                    parameters: &cx.scope().expect("the caller's signature").generics,
                    never_type_used: &cx.names.never_type_used,
                };
                let carrier = types
                    .core_ty(*charter)
                    .ok_or_else(|| unsupported(*value, "this deed carrier"))?;
                let value = cx.expr(*value)?;
                let (_, required, domain) =
                    create_result_types(program, scope, &locals, &carrier, &value)
                        .map_err(|_| cx.mismatch(call))?;
                let validity = proof_operand(cx, *proof, &required, calls, inputs)?;
                result_types.logical.push(domain);
                result_types.deeds.push(DeedType {
                    carrier: carrier.clone(),
                    asset: Term::Bound { index: 0 },
                    stake: traits::shifted(&value, 1, 0),
                });
                (
                    &[Output::Logical, Output::Deed],
                    Operands::Create(carrier, value, validity),
                )
            }
            (Self::Split, [left, right, deed]) => {
                let input = argument(cx, *deed, Mode::Val, bound)?;
                let ty = input.type_at(depth);
                let left = cx.expr(*left)?;
                let right = cx.expr(*right)?;
                result_types.deeds.extend([
                    DeedType {
                        stake: left.clone(),
                        ..ty.clone()
                    },
                    DeedType {
                        stake: right.clone(),
                        ..ty
                    },
                ]);
                (
                    &[Output::Deed, Output::Deed],
                    Operands::Split(input.name.clone(), left, right),
                )
            }
            (Self::Join, [first, second]) => {
                let first = argument(cx, *first, Mode::Val, bound)?;
                let second = argument(cx, *second, Mode::Val, bound)?;
                let ty = first.type_at(depth);
                let (_, _, stake) = joined_stake(
                    program,
                    scope,
                    &locals,
                    &ty.carrier,
                    ty.stake.clone(),
                    second.type_at(depth).stake,
                )
                .map_err(|_| cx.mismatch(call))?;
                result_types.deeds.push(DeedType { stake, ..ty });
                (
                    &[Output::Deed],
                    Operands::Join(first.name.clone(), second.name.clone()),
                )
            }
            (Self::Validate, [deed]) => {
                let input = argument(cx, *deed, Mode::Shr, bound)?;
                let ty = input.type_at(depth);
                let (_, proof) =
                    create_requirement(program, scope, &locals, &ty.carrier, &ty.stake)
                        .map_err(|_| cx.mismatch(call))?;
                result_types.logical.push(proof);
                (&[Output::Logical], Operands::Validate(input.name.clone()))
            }
            (Self::Update, [deed, value, frame]) => {
                let input = argument(cx, *deed, Mode::Val, bound)?;
                let ty = input.type_at(depth);
                let value = cx.expr(*value)?;
                let (_, required) =
                    update_requirement(program, scope, &locals, &ty.carrier, &ty.stake, &value)
                        .map_err(|_| cx.mismatch(call))?;
                let frame = proof_operand(cx, *frame, &required, calls, inputs)?;
                result_types.deeds.push(DeedType {
                    stake: value.clone(),
                    ..ty
                });
                (
                    &[Output::Deed],
                    Operands::Update(input.name.clone(), value, frame),
                )
            }
            (Self::ValidateTwo, [first, second, distinct]) => {
                let first = argument(cx, *first, Mode::Shr, bound)?;
                let second = argument(cx, *second, Mode::Shr, bound)?;
                let ty = first.type_at(depth);
                let (_, required, proof) = borrowed_validation(
                    program,
                    scope,
                    &locals,
                    &ty.carrier,
                    ty.stake,
                    second.type_at(depth).stake,
                )
                .map_err(|_| cx.mismatch(call))?;
                let distinct = proof_operand(cx, *distinct, &required, calls, inputs)?;
                result_types.logical.push(proof);
                (
                    &[Output::Logical],
                    Operands::ValidateTwo(first.name.clone(), second.name.clone(), distinct),
                )
            }
            _ => return Err(cx.mismatch(call)),
        };
        let result = bind_outputs(cx, call, bound, &destination, shapes, result_types, 0)?;
        let step = operands.finish(result.names);
        Ok(PermissionStepCall {
            statement: Stmt::DeedStep(Box::new(step)),
            logical: result.logical,
            deeds: result.deeds,
        })
    }
}

enum Operands {
    Create(Ty, Term, DeedInput),
    Split(String, Term, Term),
    Join(String, String),
    Validate(String),
    Update(String, Term, DeedInput),
    ValidateTwo(String, String, DeedInput),
}

impl Operands {
    fn finish(self, names: Vec<String>) -> DeedStep {
        let mut names = names.into_iter();
        let mut next = || {
            names
                .next()
                .expect("a result name for each primitive output")
        };
        match self {
            Self::Create(ty, value, valid) => DeedStep::Create(ty, value, valid, next(), next()),
            Self::Split(deed, left, right) => DeedStep::Split(deed, left, right, next(), next()),
            Self::Join(first, second) => DeedStep::Join(first, second, next()),
            Self::Validate(deed) => DeedStep::Validate(deed, next()),
            Self::Update(deed, value, frame) => DeedStep::Update(deed, value, frame, next()),
            Self::ValidateTwo(first, second, distinct) => {
                DeedStep::ValidateTwo(first, second, distinct, next())
            }
        }
    }
}
