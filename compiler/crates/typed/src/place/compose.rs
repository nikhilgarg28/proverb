//! Compose the result of an expression-only macro into one fixed template.
//! The caller supplies the checked signature, each checked quote and the
//! references returned by evaluation. Follow a reference only when a splice
//! reads it. Duplicated results bind fresh locals, and a discarded result
//! costs no placement. Ordinary macro calls inside a quote remain calls.

use super::*;

/// The integer representation matches the evaluator: signed values
/// are sign extended. A parameter's type belongs to its entry.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Scalar {
    Bool(bool),
    Int(u128),
    Char(char),
}

impl Scalar {
    pub fn from_literal(value: &Lit) -> Option<Self> {
        match value {
            Lit::Bool(v) => Some(Self::Bool(*v)),
            Lit::Char(v) => Some(Self::Char(char::from_u32(*v)?)),
            Lit::Int(v) => Some(Self::Int(
                v.parse::<u128>()
                    .or_else(|_| v.parse::<i128>().map(|n| n as u128))
                    .ok()?,
            )),
            _ => None,
        }
    }

    fn literal(self, ty: &Ty) -> Option<Lit> {
        match (self, ty) {
            (Self::Bool(b), Ty::Bool) => Some(Lit::Bool(b)),
            (Self::Char(c), Ty::Char) => Some(Lit::Char(c as u32)),
            (Self::Int(v), Ty::Int(t)) => {
                use crate::IntTy::*;
                let text = match t {
                    I8 | I16 | I32 | I64 | I128 | Isize => (v as i128).to_string(),
                    U8 | U16 | U32 | U64 | U128 | Usize => v.to_string(),
                };
                Some(Lit::Int(text))
            }
            _ => None,
        }
    }
}

/// The declaration's type and dictionaries in destination tables.
/// Static methods cannot recover these from a receiver.
pub type VariantLayout = (String, Vec<TyId>);
pub struct SubjectInput {
    /// The Model trait path only when the producer requires DerivedModel.
    pub derived_model: Option<PathId>,
    pub openable: Vec<(PathId, PathId, PathId)>,
    pub projections: Vec<ProjectionInput>,
    pub variants: Option<Vec<VariantLayout>>,
    pub fields: Option<Vec<(String, TyId)>>,
    pub ty: TyId,
    pub evidence: Vec<(TraitRef, ImplRef)>,
}

/// A checked projection in the destination method's tables. Only the
/// compiler supplies these after resolving an executed field requirement.
pub struct FieldInput {
    pub payload: Option<u32>,
    pub subject: TyId,
    pub name: String,
    pub ty: TyId,
    pub discard: bool,
    pub copy: bool,
    pub evidence: Vec<(TraitRef, ImplRef)>,
    pub projections: Vec<ProjectionInput>,
}

/// A bound on a projection of the hidden type, in destination tables.
pub struct ProjectionInput {
    pub owner: PathId,
    pub member: String,
    pub ty: TyId,
    pub bound: TraitRef,
    pub evidence: ImplRef,
}

/// A quote's splices refer to a macro parameter or to an earlier quote,
/// numbered consecutively starting after the parameters.
pub enum Application<'a> {
    /// A declaration operation can coexist with expression construction,
    /// but its handle cannot be read as an expression.
    Declaration,
    /// The checked record in a returned item list whose nominal type
    /// is supplied by the destination. Not an expression or a type quote.
    GeneratedSubject,
    Initializer {
        field: u32,
        value: u32,
    },
    Payload {
        binding: u32,
        field: u32,
    },
    Binding {
        variant: u32,
        arity: u32,
    },
    Field(&'a FieldInput),
    /// An executed requirement on an opaque caller expression. The private
    /// parameter is in the signature's tables. Its bounds must be discharged
    /// at every call, even when the witness isn't spliced into a quote.
    Witness {
        argument: u32,
        parameter: &'a TyParam,
    },
    Quote {
        template: &'a TypedDecl,
        splices: &'a [u32],
    },
    /// The declaration supplies locals and types, not a fake match
    /// expression or a scrutinee. Only a match may consume these arms.
    Arms {
        template: &'a TypedDecl,
        arguments: &'a [u32],
        splices: &'a [u32],
        entries: &'a [Arm],
        holes: &'a [ArmHole],
        patterns: &'a [(NodeId, LocalId)],
    },
    WithArmHoles {
        template: &'a TypedDecl,
        arguments: &'a [u32],
        splices: &'a [u32],
        holes: &'a [ArmHole],
    },
    /// A Stmts quotation contributes statements directly to the
    /// enclosing block. Filler bodies are scoped quotes, never fragments.
    Fragment {
        template: &'a TypedDecl,
        arguments: &'a [u32],
        splices: &'a [u32],
    },
    /// A helper constructed code under these type arguments. They
    /// cannot be inspected or substituted into value holes.
    Instantiated {
        template: &'a TypedDecl,
        arguments: &'a [u32],
        splices: &'a [u32],
    },
    /// A fill branch can refer to a local bound outside the branch.
    /// Each pair links a branch local to its direct enclosing local.
    /// The evaluator cannot supply the links or read the bound values.
    Branch {
        template: &'a TypedDecl,
        arguments: &'a [u32],
        splices: &'a [u32],
        outer: NodeId,
        bindings: &'a [(LocalId, LocalId)],
    },
    /// Start an empty sequence or append a checked block or another
    /// sequence. The guest never supplies syntax or a list of locals.
    Statements(&'a [u32]),
    /// The index of this constructor result is its identity. Reusing
    /// the handle preserves that identity, regardless of display text.
    Variable(&'a str),
    /// A receiver operation authorized by the checked method header.
    /// Carries the private type input for the subject, never a value.
    Receiver(u32),
    /// A type written at a helper call. The bodyless declaration holds
    /// that type in its result, in the caller's type parameter scope.
    Index {
        shape: &'a TypedDecl,
        /// Checked in the shape's tables, ordered by this parameter's bounds.
        evidence: &'a [ImplRef],
        arguments: &'a [u32],
    },
    Literal(Scalar),
    /// Computed name in expression position. A name never supplies
    /// syntax or a binding. The checked hole determines its role.
    Text(&'a str),
    /// Resolve the tag against the declaration of the checked hole.
    /// A guest cannot provide a constructor name or a field name.
    Aggregate {
        tag: Option<u32>,
        fields: &'a [u32],
        declarations: &'a HashMap<String, TypedDecl>,
    },
}

#[derive(Clone, Copy)]
pub(super) enum ElementTarget {
    Array(TyId),
    Tuple,
    Snapshot,
}

pub(super) enum FrameResult {
    Proof,
    Exact(TyId),
    SnapshotField(TyId),
    Elements(ElementTarget),
}

pub(super) struct Plan<'a> {
    derived_model: Option<PathId>,
    receiver: Option<u32>,
    inputs: &'a [Param],
    base: usize,
    pub(super) method: Option<u32>,
    subject: Option<(u32, TyId)>,
    fields: Option<&'a [(String, TyId)]>,
    pub(super) variants: Option<(TyId, &'a [VariantLayout])>,
    projections: &'a [ProjectionInput],
    evidence: &'a [(TraitRef, ImplRef)],
    type_params: &'a [TyParam],
    applications: &'a [Application<'a>],
}

pub(super) enum Argument<'a> {
    Caller(Expr),
    Computed(&'a Plan<'a>, u32, usize),
    Variable(u32, &'a str),
}

impl<'a> Plan<'a> {
    pub(super) fn get(&self, index: u32) -> Option<&Application<'a>> {
        self.applications
            .get((index as usize).checked_sub(self.base)?)
    }
}

/// An expression-only run cannot observe its caller's code. Build this once
/// for the package, independently of caller local numbers and source spans.
/// A generic entry retains its type binders until placement. Its own
/// quotes must have identical binders and require no extra evidence.
pub fn compose_expression(
    signature: TypedDecl,
    applications: &[Application<'_>],
    result: u32,
    budget: usize,
) -> R<TypedDecl> {
    compose(signature, None, None, applications, result, budget)
}

/// A declaration producer receives private inputs (subject, types and
/// fields). They have no corresponding runtime arguments. Place the
/// selected expression into the reserved method's own signature tables.
/// Each parameter splice supplies a Var identity in signature order,
/// including unused parameters. Display labels never resolve a binding.
pub fn compose_method(
    signature: TypedDecl,
    private_inputs: u32,
    parameters: &[u32],
    applications: &[Application<'_>],
    result: u32,
    budget: usize,
) -> R<TypedDecl> {
    compose_method_with_subject(
        signature,
        private_inputs,
        parameters,
        None,
        applications,
        result,
        budget,
    )
}

pub fn compose_method_with_subject(
    signature: TypedDecl,
    private_inputs: u32,
    parameters: &[u32],
    subject: Option<(u32, &SubjectInput)>,
    applications: &[Application<'_>],
    result: u32,
    budget: usize,
) -> R<TypedDecl> {
    compose(
        signature,
        Some((private_inputs as usize, parameters)),
        subject,
        applications,
        result,
        budget,
    )
}

fn compose(
    mut signature: TypedDecl,
    method: Option<(usize, &[u32])>,
    subject: Option<(u32, &SubjectInput)>,
    applications: &[Application<'_>],
    result: u32,
    budget: usize,
) -> R<TypedDecl> {
    let node = signature.node;
    let mut placer = Placer {
        record_subject: subject.is_some_and(|(_, input)| input.variants.is_none()),
        copied_givings: 0,
        has_proof_arm: false,
        has_arm_gap: false,
        openable: subject.map_or_else(Vec::new, |(_, input)| input.openable.clone()),
        opened: vec![],
        t: Tables {
            paths: std::mem::take(&mut signature.paths),
            tys: std::mem::take(&mut signature.tys),
            terms: std::mem::take(&mut signature.terms),
            locals: vec![],
        },
        find: &|_, _, _| Ok(None),
        open: vec![],
        bindings: None,
        placed: 0,
        use_limit: None,
        remaining: budget,
        target_depth: 0,
        at: node,
    };
    if method.is_none() {
        placer.plain_expression(&signature)?;
    }
    let f = match &mut signature.kind {
        DeclKind::Fn(f) => f,
        DeclKind::LogicFn(f) if method.is_some() => f,
        _ => return placer.refuse("expected an expression macro signature"),
    };
    if f.body.is_some() {
        return placer.refuse("expected a signature without a runtime body");
    }
    placer.t.locals = std::mem::take(&mut f.locals);
    let mut plan = Plan {
        derived_model: subject.and_then(|(_, input)| input.derived_model),
        receiver: None,
        subject: subject.map(|(slot, input)| (slot, input.ty)),
        fields: subject.and_then(|(_, input)| input.fields.as_deref()),
        variants: subject.and_then(|(_, input)| Some((input.ty, input.variants.as_deref()?))),
        projections: subject.map_or(&[], |(_, input)| &input.projections),
        evidence: subject.map_or(&[], |(_, input)| &input.evidence),
        inputs: if method.is_some() { &[] } else { &f.params },
        base: method.map_or(f.params.len(), |(base, _)| base),
        method: method.map(|_| result),
        type_params: &f.type_params,
        applications,
    };
    let valid_subject = |plan: &Plan<'_>, slot: u32| {
        (slot as usize) < plan.base
            || (slot < result && matches!(plan.get(slot), Some(Application::GeneratedSubject)))
    };
    if plan.subject.is_some_and(|(slot, ty)| {
        !valid_subject(&plan, slot) || ty.0 as usize >= placer.t.tys.len()
    }) {
        return placer.refuse("invalid method subject");
    }
    if let Some((_, parameters)) = method {
        let Some(
            Application::Quote { template, .. }
            | Application::WithArmHoles { template, .. }
            | Application::Instantiated { template, .. },
        ) = plan.get(result)
        else {
            return placer.refuse("expected a checked method quote");
        };
        if template.file != signature.file {
            return placer.refuse("a method body from a different source file");
        }
        // The reservation may belong to a different branch. Retain
        // source locations from the chosen body, never from the first.
        placer.at = template.node;
        if parameters.len() != f.params.len() {
            return placer.refuse("expected one variable per method parameter");
        }
        for (i, (&key, param)) in parameters.iter().zip(&f.params).enumerate() {
            match plan.get(key).filter(|_| key < result) {
                Some(Application::Variable(_)) => {}
                Some(Application::Receiver(slot)) if i == 0 && valid_subject(&plan, *slot) => {
                    if plan
                        .subject
                        .is_some_and(|actual| actual != (*slot, param.ty))
                    {
                        return placer.refuse("receiver and declaration have different subjects");
                    }
                    plan.subject = Some((*slot, param.ty));
                    plan.receiver = Some(key);
                }
                _ => return placer.refuse("expected an earlier variable for a method parameter"),
            }
            if placer
                .t
                .locals
                .get(param.local.0 as usize)
                .is_none_or(|d| d.ty != param.ty)
            {
                return placer.refuse("invalid method parameter local");
            }
            if !placer
                .bindings
                .get_or_insert_with(Default::default)
                .parameter(key, param.local)
            {
                return placer.refuse("the same variable binds two method parameters");
            }
        }
    }
    let mut value = placer.build(&plan, result, f.ret, 0, None)?;
    if placer.has_arm_gap
        && method.is_some()
        && placer.copied_givings == 0
        && f.gives
            .iter()
            .any(|g| matches!(placer.t.tys.get(g.ty.0 as usize), Some(Ty::Proof(_))))
    {
        return placer.refuse("a generated match must return written proof evidence");
    }
    if placer.has_proof_arm {
        if method.is_none()
            || f.gives.is_empty()
            || f.ret_mode != Mode::Val
            || f.gives
                .iter()
                .any(|g| !matches!(placer.t.tys.get(g.ty.0 as usize), Some(Ty::Proof(_))))
        {
            return placer
                .refuse("proof arms require a method returning a value with proof guarantees");
        }
        let never = placer.t.ty(Ty::Never);
        let mut exits = 0;
        super::arms::arm_returns(&mut value, f.gives.len(), never, &mut exits, 0)?;
        if exits != placer.copied_givings {
            return placer.refuse("a proof arm must return from the generated method");
        }
    }
    f.body = if method.is_some() {
        let ExprKind::Block(block) = value.kind else {
            return placer.refuse("expected a method body block");
        };
        Some(block)
    } else {
        Some(Block {
            node,
            ty: f.ret,
            stmts: vec![],
            tail: Some(Box::new(value)),
        })
    };
    f.locals = placer.t.locals;
    for path in placer.opened {
        if !signature.opened_bodies.contains(&path) {
            signature.opened_bodies.push(path);
        }
    }
    signature.paths = placer.t.paths;
    signature.tys = placer.t.tys;
    signature.terms = placer.t.terms;
    Ok(signature)
}

#[derive(Clone, Copy)]
enum ConstructorView {
    Value,
    Snapshot,
    Model(PathId),
}
impl Placer<'_> {
    fn constructor_view(&self, plan: &Plan<'_>, output: TyId) -> (TyId, ConstructorView) {
        match self.t.tys.get(output.0 as usize) {
            Some(Ty::Snap(subject)) => (*subject, ConstructorView::Snapshot),
            Some(Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            }) if Some(*r#trait) == plan.derived_model
                && name == "M"
                && indices.is_empty()
                && let [subject] = args.as_slice() =>
            {
                (*subject, ConstructorView::Model(*r#trait))
            }
            _ => (output, ConstructorView::Value),
        }
    }
    fn component_type(&mut self, view: ConstructorView, ty: TyId) -> (TyId, Role) {
        match view {
            ConstructorView::Value => (ty, Role::Runtime),
            ConstructorView::Snapshot => (self.t.ty(Ty::Snap(ty)), Role::Term),
            ConstructorView::Model(r#trait) => (
                self.t.ty(Ty::Assoc {
                    r#trait,
                    name: "M".into(),
                    args: vec![ty],
                    indices: vec![],
                }),
                Role::Term,
            ),
        }
    }
    fn component_matches(&self, arg: &mut Expr, expected: TyId, role: Role) -> bool {
        // A stored Var<Any> element is initially a move. Read it
        // directly only when the declaration, place and argument
        // have exactly the payload's snapshot or model type.
        if role == Role::Term
            && arg.ty == expected
            && let ExprKind::Use {
                mode: UseMode::Placed,
                place,
            } = &arg.kind
            && let ExprKind::Local(local) = place.kind
            && place.ty == expected
            && self
                .t
                .locals
                .get(local.0 as usize)
                .is_some_and(|l| l.ty == expected)
        {
            arg.kind = ExprKind::Local(local);
            arg.role = Role::Term;
        }

        arg.ty == expected && arg.role == role
    }

    pub(super) fn initializers(
        &mut self,
        c: &mut Copy<'_>,
        hole: &Expr,
        expected: TyId,
    ) -> R<ExprKind> {
        let ExprKind::Use { place, .. } = &hole.kind else {
            return self.refuse("missing initializer sequence");
        };
        let ExprKind::Local(local) = place.kind else {
            return self.refuse("missing initializer operand");
        };
        let Some(&Argument::Computed(plan, index, depth)) = c.arguments.get(&local.0) else {
            return self.refuse("expected a computed initializer sequence");
        };
        let (subject, view) = self.constructor_view(plan, expected);
        let Some(layout) = plan
            .fields
            .filter(|_| plan.subject.is_some_and(|(_, ty)| ty == subject))
        else {
            return self.refuse("initializer subject does not match the method");
        };
        if depth >= 64 || layout.len() > self.remaining {
            return self.refuse("initializer placement budget exhausted");
        }
        self.remaining -= layout.len();
        let mut seen = vec![false; layout.len()];
        let mut fields = Vec::with_capacity(layout.len());
        let mut sequence = Sequence::new(index);
        loop {
            let entry = sequence.next_piece(&mut self.remaining, |at| match plan.get(at)? {
                Application::Statements([]) => Some(Piece::Empty),
                Application::Statements([left, right]) => Some(Piece::Append(*left, *right)),
                Application::Initializer { field, value } if *value < at => {
                    Some(Piece::One((*field as usize, *value)))
                }
                _ => None,
            });
            let (slot, value) = match entry {
                Ok(None) => break,
                Ok(Some(pair)) => pair,
                Err(SequenceError::Invalid) => return self.refuse("invalid initializer sequence"),
                Err(SequenceError::Exhausted) => {
                    return self.refuse("initializer placement budget exhausted");
                }
            };
            let Some((name, ty)) = layout.get(slot) else {
                return self.refuse("initializer outside this subject");
            };
            if std::mem::replace(&mut seen[slot], true) {
                return self.refuse(format!("the field `{name}` is given twice"));
            }
            let (desired, role) = self.component_type(view, *ty);
            let mut placed = self.build_value(
                plan,
                value,
                desired,
                depth + 1,
                Some(c),
                matches!(view, ConstructorView::Snapshot),
            )?;
            if !self.component_matches(&mut placed, desired, role) {
                return self.refuse("initializer value has the wrong type");
            }
            fields.push((name.clone(), placed));
        }
        if let Some(i) = seen.iter().position(|x| !x) {
            return self.refuse(format!(
                "the initializer list is missing the field `{}`",
                layout[i].0
            ));
        }
        Ok(ExprKind::Struct {
            fields,
            definition: None,
            base: None,
        })
    }

    fn plain_expression<'a>(&self, d: &'a TypedDecl) -> R<&'a FnDecl> {
        let DeclKind::Fn(f) = &d.kind else {
            return self.refuse("expected a runtime expression template");
        };
        if !d.strategies.is_empty()
            || !d.opened_bodies.is_empty()
            || !d.langs.is_empty()
            || !d.type_impls.is_empty()
            || !f.passed_on.is_empty()
            || f.type_params
                .iter()
                .any(|p| p.r#const || p.default.is_some())
            || !f.generic.is_empty()
            || !f.wheres.is_empty()
            || !f.needs.is_empty()
            || !f.gives.is_empty()
            || !f.ret_mode.is_val()
            || f.params.iter().any(|p| !p.mode.is_val())
        {
            return self.refuse("an expression template requiring additional evidence");
        }
        Ok(f)
    }

    /// Only type handles, never expression arguments, can instantiate
    /// a helper. Follow strictly earlier applications within the same
    /// limits as ordinary splices. Unused shapes need no translation.
    // A quote without captured arguments belongs to the entry. Compare its
    // bounds in the entry tables, since equal local path IDs need not denote
    // the same trait (and conversely).
    fn entry_scope(&mut self, plan: &Plan<'_>, template: &TypedDecl, params: &[TyParam]) -> R<()> {
        if params.is_empty() {
            return Ok(());
        }
        let mut c = Copy {
            template: Some(template),
            ..Copy::own()
        };
        let mut actual = params.to_vec();
        for p in &mut actual {
            for bound in &mut p.bounds {
                *bound = self.trait_ref(&mut c, bound)?;
            }
        }
        if actual != plan.type_params {
            return self.refuse("the quote has different type parameters from its macro");
        }
        Ok(())
    }

    fn projections(
        &mut self,
        template: &TypedDecl,
        p: &TyParam,
        projections: &[ProjectionInput],
        source: &mut Copy<'_>,
        sub: &mut Copy<'_>,
    ) -> R<()> {
        // The bound may also require an associated type to meet
        // another trait. Both that type and its dictionary change.
        if !projections.is_empty() {
            let work = template.tys.len().saturating_mul(projections.len());
            let Some(left) = self.remaining.checked_sub(work) else {
                return self.refuse("projection placement budget exhausted");
            };
            self.remaining = left;
            for (i, ty) in template.tys.iter().enumerate() {
                let Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    indices,
                } = ty
                else {
                    continue;
                };
                if !indices.is_empty()
                    || !matches!(args.as_slice(), [arg] if matches!(template.ty(*arg), Ty::Param(n) if n == &p.name))
                {
                    continue;
                }
                let owner = self.path(source, *r#trait);
                for projection in projections {
                    if projection.owner == owner && projection.member == *name {
                        sub.tys.insert(i as u32, projection.ty);
                        sub.projected.push((
                            TyId(i as u32),
                            projection.bound.clone(),
                            projection.evidence.clone(),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn indices(
        &mut self,
        plan: &Plan<'_>,
        index: u32,
        template: &TypedDecl,
        snapshot: Option<u32>,
        args: &[u32],
        depth: usize,
    ) -> R<Copy<'static>> {
        let params = &self.plain_expression(template)?.type_params;
        if params.len() != args.len() {
            return self.refuse("the helper has a different number of type arguments");
        }
        let mut sub = Copy::own();
        for (p, &at) in params.iter().zip(args) {
            if let Some((slot, ty)) = plan.subject
                && slot == at
            {
                if p.copy
                    || p.logical
                    || p.r#const
                    || sub.types.insert(p.name.clone(), ty).is_some()
                {
                    return self.refuse("invalid subject type substitution");
                }
                let mut source = Copy {
                    template: Some(template),
                    ..Copy::own()
                };
                for bound in &p.bounds {
                    let required = self.trait_ref(&mut source, bound)?;
                    self.remaining =
                        self.remaining
                            .checked_sub(plan.evidence.len())
                            .ok_or_else(|| NotPlaced {
                                node: self.at,
                                what: "subject placement budget exhausted".into(),
                            })?;
                    let Some((_, proof)) =
                        plan.evidence.iter().find(|(actual, _)| actual == &required)
                    else {
                        return self.refuse("missing subject evidence");
                    };
                    sub.impls
                        .push((p.name.clone(), bound.clone(), proof.clone()));
                }
                self.projections(template, p, plan.projections, &mut source, &mut sub)?;
                continue;
            }
            if let Some(Application::Variable(label)) = plan.get(at).filter(|_| at < index) {
                let Some(local) = self.bindings.as_ref().and_then(|scope| scope.lookup(at)) else {
                    return self.refuse(format!(
                        "variable {label} is outside the scope of its declaration"
                    ));
                };
                let ty = self.t.locals[local.0 as usize].ty;
                if p.copy
                    || p.logical
                    || p.r#const
                    || !p.maybe_linear
                    || !p.bounds.is_empty()
                    || (matches!(self.t.tys[ty.0 as usize], Ty::Snap(_)) && snapshot != Some(at))
                    || matches!(
                        self.t.tys[ty.0 as usize],
                        Ty::Proof(_)
                            | Ty::Prop
                            | Ty::Arrow { .. }
                            | Ty::Nat
                            | Ty::IntLogic
                            | Ty::Infer
                    )
                    || sub.types.insert(p.name.clone(), ty).is_some()
                {
                    return self.refuse("invalid variable type substitution");
                }
                continue;
            }
            if let Some(Application::Witness {
                argument,
                parameter,
            }) = plan.get(at).filter(|_| at < index)
            {
                let Some(input) = plan.inputs.get(*argument as usize) else {
                    return self.refuse("witness outside the expression arguments");
                };
                if !matches!(self.t.tys.get(input.ty.0 as usize), Some(Ty::Param(name)) if name == &parameter.name)
                    || (p.copy && !parameter.copy)
                    || p.logical
                    || p.r#const
                    || (!p.maybe_linear && parameter.maybe_linear)
                    || sub.types.insert(p.name.clone(), input.ty).is_some()
                {
                    return self.refuse("invalid expression witness substitution");
                }
                let mut source = Copy {
                    template: Some(template),
                    ..Copy::own()
                };
                for bound in &p.bounds {
                    self.remaining = self
                        .remaining
                        .checked_sub(parameter.bounds.len() + 1)
                        .ok_or_else(|| NotPlaced {
                            node: self.at,
                            what: "expression witness placement budget exhausted".into(),
                        })?;
                    let actual = self.trait_ref(&mut source, bound)?;
                    if !parameter.bounds.contains(&actual) {
                        return self.refuse("missing expression witness evidence");
                    }
                    sub.impls.push((
                        p.name.clone(),
                        bound.clone(),
                        ImplRef::Bound(actual, input.ty),
                    ));
                }
                continue;
            }
            if let Some(Application::Field(field)) = plan.get(at).filter(|_| at < index) {
                if !matches!(plan.subject, Some((_, subject)) if subject == field.subject)
                    || field.name.is_empty()
                    || (p.copy && !field.copy)
                    || p.logical
                    || p.r#const
                    || (!p.maybe_linear && !field.discard)
                    || p.bounds.len() != field.evidence.len()
                    || sub.types.insert(p.name.clone(), field.ty).is_some()
                {
                    return self.refuse("invalid field type substitution");
                }
                if self.remaining <= p.bounds.len() {
                    return self.refuse("field placement budget exhausted");
                }
                self.remaining -= 1 + p.bounds.len();
                let mut source = Copy {
                    template: Some(template),
                    ..Copy::own()
                };
                for (bound, (actual, evidence)) in p.bounds.iter().zip(&field.evidence) {
                    if self.trait_ref(&mut source, bound)? != *actual {
                        return self.refuse("a field witness for a different trait");
                    }
                    sub.impls
                        .push((p.name.clone(), bound.clone(), evidence.clone()));
                }
                self.projections(template, p, &field.projections, &mut source, &mut sub)?;
                if field.payload.is_none() {
                    sub.fields
                        .push((p.name.clone(), field.subject, field.name.clone()));
                }
                continue;
            }
            let Some(Application::Index {
                shape,
                arguments,
                evidence,
            }) = plan.get(at).filter(|_| at < index)
            else {
                return self.refuse("expected an earlier type argument");
            };
            if depth >= 64 || self.remaining == 0 {
                return self.refuse("type argument placement budget exhausted");
            }
            self.remaining -= 1;
            let f = self.plain_expression(shape)?;
            if f.body.is_some() || !f.params.is_empty() || !f.locals.is_empty() {
                return self.refuse("a value in a type argument");
            }
            if p.bounds.len() != evidence.len() {
                return self.refuse("the helper has a different number of bound witnesses");
            }
            let outer = if arguments.is_empty() {
                self.entry_scope(plan, shape, &f.type_params)?;
                Copy::own()
            } else {
                self.indices(plan, at, shape, None, arguments, depth + 1)?
            };
            let mut c = Copy {
                template: Some(shape),
                ..outer
            };
            let ty = self.ty(&mut c, f.ret)?;
            for (bound, met) in p.bounds.iter().zip(*evidence) {
                sub.impls
                    .push((p.name.clone(), bound.clone(), self.impl_ref(&mut c, met)?));
            }
            if sub.types.insert(p.name.clone(), ty).is_some() {
                return self.refuse("duplicate helper type parameter");
            }
        }
        Ok(sub)
    }

    fn aggregate(
        &mut self,
        ty: TyId,
        tag: Option<u32>,
        fields: &[u32],
        declarations: &HashMap<String, TypedDecl>,
        mut part: impl FnMut(&mut Self, u32, TyId) -> R<Expr>,
    ) -> R<ExprKind> {
        let Some(layout) = self.t.tys.get(ty.0 as usize).cloned() else {
            return self.refuse("unknown type of a literal splice");
        };
        let (path, args) = match layout {
            Ty::Tuple(ts) if tag.is_none() && ts.len() == fields.len() => {
                let values = fields
                    .iter()
                    .zip(ts)
                    .map(|(&i, t)| part(self, i, t))
                    .collect::<R<_>>()?;
                return Ok(ExprKind::Tuple(values));
            }
            Ty::Array {
                elem,
                len: LenKey::Lit(n),
            } if tag.is_none() && n == fields.len() as u64 => {
                let values = fields
                    .iter()
                    .map(|&i| part(self, i, elem))
                    .collect::<R<_>>()?;
                return Ok(ExprKind::Array(values));
            }
            Ty::Adt {
                path,
                args,
                indices,
            } if indices.is_empty() => (path, args),
            _ => return self.refuse("a literal aggregate of the wrong type"),
        };
        let Some(decl) = self
            .t
            .paths
            .get(path.0 as usize)
            .and_then(|p| declarations.get(&**p))
        else {
            return self.refuse("missing literal declaration");
        };
        let (params, variant, members) = match (&decl.kind, tag) {
            (DeclKind::Struct(s), None) if !s.logical && s.indices.is_empty() => {
                (&s.type_params, None, &s.fields)
            }
            (DeclKind::Enum(e), Some(i)) if !e.logical && !e.union => {
                let Some((name, members)) = e.variants.get(i as usize) else {
                    return self.refuse("invalid literal variant");
                };
                (&e.type_params, Some(name), members)
            }
            _ => return self.refuse("wrong kind of literal constructor"),
        };
        if params.len() != args.len() || members.len() != fields.len() {
            return self.refuse("wrong number of literal arguments");
        }
        let mut c = Copy {
            template: Some(decl),
            types: params.iter().map(|p| p.name.clone()).zip(args).collect(),
            ..Copy::own()
        };
        let values = members
            .iter()
            .zip(fields)
            .map(|(m, &index)| {
                let t = self.ty(&mut c, m.ty)?;
                part(self, index, t)
            })
            .collect::<R<Vec<_>>>()?;
        Ok(if let Some(variant) = variant {
            ExprKind::Variant {
                variant: variant.clone(),
                fields: values,
            }
        } else {
            ExprKind::Struct {
                fields: members.iter().map(|f| f.name.clone()).zip(values).collect(),
                definition: None,
                base: None,
            }
        })
    }

    pub(super) fn build(
        &mut self,
        plan: &Plan<'_>,
        index: u32,
        expected: TyId,
        depth: usize,
        enclosing: Option<&Copy<'_>>,
    ) -> R<Expr> {
        self.build_value(plan, index, expected, depth, enclosing, false)
    }

    fn build_value(
        &mut self,
        plan: &Plan<'_>,
        index: u32,
        expected: TyId,
        depth: usize,
        enclosing: Option<&Copy<'_>>,
        snapshot_field: bool,
    ) -> R<Expr> {
        let node = self.at;
        let role = Role::Runtime;
        let ty = expected;
        if let Some(param) = plan.inputs.get(index as usize) {
            if param.ty != expected {
                return self.refuse("the expression input does not match its hole");
            }
            // A placeholder. Placement substitutes the caller's entire
            // expression, including the caller's actual use mode.
            return Ok(Expr {
                node,
                ty,
                role,
                kind: ExprKind::Use {
                    place: Box::new(Expr {
                        node,
                        ty,
                        role,
                        kind: ExprKind::Local(param.local),
                    }),
                    mode: UseMode::Move,
                },
            });
        }
        let Some(app) = plan.get(index) else {
            return self.refuse("missing expression result");
        };
        if depth >= 64 {
            return self.refuse("placement nesting budget exhausted");
        }
        match app {
            Application::Witness { argument, .. } => {
                if plan.inputs.get(*argument as usize).is_none() {
                    return self.refuse("witness outside the expression arguments");
                }
                return self.build(plan, *argument, expected, depth + 1, enclosing);
            }
            Application::Arms { .. } => return self.refuse("match arms in an expression hole"),
            Application::Payload { .. }
            | Application::Binding { .. }
            | Application::Initializer { .. }
            | Application::GeneratedSubject
            | Application::Declaration => {
                return self.refuse("a declaration handle in an expression");
            }
            Application::Variable(_) | Application::Receiver(_) => {
                return self.refuse("a variable must be placed in a template");
            }
            Application::Statements(_) | Application::Fragment { .. } => {
                // A statement sequence in tail position has no following
                // reads in this block. Keep any bindings inside its result.
                let mark = self.bindings.as_ref().map_or(0, |v| v.mark());
                let mut stmts = vec![];
                self.sequence(plan, index, ty, depth, enclosing, &mut stmts)?;
                if let Some(bindings) = self.bindings.as_mut() {
                    bindings.restore(mark);
                }
                return Ok(Expr {
                    node,
                    ty,
                    role,
                    kind: ExprKind::Block(Block {
                        node,
                        ty,
                        stmts,
                        tail: None,
                    }),
                });
            }
            Application::Aggregate {
                tag,
                fields,
                declarations,
            } => {
                if fields.len() > self.remaining || fields.iter().any(|&i| i >= index) {
                    return self.refuse("invalid or oversized literal aggregate");
                }
                // Every child is copied into the output. Replaying a shared
                // subtree again consumes its full size again.
                self.remaining -= fields.len();
                let kind = self.aggregate(ty, *tag, fields, declarations, |this, i, t| {
                    this.build(plan, i, t, depth + 1, None)
                })?;
                return Ok(Expr {
                    node,
                    ty,
                    role,
                    kind,
                });
            }
            Application::Text(text) => {
                if self.t.tys.get(ty.0 as usize) != Some(&Ty::Str) {
                    return self.refuse("a text literal in a non-string hole");
                }
                // A repeated hole copies the text again. Debit the
                // Unicode scalar count before each copy, even through
                // a shared subexpression.
                let Some(room) = self.remaining.checked_sub(text.chars().count()) else {
                    return self.refuse("text literal exceeds placement budget");
                };
                self.remaining = room;
                return Ok(Expr {
                    node,
                    ty,
                    role,
                    kind: ExprKind::Lit(Lit::Str((*text).to_owned())),
                });
            }
            Application::Literal(value) => {
                let Some(literal) = self
                    .t
                    .tys
                    .get(ty.0 as usize)
                    .and_then(|ty| value.literal(ty))
                else {
                    return self.refuse("a literal of the wrong type in a splice");
                };
                return Ok(Expr {
                    node,
                    ty,
                    role,
                    kind: ExprKind::Lit(literal),
                });
            }
            Application::Quote { .. }
            | Application::Branch { .. }
            | Application::WithArmHoles { .. }
            | Application::Instantiated { .. } => {}
            Application::Field(_) | Application::Index { .. } => {
                return self.refuse("a type argument in an expression hole");
            }
        };
        // A method proof and its declared goal belong to different term
        // tables. Keep both propositions intact for elaboration, just as
        // for a handwritten proof. Nested expressions still match exactly.
        let result = if snapshot_field {
            FrameResult::SnapshotField(expected)
        } else if plan.method == Some(index)
            && matches!(self.t.tys.get(expected.0 as usize), Some(Ty::Proof(_)))
        {
            FrameResult::Proof
        } else {
            FrameResult::Exact(expected)
        };
        let (mut c, body) = self.quote_frame(plan, index, result, depth, enclosing)?;
        let block = self.block(&mut c, body)?;
        if block.stmts.is_empty()
            && let Some(tail) = block.tail
        {
            return Ok(*tail);
        }
        Ok(Expr {
            node,
            ty,
            role,
            kind: ExprKind::Block(block),
        })
    }

    pub(super) fn computed_proof(
        &mut self,
        plan: &Plan<'_>,
        index: u32,
        depth: usize,
        enclosing: &Copy<'_>,
    ) -> R<Expr> {
        if depth >= 64 {
            return self.refuse("placement nesting budget exhausted");
        }
        if !matches!(
            plan.get(index),
            Some(
                Application::Quote { .. }
                    | Application::Instantiated { .. }
                    | Application::Branch { .. }
            )
        ) {
            return self.refuse("expected a computed proof expression");
        }
        let (mut frame, body) =
            self.quote_frame(plan, index, FrameResult::Proof, depth, Some(enclosing))?;
        let placed = self.block(&mut frame, body)?;
        let Some(proof) = placed.tail.filter(|_| placed.stmts.is_empty()) else {
            return self.refuse("expected a proof expression without surrounding statements");
        };
        if proof.role != Role::Proof
            || !matches!(self.t.tys.get(proof.ty.0 as usize), Some(Ty::Proof(_)))
            || matches!(proof.kind, ExprKind::Hole)
        {
            return self.refuse("expected an explicit computed proof");
        }
        Ok(*proof)
    }

    pub(super) fn array_entries(
        &mut self,
        c: &mut Copy<'_>,
        ty: TyId,
        entries: &[Expr],
    ) -> R<Vec<Expr>> {
        if c.arguments.is_empty() {
            return self.exprs(c, entries);
        }
        let ty = self.ty(c, ty)?;
        let Some(Ty::Array { elem, len }) = self.t.tys.get(ty.0 as usize) else {
            return self.refuse("expected an array type");
        };
        let (elem, len) = (*elem, len.clone());
        let mut out = Vec::with_capacity(entries.len());
        if self.place_elements(c, ElementTarget::Array(elem), entries, &mut out)? {
            let LenKey::Lit(count) = len else {
                return self.refuse("an array fill needs a known length");
            };
            if out.len() as u64 != count {
                return self.refuse(format!(
                    "expected {count} array elements, found {}",
                    out.len()
                ));
            }
        }
        Ok(out)
    }

    pub(super) fn tuple_entries(
        &mut self,
        c: &mut Copy<'_>,
        ty: TyId,
        entries: &[Expr],
    ) -> R<Vec<Expr>> {
        let Some(Ty::Param(index)) = c.template.map(|t| t.ty(ty)) else {
            return self.exprs(c, entries);
        };
        // A tuple assembled from Elems is opaque inside its quote. Bind
        // the index before placing a let pattern or later uses of the local.
        let mut out = Vec::new();
        if !self.place_elements(c, ElementTarget::Tuple, entries, &mut out)? {
            return self.refuse("missing tuple element sequence");
        }
        let actual = self.t.ty(Ty::Tuple(out.iter().map(|e| e.ty).collect()));
        // Register a real type substitution. Later reads of a local
        // containing this tuple must recompute Copy in the destination.
        if c.types
            .insert(index.clone(), actual)
            .is_some_and(|prev| prev != actual)
            || c.tys
                .insert(ty.0, actual)
                .is_some_and(|prev| prev != actual)
        {
            return self.refuse("inconsistent tuple element types");
        }
        Ok(out)
    }

    /// A variant value is an ordinal in the input declaration range.
    /// It cannot supply a name, and every field must have the exact
    /// instantiated type of its slot, including fields from a sequence.
    pub(super) fn construct_variant(
        &mut self,
        c: &mut Copy<'_>,
        e: &Expr,
        fields: &[Expr],
    ) -> R<ExprKind> {
        let Some((
            Expr {
                kind: ExprKind::Local(local),
                ..
            },
            entries,
        )) = fields.split_first()
        else {
            return self.refuse("missing variant descriptor");
        };
        let Some(&Argument::Computed(plan, handle, _)) = c.arguments.get(&local.0) else {
            return self.refuse("expected a variant descriptor");
        };
        let output = self.ty(c, e.ty)?;
        let (subject, view) = self.constructor_view(plan, output);
        let Some((_, variants)) = plan.variants.filter(|(ty, _)| *ty == subject) else {
            return self.refuse("variant constructor belongs to another subject");
        };
        let Some((name, types)) = plan
            .base
            .checked_sub(variants.len())
            .and_then(|first| (handle as usize).checked_sub(first))
            .and_then(|ordinal| variants.get(ordinal))
        else {
            return self.refuse("variant descriptor outside the input declaration");
        };
        let mut actual = Vec::new();
        let target = if matches!(view, ConstructorView::Snapshot) {
            ElementTarget::Snapshot
        } else {
            ElementTarget::Tuple
        };
        self.place_elements(c, target, entries, &mut actual)?;
        if types.len() != actual.len() {
            return self.refuse(format!(
                "variant `{name}` expects {} {}, found {}",
                types.len(),
                if types.len() == 1 {
                    "argument"
                } else {
                    "arguments"
                },
                actual.len()
            ));
        }
        for (i, (arg, ty)) in actual.iter_mut().zip(types).enumerate() {
            let (expected, role) = self.component_type(view, *ty);
            if !self.component_matches(arg, expected, role) {
                return self.refuse(format!(
                    "argument {} of variant `{name}` has the wrong type",
                    i + 1
                ));
            }
        }
        Ok(ExprKind::Variant {
            variant: name.clone(),
            fields: actual,
        })
    }

    // Only the evaluator's sequence roots introduce repetition. An
    // ordinary splice returning an array remains a single array value.
    fn place_elements(
        &mut self,
        c: &mut Copy<'_>,
        target: ElementTarget,
        entries: &[Expr],
        out: &mut Vec<Expr>,
    ) -> R<bool> {
        let mut repeated = false;
        for e in entries {
            if let ExprKind::Use { place, .. } = &e.kind
                && let ExprKind::Local(local) = &place.kind
                && let Some(&Argument::Computed(plan, index, depth)) = c.arguments.get(&local.0)
                && matches!(
                    plan.get(index),
                    Some(Application::Statements(_) | Application::Fragment { .. })
                )
            {
                repeated = true;
                if let ElementTarget::Array(elem) = target
                    && self.ty(c, e.ty)? != elem
                {
                    return self.refuse("array fill has the wrong element type");
                }
                if depth >= 64 {
                    return self.refuse("placement nesting budget exhausted");
                }
                let mut sequence = Sequence::new(index);
                let read = |at| match plan.get(at)? {
                    Application::Statements([]) => Some(Piece::Empty),
                    Application::Statements([l, r]) => Some(Piece::Append(*l, *r)),
                    Application::Fragment { .. }
                    | Application::Quote { .. }
                    | Application::Branch { .. }
                    | Application::Instantiated { .. } => Some(Piece::One(at)),
                    _ => None,
                };
                loop {
                    let at = match sequence.next_piece(&mut self.remaining, read) {
                        Ok(Some(at)) => at,
                        Ok(None) => break,
                        Err(SequenceError::Exhausted) => {
                            return self.refuse("array repetition exceeds placement budget");
                        }
                        Err(SequenceError::Invalid) => {
                            return self.refuse("invalid array sequence");
                        }
                    };
                    let (mut frame, body) =
                        self.quote_frame(plan, at, FrameResult::Elements(target), depth, Some(c))?;
                    let Some(Expr {
                        kind: ExprKind::Array(parts) | ExprKind::Tuple(parts),
                        ..
                    }) = body.tail.as_deref().filter(|_| body.stmts.is_empty())
                    else {
                        return self.refuse("expected a quoted element list");
                    };
                    self.place_elements(&mut frame, target, parts, out)?;
                }
            } else {
                out.push(self.expr(c, e)?);
            }
        }
        Ok(repeated)
    }

    /// Only a splice of statement code may extend an enclosing scope.
    /// Never inspect or flatten a caller expression or a written block.
    pub(super) fn statement_splice(
        &mut self,
        c: &mut Copy<'_>,
        e: &Expr,
        out: &mut Vec<Stmt>,
    ) -> R<bool> {
        let ExprKind::Use { place, .. } = &e.kind else {
            return Ok(false);
        };
        let ExprKind::Local(local) = &place.kind else {
            return Ok(false);
        };
        let Some(&Argument::Computed(plan, index, depth)) = c.arguments.get(&local.0) else {
            return Ok(false);
        };
        let app = plan.get(index);
        if !matches!(
            app,
            Some(Application::Fragment { .. } | Application::Statements(_))
        ) {
            return Ok(false);
        }
        let ty = self.ty(c, e.ty)?;
        self.sequence(plan, index, ty, depth, Some(c), out)?;
        Ok(true)
    }

    fn sequence(
        &mut self,
        plan: &Plan<'_>,
        index: u32,
        ty: TyId,
        depth: usize,
        enclosing: Option<&Copy<'_>>,
        out: &mut Vec<Stmt>,
    ) -> R<()> {
        if !matches!(self.t.tys.get(ty.0 as usize), Some(Ty::Tuple(ts)) if ts.is_empty()) {
            return self.refuse("a repetition outside a statement position");
        }
        if depth >= 64 {
            return self.refuse("placement nesting budget exhausted");
        }
        // Each repetition body keeps its own scope. Adjacent Stmts
        // contribute directly, including across the two operands of +.
        // Charge each occurrence, even a shared pair of empty sequences.
        let mut sequence = Sequence::new(index);
        let read = |at| match plan.get(at)? {
            Application::Statements([]) => Some(Piece::Empty),
            Application::Statements([left, right]) => Some(Piece::Append(*left, *right)),
            Application::Fragment { .. } => Some(Piece::One((at, true))),
            Application::Quote { .. }
            | Application::Branch { .. }
            | Application::Instantiated { .. } => Some(Piece::One((at, false))),
            _ => None,
        };
        loop {
            let (at, fragment) = match sequence.next_piece(&mut self.remaining, read) {
                Ok(Some(step)) => step,
                Ok(None) => break,
                Err(SequenceError::Exhausted) => {
                    return self.refuse("statement repetition exceeds placement budget");
                }
                Err(SequenceError::Invalid) => return self.refuse("invalid statement sequence"),
            };
            if fragment {
                let (mut c, body) =
                    self.quote_frame(plan, at, FrameResult::Exact(ty), depth, enclosing)?;
                let Some(Expr {
                    kind: ExprKind::Block(block),
                    ..
                }) = body.tail.as_deref().filter(|_| body.stmts.is_empty())
                else {
                    return self.refuse("expected a quoted statement list");
                };
                self.statements(&mut c, &block.stmts, out)?;
                // The last unpunctuated splice in an unbraced
                // template is still a statement, even at the end.
                if let Some(tail) = block.tail.as_deref()
                    && !self.statement_splice(&mut c, tail, out)?
                {
                    out.push(Stmt::Expr(self.expr(&mut c, tail)?));
                }
            } else {
                out.push(Stmt::Expr(self.build(
                    plan,
                    at,
                    ty,
                    depth + 1,
                    enclosing,
                )?));
            }
        }
        Ok(())
    }

    /// Share type substitution, splice checks and captured locals
    /// between an expression and a statement fragment.
    fn quote_frame<'a>(
        &mut self,
        plan: &'a Plan<'a>,
        index: u32,
        expected: FrameResult,
        depth: usize,
        enclosing: Option<&Copy<'_>>,
    ) -> R<(Copy<'a>, &'a Block)> {
        let (scope, f) = self.quote_scope(plan, index, expected, depth, enclosing)?;
        let Some(body) = &f.body else {
            return self.refuse("a quote with no typed template");
        };
        Ok((scope, body))
    }

    pub(super) fn quote_scope<'a>(
        &mut self,
        plan: &'a Plan<'a>,
        index: u32,
        expected: FrameResult,
        depth: usize,
        enclosing: Option<&Copy<'_>>,
    ) -> R<(Copy<'a>, &'a FnDecl)> {
        let node = self.at;
        let Some(app) = plan.get(index) else {
            return self.refuse("missing template");
        };
        let (template, splices, arguments) = match app {
            Application::Fragment {
                template,
                arguments,
                splices,
            }
            | Application::WithArmHoles {
                template,
                arguments,
                splices,
                ..
            }
            | Application::Arms {
                template,
                arguments,
                splices,
                ..
            }
            | Application::Branch {
                template,
                arguments,
                splices,
                ..
            } => (
                *template,
                *splices,
                (!arguments.is_empty()).then_some(*arguments),
            ),
            Application::Instantiated {
                template,
                splices,
                arguments,
            } => (*template, *splices, Some(*arguments)),
            Application::Quote { template, splices } => (*template, *splices, None),
            _ => return self.refuse("expected a checked template"),
        };
        let f = self.plain_expression(template)?;
        let sub = if let Some(args) = arguments {
            // A bare variable in a constructor's snapshot element can
            // carry the logical binder of a congruence proof. Keep the
            // ordinary variable substitution rule for all other uses.
            let snapshot = if let ([param], [slot]) = (f.params.as_slice(), splices)
                && let Some(body) = &f.body
                && body.stmts.is_empty()
                && let Some(tail) = body.tail.as_deref()
            {
                let operand = match (&expected, &tail.kind) {
                    (FrameResult::Elements(ElementTarget::Snapshot), ExprKind::Tuple(parts))
                        if parts.len() == 1 =>
                    {
                        parts.first()
                    }
                    (FrameResult::SnapshotField(_), _) => Some(tail),
                    _ => None,
                };
                operand.and_then(|arg| match &arg.kind {
                    ExprKind::Use { place, .. }
                        if matches!(place.kind, ExprKind::Local(l) if l == param.local) => Some(*slot),
                    _ => None,
                })
            } else {
                None
            };
            self.indices(plan, index, template, snapshot, args, depth)?
        } else {
            self.entry_scope(plan, template, &f.type_params)?;
            Copy::own()
        };
        if f.params.len() != splices.len() || splices.iter().any(|i| *i >= index) {
            return self.refuse("invalid expression splice references");
        }
        let mut c = Copy {
            template: Some(template),
            arm_holes: match app {
                Application::WithArmHoles { holes, .. } | Application::Arms { holes, .. } => holes,
                _ => &[],
            },
            types: sub.types,
            fields: sub.fields,
            tys: sub.tys,
            projected: sub.projected,
            impls: sub.impls,
            template_locals: &f.locals,
            arguments: f
                .params
                .iter()
                .zip(splices)
                .map(|(p, &i)| {
                    let value = plan.get(i);
                    let arg = match value {
                        Some(Application::Receiver(slot))
                            if plan.subject.is_some_and(|(s, _)| s == *slot) =>
                        {
                            Argument::Variable(plan.receiver.unwrap_or(i), "self")
                        }
                        Some(Application::Field(FieldInput {
                            payload: Some(handle),
                            ..
                        })) => Argument::Variable(*handle, "variant payload"),
                        Some(Application::Payload { .. }) => {
                            Argument::Variable(i, "variant payload")
                        }
                        Some(Application::Variable(name)) => Argument::Variable(i, name),
                        _ => Argument::Computed(plan, i, depth + 1),
                    };
                    (p.local.0, arg)
                })
                .collect(),
            node: (plan.method != Some(index)).then_some(node),
            ..Copy::own()
        };
        if let Application::Branch {
            outer, bindings, ..
        } = app
        {
            let Some(parent) = enclosing.filter(|p| {
                p.template
                    .is_some_and(|t| t.file == template.file && t.node == *outer)
            }) else {
                return self.refuse("a fill branch placed outside its enclosing quote");
            };
            for &(here, there) in *bindings {
                let Some(local) = f.locals.get(here.0 as usize) else {
                    return self.refuse("unknown branch local");
                };
                // A written method parameter is a variable operand of
                // the parent quote. Fills must use its live destination
                // binding, just as a direct read of the parameter does.
                let Some(placed) = parent.locals.get(&there.0).copied().or_else(|| {
                    let Argument::Variable(key, _) = parent.arguments.get(&there.0)? else {
                        return None;
                    };
                    self.bindings.as_ref()?.lookup(*key)
                }) else {
                    return self.refuse("a fill refers to a local before its binding");
                };
                let ty = self.ty(&mut c, local.ty)?;
                if c.arguments.contains_key(&here.0)
                    || parent
                        .template_locals
                        .get(there.0 as usize)
                        .is_none_or(|d| d.node != local.node || d.mutable != local.mutable)
                    || self.t.locals[placed.0 as usize].ty != ty
                    || c.locals.insert(here.0, placed).is_some()
                {
                    return self.refuse("incompatible fill binding");
                }
            }
        }
        let actual = self.ty(&mut c, f.ret)?;
        let matches = match expected {
            FrameResult::Proof => matches!(self.t.tys.get(actual.0 as usize), Some(Ty::Proof(_))),
            FrameResult::SnapshotField(ty) => actual == ty,
            FrameResult::Exact(ty) => {
                actual == ty
                    || (matches!(app, Application::Arms { holes, .. } if !holes.is_empty())
                        && matches!(self.t.tys.get(actual.0 as usize), Some(Ty::Never)))
            }
            FrameResult::Elements(ElementTarget::Tuple | ElementTarget::Snapshot) => {
                matches!(app, Application::Fragment { .. })
                    && matches!(self.t.tys.get(actual.0 as usize), Some(Ty::Tuple(_)))
            }
            FrameResult::Elements(ElementTarget::Array(ty)) => {
                match self.t.tys.get(actual.0 as usize) {
                    Some(Ty::Array { elem, .. }) => *elem == ty,
                    Some(Ty::Tuple(parts)) if matches!(app, Application::Fragment { .. }) => {
                        if let Some(i) = parts.iter().position(|part| *part != ty) {
                            return self.refuse(format!(
                                "element {} of the fragment does not match the array element type",
                                i + 1
                            ));
                        }
                        true
                    }
                    _ => false,
                }
            }
        };
        if !matches {
            return self.refuse("the computed expression does not match its hole");
        }
        Ok((c, f))
    }
}
