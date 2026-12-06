//! Locate runtime declarations by their source owners. Member spellings alone
//! do not identify an implementation, and are never used as a global key.
use super::*;
use crate::HashMap;

/// Runtime predicates are checked declarations, not proofs of a body. Runtime
/// calls depend on those predicates; pure definitions and witnesses still
/// depend on checked bodies. Every runtime body gets a separate certificate.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum TaskPart {
    Definition(u32),
    Predicate(u32),
    Certificate(u32),
}
impl TaskPart {
    pub fn id(self) -> u32 {
        match self {
            Self::Definition(id) | Self::Predicate(id) | Self::Certificate(id) => id,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Target {
    Function(usize),
    Generic(usize),
    Trait(usize, usize),
    Implementation(usize, usize),
}
impl Target {
    pub(crate) fn source_declaration(self) -> proverb_core::source_fact_scope::Declaration {
        use proverb_core::source_fact_scope::Declaration as D;
        match self {
            Self::Function(i) => D::Ordinary(i),
            Self::Generic(i) => D::Function(i),
            Self::Trait(declaration, member) => D::TraitMember {
                declaration,
                member,
            },
            Self::Implementation(declaration, member) => D::ImplMember {
                declaration,
                member,
            },
        }
    }
    pub(crate) fn definition_mut(self, p: &mut proverb_core::Program) -> &mut proverb_core::FnDecl {
        match self {
            Self::Function(i) => &mut p.fns[i],
            Self::Generic(i) => &mut p.generics.functions[i].definition,
            Self::Trait(t, m) => &mut p.generics.traits[t].members[m].definition,
            Self::Implementation(d, m) => &mut p.generics.impls[d].members[m].definition,
        }
    }
    fn definition(self, program: &proverb_core::Program) -> &proverb_core::FnDecl {
        match self {
            Self::Function(i) => &program.fns[i],
            Self::Generic(i) => &program.generics.functions[i].definition,
            Self::Trait(t, m) => &program.generics.traits[t].members[m].definition,
            Self::Implementation(d, m) => &program.generics.impls[d].members[m].definition,
        }
    }
    pub fn find(
        checked: &Checked,
        names: &Names,
        program: &proverb_core::Program,
        id: FnId,
    ) -> Option<Self> {
        let f = &checked.sigs.fns[id.0 as usize];
        if let Some(owner) = f.trait_owner {
            let t = program
                .generics
                .traits
                .iter()
                .position(|t| t.name == names.items[&owner])?;
            let m = program.generics.traits[t]
                .members
                .iter()
                .position(|m| m.definition.name == f.name)?;
            return Some(Self::Trait(t, m));
        }
        if let Some(owner) = f.owner {
            let declaration = &checked.sigs.impls[owner.0 as usize];
            if declaration.interface.is_some() {
                let name = format!("impl {}:{}", declaration.file.0, declaration.node);
                let d = program.generics.impls.iter().position(|d| d.name == name)?;
                let m = program.generics.impls[d]
                    .members
                    .iter()
                    .position(|m| m.definition.name == f.name)?;
                return Some(Self::Implementation(d, m));
            }
        }
        let name = names.fns.get(&id)?;
        program
            .fns
            .iter()
            .position(|f| &f.name == name)
            .map(Self::Function)
            .or_else(|| {
                program
                    .generics
                    .functions
                    .iter()
                    .position(|g| &g.definition.name == name)
                    .map(Self::Generic)
            })
    }
    pub fn data(
        self,
        program: &proverb_core::Program,
    ) -> (
        proverb_core::FnDecl,
        proverb_core::generics::environment::Scope,
    ) {
        use proverb_core::generics::{
            calls::member_scope,
            declarations::{impl_scope, trait_scope},
            environment::Scope,
        };
        match self {
            Self::Function(i) => (program.fns[i].clone(), Scope::default()),
            Self::Generic(i) => {
                let g = &program.generics.functions[i];
                (
                    g.definition.clone(),
                    Scope {
                        parameters: g.parameters.clone(),
                        bounds: g.bounds.clone(),
                        equalities: g.equalities.clone(),
                        ..Default::default()
                    },
                )
            }
            Self::Trait(t, m) => {
                let t = &program.generics.traits[t];
                let m = &t.members[m];
                (m.definition.clone(), member_scope(&trait_scope(t), m))
            }
            Self::Implementation(d, m) => {
                let d = &program.generics.impls[d];
                let m = &d.members[m];
                (m.definition.clone(), member_scope(&impl_scope(d), m))
            }
        }
    }
    pub fn postcondition(
        self,
        program: &proverb_core::Program,
    ) -> Option<proverb_core::TypedPostcondition> {
        self.definition(program).typed_postcondition.clone()
    }

    pub fn set_postcondition(
        self,
        program: &mut proverb_core::Program,
        post: Option<proverb_core::TypedPostcondition>,
    ) {
        let definition = match self {
            Self::Function(i) => &mut program.fns[i],
            Self::Generic(i) => &mut program.generics.functions[i].definition,
            Self::Trait(t, m) => &mut program.generics.traits[t].members[m].definition,
            Self::Implementation(d, m) => &mut program.generics.impls[d].members[m].definition,
        };
        definition.typed_postcondition = post;
    }
}

/// Find the source declaration rather than treating the implementation's
/// spelling as a new public contract.
pub(super) fn declared_member(checked: &Checked, id: FnId) -> Option<FnId> {
    let f = &checked.sigs.fns[id.0 as usize];
    let implementation = &checked.sigs.impls[f.owner?.0 as usize];
    let (Def::Item(owner), _) = implementation.interface.as_ref()? else {
        return None;
    };
    checked
        .sigs
        .fns
        .iter()
        .position(|declared| declared.trait_owner == Some(*owner) && declared.name == f.name)
        .map(|i| FnId(i as u32))
}

/// Keep written operator and clause structure before logical lowering folds
/// clause lists into And or maps distinct equality operators to the same term.
/// Resolved paths and substituted types are checked separately by canonicalize.
fn source_structure(n: Node<'_>, out: &mut Vec<Option<K>>) {
    if n.kind() == K::ParenExpr {
        for child in children(n) {
            source_structure(child, out);
        }
        return;
    }
    if matches!(n.kind(), K::PathExpr | K::PathType | K::QualifiedExpr) {
        out.extend([Some(K::PathExpr), None]);
        return;
    }
    out.push(Some(n.kind()));
    for child in n.children() {
        source_structure(child, out);
    }
    out.push(None);
}

pub(super) fn check_source_structure(
    resolved: &Resolved,
    checked: &Checked,
    id: FnId,
) -> Result<()> {
    let Some(declared) = declared_member(checked, id) else {
        return Ok(());
    };
    let node = |id: FnId| {
        let f = &checked.sigs.fns[id.0 as usize];
        resolved.world.file(f.file).parsed.tree.node(f.node)
    };
    let actual = node(id);
    let expected = node(declared);
    let shape = |node: Node<'_>, clause| {
        node.child(clause).map(|n| {
            let mut result = Vec::new();
            source_structure(n, &mut result);
            result
        })
    };
    if shape(actual, K::Needs) != shape(expected, K::Needs) {
        return Err(Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "the requirement does not match the trait declaration",
                actual.child(K::Needs).unwrap_or(actual).span(),
                "a different declared requirement",
            )
            .also(
                expected.child(K::Needs).unwrap_or(expected).span(),
                "the trait declares this requirement",
            )
            .help("use the declared requirement after substituting types and renaming parameters"),
        ));
    }
    if shape(actual, K::Gives) != shape(expected, K::Gives) {
        return Err(Box::new(Diagnostic::new(proverb_types::codes::MISMATCH,
            "the guarantee does not match the trait declaration",
            actual.child(K::Gives).unwrap_or(actual).span(),
            "a different declared guarantee")
            .also(expected.child(K::Gives).unwrap_or(expected).span(), "the trait declares this guarantee")
            .note("substitution and parameter renaming preserve the written operators and separate guarantee entries")
            .help("copy the trait's guarantee with its types and parameters substituted; expose stronger guarantees through a separate ordinary method")));
    }
    Ok(())
}

pub(super) fn body_statements(
    function: &proverb_core::FnDecl,
) -> impl Iterator<Item = &proverb_core::Stmt> {
    use proverb_core::Stmt;
    let mut pending = function.body.iter().collect::<Vec<_>>();
    std::iter::from_fn(move || {
        let statement = pending.pop()?;
        match statement {
            Stmt::Block(statements) => pending.extend(statements),
            Stmt::Ite(_, yes, no) => pending.extend([yes.as_ref(), no.as_ref()]),
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                pending.extend(arms.iter().map(|arm| &arm.body));
            }
            Stmt::Loop(_, body) => pending.push(body),
            _ => {}
        }
        Some(statement)
    })
}

/// Select concrete paths before specialization can change an output type's shape.
pub(super) fn call_ranges(
    function: &proverb_core::FnDecl,
    program: &proverb_core::Program,
    post: &mut proverb_core::TypedPostcondition,
) {
    use proverb_core::{Arg, Place, RVal, Stmt, Ty};
    let mut destinations = BTreeSet::new();
    let mut finals = BTreeSet::new();
    let mut types = function
        .params
        .iter()
        .map(|param| (param.name.as_str(), &param.ty))
        .collect::<HashMap<_, _>>();
    for statement in body_statements(function) {
        match statement {
            Stmt::Var(
                name,
                ty @ (Ty::Apply(..) | Ty::Named(_) | Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..)),
            ) => {
                types.insert(name.as_str(), ty);
            }
            Stmt::Assign(
                Place::Loc(name),
                RVal::Call(_, args, ..) | RVal::Instance(_, args, ..),
            ) => {
                destinations.insert(name.as_str());
                finals.extend(args.iter().filter_map(|arg| match arg {
                    Arg::Mut(Place::Loc(name)) => Some(name.as_str()),
                    _ => None,
                }));
            }
            _ => {}
        }
    }
    select_call_ranges(
        program,
        &types,
        destinations,
        &mut post.call_result_range_fields,
        &mut post.call_result_range_variants,
    );
    select_call_ranges(
        program,
        &types,
        finals,
        &mut post.call_final_range_fields,
        &mut post.call_final_range_variants,
    );
}

fn select_call_ranges(
    program: &proverb_core::Program,
    types: &HashMap<&str, &proverb_core::Ty>,
    places: BTreeSet<&str>,
    fields: &mut Vec<(String, Vec<Vec<u32>>)>,
    variants: &mut Vec<(String, proverb_core::EnumRangePaths)>,
) {
    use proverb_core::{Ty, runtime_model};
    fields.clear();
    variants.clear();
    for name in places {
        let Some(ty) = types.get(name) else { continue };
        match ty {
            Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..) => {
                fields.push((name.to_owned(), vec![vec![]]));
            }
            Ty::Named(_) | Ty::Apply(..) => {
                if let Some(positions) = runtime_model::enum_integer_fields(program, ty) {
                    variants.push((name.to_owned(), positions));
                } else {
                    let paths = runtime_model::record_integer_fields(program, ty);
                    if !paths.is_empty() {
                        fields.push((name.to_owned(), paths));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Runtime member calls refer to their declaration's contract, including when
/// a concrete implementation is selected. Check that declaration before using
/// the predicate, without depending on the implementation's body certificate.
pub(super) fn dependencies(
    checked: &Checked,
    names: &Names,
    program: &proverb_core::Program,
    target: Target,
    typed: &BTreeSet<u32>,
) -> BTreeSet<u32> {
    use proverb_core::{CallTarget, RVal, Stmt};
    let mut out = BTreeSet::new();
    let mut require = |trait_name: &str, member_name: &str| {
        if let Some((i, _)) = checked.sigs.fns.iter().enumerate().find(|(_, f)| {
            f.name == member_name
                && f.trait_owner
                    .is_some_and(|t| names.items.get(&t).is_some_and(|n| n == trait_name))
        }) && typed.contains(&(i as u32))
        {
            out.insert(i as u32);
        }
    };
    let function = target.definition(program);
    if let Target::Implementation(d, _) = target {
        require(&program.generics.impls[d].application.name, &function.name);
    }
    for statement in body_statements(function) {
        if let Stmt::Assign(_, RVal::Instance(CallTarget::Member(application, name, ..), ..)) =
            statement
        {
            require(&application.name, name);
        }
    }
    out
}

/// Remove only generated binder applications. Logical declarations remain
/// constants: this does not unfold helper bodies, compute arithmetic or turn
/// equivalence into exact source-contract equality.
pub(super) fn substitute_binders(term: &Term) -> Term {
    match term {
        Term::App { r#fn, arg } => {
            let f = substitute_binders(r#fn);
            let a = substitute_binders(arg);
            if let Term::Lam { body, .. } = f {
                substitute_binders(&traits::instantiate(&body, &[a], 0))
            } else {
                app(f, a)
            }
        }
        Term::Lam { domain, body } => lam(substitute_binders(domain), substitute_binders(body)),
        Term::Pi { domain, body } => pi(substitute_binders(domain), substitute_binders(body)),
        Term::LetE { value, body, .. } => {
            substitute_binders(&traits::instantiate(body, &[substitute_binders(value)], 0))
        }
        _ => term.clone(),
    }
}

pub(super) fn canonicalize(
    program: &proverb_core::Program,
    traits: &Traits,
    target: Target,
    function: &mut proverb_core::FnDecl,
    at: Node<'_>,
) -> Result<()> {
    let gives = at.child(K::Gives).unwrap_or(at);
    let Target::Implementation(owner, method) = target else {
        return Ok(());
    };
    let implementation = &program.generics.impls[owner];
    let member = &implementation.members[method];
    let declaration = program
        .generics
        .traits
        .iter()
        .find(|t| t.name == implementation.application.name)
        .ok_or_else(|| unsupported(at, "this implementation's trait contract"))?;
    let declared = declaration
        .members
        .iter()
        .find(|m| m.definition.name == member.definition.name)
        .ok_or_else(|| unsupported(at, "this implementation member's declaration"))?;
    let mut expected = proverb_core::generics::calls::member_at(
        declaration,
        &implementation.application,
        declared,
    );
    let rename = proverb_core::generics::substitute::Substitution {
        types: expected
            .parameters
            .iter()
            .zip(&member.parameters)
            .map(|(e, a)| (e.name.clone(), proverb_core::Ty::Param(a.name.clone())))
            .collect(),
        ..Default::default()
    };
    expected.definition = rename.function(&expected.definition);
    let mismatch = || {
        Box::new(Diagnostic::new(proverb_types::codes::MISMATCH,
        "the guarantee does not match the trait declaration", gives.span(),
        "a different declared guarantee")
        .note("substituting Self and renaming parameters must retain the declared contract's structure")
        .help("use the trait's declared guarantee; expose stronger guarantees through a separate ordinary method"))
    };
    let actual = function.typed_postcondition.as_ref().ok_or_else(mismatch)?;
    let expected = expected
        .definition
        .typed_postcondition
        .filter(|post| !post.body_only);
    if actual.body_only && expected.is_none() {
        return Ok(());
    }
    let Some(mut expected) = expected.filter(|_| !actual.body_only) else {
        return Err(mismatch());
    };
    let context = proverb_core::generics::calls::member_scope(
        &proverb_core::generics::declarations::impl_scope(implementation),
        member,
    );
    let scope = proverb_core::logical_witness::Scope::new(
        &program.generics.traits,
        &context.parameters,
        &context.bounds,
    )
    .map_err(|_| unsupported(at, "this implementation's proof scope"))?;
    let instantiate = |post: &proverb_core::TypedPostcondition, term: &Term| {
        let mut predicate = proverb_core::typed_postcondition::instantiated_predicate_in(
            program,
            &context.parameters,
            &context.bounds,
            post,
            term,
        )
        .map_err(|_| unsupported(at, "this instantiated trait predicate"))?;
        for _ in &scope.domains {
            let Term::Lam { body, .. } = predicate else {
                return Err(mismatch());
            };
            predicate = *body;
        }
        Ok(predicate)
    };
    // Resolve only compiler-built dictionary projections to their selected
    // source declarations. General definitional equality would also compute
    // arithmetic (for example 1+2 versus 2+1), weakening exact source contracts.
    let selections = implementation
        .logical_witness
        .as_ref()
        .and_then(|witness| {
            let mut arguments = implementation
                .parameters
                .iter()
                .map(|p| scope.models[&p.name].clone())
                .collect::<Vec<_>>();
            let snapshots = proverb_core::logical_witness::implementation_snapshot_parameters(
                program,
                declaration,
                implementation,
            );
            for parameter in snapshots {
                let term = scope.snapshots.get(&parameter.name)?;
                arguments.push(term.clone());
            }
            let mut seen = Vec::new();
            for bound in &implementation.bounds {
                if seen.contains(bound) {
                    continue;
                }
                seen.push(bound.clone());
                if let Some((_, term)) = scope.evidence.iter().find(|(a, _)| a == bound) {
                    arguments.push(term.clone());
                }
            }
            Some(traits.selected_members(&apps(witness.clone(), arguments)))
        })
        .unwrap_or_default();
    fn selected(term: Term, selections: &[(Term, Term)], depth: u32) -> Term {
        if let Some((_, member)) = selections
            .iter()
            .find(|(p, _)| traits::shifted(p, depth, 0) == term)
        {
            return traits::shifted(member, depth, 0);
        }
        match term {
            Term::App { r#fn, arg } => app(
                selected(*r#fn, selections, depth),
                selected(*arg, selections, depth),
            ),
            Term::Lam { domain, body } => lam(
                selected(*domain, selections, depth),
                selected(*body, selections, depth + 1),
            ),
            Term::Pi { domain, body } => pi(
                selected(*domain, selections, depth),
                selected(*body, selections, depth + 1),
            ),
            term => term,
        }
    }
    let same = |declared: &Term, supplied: &Term| -> Result<bool> {
        let lhs = instantiate(&expected, declared)?;
        let rhs = instantiate(actual, supplied)?;
        Ok(selected(substitute_binders(&lhs), &selections, 0)
            == selected(substitute_binders(&rhs), &selections, 0))
    };
    let same_requirement = match (&expected.requirement, &actual.requirement) {
        (Some(e), Some(a)) => same(e, a)?,
        (None, None) => true,
        _ => false,
    };
    if !same_requirement {
        return Err(Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "the requirement does not match the trait declaration",
                at.child(K::Needs).unwrap_or(at).span(),
                "a different declared requirement",
            )
            .help("use the trait's requirement with its types and parameters substituted"),
        ));
    }
    if !same(&expected.condition, &actual.condition)? {
        return Err(mismatch());
    }
    // Keep the declaration's public predicate unchanged. The private proof
    // gets exactly its own models and bounds and must still prove that predicate
    // over the independently derived body obligation.
    expected.proof = actual.proof.clone();
    expected.entry_range_parameters = actual.entry_range_parameters.clone();
    expected.entry_range_fields = actual.entry_range_fields.clone();
    expected.entry_range_variants = actual.entry_range_variants.clone();
    expected.entry_snapshot_groups = actual.entry_snapshot_groups.clone();
    expected.call_result_snapshot_types = actual.call_result_snapshot_types.clone();
    expected.known_snapshot_groups = actual.known_snapshot_groups.clone();
    expected.call_result_snapshots = actual.call_result_snapshots.clone();
    expected.call_result_snapshot_fields = actual.call_result_snapshot_fields.clone();
    expected.call_result_snapshot_variants = actual.call_result_snapshot_variants.clone();
    expected.call_final_snapshots = actual.call_final_snapshots.clone();
    expected.call_result_range_fields = actual.call_result_range_fields.clone();
    expected.call_result_range_variants = actual.call_result_range_variants.clone();
    expected.call_final_range_fields = actual.call_final_range_fields.clone();
    expected.call_final_range_variants = actual.call_final_range_variants.clone();
    expected.proof_arguments =
        Some(
            actual
                .proof_arguments
                .clone()
                .unwrap_or_else(|| proverb_core::ProofArguments {
                    models: actual.models.clone(),
                    snapshots: actual.snapshots.clone(),
                    evidence: actual.evidence.clone(),
                }),
        );
    function.typed_postcondition = Some(expected);
    Ok(())
}

fn without(term: &Term, depth: u32) -> Option<Term> {
    Some(match term {
        Term::Bound { index } if *index == depth => return None,
        Term::Bound { index } if *index > depth => Term::Bound { index: index - 1 },
        Term::App { r#fn, arg } => app(without(r#fn, depth)?, without(arg, depth)?),
        Term::Lam { domain, body } => lam(without(domain, depth)?, without(body, depth + 1)?),
        Term::Pi { domain, body } => pi(without(domain, depth)?, without(body, depth + 1)?),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(without(r#type, depth)?),
            value: Box::new(without(value, depth)?),
            body: Box::new(without(body, depth + 1)?),
        },
        _ => term.clone(),
    })
}

/// Remove a model parameter only when no later type or term mentions it.
/// This avoids demanding an aggregate model for a static contract that never
/// observes Self. Evidence/application identities remain explicit and unchanged.
pub(super) fn trim_unused_models(post: &mut proverb_core::TypedPostcondition) {
    // A requirement and a guarantee share one model telescope. A parameter
    // absent from the guarantee can still determine the caller's obligation.
    if post.requirement.is_some() {
        return;
    }
    fn prune(term: &Term, count: usize) -> (Term, Vec<bool>) {
        if count == 0 {
            return (term.clone(), vec![]);
        }
        let Term::Lam { domain, body } = term else {
            return (term.clone(), vec![true; count]);
        };
        let (body, rest) = prune(body, count - 1);
        let removed = without(&body, 0);
        let keep = removed.is_none();
        let term = removed.unwrap_or_else(|| lam((**domain).clone(), body));
        (term, std::iter::once(keep).chain(rest).collect())
    }
    let (condition, keep) = prune(&post.condition, post.models.len());
    if keep.iter().all(|x| *x) {
        return;
    }
    post.proof_arguments = Some(proverb_core::ProofArguments {
        models: post.models.clone(),
        snapshots: post.snapshots.clone(),
        evidence: post.evidence.clone(),
    });
    post.models = post
        .models
        .iter()
        .zip(keep)
        .filter(|(_, keep)| *keep)
        .map(|(ty, _)| ty.clone())
        .collect();
    post.condition = condition;
}

/// Trim a model only when neither the certificate nor its independently derived
/// obligation mentions it. The resulting declaration is checked again normally.
pub(super) fn trim_certificate_models(
    post: &mut proverb_core::TypedPostcondition,
    definition: &mut Definition,
) {
    fn prune(value: &Term, ty: &Term, count: usize) -> (Term, Term, Vec<bool>) {
        if count == 0 {
            return (value.clone(), ty.clone(), vec![]);
        }
        let (
            Term::Lam {
                domain: vd,
                body: vb,
            },
            Term::Pi {
                domain: td,
                body: tb,
            },
        ) = (value, ty)
        else {
            return (value.clone(), ty.clone(), vec![true; count]);
        };
        let (v, t, rest) = prune(vb, tb, count - 1);
        let (v, t, keep) = match (without(&v, 0), without(&t, 0)) {
            (Some(v), Some(t)) => (v, t, false),
            _ => (lam((**vd).clone(), v), pi((**td).clone(), t), true),
        };
        (v, t, std::iter::once(keep).chain(rest).collect())
    }
    let arguments = post
        .proof_arguments
        .clone()
        .unwrap_or_else(|| proverb_core::ProofArguments {
            models: post.models.clone(),
            snapshots: post.snapshots.clone(),
            evidence: post.evidence.clone(),
        });
    let (value, ty, keep) = prune(
        &definition.value,
        &definition.r#type,
        arguments.models.len(),
    );
    if keep.iter().all(|x| *x) {
        return;
    }
    post.proof_arguments = Some(proverb_core::ProofArguments {
        models: arguments
            .models
            .into_iter()
            .zip(keep)
            .filter(|(_, keep)| *keep)
            .map(|(t, _)| t)
            .collect(),
        evidence: arguments.evidence,
        snapshots: arguments.snapshots,
    });
    definition.value = value;
    definition.r#type = ty;
}
