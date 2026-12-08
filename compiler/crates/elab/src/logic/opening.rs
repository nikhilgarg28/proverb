//! Explicit body access and local proof transport. Equation construction lives
//! in the untrusted core helper; only checked equalities enter this scope.
use super::*;
use search::spine;
use std::collections::HashSet;
use traits::shifted;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Rewrite {
    pub(super) left: Term,
    pub(super) right: Term,
    pub(super) ty: Term,
    pub(super) equation: Term,
    pub(super) level: u32,
    pub(super) parameters: usize,
}

fn eq(level: u32, ty: Term, left: Term, right: Term) -> Term {
    apps(cu("Eq", vec![level]), [ty, left, right])
}

fn callee_name(target: Node<'_>) -> Option<Node<'_>> {
    match target.kind() {
        K::QualifiedExpr => target.child(K::Ident),
        K::PathExpr => target
            .children()
            .filter(|node| node.kind() == K::PathSeg)
            .last()
            .and_then(|segment| segment.child(K::Ident)),
        _ => None,
    }
}

/// Proof-valued bodies already have checked opaque definitions. Generate
/// their explicit unfolding equations only when an opening can name them.
/// Deferred member resolution conservatively retains every matching member.
pub(super) fn requested_equations(resolved: &Resolved, checked: &Checked) -> HashSet<FnId> {
    let mut requests = HashSet::new();
    let mut members = BTreeSet::new();
    for (index, file) in resolved.world.files.iter().enumerate() {
        if !file.text.contains("unfold") {
            continue;
        }
        let file_id = FileId(index as u32);
        for opening in file
            .parsed
            .tree
            .all()
            .filter(|node| node.kind() == K::UnfoldExpr)
        {
            let Ok(call) = one(opening) else { continue };
            if call.kind() != K::CallExpr {
                continue;
            }
            let Some(name) = children(call)
                .into_iter()
                .find(|node| node.kind() != K::Args)
                .and_then(callee_name)
            else {
                continue;
            };
            if let Some(Def::Item(item)) = resolved_at(resolved, file_id, name.index())
                && let Some(&function) = checked.sigs.fn_of_item.get(&item)
            {
                requests.insert(function);
            } else {
                members.insert(name.text(&file.text));
            }
        }
    }
    if !members.is_empty() {
        requests.extend(checked.sigs.fns.iter().enumerate().filter_map(|(i, f)| {
            (f.logic && members.contains(f.name.as_str())).then_some(FnId(i as u32))
        }));
    }
    requests
}

/// A rewrite compares the same needle at every expression at a given binder
/// depth. Borrow the original and lift it only once per deeper scope.
struct LiftedNeedle<'a> {
    original: &'a Term,
    lifted: Vec<Term>,
}

impl<'a> LiftedNeedle<'a> {
    fn new(original: &'a Term) -> Self {
        Self {
            original,
            lifted: Vec::new(),
        }
    }

    fn at(&mut self, depth: u32) -> &Term {
        if depth == 0 {
            return self.original;
        }
        while self.lifted.len() < depth as usize {
            self.lifted
                .push(shifted(self.original, self.lifted.len() as u32 + 1, 0));
        }
        &self.lifted[depth as usize - 1]
    }
}

/// Exact captured applications, lifted under every intervening binder. This
/// does not normalize or open other source names while looking for a match.
fn replace(term: &Term, needle: &Term, value: &Term) -> Term {
    fn visit(term: &Term, needle: &mut LiftedNeedle<'_>, value: &Term, depth: u32) -> Term {
        if term == needle.at(depth) {
            return shifted(value, depth, 0);
        }
        match term {
            Term::App { r#fn, arg } => app(
                visit(r#fn, needle, value, depth),
                visit(arg, needle, value, depth),
            ),
            Term::Lam { domain, body } => lam(
                visit(domain, needle, value, depth),
                visit(body, needle, value, depth + 1),
            ),
            Term::Pi { domain, body } => pi(
                visit(domain, needle, value, depth),
                visit(body, needle, value, depth + 1),
            ),
            Term::LetE {
                r#type,
                value: v,
                body,
            } => Term::LetE {
                r#type: Box::new(visit(r#type, needle, value, depth)),
                value: Box::new(visit(v, needle, value, depth)),
                body: Box::new(visit(body, needle, value, depth + 1)),
            },
            _ => term.clone(),
        }
    }

    visit(term, &mut LiftedNeedle::new(needle), value, 0)
}

/// Most source comparison terms are already compact applications of opaque
/// names to variables. Do not ask the kernel to re-infer their whole telescope
/// when there is no remaining primitive computation. Beta/let is handled first.
fn needs_computation(term: &Term) -> bool {
    if matches!(term,Term::Constant { name, .. } if name == "Nat.zero") {
        return true;
    }
    if let Term::App { .. } = term {
        let (head, args) = spine(term);
        if let Term::Constant { name, .. } = head {
            match name.as_str() {
                "Nat.add" | "Nat.sub" | "Nat.mul" | "Nat.pred" | "Nat.succ" | "Nat.rec"
                | "Nat.le.rec" | "Int.rec" | "Bool.rec" | "Eq.rec" | "And.left" | "And.right" => {
                    return true;
                }
                "PSigma.fst" | "PSigma.snd"
                    if args.get(2).is_some_and(|arg| {
                        matches!(spine(arg).0,
                        Term::Constant { name, .. } if name == "PSigma.mk")
                    }) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    match term {
        Term::App { r#fn, arg } => needs_computation(r#fn) || needs_computation(arg),
        Term::Lam { domain, body } | Term::Pi { domain, body } => {
            needs_computation(domain) || needs_computation(body)
        }
        Term::LetE { .. } => true,
        _ => false,
    }
}

fn contains(term: &Term, needle: &Term) -> bool {
    fn visit(term: &Term, needle: &mut LiftedNeedle<'_>, depth: u32) -> bool {
        if term == needle.at(depth) {
            return true;
        }
        match term {
            Term::App { r#fn, arg } => visit(r#fn, needle, depth) || visit(arg, needle, depth),
            Term::Lam { domain, body } | Term::Pi { domain, body } => {
                visit(domain, needle, depth) || visit(body, needle, depth + 1)
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => {
                visit(r#type, needle, depth)
                    || visit(value, needle, depth)
                    || visit(body, needle, depth + 1)
            }
            _ => false,
        }
    }

    visit(term, &mut LiftedNeedle::new(needle), 0)
}

impl Rewrite {
    fn lift(&self, parameters: usize) -> Self {
        let by = (parameters - self.parameters) as u32;
        Self {
            left: shifted(&self.left, by, 0),
            right: shifted(&self.right, by, 0),
            ty: shifted(&self.ty, by, 0),
            equation: shifted(&self.equation, by, 0),
            level: self.level,
            parameters,
        }
    }
    /// Eq.rec over `left = right` with motive `P(b) -> P(left)` transports
    /// a result of the opened type back to its original opaque type. Its base
    /// case is identity; no equality is assumed by the transport builder.
    fn fold(&self, goal: &Term, proof: Term, sort: u32) -> Term {
        self.fold_generalized(goal, goal, &[], proof, sort)
    }

    fn fold_generalized(
        &self,
        goal: &Term,
        generalized: &Term,
        arguments: &[Term],
        proof: Term,
        sort: u32,
    ) -> Term {
        let variable = Term::Bound { index: 1 };
        let original = shifted(goal, 2, 0);
        let changed = replace(
            &shifted(generalized, 2, 0),
            &shifted(&self.left, 2, 0),
            &variable,
        );
        let motive = lam(
            self.ty.clone(),
            lam(
                eq(
                    self.level,
                    shifted(&self.ty, 1, 0),
                    shifted(&self.left, 1, 0),
                    Term::Bound { index: 0 },
                ),
                pi(changed, shifted(&original, 1, 0)),
            ),
        );
        app(
            apps(
                cu("Eq.rec", vec![sort, self.level]),
                [
                    self.ty.clone(),
                    self.left.clone(),
                    motive,
                    lam(
                        generalized.clone(),
                        apps(
                            Term::Bound { index: 0 },
                            arguments.iter().map(|term| shifted(term, 1, 0)),
                        ),
                    ),
                    self.right.clone(),
                    self.equation.clone(),
                ],
            ),
            proof,
        )
    }
    pub(super) fn rewrite(&self, ty: &Term, value: Term, sort: u32) -> Term {
        let motive = lam(
            self.ty.clone(),
            lam(
                eq(
                    self.level,
                    shifted(&self.ty, 1, 0),
                    shifted(&self.left, 1, 0),
                    Term::Bound { index: 0 },
                ),
                replace(
                    &shifted(ty, 2, 0),
                    &shifted(&self.left, 2, 0),
                    &Term::Bound { index: 1 },
                ),
            ),
        );
        apps(
            cu("Eq.rec", vec![sort, self.level]),
            [
                self.ty.clone(),
                self.left.clone(),
                motive,
                value,
                self.right.clone(),
                self.equation.clone(),
            ],
        )
    }
}

fn generalize_proofs(goal: &Term, proofs: &[(Term, Term)]) -> Term {
    let bind = |term: &Term, count: usize| {
        let mut body = shifted(term, count as u32, 0);
        for (position, (proof, _)) in proofs.iter().take(count).enumerate() {
            let variable = Term::Bound {
                index: (count - 1 - position) as u32,
            };
            body = replace(&body, &shifted(proof, count as u32, 0), &variable);
        }
        body
    };
    let mut result = bind(goal, proofs.len());
    for (position, (_, proposition)) in proofs.iter().enumerate().rev() {
        result = pi(bind(proposition, position), result);
    }
    result
}

impl Context<'_> {
    fn inferred(&mut self, term: Term) -> Option<Term> {
        let checked = self.environment.infer(self.close(term, true)).ok()?;
        let mut ty = checked.type_();
        for _ in &self.parameters {
            let Term::Pi { body, .. } = ty else {
                return None;
            };
            ty = body;
        }
        Some(ty.clone())
    }
    pub(super) fn convert(&mut self, value: Term, expected: &Term) -> Option<Term> {
        if self.check(value.clone(), expected.clone()) {
            return Some(value);
        }
        let actual = runtime::substitute_binders(&self.inferred(value.clone())?);
        let Term::Sort { level: sort } = self.inferred(actual.clone())? else {
            return None;
        };
        let mut value = value;
        let (_, rewrites) = self.rewrite_steps(&actual)?;
        for (o, original) in rewrites {
            value = o.rewrite(&original, value, sort);
        }
        let (goal, folds) = self.rewrite_steps(expected)?;
        if !self.check(value.clone(), goal) {
            return None;
        }
        for (o, original) in folds.into_iter().rev() {
            value = o.fold(&original, value, sort);
        }
        self.check(value.clone(), expected.clone()).then_some(value)
    }
    fn denied(&self, at: Node<'_>, reason: &str, owner: Option<FnId>) -> Box<Diagnostic> {
        let world = &self.resolved.world;
        let mut d = Diagnostic::new(codes::UNFOLD_ACCESS,
            format!("cannot open `{}` here", at.text(self.text)), at.span(), reason)
            .note(format!("this proof is in module `{}`", world.module(world.file(self.file).module).shown()))
            .help("use a declared lemma, or put this proof in an implementation and module allowed to open the body");
        if let Some(owner) = owner {
            let f = &self.checked.sigs.fns[owner.0 as usize];
            let file = world.file(f.file);
            d = d.related(
                &proverb_syntax::Source::new(&file.path, &file.text),
                f.name_span,
                format!(
                    "`{}` is defined in module `{}`",
                    f.name,
                    world.module(file.module).shown()
                ),
            );
        }
        Box::new(d)
    }
    pub(super) fn unfold(&mut self, at: Node<'_>) -> Result<Term> {
        let target = children(at).into_iter().find(|n| n.kind() != K::Args);
        if at.kind() != K::CallExpr
            || !target.is_some_and(|n| matches!(n.kind(), K::PathExpr | K::QualifiedExpr))
        {
            return Err(self.denied(at, "an opening must name one logical declaration", None));
        }
        let target = target.unwrap();
        let token = callee_name(target);
        if token.is_some_and(|t| {
            matches!(
                resolved_at(self.resolved, self.file, t.index()),
                Some(Def::Local(_))
            )
        }) {
            return Err(self.denied(
                at,
                "a local function value is an indirect call, even when its value is known",
                None,
            ));
        }
        let call = self.expr(at)?;
        self.infer(call.clone(), at)?; // ordinary argument checking comes first
        let (head, arguments) = spine(&call);
        let Term::Constant { name, levels } = head else {
            return Err(self.denied(at, "this call has no selected supplied definition", None));
        };
        let task = self.traits.tasks.values().find(|t| t.name == *name);
        let Some(task) = task else {
            return Err(self.denied(
                at,
                "abstract evidence does not expose a supplied body",
                None,
            ));
        };
        let Some(id) = task.function else {
            return Err(self.denied(at, "this is not a logical function definition", None));
        };
        let f = &self.checked.sigs.fns[id.0 as usize];
        if !f.logic
            || !levels.is_empty()
            || task.default_for.is_some()
            || f.trait_owner.is_some() && f.owner.is_none()
        {
            return Err(self.denied(
                at,
                "an inherited trait default has no openable body",
                Some(id),
            ));
        }
        let world = &self.resolved.world;
        if !crate::logical_access::descendant(
            world,
            world.file(f.file).module,
            world.file(self.file).module,
        ) {
            return Err(self.denied(
                at,
                "the proof's module is neither the defining module nor a descendant",
                Some(id),
            ));
        }
        if let Some(owner) = f.owner
            && !self.scope().and_then(|f| f.owner).is_some_and(|i| {
                let caller = crate::logical_access::constructor(
                    self.checked,
                    self.checked.sigs.impls[i.0 as usize].self_ty,
                );
                let owner = crate::logical_access::constructor(
                    self.checked,
                    self.checked.sigs.impls[owner.0 as usize].self_ty,
                );
                owner.is_some()
                    && crate::logical_access::permits(
                        world,
                        crate::logical_access::Context {
                            module: world.file(self.file).module,
                            receiver: caller,
                        },
                        crate::logical_access::Context {
                            module: world.file(f.file).module,
                            receiver: owner,
                        },
                    )
            })
        {
            return Err(self.denied(
                at,
                "opening a member requires an implementation of the same receiver constructor",
                Some(id),
            ));
        }
        let equation = apps(
            c(&unfold::equation_name(name)),
            arguments.into_iter().cloned(),
        );
        let equation_type = self.infer(equation.clone(), at).map_err(|_| {
            self.denied(
                at,
                "the complete checked definition equation is unavailable",
                Some(id),
            )
        })?;
        let (head, parts) = spine(&equation_type);
        let (Term::Constant { name, levels }, [_, left, _]) = (head, parts.as_slice()) else {
            return Err(self.denied(at, "supply all arguments of the logical call", Some(id)));
        };
        if name != "Eq" || levels.len() != 1 || **left != call {
            return Err(self.denied(
                at,
                "the checked equation does not match this exact application",
                Some(id),
            ));
        }
        Ok(equation)
    }
    pub(super) fn comparison_form(&mut self, term: &Term) -> Option<Term> {
        let compact = runtime::substitute_binders(term);
        if !needs_computation(&compact) {
            return Some(compact);
        }
        self.environment
            .normalize_opaque_in_context(self.parameters.iter().map(|(_, ty)| ty), &compact)
            .ok()
    }
    pub(super) fn add_rewrite(&mut self, statement: Node<'_>) -> Result<(Term, Term)> {
        let parts = children(statement);
        let [left, right, rest @ ..] = parts.as_slice() else {
            return Err(unsupported(statement, "this rewrite"));
        };
        let left_term = self.expr(*left)?;
        let ty = self.infer(left_term.clone(), *left)?;
        let right_term = self.logical_value(*right, &ty, *left)?;
        let Term::Sort { level } = self.infer(ty.clone(), *left)? else {
            return Err(self.mismatch(*left));
        };
        let expected = eq(level, ty.clone(), left_term.clone(), right_term.clone());
        let equation = match rest {
            [proof] => self.logical_value(*proof, &expected, statement)?,
            [] => self.proof(&expected).ok_or_else(|| {
                Box::new(codes::logical_proof(
                    statement.span(),
                    statement.text(self.text),
                    statement.span(),
                ))
            })?,
            _ => return Err(unsupported(statement, "this rewrite proof")),
        };
        let left_term = self
            .comparison_form(&left_term)
            .ok_or_else(|| self.mismatch(*left))?;
        let right_term = self
            .comparison_form(&right_term)
            .ok_or_else(|| self.mismatch(*right))?;
        if contains(&right_term, &left_term) {
            return Err(Box::new(
                Diagnostic::new(
                    codes::PROOF_NOT_FOUND,
                    "a rewrite's replacement contains the term being replaced",
                    right.span(),
                    "this replacement would reintroduce the original term",
                )
                .also(left.span(), "the term being replaced")
                .help("use an equation whose right side does not contain its left side"),
            ));
        }
        self.rewrites.push(Rewrite {
            left: left_term,
            right: right_term,
            ty,
            equation: equation.clone(),
            level,
            parameters: self.parameters.len(),
        });
        Ok((expected, equation))
    }
    pub(super) fn rewrite_steps(&mut self, goal: &Term) -> Option<(Term, Vec<(Rewrite, Term)>)> {
        self.rewrite_steps_with_join(goal, false)
    }
    fn rewrite_steps_with_join(
        &mut self,
        goal: &Term,
        include_join: bool,
    ) -> Option<(Term, Vec<(Rewrite, Term)>)> {
        self.rewrite_steps_selected(goal, true, include_join)
    }
    fn rewrite_steps_selected(
        &mut self,
        goal: &Term,
        include_source: bool,
        include_join: bool,
    ) -> Option<(Term, Vec<(Rewrite, Term)>)> {
        let mut rewritten = self.comparison_form(goal)?;
        let mut steps = vec![];
        // logic.rewrite.compare: apply each active exact-term rule once, in
        // source order. Do not search for a fixed point or reorder rules.
        for rewrite in self
            .rewrites
            .iter()
            .filter(|_| include_source)
            .chain(self.join_rewrites.iter().filter(|_| include_join))
        {
            let rewrite = rewrite.lift(self.parameters.len());
            let next = replace(&rewritten, &rewrite.left, &rewrite.right);
            if next != rewritten {
                steps.push((rewrite, rewritten));
                rewritten = next;
            }
        }
        Some((self.comparison_form(&rewritten)?, steps))
    }
    /// Transport an existing fact through checked generated value equations.
    /// This exposes the meaning of a control guard after Boolean case analysis;
    /// it never adds a fact or opens an opaque source body.
    pub(super) fn join_fact(&mut self, value: Term, ty: Term) -> Option<(Term, Term)> {
        // This fallback interprets Boolean control premises. Ordinary source
        // facts and comparison implications keep their captured vocabulary.
        let (head, args) = spine(&ty);
        if self.join_rewrites.is_empty()
            || head != &cu("Eq", vec![1])
            || !args.first().is_some_and(|&model| model == &c("Bool"))
        {
            return Some((value, ty));
        }
        let (changed, steps) = self.rewrite_steps_selected(&ty, false, true)?;
        if steps.is_empty() {
            return Some((value, ty));
        }
        let Term::Sort { level } = self.inferred(ty)? else {
            return None;
        };
        let mut value = value;
        for (rule, original) in steps {
            value = rule.rewrite(&original, value, level);
        }
        self.check(value.clone(), changed.clone())
            .then_some((value, changed))
    }

    /// Specialize a visible proof at one constructor of an erased snapshot
    /// conversion. The generated equality scopes the transported fact to
    /// this arm, and the kernel checks the transported proposition.
    pub(super) fn snapshot_branch_fact(&mut self, proof: Term, rule: &Rewrite) -> Option<Term> {
        let ty = self.fact_type(&proof)?;
        let ty = self.comparison_form(&ty)?;
        let changed = replace(&ty, &rule.left, &rule.right);
        if ty == changed || !self.check(ty.clone(), Term::Sort { level: 0 }) {
            return None;
        }
        let value = rule.rewrite(&ty, proof, 0);
        self.check(value.clone(), changed).then_some(value)
    }
    pub(super) fn proof_rewritten(&mut self, goal: &Term) -> Option<Term> {
        // Source rewrite order is observable. Try it alone first; compiler
        // join equations may help search only after those exact source steps.
        self.proof_rewritten_with_join(goal, false).or_else(|| {
            (!self.join_rewrites.is_empty())
                .then(|| self.proof_rewritten_with_join(goal, true))
                .flatten()
        })
    }

    /// An exact source rewrite of a snapshot field may change the type of
    /// a proof stored beside it. Generalize that proof while changing the
    /// field, then reapply the original witness in the reflexive case.
    pub(super) fn rewrite_snapshot_proof(&mut self, goal: &Term) -> Option<Term> {
        if self.rewrites.is_empty() {
            return None;
        }
        let (head, arguments) = spine(goal);
        let [model, left, right] = arguments.as_slice() else {
            return None;
        };
        if !matches!(head, Term::Constant { name, .. } if name == "Eq")
            || left == right
            || !matches!(spine(model).0, Term::Constant { name, .. } if name == "PSigma")
        {
            return None;
        }
        let mut rewritten = self.comparison_form(goal)?;
        let visible = self.visible_proof_parameters();
        let mut steps = Vec::new();
        for entry in self.rewrites.clone() {
            let rule = entry.lift(self.parameters.len());
            let replaced = replace(&rewritten, &rule.left, &rule.right);
            if replaced == rewritten {
                continue;
            }
            let mut proofs = Vec::<(Term, Term)>::new();
            for position in 0..self.parameters.len() {
                let index = (self.parameters.len() - 1 - position) as u32;
                let local = Term::Bound { index };
                if !visible.contains(&local) || !contains(&rewritten, &local) {
                    continue;
                }
                let proposition =
                    self.comparison_form(&shifted(&self.parameters[position].1, index + 1, 0))?;
                if (contains(&proposition, &rule.left)
                    || proofs
                        .iter()
                        .any(|(other, _)| contains(&proposition, other)))
                    && self.check(proposition.clone(), Term::Sort { level: 0 })
                {
                    proofs.push((local, proposition));
                }
            }
            let (generalized, arguments, next) = if proofs.is_empty() {
                (rewritten.clone(), Vec::new(), replaced)
            } else {
                let generalized = generalize_proofs(&rewritten, &proofs);
                let next = replace(&generalized, &rule.left, &rule.right);
                (
                    generalized,
                    proofs.into_iter().map(|(value, _)| value).collect(),
                    next,
                )
            };
            steps.push((rule, rewritten, generalized, arguments));
            rewritten = next;
        }
        if steps
            .iter()
            .all(|(_, _, _, arguments)| arguments.is_empty())
        {
            return None;
        }
        let mut domains = Vec::new();
        let mut conclusion = &rewritten;
        while let Term::Pi { domain, body } = conclusion {
            domains.push((**domain).clone());
            conclusion = body;
        }
        let (Term::Constant { name, levels }, parts) = spine(conclusion) else {
            return None;
        };
        let [model, left, _] = parts.as_slice() else {
            return None;
        };
        if name != "Eq" {
            return None;
        }
        let mut proof = apps(
            cu("Eq.refl", levels.clone()),
            [(*model).clone(), (*left).clone()],
        );
        for domain in domains.into_iter().rev() {
            proof = lam(domain, proof);
        }
        if !self.check(proof.clone(), rewritten) {
            return None;
        }
        for (rule, goal, generalized, arguments) in steps.into_iter().rev() {
            proof = rule.fold_generalized(&goal, &generalized, &arguments, proof, 0);
        }
        self.check(proof.clone(), goal.clone()).then_some(proof)
    }
    fn proof_rewritten_with_join(&mut self, goal: &Term, include_join: bool) -> Option<Term> {
        let (rewritten, steps) = self.rewrite_steps_with_join(goal, include_join)?;
        if steps.is_empty() {
            return None;
        }
        let saved = std::mem::take(&mut self.rewrites);
        let equations = std::mem::take(&mut self.join_rewrites);
        let proof = self.proof(&rewritten);
        self.rewrites = saved;
        self.join_rewrites = equations;
        let mut proof = proof?;
        for (opening, original) in steps.into_iter().rev() {
            proof = opening.fold(&original, proof, 0);
        }
        self.check(proof.clone(), goal.clone()).then_some(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrite_only_matches_the_captured_application_under_a_let() {
        let outer = Term::Bound { index: 0 };
        let outer_under_let = Term::Bound { index: 1 };
        let needle = app(c("Nat.succ"), outer.clone());
        let local = needle.clone();
        let opened = Term::LetE {
            r#type: Box::new(c("Nat")),
            value: Box::new(needle.clone()),
            body: Box::new(apps(
                c("Nat.add"),
                [local.clone(), app(c("Nat.succ"), outer_under_let.clone())],
            )),
        };
        let expected = Term::LetE {
            r#type: Box::new(c("Nat")),
            value: Box::new(outer.clone()),
            body: Box::new(apps(c("Nat.add"), [local, outer_under_let])),
        };

        assert!(contains(&opened, &needle));
        assert_eq!(replace(&opened, &needle, &outer), expected);
        assert!(!contains(&expected, &needle));
    }
}
