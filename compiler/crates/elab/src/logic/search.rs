//! Small, proof-producing closure of declared facts. Conjunction elimination,
//! implication application and Boolean discrimination use ordinary kernel terms.
//! This is a candidate search, never an assumption or a separate acceptance rule.
use super::*;
use traits::shifted;

pub(super) fn spine(term: &Term) -> (&Term, Vec<&Term>) {
    let mut head = term;
    let mut arguments = vec![];
    while let Term::App { r#fn, arg } = head {
        arguments.push(arg.as_ref());
        head = r#fn;
    }
    arguments.reverse();
    (head, arguments)
}
fn bool_eq(left: Term, right: Term) -> Term {
    apps(cu("Eq", vec![1]), [c("Bool"), left, right])
}
fn truth(term: &Term) -> Option<bool> {
    match term {
        Term::Constant { name, levels } if levels.is_empty() => match name.as_str() {
            "Bool.false" => Some(false),
            "Bool.true" => Some(true),
            _ => None,
        },
        _ => None,
    }
}
fn uses_binder(term: &Term, depth: u32) -> bool {
    match term {
        Term::Bound { index } => *index == depth,
        Term::App { r#fn, arg } => uses_binder(r#fn, depth) || uses_binder(arg, depth),
        Term::Lam { domain, body } | Term::Pi { domain, body } => {
            uses_binder(domain, depth) || uses_binder(body, depth + 1)
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => {
            uses_binder(r#type, depth) || uses_binder(value, depth) || uses_binder(body, depth + 1)
        }
        _ => false,
    }
}
fn rigid_type_head(term: &Term) -> Option<(u8, u32)> {
    match term {
        Term::Pi { .. } => Some((0, 0)),
        Term::Sort { level } => Some((1, *level)),
        Term::Bound { index } => Some((2, *index)),
        _ => {
            let (Term::Constant { name, .. }, _) = spine(term) else {
                return None;
            };
            // Distinct fixed type constructors cannot convert to one another.
            // Do not compare their arguments: proof irrelevance may identify
            // different proofs inside the same constructor application.
            let tag = match name.as_str() {
                "Nat" => 10,
                "Bool" => 11,
                "True" => 12,
                "False" => 13,
                "And" => 14,
                "Or" => 15,
                "Eq" => 16,
                "Nat.le" => 17,
                "PSigma" => 18,
                _ => return None,
            };
            Some((tag, 0))
        }
    }
}
fn incompatible_types(a: &Term, b: &Term) -> bool {
    match (rigid_type_head(a), rigid_type_head(b)) {
        (Some(a), Some(b)) => a != b,
        // Applications can differ syntactically yet convert, notably when
        // they receive different proofs of the same proposition. Leave these
        // to the kernel rather than treating unequal syntax as nonconversion.
        _ => false,
    }
}
/// A proof of unequal Boolean constructors gives False by transporting True
/// through a family that distinguishes the two constructors.
fn discriminate(left_true: bool, proof: Term) -> Term {
    let left = c(if left_true { "Bool.true" } else { "Bool.false" });
    let right = c(if left_true { "Bool.false" } else { "Bool.true" });
    let family = lam(
        c("Bool"),
        apps(
            cu("Bool.rec", vec![1]),
            [
                lam(c("Bool"), Term::Sort { level: 0 }),
                c(if left_true { "False" } else { "True" }),
                c(if left_true { "True" } else { "False" }),
                Term::Bound { index: 0 },
            ],
        ),
    );
    let motive = lam(
        c("Bool"),
        lam(
            bool_eq(left.clone(), Term::Bound { index: 0 }),
            app(family, Term::Bound { index: 1 }),
        ),
    );
    apps(
        cu("Eq.rec", vec![0, 1]),
        [c("Bool"), left, motive, c("True.intro"), right, proof],
    )
}

/// Expose a Boolean discriminator through first projections of two constructed
/// pairs. Transport the observed tag along the original equation, so the
/// kernel independently checks every projection and the contradiction.
fn distinct_pair_tags(ty: &Term, left: &Term, right: &Term, proof: &Term) -> Option<Term> {
    fn observe(left: &Term, right: &Term, value: Term) -> Option<(bool, Term)> {
        if let (Some(a), Some(b)) = (truth(left), truth(right)) {
            return (a != b).then_some((a, value));
        }
        let (head, args) = spine(left);
        let (other, fields) = spine(right);
        let (Term::Constant { name, levels }, [domain, family, first, _], [_, _, next, _]) =
            (head, args.as_slice(), fields.as_slice())
        else {
            return None;
        };
        if name != "PSigma.mk" || other != head {
            return None;
        }
        let projected = apps(
            cu("PSigma.fst", levels.clone()),
            [shifted(domain, 2, 0), shifted(family, 2, 0), value],
        );
        observe(first, next, projected)
    }
    let (tag, observed) = observe(left, right, Term::Bound { index: 1 })?;
    let literal = c(if tag { "Bool.true" } else { "Bool.false" });
    let motive = lam(
        ty.clone(),
        lam(
            apps(
                cu("Eq", vec![1]),
                [
                    shifted(ty, 1, 0),
                    shifted(left, 1, 0),
                    Term::Bound { index: 0 },
                ],
            ),
            bool_eq(literal.clone(), observed),
        ),
    );
    let same_tag = apps(cu("Eq.refl", vec![1]), [c("Bool"), literal]);
    let unequal = apps(
        cu("Eq.rec", vec![0, 1]),
        [
            ty.clone(),
            left.clone(),
            motive,
            same_tag,
            right.clone(),
            proof.clone(),
        ],
    );
    Some(discriminate(tag, unequal))
}

/// Find a field observer whose result distinguishes the requested payload
/// values. For a dependent Boolean tag the other arm returns the known
/// fallback, keeping the observer total on every possible enum value.
fn payload_observer(
    left: &Term,
    right: &Term,
    target: &Term,
    initial: &Term,
    selected: &Term,
) -> Option<Term> {
    if left == initial && right == selected {
        return Some(lam(target.clone(), Term::Bound { index: 0 }));
    }
    let (head, args) = spine(left);
    let (other, fields) = spine(right);
    let (Term::Constant { name, levels }, [domain, family, first, tail], [_, _, next, rest]) =
        (head, args.as_slice(), fields.as_slice())
    else {
        return None;
    };
    if name != "PSigma.mk" || levels != &[1, 1] || head != other {
        return None;
    }
    let pair = apps(
        cu("PSigma", levels.clone()),
        [(*domain).clone(), (*family).clone()],
    );
    let project = |name| {
        apps(
            cu(name, levels.clone()),
            [
                shifted(domain, 1, 0),
                shifted(family, 1, 0),
                Term::Bound { index: 0 },
            ],
        )
    };
    if let Some(inner) = payload_observer(first, next, target, initial, selected) {
        return Some(lam(pair, app(shifted(&inner, 1, 0), project("PSigma.fst"))));
    }
    let inner = payload_observer(tail, rest, target, initial, selected)?;
    let Term::Lam { body, .. } = family else {
        return None;
    };
    if !uses_binder(body, 0) {
        return Some(lam(pair, app(shifted(&inner, 1, 0), project("PSigma.snd"))));
    }
    let tag = truth(first)?;
    if truth(next) != Some(tag) {
        return None;
    }
    let opposite = c(if tag { "Bool.false" } else { "Bool.true" });
    let fallback = lam(app((*family).clone(), opposite), shifted(initial, 1, 0));
    let (no, yes) = if tag {
        (fallback, inner)
    } else {
        (inner, fallback)
    };
    let motive = lam(
        c("Bool"),
        pi(
            app(shifted(family, 1, 0), Term::Bound { index: 0 }),
            shifted(target, 2, 0),
        ),
    );
    Some(lam(
        pair,
        apps(
            cu("Bool.rec", vec![1]),
            [
                shifted(&motive, 1, 0),
                shifted(&no, 1, 0),
                shifted(&yes, 1, 0),
                project("PSigma.fst"),
                project("PSigma.snd"),
            ],
        ),
    ))
}

fn payload_equation(
    ty: &Term,
    left: &Term,
    right: &Term,
    proof: &Term,
    goal: &Term,
) -> Option<Term> {
    let (head, args) = spine(goal);
    let (Term::Constant { name, levels }, [target, a, b]) = (head, args.as_slice()) else {
        return None;
    };
    if name != "Eq" || levels != &[1] {
        return None;
    }
    for (initial, selected, reverse) in [(a, b, false), (b, a, true)] {
        let Some(observer) = payload_observer(left, right, target, initial, selected) else {
            continue;
        };
        let observed = app(shifted(&observer, 2, 0), Term::Bound { index: 1 });
        let original = shifted(initial, 2, 0);
        let (a, b) = if reverse {
            (observed, original)
        } else {
            (original, observed)
        };
        let motive = lam(
            ty.clone(),
            lam(
                apps(
                    cu("Eq", vec![1]),
                    [
                        shifted(ty, 1, 0),
                        shifted(left, 1, 0),
                        Term::Bound { index: 0 },
                    ],
                ),
                apps(cu("Eq", vec![1]), [shifted(target, 2, 0), a, b]),
            ),
        );
        let refl = apps(
            cu("Eq.refl", vec![1]),
            [(*target).clone(), (**initial).clone()],
        );
        return Some(apps(
            cu("Eq.rec", vec![0, 1]),
            [
                ty.clone(),
                left.clone(),
                motive,
                refl,
                right.clone(),
                proof.clone(),
            ],
        ));
    }
    None
}

/// Prove x <= x + d by induction, then specialize d to y - x. For closed
/// numerals the kernel checks x + (y - x) = y by computation. The proof has
/// the same shape for every numerical gap.
pub(super) fn numeral_order(left: &Term, right: &Term) -> Option<Term> {
    fn numeral(value: &Term) -> bool {
        matches!(value, Term::Nat { .. })
            || matches!(value, Term::App { r#fn, arg }
                if **r#fn == c("Nat.succ") && matches!(arg.as_ref(), Term::Nat { .. }))
    }
    if !numeral(left) || !numeral(right) || left == right {
        return None;
    }
    let bound = |index| Term::Bound { index };
    let add = |offset| apps(c("Nat.add"), [left.clone(), offset]);
    let le = |end| apps(c("Nat.le"), [left.clone(), end]);
    let motive = lam(c("Nat"), le(add(bound(0))));
    let step = lam(
        c("Nat"),
        lam(
            le(add(bound(0))),
            apps(c("Nat.le.step"), [left.clone(), add(bound(1)), bound(0)]),
        ),
    );
    Some(apps(
        cu("Nat.rec", vec![0]),
        [
            motive,
            app(c("Nat.le.refl"), left.clone()),
            step,
            apps(c("Nat.sub"), [right.clone(), left.clone()]),
        ],
    ))
}

/// Nat's checked recursor derives `n + 1 <= m -> n <= m`.
/// This is an ordinary proof term, not an arithmetic acceptance shortcut.
fn weaken_natural_order() -> Term {
    let b = |index| Term::Bound { index };
    let le = |left, right| apps(c("Nat.le"), [left, right]);
    let succ = |n| app(c("Nat.succ"), n);
    lam(
        c("Nat"),
        lam(
            c("Nat"),
            lam(
                le(succ(b(1)), b(0)),
                apps(
                    c("Nat.le.rec"),
                    [
                        succ(b(2)),
                        lam(c("Nat"), lam(le(succ(b(3)), b(0)), le(b(4), b(1)))),
                        apps(c("Nat.le.step"), [b(2), b(2), app(c("Nat.le.refl"), b(2))]),
                        lam(
                            c("Nat"),
                            lam(
                                le(succ(b(3)), b(0)),
                                lam(le(b(4), b(1)), apps(c("Nat.le.step"), [b(5), b(2), b(0)])),
                            ),
                        ),
                        b(1),
                        b(0),
                    ],
                ),
            ),
        ),
    )
}

impl Context<'_> {
    /// Explicit computation proposes constructors from the reduced goal.
    /// It uses definitional conversion and active rewrites, without searching
    /// hypotheses or opening an opaque source definition.
    pub(super) fn compute_proof(&mut self, goal: &Term) -> Option<Term> {
        let (reduced, _) = self.rewrite_steps(goal)?;
        let candidate = self.compute_reduced(&reduced)?;
        self.convert(candidate, goal)
    }

    fn compute_reduced(&mut self, goal: &Term) -> Option<Term> {
        let (head, arguments) = spine(goal);
        let Term::Constant { name, levels } = head else {
            return None;
        };
        let candidate = match (name.as_str(), arguments.as_slice()) {
            ("True", []) => c("True.intro"),
            ("Eq", [model, left, _]) => apps(
                cu("Eq.refl", levels.clone()),
                [(*model).clone(), (*left).clone()],
            ),
            ("Nat.le", [left, right]) if left == right => app(c("Nat.le.refl"), (*left).clone()),
            ("Nat.le", [left, right]) => numeral_order(left, right)?,
            ("And", [left, right]) => apps(
                c("And.intro"),
                [
                    (*left).clone(),
                    (*right).clone(),
                    self.compute_reduced(left)?,
                    self.compute_reduced(right)?,
                ],
            ),
            ("Or", [left, right]) => {
                let (ctor, proof) = if let Some(proof) = self.compute_reduced(left) {
                    ("Or.inl", proof)
                } else {
                    ("Or.inr", self.compute_reduced(right)?)
                };
                apps(c(ctor), [(*left).clone(), (*right).clone(), proof])
            }
            _ => return None,
        };
        self.check(candidate.clone(), goal.clone())
            .then_some(candidate)
    }

    /// Rigid type heads cannot become definitionally equal by conversion.
    /// With active rewrites, retain the ordinary transport path instead.
    pub(super) fn possible_bound_candidate(&self, value: &Term, goal: &Term) -> bool {
        if !self.rewrites.is_empty() {
            return true;
        }
        let Term::Bound { index } = value else {
            return true;
        };
        let Some(position) = self.parameters.len().checked_sub(*index as usize + 1) else {
            return false;
        };
        let ty = runtime::substitute_binders(&shifted(&self.parameters[position].1, index + 1, 0));
        !incompatible_types(&ty, goal)
    }
    pub(super) fn fact_type(&mut self, value: &Term) -> Option<Term> {
        // Parameter types are already checked in their preceding telescope.
        // Reuse them instead of reinferring a closed lambda for every fact.
        if let Term::Bound { index } = value {
            let position = self.parameters.len().checked_sub(*index as usize + 1)?;
            return Some(runtime::substitute_binders(&shifted(
                &self.parameters[position].1,
                index + 1,
                0,
            )));
        }
        let checked = self
            .environment
            .infer(self.close(value.clone(), true))
            .ok()?;
        let mut ty = checked.type_();
        for _ in &self.parameters {
            let Term::Pi { body, .. } = ty else {
                return None;
            };
            ty = body;
        }
        Some(runtime::substitute_binders(ty))
    }

    fn weakened_order_parts(&mut self, ty: &Term, goal_key: &Term) -> Option<(Term, Term, Term)> {
        if self.rewrites.is_empty() && rigid_type_head(goal_key).is_some_and(|head| head != (17, 0))
        {
            return None;
        }
        fn parts(ty: &Term) -> Option<(Term, Term)> {
            let (Term::Constant { name, levels }, args) = spine(ty) else {
                return None;
            };
            if name != "Nat.le" || !levels.is_empty() {
                return None;
            }
            let [left, right] = args.as_slice() else {
                return None;
            };
            let (Term::Constant { name, levels }, args) = spine(left) else {
                return None;
            };
            if name != "Nat.succ" || !levels.is_empty() {
                return None;
            }
            let [smaller] = args.as_slice() else {
                return None;
            };
            Some(((*smaller).clone(), (*right).clone()))
        }
        let (left, right, strict) = if let Some((left, right)) = parts(ty) {
            (left, right, ty.clone())
        } else {
            let normalized = self.rewrite_steps(ty)?.0;
            let (left, right) = parts(&normalized)?;
            (left, right, normalized)
        };
        let weak = apps(c("Nat.le"), [left.clone(), right.clone()]);
        let weak_key = self.rewrite_steps(&weak)?.0;
        if incompatible_types(&weak_key, goal_key) {
            return None;
        }
        Some((left, right, strict))
    }
    fn weaken_order_fact(
        &mut self,
        proof: Term,
        ty: &Term,
        goal: &Term,
        goal_key: &Term,
    ) -> Option<Term> {
        let (left, right, strict) = self.weakened_order_parts(ty, goal_key)?;
        let proof = self.convert(proof, &strict)?;
        self.convert(apps(weaken_natural_order(), [left, right, proof]), goal)
    }

    pub(super) fn proof_from_facts(&mut self, goal: &Term, candidates: &[Term]) -> Option<Term> {
        let mut facts = candidates
            .iter()
            .filter_map(|term| self.fact_type(term).map(|ty| (term.clone(), ty)))
            .collect::<Vec<_>>();
        if let Some(proof) = self.proof_closure(goal, &mut facts, 0) {
            return Some(proof);
        }
        if self.join_rewrites.is_empty() {
            return None;
        }
        // Only after ordinary fact search fails, add checked alternative views.
        // Originals retain their vocabulary for projection and implication.
        let original_count = facts.len();
        for index in 0..original_count {
            let (value, ty) = facts[index].clone();
            if let Some((value, changed)) = self.join_fact(value, ty.clone())
                && changed != ty
            {
                if let Some(proof) = self.convert(value.clone(), goal) {
                    return Some(proof);
                }
                facts.push((value, changed));
            }
        }
        if facts.len() == original_count {
            return None;
        }
        self.proof_closure(goal, &mut facts, original_count)
    }
    /// A failed comparison supplies a negation under its Boolean guard.
    /// Apply such an implication only to proof facts already in scope. Each
    /// application removes a binder, and the kernel checks the resulting term.
    fn contradiction_from_premises(
        &mut self,
        function: &Term,
        ty: &Term,
        facts: &[(Term, Term)],
        keys: &[Option<Term>],
        goal: &Term,
    ) -> Option<Term> {
        let mut conclusion = ty;
        while let Term::Pi { body, .. } = conclusion {
            conclusion = body;
        }
        if !matches!(conclusion, Term::Constant { name, levels } if name == "False" && levels.is_empty())
        {
            return None;
        }
        let mut applied = function.clone();
        let mut remaining = ty.clone();
        while let Term::Pi { domain, body } = remaining {
            if uses_binder(&body, 0) {
                return None;
            }
            let key = self.rewrite_steps(&domain)?.0;
            let (proof, _) = facts
                .iter()
                .zip(keys)
                .find_map(|(fact, k)| (k.as_ref() == Some(&key)).then_some(fact))?;
            if !self.check((*domain).clone(), Term::Sort { level: 0 }) {
                return None;
            }
            let argument = self.convert(proof.clone(), &domain)?;
            remaining = traits::instantiate(&body, std::slice::from_ref(&argument), 0);
            applied = app(applied, argument);
        }
        self.convert(
            apps(cu("False.elim", vec![0]), [goal.clone(), applied]),
            goal,
        )
    }
    fn assemble_premise(
        &mut self,
        goal: &Term,
        facts: &[(Term, Term)],
        keys: &[Option<Term>],
    ) -> Option<Term> {
        let key = self.rewrite_steps(goal)?.0;
        if let Some(((proof, _), _)) = facts
            .iter()
            .zip(keys)
            .find(|(_, old)| old.as_ref() == Some(&key))
            && let Some(result) = self.convert(proof.clone(), goal)
        {
            return Some(result);
        }
        for ((proof, _), old_key) in facts.iter().zip(keys) {
            if old_key
                .as_ref()
                .is_none_or(|old| !incompatible_types(old, &key))
                && let Some(result) = self.convert(proof.clone(), goal)
            {
                return Some(result);
            }
        }
        let (Term::Constant { name, levels }, arguments) = spine(&key) else {
            return None;
        };
        let [left, right] = arguments.as_slice() else {
            return None;
        };
        if !levels.is_empty() {
            return None;
        }
        let candidate = match name.as_str() {
            "And" => apps(
                c("And.intro"),
                [
                    (*left).clone(),
                    (*right).clone(),
                    self.assemble_premise(left, facts, keys)?,
                    self.assemble_premise(right, facts, keys)?,
                ],
            ),
            "Nat.le" => numeral_order(left, right)?,
            _ => return None,
        };
        self.convert(candidate, goal)
    }

    fn proof_closure(
        &mut self,
        goal: &Term,
        facts: &mut Vec<(Term, Term)>,
        mut at: usize,
    ) -> Option<Term> {
        // Each projection removes one And constructor from a finite fact type.
        while at < facts.len() {
            let (proof, ty) = facts[at].clone();
            // A constructor equality can make an enum range recursor reduce
            // to a conjunction. Expose its head before projecting the facts
            // of the selected variant, which can contain several ranges.
            let ty = if matches!(spine(&ty).0, Term::Constant { name, .. } if name == "Bool.rec") {
                self.reduce_proof_type(&ty).unwrap_or(ty)
            } else {
                ty
            };
            let (head, arguments) = spine(&ty);
            if let (Term::Constant { name, levels }, [left, right]) = (head, arguments.as_slice())
                && name == "And"
                && levels.is_empty()
            {
                for (projection, part) in [("And.left", *left), ("And.right", *right)] {
                    let value = apps(
                        c(projection),
                        [(*left).clone(), (*right).clone(), proof.clone()],
                    );
                    if let Some(answer) = self.convert(value.clone(), goal) {
                        return Some(answer);
                    }
                    facts.push((value, part.clone()));
                }
            }
            at += 1;
        }
        // Apply a declared implication to an established premise. More involved
        // chains can be written explicitly; no speculative fact is retained.
        // Normalize each key once, including the explicitly active rewrites.
        // Failed candidate selection is not a judgement; selected applications
        // still undergo full conversion. Avoid a whole-context check for every
        // irrelevant function/fact pair.
        let goal_key = self.rewrite_steps(goal)?.0;
        let fact_keys = facts
            .iter()
            .map(|(_, ty)| self.rewrite_steps(ty).map(|r| r.0))
            .collect::<Vec<_>>();
        for (function, ty) in facts.iter() {
            if let Term::Pi { domain, body } = ty {
                let implication = !uses_binder(body, 0);
                if implication {
                    let result = traits::instantiate(body, &[c("True.intro")], 0);
                    if incompatible_types(&self.rewrite_steps(&result)?.0, &goal_key)
                        && self.weakened_order_parts(&result, &goal_key).is_none()
                    {
                        continue;
                    }
                }
                let domain_key = self.rewrite_steps(domain)?.0;
                // Snapshot contracts can depend on a conjunction of physical
                // ranges witnessed by separate entry and output facts.
                if matches!(spine(&domain_key).0, Term::Constant { name, .. } if name == "And")
                    && let Some(argument) = self.assemble_premise(domain, facts, &fact_keys)
                    && let Some(answer) = self.convert(app(function.clone(), argument), goal)
                {
                    return Some(answer);
                }
                if !fact_keys.iter().any(|key| {
                    key.as_ref()
                        .is_none_or(|key| !incompatible_types(key, &domain_key))
                }) || !self.check((**domain).clone(), Term::Sort { level: 0 })
                {
                    continue;
                }
                // Instantiating a premise such as the truth of literal true
                // needs only reflexivity. The complete application is checked.
                let (head, parts) = spine(&domain_key);
                if let (Term::Constant { name, levels }, [model, left, right]) =
                    (head, parts.as_slice())
                    && implication
                    && name == "Eq"
                    && left == right
                {
                    let reflexivity = apps(
                        cu("Eq.refl", levels.clone()),
                        [(*model).clone(), (*left).clone()],
                    );
                    if let Some(argument) = self.convert(reflexivity, domain)
                        && let Some(answer) = self.convert(app(function.clone(), argument), goal)
                    {
                        return Some(answer);
                    }
                }
                for ((proof, _), key) in facts.iter().zip(&fact_keys) {
                    if key
                        .as_ref()
                        .is_some_and(|key| incompatible_types(key, &domain_key))
                    {
                        continue;
                    }
                    if let Some(argument) = self.convert(proof.clone(), domain) {
                        let result_type =
                            traits::instantiate(body, std::slice::from_ref(&argument), 0);
                        let value = app(function.clone(), argument);
                        if let Some(answer) = self.convert(value.clone(), goal).or_else(|| {
                            self.weaken_order_fact(value, &result_type, goal, &goal_key)
                        }) {
                            return Some(answer);
                        }
                    }
                }
            }
        }
        let mut equations = vec![];
        for (proof, ty) in facts.iter() {
            if let Some(answer) =
                self.contradiction_from_premises(proof, ty, facts, &fact_keys, goal)
            {
                return Some(answer);
            }
            if let Some(answer) = self.weaken_order_fact(proof.clone(), ty, goal, &goal_key) {
                return Some(answer);
            }
            let (head, args) = spine(ty);
            if let (Term::Constant { name, levels }, [ty, left, right]) = (head, args.as_slice())
                && name == "Eq"
                && levels == &[1]
            {
                if **ty == c("Bool") {
                    equations.push(((*left).clone(), (*right).clone(), proof.clone()));
                } else if let Some(term) = payload_equation(ty, left, right, proof, &goal_key)
                    && let Some(answer) = self.convert(term, goal)
                {
                    return Some(answer);
                } else if let Some(impossible) = distinct_pair_tags(ty, left, right, proof)
                    && let Some(answer) = self.convert(
                        apps(cu("False.elim", vec![0]), [goal.clone(), impossible]),
                        goal,
                    )
                {
                    return Some(answer);
                }
            }
        }
        for (left, right, proof) in &equations {
            if let (Some(a), Some(b)) = (truth(left), truth(right))
                && a != b
            {
                let value = apps(
                    cu("False.elim", vec![0]),
                    [goal.clone(), discriminate(a, proof.clone())],
                );
                if let Some(answer) = self.convert(value, goal) {
                    return Some(answer);
                }
            }
            for (other_left, other_right, other_proof) in &equations {
                if left != other_left {
                    continue;
                }
                if let (Some(a), Some(b)) = (truth(right), truth(other_right))
                    && a != b
                {
                    // From x = a and x = b obtain a = b, retaining both proofs.
                    let motive = lam(
                        c("Bool"),
                        lam(
                            bool_eq(shifted(left, 1, 0), Term::Bound { index: 0 }),
                            bool_eq(Term::Bound { index: 1 }, shifted(other_right, 2, 0)),
                        ),
                    );
                    let contradiction = apps(
                        cu("Eq.rec", vec![0, 1]),
                        [
                            c("Bool"),
                            left.clone(),
                            motive,
                            other_proof.clone(),
                            right.clone(),
                            proof.clone(),
                        ],
                    );
                    let value = apps(
                        cu("False.elim", vec![0]),
                        [goal.clone(), discriminate(a, contradiction)],
                    );
                    if let Some(answer) = self.convert(value, goal) {
                        return Some(answer);
                    }
                }
            }
        }
        None
    }
}
