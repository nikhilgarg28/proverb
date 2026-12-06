//! Checked compilation of finite proposition arms. Each declaration exports an
//! opaque predicate, introductions and a proof-only eliminator together. Only
//! the kernel checking that bundle sees the curried representation of its arms.
use super::*;
use proverb_resolve::ItemId;
use proverb_types::codes::{MISMATCH, NOT_EXHAUSTIVE, WRONG_COUNT};
use traits::shifted;
mod recursive;

pub(super) fn family_name(id: ItemId) -> String {
    format!("$source proposition {}", id.0)
}
fn constructor_name(id: ItemId, arm: usize) -> String {
    format!("{} arm {arm}", family_name(id))
}
fn eliminator_name(id: ItemId) -> String {
    format!("{} cases", family_name(id))
}
fn bound(index: usize) -> Term {
    Term::Bound {
        index: index as u32,
    }
}
fn quantify(domains: &[Term], body: Term, lambda: bool) -> Term {
    domains.iter().rev().fold(body, |body, domain| {
        if lambda {
            lam(domain.clone(), body)
        } else {
            pi(domain.clone(), body)
        }
    })
}
fn applied_family(id: ItemId, params: usize, inner: usize) -> Term {
    apps(
        c(&family_name(id)),
        (inner..inner + params).rev().map(bound),
    )
}
fn spine(mut term: &Term) -> (&Term, Vec<Term>) {
    let mut arguments = vec![];
    while let Term::App { r#fn, arg } = term {
        arguments.push((**arg).clone());
        term = r#fn;
    }
    arguments.reverse();
    (term, arguments)
}

struct Arm {
    domains: Vec<Term>,
    condition: Term,
}
impl Arm {
    /// Under the declaration parameters and a fresh goal, quantify over
    /// witnesses and evidence, with the witnesses in scope for the condition.
    fn handler(&self) -> Term {
        let n = self.domains.len();
        let ty = pi(shifted(&self.condition, 1, n as u32), bound(n + 1));
        self.domains
            .iter()
            .enumerate()
            .rev()
            .fold(ty, |ty, (i, domain)| pi(shifted(domain, 1, i as u32), ty))
    }
}

fn bind_parameters(cx: &mut Context<'_>, list: Option<Node<'_>>) -> Result<Vec<Term>> {
    let mut domains = vec![];
    for param in list.map(children).unwrap_or_default() {
        let token = param
            .child(K::Ident)
            .ok_or_else(|| unsupported(param, "this proposition parameter"))?;
        let annotation = one(param)?;
        let ty = cx.ty(annotation)?;
        if !matches!(
            cx.infer(ty.clone(), annotation)?,
            Term::Sort { level: 0 | 1 }
        ) {
            return Err(unsupported(
                annotation,
                "a proposition parameter outside the represented logical universes",
            ));
        }
        cx.remember_model(token.index(), Some(annotation), None);
        cx.parameters.push((token.index(), ty.clone()));
        domains.push(ty);
    }
    Ok(domains)
}

/// The first represented type parameters are pure logical carriers. Bounds
/// outside this fragment need actual evidence and cannot disappear into Type.
fn bind_carriers(cx: &mut Context<'_>, decl: Node<'_>) -> Result<Vec<Term>> {
    let mut domains = vec![];
    for parameter in decl.child(K::Generics).map(children).unwrap_or_default() {
        let mut logical = false;
        let mut copy = false;
        for bound in parameter.child(K::Bounds).map(children).unwrap_or_default() {
            let token = bound
                .child(K::PathType)
                .and_then(|p| p.child(K::PathSeg))
                .filter(|s| s.child(K::GenericArgs).is_none() && s.child(K::ValueArgs).is_none())
                .and_then(|s| s.child(K::Ident));
            let Some(Def::Builtin(index)) =
                token.and_then(|t| resolved_at(cx.resolved, cx.file, t.index()))
            else {
                return Err(unsupported(bound, "this proposition type requirement"));
            };
            if bound.child(K::Question).is_some() || bound.child(K::Bang).is_some() {
                return Err(unsupported(
                    bound,
                    "a relaxed or negative proposition type requirement",
                ));
            }
            match proverb_resolve::names::BUILTIN[index as usize].0 {
                "Logical" => logical = true,
                "Copy" => copy = true,
                "Discard" => {}
                _ => return Err(unsupported(bound, "this proposition type requirement")),
            }
        }
        if parameter.kind() != K::GenericParam
            || parameter.child(K::Eq).is_some()
            || !logical
            || !copy
        {
            return Err(unsupported(
                parameter,
                "a proposition type parameter without Logical and Copy bounds",
            ));
        }
        let token = parameter
            .child(K::Ident)
            .ok_or_else(|| unsupported(parameter, "this proposition type parameter"))?;
        let ty = Term::Sort { level: 1 };
        cx.parameters.push((token.index(), ty.clone()));
        domains.push(ty);
    }
    Ok(domains)
}

pub(super) fn declaration(
    cx: &mut Context<'_>,
    id: ItemId,
    decl: Node<'_>,
) -> Result<Vec<Definition>> {
    if cx.resolved.world.is_std_item(id, "lifetime", "Dead") {
        if decl.child(K::LBrace).is_some() || decl.child(K::Generics).is_some() {
            return Err(unsupported(
                decl,
                "a definition of the sealed lifetime proposition",
            ));
        }
        let parameters = bind_parameters(cx, decl.child(K::Params))?;
        let [key] = parameters.as_slice() else {
            return Err(unsupported(decl, "a lifetime proposition without one key"));
        };
        let admitted = cx.names.logical_types.iter().any(|(&item, name)| {
            cx.resolved.world.is_std_item(item, "lifetime", "Lifetime") && *key == c(name)
        });
        if !admitted {
            return Err(unsupported(
                decl,
                "a death proposition over a type other than Lifetime",
            ));
        }
        // This is an opaque kernel type family. No introduction or case
        // eliminator is exported; End supplies evidence as a resource action.
        return Ok(vec![Definition {
            name: family_name(id),
            r#type: pi(key.clone(), Term::Sort { level: 0 }),
            value: lam(key.clone(), c("True")),
            opaque_body: true,
        }]);
    }
    if decl.child(K::LBrace).is_none() {
        return Err(unsupported(decl, "this incomplete proposition declaration"));
    }
    let mut params = bind_carriers(cx, decl)?;
    params.extend(bind_parameters(cx, decl.child(K::Params))?);
    let family_type = quantify(&params, Term::Sort { level: 0 }, false);
    let file = cx.resolved.world.file(cx.file);
    let recursive = cx.resolved.files[cx.file.0 as usize].uses.iter().any(|u| {
        if u.def != Def::Item(id) {
            return false;
        }
        let span = file.parsed.tree.node(u.at).span();
        span.start >= decl.span().start && span.end <= decl.span().end
    });
    if recursive {
        cx.recursive_proposition = Some((id, params.len()));
        cx.parameters.push((u32::MAX, family_type.clone()));
    }
    let mut arms = vec![];
    for arm in decl.children().filter(|n| n.kind() == K::PropCtor) {
        let domains = bind_parameters(cx, arm.child(K::Params))?;
        let body = arm
            .child(K::Block)
            .ok_or_else(|| unsupported(arm, "a proposition arm without a condition"))?;
        let condition = cx.logical_value(body, &Term::Sort { level: 0 }, body)?;
        if recursive {
            recursive::check_arm(cx, id, arm, body, &domains, &condition, params.len())?;
        }
        arms.push(Arm { domains, condition });
        cx.parameters
            .truncate(params.len() + usize::from(recursive));
    }

    if recursive {
        return recursive::definitions(cx, id, &params, &family_type, &arms, decl);
    }
    let prop = Term::Sort { level: 0 };
    let handlers: Vec<_> = arms
        .iter()
        .enumerate()
        .map(|(i, a)| shifted(&a.handler(), i as u32, 0))
        .collect();
    let cases = quantify(&handlers, bound(arms.len()), false);
    let representation = pi(prop.clone(), cases.clone());
    let family_level = match cx.environment.infer(family_type.clone()) {
        Ok(check) => match check.type_() {
            Term::Sort { level } => *level,
            _ => return Err(cx.mismatch(decl)),
        },
        Err(_) => return Err(cx.mismatch(decl)),
    };
    let mut fields = vec![(
        Definition {
            name: family_name(id),
            r#type: family_type,
            value: quantify(&params, representation, true),
            opaque_body: false,
        },
        family_level,
    )];
    for (i, arm) in arms.iter().enumerate() {
        // Every condition and handler was checked above. An unused
        // introduction need not duplicate the full case telescope.
        if !cx.traits.proposition_constructors.contains(&(id, i as u32)) {
            continue;
        }
        let n = arm.domains.len();
        let mut telescope = params.clone();
        telescope.extend(arm.domains.iter().cloned());
        telescope.push(arm.condition.clone());
        let body = apps(
            bound(arms.len() - 1 - i),
            (0..=n).rev().map(|j| bound(arms.len() + 1 + j)),
        );
        // Bind the goal and all handlers below the actual witnesses and proof.
        // They still describe the declaration's parameters, not those witnesses.
        let lifted = handlers
            .iter()
            .enumerate()
            .map(|(j, h)| shifted(h, (n + 1) as u32, (j + 1) as u32))
            .collect::<Vec<_>>();
        let value = lam(prop.clone(), quantify(&lifted, body, true));
        fields.push((
            Definition {
                name: constructor_name(id, i),
                r#type: quantify(&telescope, applied_family(id, params.len(), n + 1), false),
                value: quantify(&telescope, value, true),
                opaque_body: false,
            },
            0,
        ));
    }
    // Cases takes an opaque proof and returns a proof of the supplied goal.
    // There is no motive into Type, even for a proposition with one arm.
    let scrutinee = applied_family(id, params.len(), 1);
    let rest = shifted(&cases, 1, 0);
    let mut telescope = params;
    telescope.push(prop);
    telescope.push(scrutinee);
    let lifted = handlers
        .iter()
        .enumerate()
        .map(|(i, h)| shifted(h, 1, i as u32))
        .collect::<Vec<_>>();
    let run = apps(
        app(bound(arms.len()), bound(arms.len() + 1)),
        (0..arms.len()).rev().map(bound),
    );
    fields.push((
        Definition {
            name: eliminator_name(id),
            r#type: quantify(&telescope, rest, false),
            value: quantify(&telescope, quantify(&lifted, run, true), true),
            opaque_body: false,
        },
        0,
    ));
    Ok(proverb_core::proof_kernel::seal::definitions(
        format!("{} bundle", family_name(id)),
        &fields,
    ))
}

impl Context<'_> {
    pub(super) fn proposition_path(
        &mut self,
        path: Node<'_>,
        segment: Node<'_>,
        id: ItemId,
    ) -> Result<Term> {
        let item = self.resolved.world.item(id);
        let decl = self
            .resolved
            .world
            .file(item.file)
            .parsed
            .tree
            .node(item.node);
        let arity = decl.child(K::Generics).map_or(0, |g| children(g).len());
        let args = segment
            .child(K::GenericArgs)
            .map(children)
            .unwrap_or_default();
        if args.len() != arity {
            return Err(Box::new(Diagnostic::new(
                WRONG_COUNT,
                format!("`{}` requires {arity} type arguments", item.name),
                path.span(),
                format!("{} type arguments supplied", args.len()),
            )));
        }
        let mut term = match self.recursive_proposition {
            Some((owner, position)) if owner == id => bound(self.parameters.len() - 1 - position),
            _ => c(&family_name(id)),
        };
        for arg in args {
            if arg.kind() == K::PathType
                && let Some(token) = arg
                    .children()
                    .filter(|s| s.kind() == K::PathSeg)
                    .last()
                    .and_then(|s| s.child(K::Ident))
                && matches!(resolved_at(self.resolved, self.file, token.index()),
                    Some(Def::Builtin(index)) if proverb_resolve::names::BUILTIN[index as usize].1 == "prim")
            {
                return Err(unsupported(
                    arg,
                    "a runtime type argument to a Logical proposition parameter",
                ));
            }
            let ty = self.ty(arg)?;
            if self.infer(ty.clone(), arg)? != (Term::Sort { level: 1 }) {
                return Err(self.mismatch(arg));
            }
            term = app(term, ty);
        }
        for argument in path.child(K::ValueArgs).map(children).unwrap_or_default() {
            let Term::Pi { domain, .. } = self.infer(term.clone(), argument)? else {
                return Err(self.mismatch(argument));
            };
            let actual = self.logical_value(argument, &domain, path)?;
            term = app(term, actual);
        }
        Ok(term)
    }

    fn prop_application(&self, ty: &Term) -> Option<(ItemId, Vec<Term>)> {
        let (head, args) = spine(ty);
        let Term::Constant { name, levels } = head else {
            return None;
        };
        if !levels.is_empty() {
            return None;
        }
        let id = ItemId(name.strip_prefix("$source proposition ")?.parse().ok()?);
        (self.resolved.world.items.get(id.0 as usize)?.kind == proverb_resolve::ItemKind::Prop)
            .then_some((id, args))
    }

    pub(super) fn proposition_constructor(
        &mut self,
        expression: Node<'_>,
        expected: &Term,
    ) -> Result<Term> {
        let (id, parameters) = self.prop_application(expected).ok_or_else(|| {
            unsupported(
                expression,
                "a proof constructor without its expected proposition type",
            )
        })?;
        let head = children(expression)
            .into_iter()
            .next()
            .ok_or_else(|| unsupported(expression, "this proof constructor"))?;
        let (path, witnesses) = if head.kind() == K::CallExpr {
            (
                children(head)
                    .into_iter()
                    .find(|c| c.kind() != K::Args)
                    .ok_or_else(|| unsupported(head, "this proof constructor"))?,
                head.child(K::Args).map(children).unwrap_or_default(),
            )
        } else {
            (head, vec![])
        };
        let token = path
            .children()
            .filter(|c| c.kind() == K::PathSeg)
            .last()
            .and_then(|s| s.child(K::Ident));
        let Some(Def::Variant(owner, arm)) =
            token.and_then(|t| resolved_at(self.resolved, self.file, t.index()))
        else {
            return Err(unsupported(path, "this proof constructor name"));
        };
        if owner != id {
            return Err(self.mismatch(path));
        }
        if path
            .children()
            .any(|p| p.child(K::GenericArgs).is_some() || p.child(K::ValueArgs).is_some())
        {
            return Err(unsupported(
                path,
                "explicit type or index arguments on a proof constructor",
            ));
        }
        let item = self.resolved.world.item(id);
        let tree = &self.resolved.world.file(item.file).parsed.tree;
        let arm_node = tree
            .node(item.node)
            .children()
            .filter(|n| n.kind() == K::PropCtor)
            .nth(arm as usize)
            .ok_or_else(|| unsupported(path, "this proof constructor declaration"))?;
        let count = arm_node.child(K::Params).map_or(0, |p| children(p).len());
        if witnesses.len() != count {
            return Err(Box::new(Diagnostic::new(
                WRONG_COUNT,
                format!("this proof constructor requires {count} witnesses"),
                head.span(),
                format!("{} witnesses supplied", witnesses.len()),
            )));
        }
        let mut value = apps(c(&constructor_name(id, arm as usize)), parameters);
        for witness in witnesses {
            let Term::Pi { domain, .. } = self.infer(value.clone(), witness)? else {
                return Err(self.mismatch(witness));
            };
            let witness = self.logical_value(witness, &domain, head)?;
            value = app(value, witness);
        }
        let Term::Pi { domain, .. } = self.infer(value.clone(), head)? else {
            return Err(self.mismatch(head));
        };
        let proof = if let Some(arguments) = expression.child(K::Args) {
            match children(arguments).as_slice() {
                [proof] => self.logical_value(*proof, &domain, expression)?,
                [left, right] => {
                    let (head, parts) = spine(&domain);
                    let [a, b] = parts.as_slice() else {
                        return Err(self.mismatch(arguments));
                    };
                    if head != &c("And") {
                        return Err(self.mismatch(arguments));
                    }
                    let first = self.logical_value(*left, a, expression)?;
                    let second = self.logical_value(*right, b, expression)?;
                    apps(c("And.intro"), [a.clone(), b.clone(), first, second])
                }
                _ => return Err(unsupported(arguments, "this constructor evidence list")),
            }
        } else if let Some(name) = expression.child(K::Ident) {
            let Some(Def::Local(local)) = resolved_at(self.resolved, self.file, name.index())
            else {
                return Err(unsupported(name, "this proof name"));
            };
            let proof = if let Some((_, value, depth)) = self
                .local_values
                .iter()
                .rev()
                .find(|(decl, _, _)| *decl == local.decl)
            {
                shifted(value, (self.parameters.len() - depth) as u32, 0)
            } else {
                let position = self
                    .parameters
                    .iter()
                    .rev()
                    .position(|(decl, _)| *decl == local.decl)
                    .ok_or_else(|| unsupported(name, "this proof binding"))?;
                bound(position)
            };
            self.convert(proof, &domain)
                .ok_or_else(|| self.mismatch(name))?
        } else if let Some(hole) = expression.child(K::Underscore) {
            self.proof(&domain).ok_or_else(|| {
                let file = self.resolved.world.file(item.file);
                let condition = arm_node.child(K::Block).unwrap_or(arm_node);
                Box::new(
                    Diagnostic::new(
                        codes::PROOF_NOT_FOUND,
                        format!("cannot prove the condition of `{}`", path.text(self.text)),
                        hole.span(),
                        "the condition must hold for these witnesses",
                    )
                    .related(
                        &proverb_syntax::Source::new(&file.path, &file.text),
                        condition.span(),
                        "this is the constructor's condition",
                    )
                    .help("give a proof of the condition, or choose witnesses for which it holds"),
                )
            })?
        } else {
            return Err(unsupported(expression, "this constructor condition proof"));
        };
        self.convert(app(value, proof), expected)
            .ok_or_else(|| self.mismatch(expression))
    }

    pub(super) fn try_proposition_match(
        &mut self,
        node: Node<'_>,
        source: Node<'_>,
        expected: Option<&Term>,
    ) -> Result<Option<Term>> {
        // Enum model matches have their own representation. Avoid inferring
        // their scrutinee twice unless the source actually names proof arms.
        if self.model_value_receiver(source).is_some()
            && !node.children().any(|n| n.child(K::WitnessPat).is_some())
        {
            return Ok(None);
        }
        let value = self.expr(source)?;
        if node.child(K::MatchArm).is_none() && self.check(value.clone(), c("False")) {
            let goal = expected.ok_or_else(|| {
                unsupported(
                    node,
                    "an empty logical match without a declared result type",
                )
            })?;
            let Term::Sort { level } = self.infer(goal.clone(), node)? else {
                return Err(self.mismatch(node));
            };
            return Ok(Some(apps(
                cu("False.elim", vec![level]),
                [goal.clone(), value],
            )));
        }
        let ty = self.infer(value.clone(), source)?;
        let Some((id, parameters)) = self.prop_application(&ty) else {
            return Ok(None);
        };
        let goal = expected.ok_or_else(|| {
            unsupported(node, "a proof match without its expected proposition type")
        })?;
        if !self.check(goal.clone(), Term::Sort { level: 0 }) {
            return Err(Box::new(Diagnostic::new(
                MISMATCH,
                "a match on a proof must produce a proof",
                node.span(),
                "this result is a value",
            )));
        }
        let item = self.resolved.world.item(id);
        let declaration = self
            .resolved
            .world
            .file(item.file)
            .parsed
            .tree
            .node(item.node);
        let counts: Vec<_> = declaration
            .children()
            .filter(|n| n.kind() == K::PropCtor)
            .map(|n| n.child(K::Params).map_or(0, |p| children(p).len()))
            .collect();
        let mut arms = vec![None; counts.len()];
        for arm in node.children().filter(|n| n.kind() == K::MatchArm) {
            let parts = children(arm);
            let [pattern, body] = parts.as_slice() else {
                return Err(unsupported(arm, "this guarded proof match arm"));
            };
            let (index, bindings) = self.proposition_pattern(*pattern, id, &counts)?;
            let slot = &mut arms[index];
            if slot.is_some() {
                return Err(unsupported(*pattern, "an overlapping proof match arm"));
            }
            *slot = Some((*body, *pattern, bindings));
        }
        if let Some(missing) = arms.iter().position(Option::is_none) {
            return Err(Box::new(Diagnostic::new(
                NOT_EXHAUSTIVE,
                format!(
                    "the proof match on `{}` has no arm for `{}`",
                    item.name, item.variants[missing].0
                ),
                node.span(),
                "a declared constructor is not matched",
            )));
        }
        let mut result = apps(
            c(&eliminator_name(id)),
            parameters.into_iter().chain([goal.clone(), value]),
        );
        for (body, pattern, bindings) in arms.into_iter().flatten() {
            let branch =
                self.proposition_handler(&result, pattern, bindings, goal, |cx, goal| {
                    cx.logical_value(body, goal, pattern)
                })?;
            result = app(result, branch);
        }
        Ok(Some(
            self.convert(result, goal)
                .ok_or_else(|| self.mismatch(node))?,
        ))
    }

    fn proposition_pattern(
        &self,
        pattern: Node<'_>,
        id: ItemId,
        counts: &[usize],
    ) -> Result<(usize, Vec<Option<u32>>)> {
        if pattern.kind() != K::WitnessPat {
            return Err(unsupported(
                pattern,
                "a proof arm without a constructor and condition binding",
            ));
        }
        let ctor = one(pattern)?;
        let name = ctor
            .children()
            .take_while(|n| n.kind() != K::LParen)
            .filter(|n| n.kind() == K::Ident)
            .last()
            .ok_or_else(|| unsupported(ctor, "this proof constructor pattern"))?;
        let Some(Def::Variant(owner, index)) = resolved_at(self.resolved, self.file, name.index())
        else {
            return Err(self.mismatch(ctor));
        };
        if owner != id {
            return Err(self.mismatch(ctor));
        }
        let index = index as usize;
        let count = *counts.get(index).ok_or_else(|| self.mismatch(ctor))?;
        let mut bindings = vec![];
        for pat in children(ctor) {
            bindings.push(match pat.kind() {
                K::IdentPat if pat.child(K::Mut).is_none() => Some(
                    crate::pattern_binding(self.resolved, self.file, pat)
                        .ok_or_else(|| unsupported(pat, "a nested proof witness pattern"))?
                        .index(),
                ),
                K::WildPat => None,
                _ => {
                    return Err(unsupported(
                        pat,
                        "this nested or mutable proof witness pattern",
                    ));
                }
            });
        }
        if bindings.len() != count {
            return Err(Box::new(Diagnostic::new(
                WRONG_COUNT,
                "the proof pattern must bind each witness and the condition proof",
                pattern.span(),
                format!("expected {count} witness patterns"),
            )));
        }
        bindings.push(pattern.child(K::Ident).map(|n| n.index()));
        Ok((index, bindings))
    }

    fn proposition_handler(
        &mut self,
        elimination: &Term,
        pattern: Node<'_>,
        bindings: Vec<Option<u32>>,
        goal: &Term,
        continuation: impl FnOnce(&mut Self, &Term) -> Result<Term>,
    ) -> Result<Term> {
        let Term::Pi { domain, .. } = self.infer(elimination.clone(), pattern)? else {
            return Err(self.mismatch(pattern));
        };
        let start = self.parameters.len();
        let saved = self.local_values.clone();
        let rewrites = self.rewrites.len();
        let result = (|| {
            let mut remaining = *domain;
            for name in bindings {
                let Term::Pi { domain: ty, body } = remaining else {
                    return Err(self.mismatch(pattern));
                };
                self.parameters.push((name.unwrap_or(u32::MAX), *ty));
                remaining = *body;
            }
            let goal = shifted(goal, (self.parameters.len() - start) as u32, 0);
            let value = continuation(self, &goal)?;
            if !self.local_values.starts_with(&saved) {
                return Err(unsupported(
                    pattern,
                    "a proof arm updating an outer logical binding",
                ));
            }
            Ok(self.close_from(start, value, true))
        })();
        self.parameters.truncate(start);
        self.local_values = saved;
        self.rewrites.truncate(rewrites);
        result
    }

    pub(super) fn destructure_proposition(
        &mut self,
        statement: Node<'_>,
        pattern: Node<'_>,
        goal: &Term,
        continuation: impl FnOnce(&mut Self, &Term) -> Result<Term>,
    ) -> Result<Term> {
        let input = statement
            .children()
            .skip_while(|n| n.kind() != K::Eq)
            .skip(1)
            .find(|n| !n.is_token())
            .ok_or_else(|| unsupported(statement, "an uninitialized proof pattern"))?;
        let value = if let Some(annotation) = statement
            .children()
            .take_while(|n| n.kind() != K::Eq)
            .skip_while(|n| n.kind() != K::Colon)
            .skip(1)
            .find(|n| !n.is_token())
        {
            let ty = self.ty(annotation)?;
            self.logical_value(input, &ty, annotation)?
        } else {
            self.expr(input)?
        };
        let ty = self.infer(value.clone(), input)?;
        let (id, arguments) = self
            .prop_application(&ty)
            .ok_or_else(|| self.mismatch(input))?;
        let item = self.resolved.world.item(id);
        if item.variants.len() != 1 {
            return Err(Box::new(
                Diagnostic::new(
                    NOT_EXHAUSTIVE,
                    "a `let` can destructure only a proposition with one arm",
                    pattern.span(),
                    "other constructors are possible",
                )
                .help("use a `match` that covers every arm"),
            ));
        }
        if !self.check(goal.clone(), Term::Sort { level: 0 }) {
            return Err(Box::new(Diagnostic::new(
                MISMATCH,
                "destructuring a proof must produce a proof",
                pattern.span(),
                "this block produces a value",
            )));
        }
        let decl = self
            .resolved
            .world
            .file(item.file)
            .parsed
            .tree
            .node(item.node);
        let only = decl
            .child(K::PropCtor)
            .ok_or_else(|| self.mismatch(pattern))?;
        let count = only.child(K::Params).map_or(0, |p| children(p).len());
        let (_, bindings) = self.proposition_pattern(pattern, id, &[count])?;
        let elimination = apps(
            c(&eliminator_name(id)),
            arguments.into_iter().chain([goal.clone(), value]),
        );
        let handler =
            self.proposition_handler(&elimination, pattern, bindings, goal, continuation)?;
        self.convert(app(elimination, handler), goal)
            .ok_or_else(|| self.mismatch(pattern))
    }
}
