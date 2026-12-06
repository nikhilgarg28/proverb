//! Logical elimination of represented enum models and snapshots. Variant identities come from
//! resolution; payload types and constructors come from the actual declaration.
use super::*;
use proverb_core::runtime_model as model;

#[derive(Clone)]
struct Arm<'a> {
    body: Node<'a>,
    proof: Option<u32>,
    names: Vec<Option<u32>>,
}

impl Context<'_> {
    pub(super) fn logical_match(
        &mut self,
        node: Node<'_>,
        expected: Option<&Term>,
    ) -> Result<Term> {
        let source = children(node)
            .into_iter()
            .find(|n| n.kind() != K::MatchArm)
            .ok_or_else(|| unsupported(node, "this logical match"))?;
        if let Some(proof) = self.try_proposition_match(node, source, expected)? {
            return Ok(proof);
        }
        let snapshot = self.snapshot_value_receiver(source);
        let receiver = snapshot
            .clone()
            .or_else(|| self.model_value_receiver(source))
            .ok_or_else(|| {
                unsupported(
                    source,
                    "a logical match without a declared enum representation",
                )
            })?;
        let id = match &receiver {
            Receiver::Item(id) | Receiver::Applied(id, _) => *id,
            _ => {
                return Err(unsupported(
                    source,
                    "a logical match without a known enum declaration",
                ));
            }
        };
        let adt = self
            .checked
            .sigs
            .adts
            .get(&id)
            .ok_or_else(|| unsupported(source, "this logical match type"))?;
        if adt.kind != proverb_types::AdtKind::Enum {
            return Err(unsupported(
                source,
                "a logical match on this non-enum model",
            ));
        }
        let mut arms = vec![None; adt.variants.len()];
        for arm in node.children().filter(|n| n.kind() == K::MatchArm) {
            if arm.child(K::If).is_some() {
                return Err(unsupported(arm, "a guarded logical match arm"));
            }
            let proof = arm.child(K::Ident).map(|token| token.index());
            let parts = children(arm);
            let [pattern, body] = parts.as_slice() else {
                return Err(unsupported(arm, "this logical match arm"));
            };
            if pattern.kind() == K::WildPat {
                if proof.is_some() {
                    return Err(unsupported(*pattern, "a named proof on a wildcard arm"));
                }
                if arms.iter().all(Option::is_some) {
                    return Err(unsupported(*pattern, "an overlapping logical match arm"));
                }
                for (slot, variant) in arms.iter_mut().zip(&adt.variants) {
                    if slot.is_none() {
                        *slot = Some(Arm {
                            body: *body,
                            proof,
                            names: vec![None; variant.payload.len()],
                        });
                    }
                }
                continue;
            }
            let name = pattern
                .children()
                .take_while(|n| n.kind() != K::LParen)
                .filter(|n| n.kind() == K::Ident)
                .last()
                .ok_or_else(|| unsupported(*pattern, "this logical variant pattern"))?;
            let Some(Def::Variant(owner, index)) =
                resolved_at(self.resolved, self.file, name.index())
            else {
                return Err(unsupported(*pattern, "this logical variant pattern"));
            };
            if owner != id {
                return Err(self.mismatch(*pattern));
            }
            let index = index as usize;
            let variant = &adt.variants[index];
            if arms[index].is_some() {
                return Err(unsupported(*pattern, "an overlapping logical match arm"));
            }
            let mut names = vec![];
            for binding in children(*pattern) {
                match binding.kind() {
                    K::IdentPat => names.push(Some(
                        crate::pattern_binding(self.resolved, self.file, binding)
                            .ok_or_else(|| unsupported(binding, "a nested logical match pattern"))?
                            .index(),
                    )),
                    K::WildPat => names.push(None),
                    _ => return Err(unsupported(binding, "a nested logical match pattern")),
                }
            }
            if names.len() != variant.payload.len() {
                return Err(Box::new(
                    Diagnostic::new(
                        proverb_types::codes::WRONG_COUNT,
                        format!(
                            "the pattern for `{}` binds {} values, but this variant has {}",
                            variant.name,
                            names.len(),
                            variant.payload.len()
                        ),
                        pattern.span(),
                        "payload count does not match the variant",
                    )
                    .help("bind each payload value, using `_` for a value you do not need"),
                ));
            }
            arms[index] = Some(Arm {
                body: *body,
                proof,
                names,
            });
        }
        let missing = arms
            .iter()
            .zip(&adt.variants)
            .filter(|(arm, _)| arm.is_none())
            .map(|(_, v)| v)
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            let file = self.resolved.world.file(adt.file);
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::NOT_EXHAUSTIVE,
                    format!(
                        "the `match` on `{}` has no arm for {}",
                        adt.name,
                        missing
                            .iter()
                            .map(|v| format!("`{}`", v.name))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    node.span(),
                    "some variants match no arm",
                )
                .related(
                    &proverb_syntax::Source::new(&file.path, &file.text),
                    missing[0].span,
                    "this variant is not matched",
                )
                .help("add the missing variants or a final `_ => ..` arm"),
            ));
        }
        let arms = arms.into_iter().flatten().collect::<Vec<_>>();
        let available = self
            .runtime_models
            .iter()
            .map(|(r, position)| {
                (
                    r.clone(),
                    Term::Bound {
                        index: (self.parameters.len() - 1 - position) as u32,
                    },
                )
            })
            .collect::<Vec<_>>();
        let (shape, variants) = if snapshot.is_some() {
            self.traits
                .enum_snapshot(&receiver, &self.snapshot_carriers())
                .ok_or_else(|| unsupported(source, "this logical enum snapshot"))?
        } else {
            self.source_enum_model(&receiver, source, &available)?
        };
        let payload_type = model::enum_payload_type(&variants)
            .map_err(|_| unsupported(source, "this logical enum model"))?;
        let (tail, marker) = model::marker(&shape.origin)
            .map_err(|_| unsupported(source, "this logical enum identity"))?;
        let root_model = model::product_type(std::slice::from_ref(&payload_type), tail.clone())
            .map_err(|_| unsupported(source, "this logical enum model"))?;
        let value = self.expr(source)?;
        if !self.check(value.clone(), root_model.clone()) {
            return Err(self.mismatch(source));
        }
        let base = self.parameters.len();
        let locals = self.local_values.clone();
        let rewrites = self.rewrites.len();
        let equations = self.join_rewrites.len();
        let result = (|| {
            let mut result_type = expected.cloned();
            let mut handlers = vec![];
            let mut independent_handlers = vec![];
            for (index, (arm, fields)) in arms.iter().zip(&variants).enumerate() {
                for (field, (name, ty)) in arm.names.iter().zip(fields).enumerate() {
                    self.parameters.push((
                        name.unwrap_or(u32::MAX),
                        traits::shifted(ty, field as u32, 0),
                    ));
                    if let Some(name) = name
                        && let Some(r) = self.payload_receiver(&receiver, index, field)
                    {
                        if snapshot.is_some() {
                            self.snapshot_values.insert(*name, r);
                        } else {
                            self.model_values.insert(*name, r);
                        }
                    }
                }
                let count = fields.len() as u32;
                let lifted_variants = variants
                    .iter()
                    .map(|fields| {
                        fields
                            .iter()
                            .map(|t| traits::shifted(t, count, 0))
                            .collect()
                    })
                    .collect::<Vec<_>>();
                let values = (0..count)
                    .map(|i| Term::Bound {
                        index: count - 1 - i,
                    })
                    .collect::<Vec<_>>();
                let payload = model::enum_payload_value(&lifted_variants, index, &values)
                    .map_err(|_| unsupported(arm.body, "this logical variant construction"))?;
                let constructor = model::product_value(
                    &[traits::shifted(&payload_type, count, 0)],
                    traits::shifted(&tail, count, 0),
                    &[payload],
                    traits::shifted(&marker, count, 0),
                )
                .map_err(|_| unsupported(arm.body, "this logical variant construction"))?;
                let guard = apps(
                    cu("Eq", vec![1]),
                    [
                        traits::shifted(&root_model, count, 0),
                        traits::shifted(&value, count, 0),
                        constructor.clone(),
                    ],
                );
                self.parameters.push((arm.proof.unwrap_or(u32::MAX), guard));
                self.join_rewrites.push(opening::Rewrite {
                    left: traits::shifted(&value, count + 1, 0),
                    right: traits::shifted(&constructor, 1, 0),
                    ty: traits::shifted(&root_model, count + 1, 0),
                    equation: Term::Bound { index: 0 },
                    level: 1,
                    parameters: self.parameters.len(),
                });
                let selected = if let Some(ty) = &result_type {
                    self.logical_value(arm.body, &traits::shifted(ty, count + 1, 0), arm.body)?
                } else {
                    let selected = self.expr(arm.body)?;
                    let mut ty = self.infer(selected.clone(), arm.body)?;
                    for _ in 0..=count {
                        ty = conditional::outer_type(&ty, 0).ok_or_else(|| {
                            unsupported(
                                arm.body,
                                "a logical match result type depending on a local payload",
                            )
                        })?;
                    }
                    result_type = Some(ty);
                    selected
                };
                if self.local_values != locals {
                    return Err(unsupported(
                        arm.body,
                        "a logical match updating an outer proof binding",
                    ));
                }
                // A value arm often does not use its constructor equation.
                // Preserve every checked proof let; remove only an actually
                // unused binder, then let the kernel recheck the smaller term.
                independent_handlers.push(conditional::outer_type(&selected, 0).map(|mut term| {
                    for (_, ty) in self.parameters[base..self.parameters.len() - 1]
                        .iter()
                        .rev()
                    {
                        term = lam(ty.clone(), term);
                    }
                    term
                }));
                handlers.push(self.close_from(base, selected, true));
                self.parameters.truncate(base);
                self.rewrites.truncate(rewrites);
                self.join_rewrites.truncate(equations);
            }
            let result_type = result_type.ok_or_else(|| {
                unsupported(
                    node,
                    "an empty logical match without a declared result type",
                )
            })?;
            let Term::Sort { level } = self.infer(result_type.clone(), node)? else {
                return Err(self.mismatch(node));
            };
            let payload =
                model::project(std::slice::from_ref(&payload_type), &tail, value.clone(), 0)
                    .map_err(|_| unsupported(source, "this logical enum model"))?;
            if let Some(handlers) = independent_handlers.into_iter().collect::<Option<Vec<_>>>() {
                let motive = lam(payload_type.clone(), traits::shifted(&result_type, 1, 0));
                let selected = model::enum_elimination::eliminate(
                    level, &variants, &motive, &handlers, payload,
                )
                .map_err(|_| unsupported(node, "this logical enum elimination"))?;
                return self
                    .convert(selected, &result_type)
                    .ok_or_else(|| self.mismatch(node));
            }
            let constructed = model::product_value(
                &[traits::shifted(&payload_type, 1, 0)],
                traits::shifted(&tail, 1, 0),
                &[Term::Bound { index: 0 }],
                traits::shifted(&marker, 1, 0),
            )
            .map_err(|_| unsupported(node, "this logical enum model"))?;
            let motive = lam(
                payload_type.clone(),
                pi(
                    apps(
                        cu("Eq", vec![1]),
                        [
                            traits::shifted(&root_model, 1, 0),
                            traits::shifted(&value, 1, 0),
                            constructed,
                        ],
                    ),
                    traits::shifted(&result_type, 2, 0),
                ),
            );
            let elimination =
                model::enum_elimination::eliminate(level, &variants, &motive, &handlers, payload)
                    .map_err(|_| unsupported(node, "this logical enum elimination"))?;
            let selected = app(
                elimination,
                apps(cu("Eq.refl", vec![1]), [root_model, value]),
            );
            self.convert(selected, &result_type)
                .ok_or_else(|| self.mismatch(node))
        })();
        self.parameters.truncate(base);
        self.local_values = locals;
        self.rewrites.truncate(rewrites);
        self.join_rewrites.truncate(equations);
        result
    }
}
