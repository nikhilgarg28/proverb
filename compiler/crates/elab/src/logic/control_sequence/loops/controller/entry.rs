use super::*;
impl Controller {
    pub fn enter(
        &mut self,
        replay: &Replay<'_, '_>,
        cx: &mut Context<'_>,
        sites: &[&SharedSite<'_>],
        current: &join::FlowState,
        scopes: &SourceScopes,
        branch_depth: usize,
    ) -> Result<()> {
        let ProofEvent::LoopEntry { node, owner } = *sites[0].event else {
            return Err(unsupported(
                replay.block,
                "an invariant without a loop entry",
            ));
        };
        let fail = |e: String| Box::new(codes::core_rejected(replay.block.span(), &e));
        let first = replay
            .loop_entries
            .get(&sites[0].hole)
            .ok_or_else(|| unsupported(replay.block, "a loop without its actual cutpoint"))?;
        let carried = first
            .carried
            .iter()
            .map(|(n, _)| n.clone())
            .collect::<Vec<_>>();
        if sites.iter().any(|s| {
            replay
                .loop_entries
                .get(&s.hole)
                .is_none_or(|c| c.carried != first.carried)
        }) {
            return Err(unsupported(
                replay.block,
                "differing carried places at a shared loop",
            ));
        }
        let goals = sites
            .iter()
            .map(|s| {
                s.goal
                    .clone()
                    .ok_or("source loop: missing entry goal".to_string())
            })
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(fail)?;
        let goal = join::abstract_images(&current.joined.edges, &goals).map_err(fail)?;
        let Term::Pi { body: result, .. } = &goal else {
            return Err(unsupported(replay.block, "a malformed loop cutpoint"));
        };
        let Term::Pi {
            domain: handler, ..
        } = &**result
        else {
            return Err(unsupported(replay.block, "a malformed loop handler"));
        };
        let Term::Pi {
            domain: family_type,
            ..
        } = &**handler
        else {
            return Err(unsupported(
                replay.block,
                "a malformed loop invariant family",
            ));
        };
        let family_type = join::lower(family_type, 1).map_err(fail)?;
        let mut domains = vec![];
        let mut tail = &family_type;
        while let Term::Pi { domain, body } = tail {
            domains.push((**domain).clone());
            tail = body;
        }
        if domains.len() != carried.len() || *tail != (Term::Sort { level: 0 }) {
            return Err(unsupported(
                replay.block,
                "an invariant family with different carried places",
            ));
        }
        let syntax = cx.resolved.world.file(cx.file).parsed.tree.node(node);
        fn assignments(
            node: Node<'_>,
            cx: &Context<'_>,
            out: &mut std::collections::BTreeSet<u32>,
        ) {
            if let Some((token, _, _)) = kept::assignment(cx.resolved, cx.file, node) {
                out.insert(token);
            }
            for child in children(node) {
                assignments(child, cx, out);
            }
        }
        let mut ids = std::collections::BTreeSet::new();
        assignments(syntax, cx, &mut ids);
        ids.retain(|id| {
            current
                .joined
                .point
                .source
                .facts
                .iter()
                .any(|f| f.origin == FactOrigin::Named(*id))
        });
        let saved = Saved::new(cx);
        let templates = {
            for domain in &domains {
                cx.parameters.push((u32::MAX, domain.clone()));
            }
            let extra = domains.len();
            for (i, name) in carried.iter().enumerate() {
                for (token, place) in &replay.sites.locals {
                    if place == name {
                        cx.runtime_values.insert(
                            *token,
                            sequence::RuntimeValue::Available(
                                Term::Bound {
                                    index: (extra - 1 - i) as u32,
                                },
                                cx.parameters.len(),
                            ),
                        );
                    }
                }
            }
            ids.iter()
                .map(|id| {
                    let annotation =
                        kept::template(cx.resolved, cx.file, *id).ok_or_else(|| {
                            unsupported(
                                syntax,
                                "a carried proof without an explicit mutable template",
                            )
                        })?;
                    let proposition = cx.ty(annotation)?;
                    Ok(kernel::KeptTemplate {
                        id: *id,
                        family: domains
                            .iter()
                            .rev()
                            .fold(proposition, |t, d| lam(d.clone(), t)),
                    })
                })
                .collect::<Result<Vec<_>>>()
        };
        saved.restore(cx);
        let ds = &current.joined.point.state.domains;
        let kept = kernel::KeptInvariant::new(&mut cx.environment, ds, family_type, templates?)
            .map_err(fail)?;
        let entry = establish(cx, &current.joined.point, &kept, &carried, syntax.span())?;
        let obligation =
            kernel::specialize(&mut cx.environment, ds, &goal, &kept.predicate).map_err(fail)?;
        let predecessors = current
            .joined
            .edges
            .iter()
            .zip(&goals)
            .map(|(edge, g)| {
                let predicate = join::substitute(&edge.arguments, &kept.predicate)?;
                let actual = kernel::specialize(&mut cx.environment, &edge.domains, g, &predicate)?;
                Ok(join::Predecessor {
                    domains: edge.domains.clone(),
                    arguments: edge.arguments.clone(),
                    goal: actual.entry,
                })
            })
            .collect::<std::result::Result<Vec<_>, String>>()
            .map_err(fail)?;
        let proofs = join::instantiate(
            &mut cx.environment,
            &join::SourceLemma {
                domains: ds.clone(),
                goal: obligation.entry,
                proof: entry,
            },
            &predecessors,
        )
        .map_err(fail)?;
        for ((site, edge), proof) in sites.iter().zip(&current.joined.edges).zip(proofs) {
            let raw = &replay.loop_entries[&site.hole];
            let predicate = join::substitute(&edge.arguments, &kept.predicate).map_err(fail)?;
            self.instances.push(Instance {
                prefix: raw.state.binders.clone(),
                path: raw.path.clone(),
                label: raw.label.clone(),
                predicate: predicate.clone(),
            });
            self.solutions.insert(
                site.hole,
                Solved {
                    predicate,
                    entry: proof.proof,
                },
            );
        }
        // A break in a nested loop does not bypass this while's condition.
        // Any explicit break belonging to this loop suppresses the export,
        // including one in a branch that proof search could show unreachable.
        fn has_break(node: Node<'_>) -> bool {
            if matches!(
                node.kind(),
                K::LoopExpr | K::WhileExpr | K::ForExpr | K::FnItem
            ) {
                return false;
            }
            node.kind() == K::BreakExpr || children(node).into_iter().any(has_break)
        }
        let condition = if syntax.kind() == K::WhileExpr
            && syntax.child(K::Block).is_some_and(|body| !has_break(body))
        {
            children(syntax)
                .into_iter()
                .find(|n| n.kind() != K::Block)
                .map(|n| n.index())
        } else {
            None
        };
        self.active.push(Active {
            node,
            owner,
            entry: current.clone(),
            saved,
            scopes: scopes.clone(),
            branch_depth,
            carried,
            kept,
            breaks: vec![],
            condition,
            exit_conditions: vec![],
        });
        Ok(())
    }
}
