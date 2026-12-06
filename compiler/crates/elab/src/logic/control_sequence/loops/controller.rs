//! Source loops share checked heads and exits across all actual predecessors.
use super::*;
use kernel::trace;
use proverb_core::typed_postcondition::control::{Binder, Origin};
use proverb_syntax::Span;
mod condition;
mod entry;
struct Instance {
    prefix: Vec<Binder>,
    path: Vec<usize>,
    label: String,
    predicate: Term,
}
struct Active {
    node: u32,
    owner: u32,
    entry: join::FlowState,
    saved: Saved,
    scopes: SourceScopes,
    branch_depth: usize,
    carried: Vec<String>,
    kept: kernel::KeptInvariant,
    breaks: Vec<join::FlowState>,
    condition: Option<u32>,
    exit_conditions: Vec<Option<(Term, Term)>>,
}
#[derive(Default)]
pub(in super::super) struct Controller {
    active: Vec<Active>,
    instances: Vec<Instance>,
    pub solutions: BTreeMap<usize, Solved>,
}
fn values(point: &SourcePoint, names: &[String]) -> std::result::Result<Vec<Term>, String> {
    names
        .iter()
        .map(|name| {
            let local = point
                .state
                .locals
                .get(name)
                .ok_or("source loop: missing carried place")?;
            if !local.readable {
                return Err("source loop: unreadable carried place".into());
            }
            local
                .value
                .clone()
                .ok_or("source loop: uninitialized carried place".into())
        })
        .collect()
}
fn witnesses(
    point: &SourcePoint,
    kept: &kernel::KeptInvariant,
) -> std::result::Result<Vec<Term>, String> {
    kept.templates
        .iter()
        .map(|t| {
            let mut matches = point
                .source
                .facts
                .iter()
                .filter(|f| f.origin == FactOrigin::Named(t.id));
            let fact = matches
                .next()
                .ok_or("source loop: missing stored kept proof")?;
            if matches.next().is_some() || !point.source.scopes.contains(&fact.owner) {
                return Err("source loop: ambiguous or out-of-scope kept proof".into());
            }
            Ok(fact.proof.clone())
        })
        .collect()
}
/// Check the actual stored witnesses before constructing the conjunction.
/// Ambient facts may not silently repair an omitted source assignment.
fn establish(
    cx: &mut Context<'_>,
    point: &SourcePoint,
    kept: &kernel::KeptInvariant,
    carried: &[String],
    at: Span,
) -> Result<Term> {
    let fail = |e: String| Box::new(codes::core_rejected(at, &e));
    let values = values(point, carried).map_err(fail)?;
    let proofs = witnesses(point, kept).map_err(fail)?;
    for (template, proof) in kept.templates.iter().zip(&proofs) {
        if !cx.check(proof.clone(), apps(template.family.clone(), values.clone())) {
            let name = cx
                .resolved
                .world
                .file(cx.file)
                .parsed
                .tree
                .node(template.id);
            let annotation = kept::template(cx.resolved, cx.file, template.id)
                .ok_or_else(|| unsupported(name, "a carried proof without its declaration"))?;
            return Err(Box::new(codes::loop_kept_proof(
                at,
                name.text(cx.text),
                annotation.span(),
                annotation.text(cx.text),
            )));
        }
    }
    kept.establish(&mut cx.environment, &point.state.domains, &values, &proofs)
        .map_err(fail)
}
impl Controller {
    pub fn normalize<'a>(
        &self,
        env: &mut CheckedLogicEnv,
        site: &SharedSite<'a>,
    ) -> std::result::Result<SharedSite<'a>, String> {
        let mut selected = self
            .instances
            .iter()
            .filter(|instance| {
                let n = instance.prefix.len();
                site.point.state.binders.starts_with(&instance.prefix)
                    && site.point.state.binders.get(n).is_some_and(|b| {
                        b.path == instance.path
                            && b.origin == Origin::LoopInvariant(instance.label.clone())
                    })
            })
            .collect::<Vec<_>>();
        selected.sort_by_key(|i| i.prefix.len());
        let mut next = SharedSite {
            point: site.point.clone(),
            saved: site.saved.clone(),
            scopes: site.scopes.clone(),
            event_index: site.event_index,
            event: site.event,
            goal: site.goal.clone(),
            hole: site.hole,
        };
        for instance in selected {
            let specialized = kernel::source::specialize(
                env,
                &trace::Point {
                    boundary: next.point.boundary.clone(),
                    state: next.point.state.clone(),
                    goal: next.goal.clone().unwrap_or_else(|| c("True")),
                },
                &instance.path,
                &instance.label,
                &instance.predicate,
            )?;
            next.point.state = specialized.point.state;
            if next.goal.is_some() {
                next.goal = Some(specialized.point.goal);
            }
            for fact in &mut next.point.source.facts {
                fact.ty = join::substitute(&specialized.images, &fact.ty)?;
                fact.proof = join::substitute(&specialized.images, &fact.proof)?;
            }
            for r in &mut next.point.source.rewrites {
                r.model = join::substitute(&specialized.images, &r.model)?;
                r.left = join::substitute(&specialized.images, &r.left)?;
                r.right = join::substitute(&specialized.images, &r.right)?;
                r.proof = join::substitute(&specialized.images, &r.proof)?;
            }
        }
        Ok(next)
    }
    pub fn head(
        &self,
        env: &mut CheckedLogicEnv,
        node: u32,
        points: Vec<SourcePoint>,
    ) -> std::result::Result<join::FlowState, String> {
        let frame = self
            .active
            .last()
            .filter(|f| f.node == node)
            .ok_or("source loop: unmatched head")?;
        kernel::head::derive(env, &frame.entry, points, &frame.carried, &frame.kept)
    }
    pub fn jump(
        &mut self,
        replay: &Replay<'_, '_>,
        cx: &mut Context<'_>,
        scopes: &mut SourceScopes,
        mut current: join::FlowState,
        sites: &[&SharedSite<'_>],
        holes: &mut [Option<(Term, Term)>],
    ) -> Result<()> {
        let ProofEvent::LoopJump { node, backedge } = *sites[0].event else {
            return Err(unsupported(
                replay.block,
                "a loop transfer without its source event",
            ));
        };
        let fail = |e: String| Box::new(codes::core_rejected(replay.block.span(), &e));
        let frame = self
            .active
            .iter_mut()
            .rfind(|f| f.node == node)
            .ok_or_else(|| unsupported(replay.block, "a transfer without an active source loop"))?;
        // Capture the failed-condition witness before lexical cleanup removes
        // the guard. It describes the exit's current values, not an old head.
        let condition = if !backedge && frame.condition.is_some() {
            let (equations, conditions) = replay.join_equations(
                &current.joined.point.source,
                current.joined.point.state.domains.len(),
            )?;
            let old_equations = std::mem::replace(&mut cx.join_rewrites, equations);
            let old_conditions = cx
                .join_conditions
                .replace((cx.parameters.len(), conditions));
            let proof = frame
                .condition
                .and_then(|index| condition::failed(cx, index));
            cx.join_rewrites = old_equations;
            cx.join_conditions = old_conditions;
            proof.or_else(|| {
                frame
                    .condition
                    .and_then(|index| condition::from_paths(replay, cx, &mut current, index))
            })
        } else {
            None
        };
        replay.unwind(
            cx,
            &mut current.joined.point.source,
            scopes,
            frame.owner,
            &current.joined.point.state,
        )?;
        if !backedge {
            frame.breaks.push(current);
            frame.exit_conditions.push(condition);
            return Ok(());
        }
        let outer = &frame.entry.joined.point.state.binders;
        if !current.joined.point.state.binders.starts_with(outer) {
            return Err(unsupported(
                replay.block,
                "a backedge with changed outer captures",
            ));
        }
        let kept = frame
            .kept
            .shifted(current.joined.point.state.domains.len() - outer.len())
            .map_err(fail)?;
        let at = cx
            .resolved
            .world
            .file(cx.file)
            .parsed
            .tree
            .node(node)
            .span();
        let proof = establish(cx, &current.joined.point, &kept, &frame.carried, at)?;
        let goals = sites
            .iter()
            .map(|s| {
                s.goal
                    .clone()
                    .ok_or("source loop: missing backedge goal".to_string())
            })
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(fail)?;
        let goal = join::abstract_images(&current.joined.edges, &goals).map_err(fail)?;
        let proofs = join::instantiate(
            &mut cx.environment,
            &join::SourceLemma {
                domains: current.joined.point.state.domains.clone(),
                goal,
                proof,
            },
            &current
                .joined
                .edges
                .iter()
                .zip(goals)
                .map(|(edge, goal)| join::Predecessor {
                    domains: edge.domains.clone(),
                    arguments: edge.arguments.clone(),
                    goal,
                })
                .collect::<Vec<_>>(),
        )
        .map_err(fail)?;
        for (site, proof) in sites.iter().zip(proofs) {
            holes[site.hole] = Some((proof.goal, proof.proof));
        }
        Ok(())
    }
    pub fn exit(
        &mut self,
        cx: &mut Context<'_>,
        node: u32,
        points: Vec<SourcePoint>,
        scopes: &mut SourceScopes,
        branches: &mut Vec<Branch>,
    ) -> std::result::Result<join::FlowState, String> {
        let index = self
            .active
            .iter()
            .rposition(|f| f.node == node)
            .ok_or("source loop: unmatched shared exit")?;
        self.active.truncate(index + 1);
        let mut frame = self.active.pop().unwrap();
        let mut used = std::collections::BTreeSet::new();
        for arm in &mut frame.breaks {
            for before in &mut arm.predecessors {
                let matches = points
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| p.state.binders == before.state.binders)
                    .collect::<Vec<_>>();
                let [(i, p)] = matches.as_slice() else {
                    return Err("source loop: shared exit has an ambiguous actual break".into());
                };
                if !used.insert(*i)
                    || p.state.models != before.state.models
                    || p.state.entry_inputs != before.state.entry_inputs
                    || p.state.evidence != before.state.evidence
                {
                    return Err(
                        "source loop: shared exit changed or duplicated an actual break".into(),
                    );
                }
                *before = (*p).clone();
            }
            let Some(first) = arm.predecessors.first() else {
                return Err("source loop: empty break path".into());
            };
            arm.joined.point.id = first.id;
            arm.joined.point.boundary = first.boundary.clone();
        }
        if used.len() != points.len() {
            return Err("source loop: a continuing exit has no checked break".into());
        }
        let outer = &frame.entry.joined.point;
        let source_points = frame
            .breaks
            .iter()
            .map(|arm| arm.joined.point.clone())
            .collect::<Vec<_>>();
        let arguments = source_points
            .iter()
            .map(|p| {
                if !p.state.binders.starts_with(&outer.state.binders) {
                    return Err("source loop: break lost the original outer telescope".to_string());
                }
                Ok((0..outer.state.domains.len())
                    .map(|i| Term::Bound {
                        index: (p.state.domains.len() - 1 - i) as u32,
                    })
                    .collect::<Vec<_>>())
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let source = kernel::shared_exit::derive(
            &mut cx.environment,
            outer,
            source_points,
            arguments,
            &frame.carried,
            &frame
                .kept
                .templates
                .iter()
                .map(|t| t.id)
                .collect::<Vec<_>>(),
            &frame.kept.templates,
        )?;
        let source =
            kernel::condition::retain(&mut cx.environment, source, &frame.exit_conditions)?;
        let next =
            join::compose_continuations(&mut cx.environment, source.joined, &frame.breaks, points)?;
        frame.saved.restore(cx);
        *scopes = frame.scopes;
        branches.truncate(frame.branch_depth);
        Ok(next)
    }
}
