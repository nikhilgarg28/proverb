//! Place erased resource steps in the lowered runtime control flow.

use super::*;
use proverb_syntax::Tree;

/// Source certificates describe the runtime effects. The final ledger pass
/// replaces each private marker with a checked resource action at that slot.
pub(crate) fn mask_resource_markers(body: &mut Stmt, sites: &[ResourceSite]) {
    fn mask(body: &mut Stmt, names: &std::collections::BTreeSet<&str>) {
        match body {
            Stmt::Block(code) => code.iter_mut().for_each(|stmt| mask(stmt, names)),
            Stmt::Ite(_, yes, no) => {
                mask(yes, names);
                mask(no, names);
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                arms.iter_mut().for_each(|arm| mask(&mut arm.body, names));
            }
            Stmt::Loop(_, code) => mask(code, names),
            Stmt::Var(name, Ty::Unit) if names.contains(name.as_str()) => *body = Stmt::Skip,
            _ => {}
        }
    }
    let names = sites.iter().map(|site| site.marker.as_str()).collect();
    mask(body, &names);
}

pub(super) fn lower(
    cx: &mut Context<'_>,
    calls: &Calls<'_>,
    tree: &Tree,
    sites: &[ResourceSite],
    body: &mut Stmt,
    exports: &BTreeSet<u32>,
) -> Result<()> {
    let mut lowering = Body {
        cx,
        calls,
        tree,
        sites: sites
            .iter()
            .map(|site| (site.marker.as_str(), site))
            .collect(),
        lexical: vec![],
        tokens: Bindings::new(),
        exports,
    };
    lowering.visit(body)?;
    if !lowering.sites.is_empty() {
        return Err(lowering.lost_position());
    }
    Ok(())
}

struct Body<'a, 'source> {
    cx: &'a mut Context<'source>,
    calls: &'a Calls<'a>,
    tree: &'a Tree,
    sites: BTreeMap<&'a str, &'a ResourceSite>,
    lexical: Vec<(u32, usize)>,
    tokens: Bindings,
    exports: &'a BTreeSet<u32>,
}

impl Body<'_, '_> {
    fn lost_position(&self) -> Box<Diagnostic> {
        Box::new(codes::core_rejected(
            self.cx.scope().expect("runtime source function").name_span,
            "token call lost its source position",
        ))
    }

    fn visit(&mut self, stmt: &mut Stmt) -> Result<()> {
        if self.sites.is_empty() {
            return Ok(());
        }
        match stmt {
            Stmt::Block(statements) => {
                for stmt in statements {
                    self.visit(stmt)?;
                }
            }
            Stmt::Ite(_, yes, no) => {
                self.branch(yes)?;
                self.branch(no)?;
            }
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                for arm in arms {
                    self.branch(&mut arm.body)?;
                }
            }
            Stmt::Loop(_, body) => self.branch(body)?,
            Stmt::Var(name, Ty::Unit) => {
                if let Some(site) = self.sites.remove(name.as_str()) {
                    self.lexical_at(&site.scopes);
                    if let Some(binding) = site.snapshot_binding {
                        let [snapshot] = site.snapshots.as_slice() else {
                            return Err(self.lost_position());
                        };
                        let domain = proverb_core::runtime_model::scalar_snapshot(&snapshot.ty)
                            .map_err(|_| self.lost_position())?;
                        self.cx.parameters.push((binding, domain));
                        *stmt = Stmt::TokenStep(Box::new(TokenStep::Snapshot(
                            snapshot.local.clone(),
                            snapshot.ty.clone(),
                        )));
                        return Ok(());
                    }
                    let mut steps = Vec::new();
                    let mut places = BTreeMap::new();
                    for snapshot in &site.snapshots {
                        let position = match places.entry(snapshot.local.as_str()) {
                            std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                            std::collections::btree_map::Entry::Vacant(entry) => {
                                let position = self.cx.parameters.len();
                                let domain =
                                    proverb_core::runtime_model::scalar_snapshot(&snapshot.ty)
                                        .map_err(|_| self.lost_position())?;
                                self.cx.parameters.push((u32::MAX, domain));
                                steps.push(Stmt::TokenStep(Box::new(TokenStep::Snapshot(
                                    snapshot.local.clone(),
                                    snapshot.ty.clone(),
                                ))));
                                *entry.insert(position)
                            }
                        };
                        self.cx.resource_snapshots.push((snapshot.source, position));
                    }
                    let action = statement(
                        self.cx,
                        self.calls,
                        &mut self.tokens,
                        self.tree.node(site.source),
                    );
                    self.cx.resource_snapshots.clear();
                    let mut action = action?;
                    if !self.exports.is_empty()
                        && let Stmt::TokenStep(step) = &mut action
                        && matches!(
                            step.as_ref(),
                            TokenStep::Validate(..) | TokenStep::ValidateTwo(..)
                        )
                        && let Some((binding, domain)) = self.cx.parameters.last()
                        && self.exports.contains(binding)
                    {
                        let depth = self.cx.parameters.len() - self.calls.witness_depth - 1;
                        let node = self.tree.node(site.source);
                        let domain = proverb_core::typed_postcondition::join::lower(domain, depth)
                            .map_err(|_| {
                                unsupported(
                                    node,
                                    "a validation proof that depends on a resource-local value",
                                )
                            })?;
                        let predicate = self.cx.parameters[..self.calls.witness_depth]
                            .iter()
                            .rev()
                            .fold(domain, |body, (_, ty)| lam(ty.clone(), body));
                        let (name, operation) = match step.as_ref() {
                            TokenStep::Validate(token, name) => (
                                name.clone(),
                                TokenStep::ValidateProof(token.clone(), name.clone(), predicate),
                            ),
                            TokenStep::ValidateTwo(first, second, distinct, name) => (
                                name.clone(),
                                TokenStep::ValidateTwoProof(
                                    first.clone(),
                                    second.clone(),
                                    distinct.clone(),
                                    name.clone(),
                                    predicate,
                                ),
                            ),
                            _ => unreachable!("a validation action"),
                        };
                        self.cx.resource_proof_sources.insert(name, *binding);
                        **step = operation;
                    }
                    *stmt = if steps.is_empty() {
                        action
                    } else {
                        steps.push(action);
                        Stmt::Block(steps)
                    };
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn branch(&mut self, body: &mut Stmt) -> Result<()> {
        let depth = self.cx.parameters.len();
        let lexical = self.lexical.clone();
        let facts = self.cx.visible_facts.clone();
        let nested = self.tokens.branch.is_some();
        let changes = self.tokens.branch.get_or_insert_with(Vec::new).len();
        self.visit(body)?;
        self.lexical = lexical;
        self.cx.parameters.truncate(depth);
        self.cx.visible_facts = facts;
        for (binding, previous) in self.tokens.branch.as_mut().unwrap().drain(changes..).rev() {
            if let Some(token) = previous {
                self.tokens.tokens.insert(binding, token);
            } else {
                self.tokens.tokens.remove(&binding);
            }
        }
        if !nested {
            self.tokens.branch = None;
        }
        Ok(())
    }

    fn lexical_at(&mut self, scopes: &[u32]) {
        let shared = self
            .lexical
            .iter()
            .zip(scopes)
            .take_while(|((actual, _), expected)| actual == *expected)
            .count();
        let depth = self.cx.parameters.len();
        if let Some(&(_, entry)) = self.lexical.get(shared)
            && entry < depth
        {
            // Keep the binder slots needed by token types. Only their
            // visibility in source proof search ends with the block.
            let hidden = (depth - entry) as u32;
            let mut facts = self.cx.visible_proof_parameters();
            facts.retain(|fact| matches!(fact, Term::Bound { index } if *index >= hidden));
            self.cx.visible_facts = Some((depth, facts));
        }
        self.lexical.truncate(shared);
        self.lexical
            .extend(scopes[shared..].iter().map(|scope| (*scope, depth)));
    }
}
