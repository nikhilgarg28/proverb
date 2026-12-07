//! Place erased resource steps in the lowered runtime control flow.

use super::*;
use crate::lower::{ProofEvent, SourceMarkers};
use proverb_syntax::Tree;

pub(super) fn lower(
    cx: &mut Context<'_>,
    calls: &Calls<'_>,
    tree: &Tree,
    scopes: &SourceMarkers,
    sites: &[(String, u32)],
    body: &mut Stmt,
) -> Result<()> {
    let mut lowering = Body {
        cx,
        calls,
        tree,
        scopes,
        sites: sites
            .iter()
            .map(|(name, node)| (name.as_str(), *node))
            .collect(),
        lexical: vec![(0, calls.witness_depth)],
        tokens: Bindings::new(),
    };
    lowering.visit(body)?;
    if !lowering.sites.is_empty() || lowering.lexical.len() != 1 {
        return Err(lowering.lost_position());
    }
    Ok(())
}

struct Body<'a, 'source> {
    cx: &'a mut Context<'source>,
    calls: &'a Calls<'a>,
    tree: &'a Tree,
    scopes: &'a SourceMarkers,
    sites: BTreeMap<&'a str, u32>,
    lexical: Vec<(u32, usize)>,
    tokens: Bindings,
}

impl Body<'_, '_> {
    fn lost_position(&self) -> Box<Diagnostic> {
        Box::new(codes::core_rejected(
            self.cx.scope().expect("runtime source function").name_span,
            "token call lost its source position",
        ))
    }

    fn visit(&mut self, stmt: &mut Stmt) -> Result<()> {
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
                if let Some(node) = self.sites.remove(name.as_str()) {
                    *stmt = statement(self.cx, self.calls, &mut self.tokens, self.tree.node(node))?;
                } else {
                    self.lexical_boundary(name)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn branch(&mut self, body: &mut Stmt) -> Result<()> {
        let depth = self.cx.parameters.len();
        let lexical_depth = self.lexical.len();
        let facts = self.cx.visible_facts.clone();
        let nested = self.tokens.branch.is_some();
        let changes = self.tokens.branch.get_or_insert_with(Vec::new).len();
        self.visit(body)?;
        if self.lexical.len() != lexical_depth {
            return Err(self.lost_position());
        }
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

    fn lexical_boundary(&mut self, name: &str) -> Result<()> {
        match self.scopes.event(name) {
            Some(ProofEvent::Enter { parent, scope }) => {
                if self.lexical.last().map(|(id, _)| id) != Some(parent) {
                    return Err(self.lost_position());
                }
                self.lexical.push((*scope, self.cx.parameters.len()));
            }
            Some(ProofEvent::Leave(scope)) => {
                let Some((id, entry)) = self.lexical.pop() else {
                    return Err(self.lost_position());
                };
                if id != *scope || self.lexical.is_empty() {
                    return Err(self.lost_position());
                }
                let depth = self.cx.parameters.len();
                if entry < depth {
                    // A Core sequence retains the binder slots, including
                    // those needed by token types. Hide the block's results
                    // from source proof search while preserving these indices.
                    let new_binders = (depth - entry) as u32;
                    let mut facts = self.cx.visible_proof_parameters();
                    facts.retain(
                        |fact| matches!(fact, Term::Bound { index } if *index >= new_binders),
                    );
                    self.cx.visible_facts = Some((depth, facts));
                }
            }
            _ => {}
        }
        Ok(())
    }
}
