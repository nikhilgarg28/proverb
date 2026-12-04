//! Typed elaboration of pure logical definitions. Candidate proof terms are
//! checked here for source diagnostics and checked independently on core
//! admission. File interfaces are sealed dependent bundles.
use crate::{Names, codes};
use proverb_core::proof_kernel::{CheckedLogicEnv, Definition, Term, unfold};
use proverb_resolve::{Def, FileId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use proverb_types::{Checked, FnId};
use std::collections::{BTreeMap, BTreeSet};
mod equality;
mod opening;
mod runtime;
mod search;
mod traits;
use traits::{Receiver, Traits};

type Result<T> = std::result::Result<T, Box<Diagnostic>>;
fn logical_name(name: &str) -> String {
    format!("$source logical {name}")
}
fn c(name: &str) -> Term {
    cu(name, vec![])
}
fn cu(name: &str, levels: Vec<u32>) -> Term {
    Term::Constant {
        name: name.into(),
        levels,
    }
}
fn app(f: Term, a: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    }
}
fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, app)
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn unsupported(n: Node<'_>, what: &str) -> Box<Diagnostic> {
    Box::new(codes::not_yet(n.span(), "written here", what))
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|n| !n.is_token()).collect()
}
fn one(n: Node<'_>) -> Result<Node<'_>> {
    let nodes = children(n);
    if nodes.len() == 1 {
        Ok(nodes[0])
    } else {
        Err(unsupported(n, "this logical expression"))
    }
}
fn resolved_at(resolved: &Resolved, file: FileId, token: u32) -> Option<Def> {
    let uses = &resolved.files[file.0 as usize].uses;
    uses.binary_search_by_key(&token, |u| u.at)
        .ok()
        .map(|i| uses[i].def)
}

/// Source statements that may belong to an erased entry proof prefix. Every
/// selected statement is still checked by postcondition elaboration before the
/// core program is returned; this predicate alone never certifies a proof.
pub(super) fn entry_proof_statement(n: Node<'_>) -> bool {
    if n.kind() == K::RewriteStmt {
        return true;
    }
    if n.kind() == K::LetStmt && n.child(K::ProofType).is_some() {
        return true;
    }
    if matches!(n.kind(), K::LetStmt | K::ExprStmt) {
        return children(n)
            .iter()
            .any(|c| matches!(c.kind(), K::UnfoldExpr | K::ProveExpr));
    }
    false
}

struct Context<'a> {
    traits: &'a Traits,
    current: FnId,
    self_impl: Option<usize>,
    witness_parameters: Vec<(Receiver, proverb_resolve::ItemId, usize)>,
    member_parameters: Vec<(proverb_resolve::ItemId, usize, usize)>,
    runtime_models: Vec<(Receiver, usize)>,
    resolved: &'a Resolved,
    checked: &'a Checked,
    names: &'a Names,
    file: FileId,
    text: &'a str,
    // Each type is written in the scope preceding that parameter.
    parameters: Vec<(u32, Term)>,
    environment: CheckedLogicEnv,
    rewrites: Vec<opening::Rewrite>,
    /// Immutable logical let values, scoped at the parameter depth where they
    /// were checked. Substitution preserves ordinary let reduction during
    /// proof search instead of turning a known value into an arbitrary input.
    local_values: Vec<(u32, Term, usize)>,
}
impl<'a> Context<'a> {
    fn new(
        resolved: &'a Resolved,
        checked: &'a Checked,
        names: &'a Names,
        traits: &'a Traits,
        current: FnId,
        self_impl: Option<usize>,
        environment: CheckedLogicEnv,
    ) -> Self {
        let f = &checked.sigs.fns[current.0 as usize];
        Self {
            resolved,
            checked,
            names,
            traits,
            current,
            self_impl,
            file: f.file,
            text: &resolved.world.file(f.file).text,
            parameters: vec![],
            witness_parameters: vec![],
            member_parameters: vec![],
            runtime_models: vec![],
            environment,
            rewrites: vec![],
            local_values: vec![],
        }
    }
    fn bind_model(&mut self, receiver: Receiver) {
        if !self.runtime_models.iter().any(|(r, _)| *r == receiver) {
            self.runtime_models.push((receiver, self.parameters.len()));
            self.parameters.push((u32::MAX, Term::Sort { level: 1 }));
        }
    }
    fn model(&self, receiver: &Receiver) -> Option<Term> {
        if let Some((_, position)) = self.runtime_models.iter().find(|(r, _)| r == receiver) {
            return Some(Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            });
        }
        traits::concrete_model(receiver)
    }

    fn bind_witness(&mut self, receiver: Receiver, tr: proverb_resolve::ItemId) {
        let interface = &self.traits.interfaces[&tr];
        let model = if interface.self_model {
            if self.model(&receiver).is_none() {
                self.bind_model(receiver.clone());
            }
            self.model(&receiver)
        } else {
            None
        };
        let ty = interface.type_at(model);
        self.witness_parameters
            .push((receiver, tr, self.parameters.len()));
        self.parameters.push((u32::MAX, ty));
    }

    fn bind_default_members(&mut self, tr: proverb_resolve::ItemId) {
        if self.traits.interfaces[&tr].self_model {
            self.bind_model(Receiver::SelfType);
        }
        let needed = self
            .traits
            .default_members(self.resolved, self.checked, self.current);
        for member in needed {
            let ty = self.member_type(tr, member);
            self.member_parameters
                .push((tr, member, self.parameters.len()));
            self.parameters.push((u32::MAX, ty));
        }
    }
    fn member_type(&self, tr: proverb_resolve::ItemId, member: usize) -> Term {
        let interface = &self.traits.interfaces[&tr];
        let model = interface
            .self_model
            .then(|| self.model(&Receiver::SelfType).unwrap());
        let members = interface.members_at(model);
        let values = (0..member)
            .map(|m| {
                self.member_parameters
                    .iter()
                    .find(|(t, i, _)| *t == tr && *i == m)
                    .map(|(_, _, p)| Term::Bound {
                        index: (self.parameters.len() - 1 - p) as u32,
                    })
                    // A missing, unused prefix is replaced with a loose index.
                    // The default dependency closure ensures any used prefix is bound.
                    .unwrap_or(Term::Bound {
                        index: u32::MAX / 2,
                    })
            })
            .collect::<Vec<_>>();
        traits::instantiate(&members[member].ty, &values, 0)
    }
    fn close_from(&self, from: usize, mut expression: Term, lambda: bool) -> Term {
        for (_, ty) in self.parameters[from..].iter().rev() {
            expression = if lambda {
                lam(ty.clone(), expression)
            } else {
                pi(ty.clone(), expression)
            };
        }
        expression
    }
    fn close(&self, expression: Term, lambda: bool) -> Term {
        self.close_from(0, expression, lambda)
    }
    fn check(&mut self, expression: Term, expected: Term) -> bool {
        self.environment
            .check(self.close(expression, true), self.close(expected, false))
            .is_ok()
    }
    fn infer(&mut self, expression: Term, at: Node<'_>) -> Result<Term> {
        let checked = self
            .environment
            .infer(self.close(expression, true))
            .map_err(|_| self.mismatch(at))?;
        let mut ty = checked.type_();
        for _ in &self.parameters {
            let Term::Pi { body, .. } = ty else {
                return Err(self.mismatch(at));
            };
            ty = body;
        }
        Ok(ty.clone())
    }
    fn mismatch(&self, at: Node<'_>) -> Box<Diagnostic> {
        Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                "this logical expression does not have the required type",
                at.span(),
                "type does not match",
            )
            .note(format!("the expression is `{}`", at.text(self.text)))
            .help("check the logical parameter and result types of the values used here"),
        )
    }
    fn path(&mut self, n: Node<'_>) -> Result<Term> {
        let segments: Vec<_> = n.children().filter(|n| n.kind() == K::PathSeg).collect();
        if n.child(K::ValueArgs).is_some()
            || segments.iter().any(|s| s.child(K::ValueArgs).is_some())
        {
            return Err(unsupported(n, "this indexed logical call"));
        }
        if let [segment] = segments.as_slice()
            && let Some(token) = segment.child(K::Ident)
            && matches!(resolved_at(self.resolved,self.file,token.index()),
                Some(Def::Planned(i)) if proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf")
        {
            let args = segment
                .child(K::GenericArgs)
                .map(children)
                .unwrap_or_default();
            let [argument] = args.as_slice() else {
                return Err(unsupported(n, "a model type without one explicit argument"));
            };
            let parts = children(*argument);
            let [part] = parts.as_slice() else {
                return Err(unsupported(*argument, "this runtime model type"));
            };
            if part.kind() != K::PathSeg
                || part.child(K::GenericArgs).is_some()
                || part.child(K::ValueArgs).is_some()
                || argument.child(K::ValueArgs).is_some()
            {
                return Err(unsupported(*argument, "this runtime model type"));
            }
            let name = part
                .children()
                .find(|n| matches!(n.kind(), K::Ident | K::SelfUpper))
                .ok_or_else(|| unsupported(*argument, "this runtime model type"))?;
            let receiver = self.traits.receiver_token(self, name)?;
            return self.model(&receiver).ok_or_else(|| {
                unsupported(
                    *argument,
                    "this runtime model type outside its represented model context",
                )
            });
        }
        if let Some(term) = self.traits.method(self, n)? {
            return Ok(term);
        }
        let token = segments
            .last()
            .and_then(|s| {
                s.children()
                    .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))
            })
            .ok_or_else(|| unsupported(n, "this logical path"))?;
        let target = resolved_at(self.resolved, self.file, token.index());
        if !matches!(target, Some(Def::Item(_)))
            && segments
                .last()
                .is_some_and(|s| s.child(K::GenericArgs).is_some())
        {
            return Err(unsupported(n, "arguments on this logical type or value"));
        }
        match target {
            Some(Def::Local(local))
                if self
                    .local_values
                    .iter()
                    .any(|(decl, _, _)| *decl == local.decl) =>
            {
                let (_, value, depth) = self
                    .local_values
                    .iter()
                    .rev()
                    .find(|(decl, _, _)| *decl == local.decl)
                    .unwrap();
                Ok(traits::shifted(
                    value,
                    (self.parameters.len() - depth) as u32,
                    0,
                ))
            }
            Some(Def::Local(local)) => self
                .parameters
                .iter()
                .rev()
                .position(|(decl, _)| *decl == local.decl)
                .map(|index| Term::Bound {
                    index: index as u32,
                })
                .ok_or_else(|| unsupported(n, "this logical local")),
            Some(Def::Item(item)) => {
                let id = self
                    .checked
                    .sigs
                    .fn_of_item
                    .get(&item)
                    .ok_or_else(|| unsupported(n, "this logical declaration"))?;
                let f = &self.checked.sigs.fns[id.0 as usize];
                if !f.logic {
                    return Err(unsupported(n, "a runtime function in pure logical code"));
                }
                let name = self
                    .names
                    .fns
                    .get(id)
                    .ok_or_else(|| unsupported(n, "this logical library function"))?;
                let arguments = segments
                    .last()
                    .and_then(|s| s.child(K::GenericArgs))
                    .map(children)
                    .unwrap_or_default();
                if arguments.len() != f.generics.len() {
                    return Err(unsupported(
                        n,
                        "inferred or mismatched logical type arguments",
                    ));
                }
                let mut actual = vec![];
                for (parameter, a) in f.generics.iter().zip(arguments) {
                    let required: Vec<_>=f.bounds.iter().filter(|b| self.traits.interfaces.contains_key(&b.interface)
                        && b.arguments.is_empty()
                        && matches!(self.checked.sigs.interner.global_kind(b.receiver),proverb_types::Kind::Param(i) if f.generics[i as usize].decl==parameter.decl))
                        .map(|b|b.interface).collect();
                    if !required.is_empty() {
                        let receiver = self.traits.receiver(self, a)?;
                        self.traits.classes(self, &receiver, parameter, a)?;
                        if required
                            .iter()
                            .any(|tr| self.traits.interfaces[tr].self_model)
                        {
                            actual.push(self.model(&receiver).ok_or_else(|| {
                                unsupported(a, "this logical type argument's model")
                            })?);
                        }
                        for tr in required {
                            actual.push(self.traits.witness(self, &receiver, tr, a)?);
                        }
                        continue;
                    }
                    if a.kind() == K::PathType {
                        let last = a
                            .children()
                            .filter(|s| s.kind() == K::PathSeg)
                            .last()
                            .and_then(|s| s.child(K::Ident));
                        if last.is_some_and(|t| matches!(resolved_at(self.resolved,self.file,t.index()),
                            Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].1 == "prim")) {
                            return Err(unsupported(a,"a runtime type argument to a Logical parameter"));
                        }
                    }
                    let ty = self.ty(a)?;
                    if self.infer(ty.clone(), a)? != (Term::Sort { level: 1 }) {
                        return Err(unsupported(
                            a,
                            "universe-polymorphic logical type arguments",
                        ));
                    }
                    actual.push(ty);
                }
                let _ = name;
                Ok(apps(c(&self.traits.function_name(*id, self.names)), actual))
            }
            Some(Def::Builtin(i)) => self.builtin(n, proverb_resolve::names::BUILTIN[i as usize].0),
            Some(Def::Planned(i)) => self.builtin(n, proverb_resolve::names::PLANNED[i as usize].0),
            _ => Err(unsupported(n, "this logical path")),
        }
    }
    fn builtin(&self, n: Node<'_>, name: &str) -> Result<Term> {
        match name {
            "Nat" => Ok(c("Nat")),
            "Bool" | "bool" => Ok(c("Bool")),
            "Prop" => Ok(Term::Sort { level: 0 }),
            "True" | "False" => Ok(c(name)),
            _ => Err(unsupported(n, "this logical builtin")),
        }
    }
    fn ty(&mut self, n: Node<'_>) -> Result<Term> {
        match n.kind() {
            K::ProofType => self.expr(one(n)?),
            K::PathType => self.path(n),
            K::ArrowType => {
                let parts = children(n);
                let [domain, range] = parts.as_slice() else {
                    return Err(unsupported(n, "this logical function type"));
                };
                let domain = self.ty(*domain)?;
                // The anonymous arrow binder shifts every enclosing source
                // parameter in its range. It has no source declaration token.
                self.parameters.push((u32::MAX, domain.clone()));
                let range = self.ty(*range);
                self.parameters.pop();
                Ok(pi(domain, range?))
            }
            _ => Err(unsupported(n, "this logical type")),
        }
    }
    fn expr(&mut self, n: Node<'_>) -> Result<Term> {
        match n.kind() {
            K::PathExpr | K::PathType => self.path(n),
            K::QualifiedExpr => self
                .traits
                .method(self, n)?
                .ok_or_else(|| unsupported(n, "this qualified logical member")),
            K::ParenExpr | K::ExprStmt => self.expr(one(n)?),
            K::UnfoldExpr => self.unfold(one(n)?),
            K::Block => self.inferred_block(n),
            K::ClosureExpr => self.logical_closure(n),
            K::ProveExpr => self.prove_expression(n),
            K::Lit => {
                let token = n
                    .children()
                    .next()
                    .ok_or_else(|| unsupported(n, "this logical literal"))?;
                match token.kind() {
                    K::True => Ok(c("Bool.true")),
                    K::False => Ok(c("Bool.false")),
                    K::Int => {
                        let value = token.text(self.text).replace('_', "");
                        if value.bytes().all(|c| c.is_ascii_digit()) {
                            Ok(Term::Nat { value })
                        } else {
                            Err(unsupported(n, "this logical integer spelling"))
                        }
                    }
                    _ => Err(unsupported(n, "this logical literal")),
                }
            }
            K::CallExpr => {
                let target = children(n)
                    .into_iter()
                    .find(|n| n.kind() != K::Args)
                    .ok_or_else(|| unsupported(n, "this logical call"))?;
                if let Some(value) = self.equality_helper(n, target)? {
                    return Ok(value);
                }
                let mut f = self.expr(target)?;
                let args = n.child(K::Args).map(children).unwrap_or_default();
                for argument in args {
                    let ty = self.infer(f.clone(), target)?;
                    let Term::Pi { domain, .. } = ty else {
                        return Err(self.mismatch(argument));
                    };
                    let value = self.logical_value(argument, &domain, argument)?;
                    f = app(f, value);
                }
                Ok(f)
            }
            K::BinExpr => {
                let es = children(n);
                if es.len() != 2 {
                    return Err(unsupported(n, "this logical operator"));
                }
                let a = self.expr(es[0])?;
                let b = self.expr(es[1])?;
                let op = n
                    .children()
                    .filter(|n| n.is_token())
                    .map(|n| n.text(self.text))
                    .collect::<String>();
                match op.as_str() {
                    "+" | "-" | "*" | "<=" => Ok(apps(
                        c(match op.as_str() {
                            "+" => "Nat.add",
                            "-" => "Nat.sub",
                            "*" => "Nat.mul",
                            _ => "Nat.le",
                        }),
                        [a, b],
                    )),
                    "<" => Ok(apps(c("Nat.le"), [app(c("Nat.succ"), a), b])),
                    ">" => Ok(apps(c("Nat.le"), [app(c("Nat.succ"), b), a])),
                    ">=" => Ok(apps(c("Nat.le"), [b, a])),
                    "===" | "==" => {
                        let ty = self.infer(a.clone(), es[0])?;
                        if op == "=="
                            && !matches!(&ty, Term::Constant {name,levels} if levels.is_empty() && matches!(name.as_str(), "Nat" | "Bool"))
                        {
                            return Err(unsupported(
                                n,
                                "the declared equivalence of this logical type",
                            ));
                        }
                        let sort = self.infer(ty.clone(), es[0])?;
                        let Term::Sort { level } = sort else {
                            return Err(self.mismatch(n));
                        };
                        Ok(apps(cu("Eq", vec![level]), [ty, a, b]))
                    }
                    "&&" | "||" => Ok(apps(c(if op == "&&" { "And" } else { "Or" }), [a, b])),
                    "==>" => {
                        if !self.check(a.clone(), Term::Sort { level: 0 })
                            || !self.check(b.clone(), Term::Sort { level: 0 })
                        {
                            return Err(self.mismatch(n));
                        }
                        Ok(pi(a, traits::shifted(&b, 1, 0)))
                    }
                    _ => Err(unsupported(n, "this logical operator")),
                }
            }
            _ => Err(unsupported(n, "this logical expression")),
        }
    }
    fn proof(&mut self, original_goal: &Term) -> Option<Term> {
        if let Some(proof) = self.proof_base(original_goal) {
            return Some(proof);
        }
        self.proof_rewritten(original_goal)
    }
    fn logical_value(&mut self, body: Node<'_>, ty: &Term, result: Node<'_>) -> Result<Term> {
        if body.kind() == K::Block {
            return self.logical_block(body, ty, result);
        }
        let value = if body.kind() == K::Hole {
            if self.infer(ty.clone(), result)? != (Term::Sort { level: 0 }) {
                return Err(Box::new(
                    Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        "a hole can only stand for a proof",
                        body.span(),
                        "a value is required here",
                    )
                    .also(result.span(), "this result is not a proof")
                    .help("write the logical value that this function returns"),
                ));
            }
            self.proof(ty).ok_or_else(|| {
                Box::new(codes::logical_proof(
                    body.span(),
                    result.text(self.text),
                    result.span(),
                ))
            })?
        } else {
            self.expr(body)?
        };
        self.convert(value, ty).ok_or_else(|| self.mismatch(body))
    }
    fn logical_block(
        &mut self,
        block: Node<'_>,
        expected: &Term,
        result: Node<'_>,
    ) -> Result<Term> {
        let rewrites = self.rewrites.len();
        let local_values = self.local_values.len();
        let answer = (|| {
            let statements = children(block);
            let Some((tail, prefix)) = statements.split_last() else {
                return Err(unsupported(block, "an empty logical body"));
            };
            for statement in prefix {
                self.logical_statement(*statement)?;
            }
            if let Some(semi) = tail.child(K::Semi) {
                return Err(Box::new(
                    Diagnostic::new(
                        proverb_types::codes::MISMATCH,
                        "this block discards its final value",
                        semi.span(),
                        "the semicolon discards this value",
                    )
                    .also(result.span(), "the function requires this result")
                    .help("remove the final semicolon to return the value"),
                ));
            }
            self.logical_value(one(*tail)?, expected, result)
        })();
        self.local_values.truncate(local_values);
        self.rewrites.truncate(rewrites);
        answer
    }
    fn logical_statement(&mut self, statement: Node<'_>) -> Result<()> {
        match statement.kind() {
            K::RewriteStmt => self.add_rewrite(statement)?,
            K::ExprStmt => {
                let expression = one(statement)?;
                let value = self.expr(expression)?;
                let ty = self.infer(value.clone(), expression)?;
                if !self.check(ty, Term::Sort { level: 0 }) {
                    return Err(unsupported(statement, "this non-proof logical statement"));
                }
                if expression.kind() == K::ProveExpr {
                    self.local_values
                        .push((u32::MAX, value, self.parameters.len()));
                }
            }
            K::LetStmt => {
                let name = statement
                    .child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .ok_or_else(|| unsupported(statement, "this logical binding pattern"))?;
                let mut after_eq = false;
                let value = statement
                    .children()
                    .find(|n| {
                        if n.kind() == K::Eq {
                            after_eq = true;
                            return false;
                        }
                        after_eq && !n.is_token()
                    })
                    .ok_or_else(|| unsupported(statement, "an uninitialized logical binding"))?;
                let annotation = statement
                    .children()
                    .skip_while(|n| n.kind() != K::Colon)
                    .skip(1)
                    .find(|n| !n.is_token());
                let (_ty, value) = if let Some(annotation) = annotation {
                    let ty = self.ty(annotation)?;
                    let value = self.logical_value(value, &ty, annotation)?;
                    (ty, value)
                } else {
                    let value_term = self.expr(value)?;
                    let ty = self.infer(value_term.clone(), value)?;
                    (ty, value_term)
                };
                self.local_values
                    .push((name.index(), value, self.parameters.len()));
            }
            _ => return Err(unsupported(statement, "this logical statement")),
        }
        Ok(())
    }
    fn proof_base(&mut self, original_goal: &Term) -> Option<Term> {
        let reduced = self
            .environment
            .reduce_type(self.close(original_goal.clone(), false))
            .ok()?;
        let mut goal = &reduced;
        for _ in &self.parameters {
            let Term::Pi { body, .. } = goal else {
                return None;
            };
            goal = body;
        }
        let mut candidates = (0..self.parameters.len())
            .map(|index| Term::Bound {
                index: index as u32,
            })
            .collect::<Vec<_>>();
        candidates.extend(self.local_values.iter().map(|(_, value, depth)| {
            traits::shifted(value, (self.parameters.len() - depth) as u32, 0)
        }));
        candidates.push(c("True.intro"));
        if let Term::Pi { domain, body } = goal {
            self.parameters.push((u32::MAX, (**domain).clone()));
            let proof = self.proof(body);
            self.parameters.pop();
            if let Some(proof) = proof {
                candidates.push(lam((**domain).clone(), proof));
            }
        }
        let mut head = goal;
        let mut arguments = vec![];
        while let Term::App { r#fn, arg } = head {
            arguments.push((**arg).clone());
            head = r#fn;
        }
        arguments.reverse();
        if let Term::Constant { name, levels } = head {
            match (name.as_str(), arguments.as_slice()) {
                ("Eq", [ty, left, _]) => candidates.push(apps(
                    cu("Eq.refl", levels.clone()),
                    [ty.clone(), left.clone()],
                )),
                ("Nat.le", [left, _]) => candidates.push(app(c("Nat.le.refl"), left.clone())),
                ("And", [left, right]) => {
                    if let (Some(l), Some(r)) = (self.proof(left), self.proof(right)) {
                        candidates.push(apps(c("And.intro"), [left.clone(), right.clone(), l, r]));
                    }
                }
                _ => {}
            }
        }
        for (receiver, tr, position) in &self.witness_parameters {
            let interface = &self.traits.interfaces[tr];
            let model = if interface.self_model {
                self.model(receiver)
            } else {
                None
            };
            if interface.self_model && model.is_none() {
                continue;
            }
            let members = interface.members_at(model);
            let witness = Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            };
            for (index, _) in members.iter().enumerate().filter(|(_, m)| m.level == 0) {
                let law = traits::projection(&members, index, witness.clone());
                candidates.push(law.clone());
                for argument in 0..self.parameters.len() {
                    candidates.push(app(
                        law.clone(),
                        Term::Bound {
                            index: argument as u32,
                        },
                    ));
                }
            }
        }
        for candidate in &candidates {
            if self.possible_bound_candidate(candidate, goal)
                && let Some(proof) = self.convert(candidate.clone(), original_goal)
            {
                return Some(proof);
            }
        }
        self.proof_from_facts(original_goal, &candidates)
    }
}

/// Typed calls in a guarantee select the typed kernel path for the complete
/// guarantee. No failure on this path can fall back to boolean search.
pub(crate) fn typed_postcondition(resolved: &Resolved, checked: &Checked, id: FnId) -> bool {
    let f = &checked.sigs.fns[id.0 as usize];
    if f.logic {
        return false;
    }
    let file = resolved.world.file(f.file);
    let Some(gives) = file.parsed.tree.node(f.node).child(K::Gives) else {
        return false;
    };
    let span = gives.span();
    // Contract calls are not in the runtime BodyCall table. A deferred member
    // call must take the typed path; that path resolves its trait declaration
    // and rejects unsupported or runtime-only members without a search fallback.
    fn member_call(resolved: &Resolved, file: FileId, n: Node<'_>) -> bool {
        if n.kind() == K::CallExpr
            && let Some(target) = children(n).into_iter().find(|c| c.kind() != K::Args)
        {
            let token = match target.kind() {
                K::QualifiedExpr => target.child(K::Ident),
                K::PathExpr => target
                    .children()
                    .filter(|s| s.kind() == K::PathSeg)
                    .last()
                    .and_then(|s| s.child(K::Ident)),
                _ => None,
            };
            if token.is_some_and(|t| resolved_at(resolved, file, t.index()) == Some(Def::Member)) {
                return true;
            }
        }
        children(n)
            .into_iter()
            .any(|c| member_call(resolved, file, c))
    }
    if member_call(resolved, f.file, gives) {
        return true;
    }
    resolved.files[f.file.0 as usize].uses.iter().any(|u| {
        let at = file.parsed.tree.node(u.at).span();
        if at.start < span.start || at.end > span.end {
            return false;
        }
        let Def::Item(item) = u.def else {
            return false;
        };
        checked
            .sigs
            .fn_of_item
            .get(&item)
            .is_some_and(|id| checked.sigs.fns[id.0 as usize].logic)
    })
}

/// Returns exactly the function declarations handled here, including failures
/// already diagnosed. Unsupported generic/resource forms retain the existing
/// explicit gap diagnostic; they are never erased as though checked.
pub(crate) fn elaborate(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    program: &mut proverb_core::Program,
    diags: &mut Vec<(FileId, Diagnostic)>,
) -> BTreeSet<u32> {
    let previous_errors = diags.len();
    let previous_definitions = program.logical_definitions.len();
    let mut traits = Traits::new(resolved, checked, names, diags);
    // Candidate identities are available to obligation construction. Their
    // definitions still have to be admitted in dependency order, and the core
    // independently checks every witness. Failed source exposes no annotation.
    annotate_traits(&traits, program, names, checked);
    let mut typed = BTreeSet::new();
    let mut runtime_targets = BTreeMap::new();
    for (i, f) in checked.sigs.fns.iter().enumerate() {
        let id = FnId(i as u32);
        if f.logic || !names.fns.contains_key(&id) {
            continue;
        }
        let Some(target) = runtime::Target::find(checked, names, program, id) else {
            continue;
        };
        if typed_postcondition(resolved, checked, id)
            || runtime::declared_member(checked, id)
                .is_some_and(|declared| typed_postcondition(resolved, checked, declared))
        {
            typed.insert(id.0);
            runtime_targets.insert(id.0, target);
            traits.tasks.insert(
                id.0,
                traits::Task {
                    function: Some(id),
                    default_for: None,
                    witness_for: None,
                    file: f.file,
                    name: format!("$source contract {}", id.0),
                },
            );
        }
    }
    let previous_posts: Vec<_> = runtime_targets
        .values()
        .map(|target| (*target, target.postcondition(program)))
        .collect();
    use runtime::TaskPart::{Certificate, Definition as Body, Predicate};
    let task_names = traits
        .tasks
        .iter()
        .map(|(id, t)| (t.name.as_str(), *id))
        .collect::<std::collections::HashMap<_, _>>();
    let dependency = |id| {
        if typed.contains(&id) {
            Predicate(id)
        } else {
            Body(id)
        }
    };
    let mut dependencies = BTreeMap::new();
    for id in traits.tasks.keys().copied() {
        let full = || traits.dependencies(resolved, checked, names, Body(id), &typed, &task_names);
        if typed.contains(&id) {
            let mut header =
                traits.dependencies(resolved, checked, names, Predicate(id), &typed, &task_names);
            if let Some(declared) = runtime::declared_member(checked, FnId(id))
                && typed.contains(&declared.0)
            {
                header.insert(declared.0);
            }
            dependencies.insert(
                Predicate(id),
                header.into_iter().map(dependency).collect::<BTreeSet<_>>(),
            );
            let (function, _) = runtime_targets[&id].data(program);
            // A required trait member declares a predicate, but has no body to
            // certify. Every other runtime task must check its own body.
            if function.body.is_none() && checked.sigs.fns[id as usize].trait_owner.is_some() {
                continue;
            }
            let mut body = full();
            body.extend(runtime::dependencies(
                checked,
                names,
                program,
                runtime_targets[&id],
                &typed,
            ));
            body.extend(traits.runtime_dependencies(program, runtime_targets[&id], &task_names));
            let mut body = body.into_iter().map(dependency).collect::<BTreeSet<_>>();
            body.insert(Predicate(id));
            dependencies.insert(Certificate(id), body);
        } else {
            dependencies.insert(Body(id), full().into_iter().map(dependency).collect());
        }
    }
    let mut handled = BTreeSet::new();
    let mut completed = BTreeSet::new();
    let mut failures = BTreeSet::new();
    let mut source_predicates = BTreeMap::new();
    let mut environment = CheckedLogicEnv::new(program.logical_definitions.clone());
    while !dependencies.is_empty() {
        let ready = dependencies
            .iter()
            .find(|(_, deps)| deps.iter().all(|d| completed.contains(d)))
            .map(|(part, _)| *part);
        let Some(part) = ready else {
            // Runtime calls use declarations, but a logical body or law must
            // never depend on its own unfinished proof, even through defaults.
            let part = *dependencies.keys().next().unwrap();
            let id = part.id();
            let diagnostic = if dependencies
                .keys()
                .any(|part| traits.tasks[&part.id()].witness_for.is_some())
            {
                codes::logical_cycle(traits.task_span(resolved, checked, id))
            } else {
                codes::not_yet(
                    traits.task_span(resolved, checked, id),
                    "declared here",
                    "this recursive logical definition",
                )
            };
            diags.push((traits.task_file(checked, id), diagnostic));
            handled.extend(dependencies.keys().map(|part| part.id()));
            break;
        };
        let prerequisites = dependencies.remove(&part).unwrap();
        let id = part.id();
        handled.insert(id);
        if prerequisites.iter().any(|d| failures.contains(d)) {
            failures.insert(part);
            completed.insert(part);
            continue;
        }
        let task = &traits.tasks[&id];
        let admitted = match environment {
            Ok(e) => e,
            Err(ref error) => {
                diags.push((
                    traits.task_file(checked, id),
                    codes::core_rejected(traits.task_span(resolved, checked, id), error),
                ));
                handled.extend(dependencies.keys().map(|part| part.id()));
                break;
            }
        };
        let (lowered, mut next, source_arity) = if let Some(source) = task.witness_for {
            (Ok(traits.witness_definition(source)), admitted, None)
        } else if let Some(source) = task.default_for {
            (
                Ok(traits.default_definition(resolved, checked, id, source)),
                admitted,
                None,
            )
        } else {
            let fid = task.function.unwrap();
            let f = &checked.sigs.fns[fid.0 as usize];
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            let mut cx = Context::new(
                resolved,
                checked,
                names,
                &traits,
                fid,
                task.default_for,
                admitted,
            );
            let lowered = if f.logic {
                function(&mut cx, decl, task.name.clone())
            } else if let Some(target) = runtime_targets.get(&id) {
                let (mut core, scope) = target.data(program);
                if matches!(part, Certificate(_)) {
                    core.typed_postcondition = source_predicates.get(&id).cloned();
                }
                let result = runtime::check_source_structure(resolved, checked, fid)
                    .and_then(|()| {
                        postcondition(
                            &mut cx,
                            decl,
                            f,
                            &mut core,
                            program,
                            &scope,
                            matches!(part, Predicate(_)),
                        )
                    })
                    .and_then(|definition| {
                        if matches!(part, Predicate(_)) {
                            source_predicates.insert(
                                id,
                                core.typed_postcondition
                                    .clone()
                                    .expect("checked source predicate"),
                            );
                        }
                        runtime::canonicalize(
                            program,
                            &traits,
                            *target,
                            &mut core,
                            decl.child(K::Gives).unwrap_or(decl),
                        )?;
                        Ok(definition)
                    });
                if result.is_ok() {
                    target.set_postcondition(program, core.typed_postcondition);
                }
                result
            } else {
                Err(unsupported(decl, "this typed contract declaration"))
            };
            (
                lowered,
                cx.environment,
                f.logic.then_some(cx.parameters.len()),
            )
        };
        let lowered=lowered.and_then(|d| {
            if let Some(expected)=traits.expected_member_type(id) && expected!=d.0.r#type {
                return Err(Box::new(Diagnostic::new(proverb_types::codes::MISMATCH,
                    "the logical method's signature does not match its trait declaration",
                    traits.task_span(resolved,checked,id),"a different declared signature")
                    .note("parameter names may change; the parameter and result types must retain the trait's structure")
                    .help("use the trait's declared signature, and expose stronger guarantees through a separate ordinary method")));
            }
            Ok(d)
        });
        match lowered {
            Ok(d) => {
                let definitions = if let Some(arity) = source_arity {
                    unfold::result_level(&mut next, &d.0, arity)
                        .and_then(|level| unfold::definition(&d.0, d.1, level, arity))
                } else {
                    Ok(vec![d.0])
                };
                environment = definitions.and_then(|definitions| {
                    for definition in definitions {
                        next = next.with_definition(definition.clone())?;
                        program.logical_definitions.push(definition);
                    }
                    Ok(next)
                });
            }
            Err(d) => {
                environment = Ok(next);
                diags.push((
                    task.function
                        .map(|fid| checked.sigs.fns[fid.0 as usize].file)
                        .unwrap_or(task.file),
                    *d,
                ));
                failures.insert(part);
            }
        }
        completed.insert(part);
        // Diagnose even a failure on the final definition, before handing any
        // candidate certificates to the independent core checker.
        if let Err(error) = &environment {
            diags.push((
                traits.task_file(checked, id),
                codes::core_rejected(traits.task_span(resolved, checked, id), error),
            ));
            handled.extend(dependencies.keys().map(|part| part.id()));
            break;
        }
    }
    // A failed source file exposes no evidence annotation. The partial
    // program remains available for independent diagnostics, while its source
    // errors prevent execution/publication as a checked program.
    if diags.len() != previous_errors {
        program.logical_definitions.truncate(previous_definitions);
        for (target, post) in previous_posts {
            target.set_postcondition(program, post);
        }
        for t in &mut program.generics.traits {
            t.logical_interface = None;
            t.logical_models.clear();
        }
        for d in &mut program.generics.impls {
            d.logical_witness = None;
        }
        return handled;
    }
    handled
}
fn annotate_traits(
    traits: &Traits,
    program: &mut proverb_core::Program,
    names: &Names,
    checked: &Checked,
) {
    for (id, interface) in &traits.interfaces {
        if let Some(t) = program
            .generics
            .traits
            .iter_mut()
            .find(|t| t.name == names.items[id])
        {
            t.logical_models = if interface.self_model {
                vec!["Self".into()]
            } else {
                vec![]
            };
            t.logical_interface = Some(interface.ty.clone());
        }
    }
    for imp in &traits.implementations {
        let source = &checked.sigs.impls[imp.source];
        if let Some(d) = program
            .generics
            .impls
            .iter_mut()
            .find(|d| d.name == format!("impl {}:{}", source.file.0, source.node))
        {
            d.logical_witness = Some(c(&traits.tasks[&imp.task].name));
        }
    }
}

fn signature<'s>(
    cx: &mut Context<'_>,
    decl: Node<'s>,
    bind_traits: bool,
) -> Result<(Node<'s>, Term)> {
    if decl.child(K::Needs).is_some()
        || decl.child(K::Gives).is_some()
        || decl.child(K::WhereClause).is_some()
    {
        return Err(unsupported(decl, "contracts on this pure logical function"));
    }
    if bind_traits
        && cx.self_impl.is_none()
        && cx.checked.sigs.fns[cx.current.0 as usize].owner.is_none()
        && let Some(tr) = cx.checked.sigs.fns[cx.current.0 as usize].trait_owner
        && cx.traits.interfaces.contains_key(&tr)
    {
        cx.bind_default_members(tr);
    }
    for generic in decl.child(K::Generics).map(children).unwrap_or_default() {
        if generic.child(K::Eq).is_some() {
            return Err(unsupported(
                generic,
                "a default on this logical type parameter",
            ));
        }
        let Some(token) = generic.child(K::Ident) else {
            return Err(unsupported(generic, "this logical generic parameter"));
        };
        let mut logical = false;
        let mut trait_bounds = vec![];
        let mut copy = false;
        for bound in generic.child(K::Bounds).map(children).unwrap_or_default() {
            let path = bound.child(K::PathType);
            let segments = path.map(children).unwrap_or_default();
            let name = segments.last().and_then(|s| s.child(K::Ident));
            let def = name.and_then(|t| resolved_at(cx.resolved, cx.file, t.index()));
            let builtin = match def {
                Some(Def::Builtin(i)) => Some(proverb_resolve::names::BUILTIN[i as usize].0),
                Some(Def::Planned(i)) => Some(proverb_resolve::names::PLANNED[i as usize].0),
                _ => None,
            };
            if builtin == Some("Discard")
                && path.is_none_or(|p| p.child(K::ValueArgs).is_none())
                && bound.child(K::Question).is_some()
                && bound.child(K::Bang).is_none()
                && segments
                    .iter()
                    .all(|s| s.child(K::GenericArgs).is_none() && s.child(K::ValueArgs).is_none())
            {
                continue;
            }
            if bound.child(K::Question).is_some()
                || bound.child(K::Bang).is_some()
                || path.is_some_and(|p| p.child(K::ValueArgs).is_some())
                || segments
                    .iter()
                    .any(|s| s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
            {
                return Err(unsupported(bound, "this logical generic requirement"));
            }
            match builtin {
                Some("Logical") => logical = true,
                Some("Copy") => copy = true,
                Some("Discard") => {}
                _ => match def {
                    Some(Def::Item(tr))
                        if bind_traits && cx.traits.interfaces.contains_key(&tr) =>
                    {
                        trait_bounds.push(tr)
                    }
                    _ => return Err(unsupported(bound, "this logical generic requirement")),
                },
            }
        }
        if !trait_bounds.is_empty() && !logical && !copy && generic.kind() == K::GenericParam {
            if trait_bounds
                .iter()
                .any(|tr| cx.traits.interfaces[tr].self_model)
            {
                cx.bind_model(Receiver::Local(token.index()));
            }
            for tr in trait_bounds {
                cx.bind_witness(Receiver::Local(token.index()), tr);
            }
            continue;
        }
        if !trait_bounds.is_empty() {
            return Err(unsupported(
                generic,
                "a logical carrier with trait evidence",
            ));
        }
        // A kernel type contains pure logical values, never linear resource
        // permissions. Do not erase the distinction for a possibly-resource
        // type parameter; that requires the resource-step integration.
        if generic.kind() != K::GenericParam || !logical || !copy {
            return Err(unsupported(
                generic,
                "a pure logical type parameter without Logical and Copy bounds",
            ));
        }
        cx.parameters.push((token.index(), Term::Sort { level: 1 }));
    }
    for param in decl.child(K::Params).map(children).unwrap_or_default() {
        if param.kind() != K::Param {
            return Err(unsupported(param, "this logical parameter"));
        }
        let token = param
            .child(K::Ident)
            .ok_or_else(|| unsupported(param, "this logical parameter"))?;
        let ty = cx.ty(one(param)?)?;
        cx.parameters.push((token.index(), ty));
    }
    let result = decl
        .child(K::Ret)
        .ok_or_else(|| unsupported(decl, "a logical function without a result type"))?;
    let result = one(result)?;
    let ty = cx.ty(result)?;
    Ok((result, ty))
}

fn function(cx: &mut Context<'_>, decl: Node<'_>, name: String) -> Result<(Definition, u32)> {
    cx.traits.bind_implementation(cx);
    let (result, ty) = signature(cx, decl, true)?;
    let body = decl
        .child(K::Block)
        .ok_or_else(|| unsupported(decl, "a bodyless logical declaration"))?;
    let value = cx.logical_block(body, &ty, result)?;
    let type_ = cx.close(ty, false);
    let sort = cx
        .environment
        .infer(type_.clone())
        .map_err(|_| cx.mismatch(result))?;
    let Term::Sort { level } = sort.type_() else {
        return Err(cx.mismatch(result));
    };
    Ok((
        Definition {
            name,
            r#type: type_,
            value: cx.close(value, true),
            opaque_body: true,
        },
        *level,
    ))
}

fn postcondition(
    cx: &mut Context<'_>,
    decl: Node<'_>,
    f: &proverb_types::FnSig,
    core: &mut proverb_core::FnDecl,
    program: &proverb_core::Program,
    scope: &proverb_core::generics::environment::Scope,
    declaration_only: bool,
) -> Result<(Definition, u32)> {
    use proverb_core::{Ty, TypedPostcondition};
    let generic = &scope.parameters;
    let bounds = &scope.bounds;
    for source in &f.generics {
        let receiver = if f.trait_owner.is_some() && source.name == "Self" {
            Receiver::SelfType
        } else {
            Receiver::Local(source.decl)
        };
        cx.runtime_models.push((receiver, cx.parameters.len()));
        cx.parameters.push((u32::MAX, Term::Sort { level: 1 }));
    }
    let mut evidence = vec![];
    for bound in bounds {
        let Some(tr) = cx
            .traits
            .interfaces
            .keys()
            .find(|id| cx.names.items[*id] == bound.name)
        else {
            continue;
        };
        if evidence.contains(bound) {
            continue;
        }
        let Ty::Param(parameter) = &bound.receiver else {
            return Err(unsupported(
                decl,
                "this concrete logical bound in a runtime certificate",
            ));
        };
        if !bound.types.is_empty() || !bound.indices.is_empty() {
            return Err(unsupported(
                decl,
                "this parameterized logical bound in a runtime certificate",
            ));
        }
        let position = generic
            .iter()
            .position(|p| &p.name == parameter)
            .ok_or_else(|| unsupported(decl, "this logical bound's runtime model"))?;
        let source = &f.generics[position];
        let receiver = if f.trait_owner.is_some() && source.name == "Self" {
            Receiver::SelfType
        } else {
            Receiver::Local(source.decl)
        };
        cx.bind_witness(receiver, *tr);
        evidence.push(bound.clone());
    }
    let model = |ty: &Ty, count: usize| match ty {
        Ty::Param(name) => generic
            .iter()
            .position(|p| &p.name == name)
            .map(|position| Term::Bound {
                index: (count - 1 - position) as u32,
            }),
        Ty::Int(_) | Ty::TargetInt(_, false) => Some(c("Nat")),
        Ty::Bool => Some(c("Bool")),
        _ => None,
    };
    if decl.child(K::Needs).is_some() {
        return Err(unsupported(decl, "a typed contract with requirements"));
    }
    if core
        .params
        .iter()
        .any(|p| p.mode == proverb_core::Mode::Mut)
    {
        return Err(unsupported(
            decl,
            "a typed contract with mutable parameters",
        ));
    }
    let source_parameters = f
        .receiver
        .iter()
        .map(|(_, decl)| *decl)
        .chain(f.params.iter().map(|p| p.decl));
    if source_parameters.clone().count() != core.params.len() {
        return Err(unsupported(decl, "this runtime parameter telescope"));
    }
    for (source, parameter) in source_parameters.zip(&core.params) {
        let ty = model(&parameter.ty, cx.parameters.len())
            .ok_or_else(|| unsupported(decl, "this runtime snapshot type"))?;
        cx.parameters.push((source, ty));
    }
    let gives = decl.child(K::Gives).expect("selected typed guarantee");
    let mut post = if declaration_only {
        let result = decl
            .child(K::Ret)
            .and_then(|n| n.child(K::NamedRet))
            .map(children)
            .unwrap_or_default();
        let [result] = result.as_slice() else {
            return Err(unsupported(
                decl,
                "a typed postcondition without one named result",
            ));
        };
        let result = result
            .child(K::Ident)
            .ok_or_else(|| unsupported(*result, "this result binder"))?;
        let result_ty = model(&core.ret, cx.parameters.len())
            .ok_or_else(|| unsupported(result, "this runtime result snapshot"))?;
        cx.parameters.push((result.index(), result_ty));
        let mut propositions = vec![];
        for item in children(gives) {
            if item.child(K::If).is_some() {
                return Err(unsupported(item, "a conditional typed contract"));
            }
            let prop = item
                .child(K::ProofType)
                .ok_or_else(|| unsupported(item, "a permission in this typed contract"))?;
            propositions.push(cx.expr(one(prop)?)?);
        }
        let proposition = propositions
            .into_iter()
            .reduce(|a, b| apps(c("And"), [a, b]))
            .ok_or_else(|| unsupported(gives, "an empty typed contract"))?;
        if !cx.check(proposition.clone(), Term::Sort { level: 0 }) {
            return Err(cx.mismatch(gives));
        }
        let condition = cx.close(proposition, true);
        cx.parameters.pop();
        TypedPostcondition {
            proof_arguments: None,
            evidence,
            models: generic.iter().map(|p| Ty::Param(p.name.clone())).collect(),
            condition,
            proof: c("True.intro"),
        }
    } else {
        // The declaration task already checked this exact source predicate.
        // Keep its own telescope for the body proof; canonicalize subsequently
        // adapts the proof to the trait's public model/evidence telescope.
        core.typed_postcondition.clone().ok_or_else(|| {
            unsupported(decl, "a runtime certificate without its checked predicate")
        })?
    };
    if declaration_only {
        runtime::trim_unused_models(&mut post);
        let type_ = cx
            .environment
            .infer(post.condition.clone())
            .map_err(|_| cx.mismatch(gives))?
            .type_()
            .clone();
        let sort = cx
            .environment
            .infer(type_.clone())
            .map_err(|_| cx.mismatch(gives))?;
        let Term::Sort { level } = sort.type_() else {
            return Err(cx.mismatch(gives));
        };
        let definition = Definition {
            name: format!("$source predicate {}", cx.current.0),
            r#type: type_,
            value: post.condition.clone(),
            opaque_body: false,
        };
        core.typed_postcondition = Some(post);
        return Ok((definition, *level));
    }
    if let Some(block) = decl.child(K::Block) {
        for statement in children(block)
            .into_iter()
            .take_while(|n| entry_proof_statement(*n))
        {
            cx.logical_statement(statement)?;
            if statement.kind() == K::LetStmt {
                let (_, value, _) = cx.local_values.last().expect("checked logical binding");
                let ty = cx.infer(value.clone(), statement)?;
                if !cx.check(ty, Term::Sort { level: 0 }) {
                    return Err(unsupported(
                        statement,
                        "a non-proof binding in the erased proof prefix",
                    ));
                }
            }
        }
    }
    let (_, goal) =
        proverb_core::typed_postcondition::obligation_in(program, core, &post, generic, bounds)
            .map_err(|_| unsupported(decl, "this runtime body in a typed postcondition"))?;
    let mut body_goal = &goal;
    for _ in &cx.parameters {
        let Term::Pi { body, .. } = body_goal else {
            return Err(cx.mismatch(gives));
        };
        body_goal = body;
    }
    let proof = cx.proof(body_goal).ok_or_else(|| {
        Box::new(codes::postcondition_proof(
            gives.span(),
            gives.text(cx.text),
            decl.child(K::Block).unwrap_or(decl).span(),
        ))
    })?;
    let name = if f.owner.is_some() || f.trait_owner.is_some() {
        format!("$source postcondition member {}", cx.current.0)
    } else {
        format!("$source postcondition {}", core.name)
    };
    let mut definition = Definition {
        name: name.clone(),
        r#type: goal,
        value: cx.close(proof, true),
        opaque_body: false,
    };
    post.proof = c(&name);
    runtime::trim_certificate_models(&mut post, &mut definition);
    core.typed_postcondition = Some(post);
    Ok((definition, 0))
}
