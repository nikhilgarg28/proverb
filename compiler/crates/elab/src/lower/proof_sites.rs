//! Private markers bind erased source code to the exact lowered body before
//! cleanup. They are removed before proof planning and never become locals,
//! serialized core declarations or runtime storage.
use super::*;

pub(super) fn boundary(
    body: &Stmt,
    mut path: Vec<usize>,
    call: Option<&RVal>,
) -> Result<proverb_core::typed_postcondition::control::Boundary, String> {
    use proverb_core::typed_postcondition::control::{Boundary, Phase};
    let mut node = body;
    for (depth, index) in path.iter().enumerate() {
        node = match node {
            Stmt::Block(code) if *index == code.len() && depth + 1 == path.len() => {
                if call.is_some() {
                    return Err("a call witness has no following call".into());
                }
                path.pop();
                return Ok(Boundary {
                    path,
                    phase: Phase::After,
                });
            }
            Stmt::Block(code) => code.get(*index),
            Stmt::Ite(_, yes, no) => match index {
                0 => Some(&**yes),
                1 => Some(&**no),
                _ => None,
            },
            Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => arms.get(*index).map(|a| &a.body),
            Stmt::Loop(_, body) | Stmt::ExistOpen(.., body) | Stmt::ExistOpenAt(.., body)
                if *index == 0 =>
            {
                Some(&**body)
            }
            _ => None,
        }
        .ok_or("a source proof boundary has no exact core statement")?;
    }
    if let Some(expected) = call
        && !matches!(node, Stmt::Assign(_, actual) if actual == expected)
        && !node
            .held_call()
            .is_some_and(|(_, actual)| &actual == expected)
    {
        return Err("a call witness no longer precedes its original call".into());
    }
    Ok(Boundary {
        path,
        phase: Phase::Before,
    })
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct Markers {
    owned: HashMap<String, ProofEvent>,
    sources: FastSet<u32>,
    exports: HashMap<u32, (u32, FastSet<u32>)>,
    exported: FastSet<(u32, u32)>,
}

pub(super) struct Site {
    /// Child indices from the root Block. A Block's final boundary is its
    /// length; multiple ordered sites may name the same boundary.
    pub path: Vec<usize>,
    pub event: ProofEvent,
}

pub(super) struct Stripped {
    pub code: Vec<Stmt>,
    pub sites: Vec<Site>,
    /// Original root boundaries mapped to boundaries after marker removal.
    pub root_offsets: Vec<usize>,
}

impl Markers {
    /// The scope or location a marker opens (`Some(true, id)`) or closes
    /// (`Some(false, id)`).
    pub(crate) fn bracket(&self, stmt: &Stmt) -> Option<(bool, u32, bool)> {
        let Stmt::Var(name, _) = stmt else {
            return None;
        };
        match self.owned.get(name)? {
            ProofEvent::Enter { scope, .. } => Some((true, *scope, false)),
            ProofEvent::Leave(scope) => Some((false, *scope, false)),
            ProofEvent::Locate(node) => Some((true, *node, true)),
            ProofEvent::EndLocation(node) => Some((false, *node, true)),
            _ => None,
        }
    }

    /// Scope and branch IDs are private to the lowered body. Only diagnostic
    /// locations point back into the source tree.
    pub(crate) fn relocate_locations(&mut self, old: u32, new: u32, end: u32) -> Option<()> {
        for event in self.owned.values_mut() {
            if let ProofEvent::Locate(node) | ProofEvent::EndLocation(node) = event {
                let relative = node.checked_sub(old)?;
                *node = new.checked_add(relative).filter(|node| *node < end)?;
            }
        }
        Some(())
    }

    pub fn branch_id(&self) -> Result<u32, String> {
        self.owned
            .len()
            .try_into()
            .map_err(|_| "too many source proof boundaries".into())
    }

    pub fn insert(
        &mut self,
        event: ProofEvent,
        taken: &mut FastSet<String>,
    ) -> Result<Stmt, String> {
        match event {
            ProofEvent::Statement(source) if !self.sources.insert(source) => {
                return Err("a source proof was mapped more than once".into());
            }
            ProofEvent::Export {
                statement,
                value,
                target,
            } => {
                let Some((owner, leaves)) = self.exports.get(&statement) else {
                    return Err("a proof export has no declared value leaves".into());
                };
                if *owner != target || !leaves.contains(&value) {
                    return Err(
                        "a proof export differs from its declared value or destination".into(),
                    );
                }
                if !self.exported.insert((statement, value)) {
                    return Err("a source proof value was mapped more than once".into());
                }
            }
            _ => {}
        }
        let mut serial = self.owned.len();
        let name = loop {
            let name = format!("$proof site {serial}");
            if taken.insert(name.clone()) {
                break name;
            }
            serial += 1;
        };
        self.owned.insert(name.clone(), event);
        Ok(Stmt::Var(name, CTy::Unit))
    }

    pub fn begin_exports(
        &mut self,
        source: u32,
        target: u32,
        values: Vec<u32>,
    ) -> Result<(), String> {
        if !self.sources.insert(source) {
            return Err("a source proof was mapped more than once".into());
        }
        let count = values.len();
        let leaves: FastSet<_> = values.into_iter().collect();
        if leaves.len() != count {
            return Err("a source proof has duplicate value leaves".into());
        }
        self.exports.insert(source, (target, leaves));
        Ok(())
    }

    pub fn has_source(&self, source: u32) -> bool {
        self.sources.contains(&source)
            && self.exports.get(&source).is_none_or(|(_, leaves)| {
                leaves
                    .iter()
                    .all(|value| self.exported.contains(&(source, *value)))
            })
    }

    fn complete(&self) -> Result<(), String> {
        if self.sources.iter().any(|source| !self.has_source(*source)) {
            return Err("a source proof value was not mapped to its runtime boundary".into());
        }
        Ok(())
    }

    /// Source scopes are preserved through runtime cleanup by private markers,
    /// then represented as an optional exact structural checker overlay.
    pub(crate) fn strip_scoped(
        self,
        body: Stmt,
    ) -> Result<proverb_core::source_fact_scope::Code, String> {
        self.complete()?;
        use proverb_core::source_fact_scope::{Case, Code};
        struct Strip {
            owned: HashMap<String, ProofEvent>,
            seen: FastSet<String>,
        }
        fn group(mut code: Vec<Code>) -> Code {
            if code.len() == 1 {
                code.pop().unwrap()
            } else {
                Code::Block(code)
            }
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Region {
            Scope(u32),
            Location(u32),
        }

        impl Strip {
            fn cases(&mut self, arms: Vec<Arm>, parent: u32) -> Result<Vec<Case>, String> {
                arms.into_iter()
                    .map(|a| {
                        Ok(Case {
                            variant: a.variant,
                            binds: a.binds,
                            body: self.statement(a.body, parent)?,
                        })
                    })
                    .collect()
            }
            fn statement(&mut self, stmt: Stmt, parent: u32) -> Result<Code, String> {
                Ok(match stmt {
                    Stmt::Block(stmts) => {
                        let mut stack = vec![(Region::Scope(parent), Vec::new())];
                        for stmt in stmts {
                            if let Stmt::Var(name, ty) = &stmt
                                && let Some(event) = self.owned.get(name).cloned()
                            {
                                if *ty != CTy::Unit || !self.seen.insert(name.clone()) {
                                    return Err(
                                        "a private source-scope marker changed or repeated".into(),
                                    );
                                }
                                match event {
                                    ProofEvent::Enter { parent, scope } => {
                                        if stack.iter().rev().find_map(|(r, _)| match r {
                                            Region::Scope(s) => Some(*s),
                                            _ => None,
                                        }) != Some(parent)
                                            || scope == 0
                                            || stack.iter().any(|(s, _)| *s == Region::Scope(scope))
                                        {
                                            return Err(
                                                "a source scope does not enter its lexical parent"
                                                    .into(),
                                            );
                                        }
                                        stack.push((Region::Scope(scope), vec![]));
                                    }
                                    ProofEvent::Leave(scope) => {
                                        if stack.len() == 1
                                            || stack.last().unwrap().0 != Region::Scope(scope)
                                        {
                                            return Err(
                                                "a source scope does not leave in lexical order"
                                                    .into(),
                                            );
                                        }
                                        let (Region::Scope(id), code) = stack.pop().unwrap() else {
                                            unreachable!()
                                        };
                                        stack
                                            .last_mut()
                                            .unwrap()
                                            .1
                                            .push(Code::Scope(id, Box::new(group(code))));
                                    }
                                    ProofEvent::Locate(id) => {
                                        stack.push((Region::Location(id), vec![]))
                                    }
                                    ProofEvent::EndLocation(id) => {
                                        if stack.len() == 1
                                            || stack.last().unwrap().0 != Region::Location(id)
                                        {
                                            return Err(
                                                "source location marker left out of order".into()
                                            );
                                        }
                                        let (_, code) = stack.pop().unwrap();
                                        stack
                                            .last_mut()
                                            .unwrap()
                                            .1
                                            .push(Code::Located(id, Box::new(group(code))));
                                    }
                                    ProofEvent::Return => {}
                                    ProofEvent::MatchNames(_)
                                    | ProofEvent::CaptureArgument(_)
                                    | ProofEvent::CallProofs { .. }
                                    | ProofEvent::Statement(_)
                                    | ProofEvent::Export { .. }
                                    | ProofEvent::Fork(_)
                                    | ProofEvent::Arm(..)
                                    | ProofEvent::EnumArm(..)
                                    | ProofEvent::Join(_)
                                    | ProofEvent::LoopEntry { .. }
                                    | ProofEvent::LoopHead(_)
                                    | ProofEvent::LoopExit(_)
                                    | ProofEvent::LoopJump { .. } => {
                                        return Err(
                                            "typed proof code reached the arithmetic scope bridge"
                                                .into(),
                                        );
                                    }
                                }
                            } else {
                                let parent = stack
                                    .iter()
                                    .rev()
                                    .find_map(|(r, _)| match r {
                                        Region::Scope(s) => Some(*s),
                                        _ => None,
                                    })
                                    .unwrap();
                                let child = self.statement(stmt, parent)?;
                                stack.last_mut().unwrap().1.push(child);
                            }
                        }
                        if stack.len() != 1 {
                            return Err("a source scope disappeared during runtime cleanup".into());
                        }
                        Code::Block(stack.pop().unwrap().1)
                    }
                    Stmt::Ite(o, a, b) => Code::Ite(
                        o,
                        Box::new(self.statement(*a, parent)?),
                        Box::new(self.statement(*b, parent)?),
                    ),
                    Stmt::CaseE(o, arms) => Code::Case(o, self.cases(arms, parent)?),
                    Stmt::CasePlace(m, p, arms) => Code::CasePlace(m, p, self.cases(arms, parent)?),
                    Stmt::Loop(label, body) => {
                        Code::Loop(label, Box::new(self.statement(*body, parent)?))
                    }
                    Stmt::ExistOpen(t, names, x, src, body) => Code::Open(
                        Stmt::ExistOpen(t, names, x, src, Box::new(Stmt::Block(vec![]))),
                        Box::new(self.statement(*body, parent)?),
                    ),
                    Stmt::ExistOpenAt(t, names, x, m, p, body) => Code::Open(
                        Stmt::ExistOpenAt(t, names, x, m, p, Box::new(Stmt::Block(vec![]))),
                        Box::new(self.statement(*body, parent)?),
                    ),
                    Stmt::Var(ref name, _) if self.owned.contains_key(name) => {
                        return Err("a private source marker escaped its block".into());
                    }
                    other => Code::Leaf(other),
                })
            }
        }
        let mut strip = Strip {
            owned: self.owned,
            seen: FastSet::default(),
        };
        let code = strip.statement(body, 0)?;
        if strip.seen.len() != strip.owned.len() {
            return Err("a private source marker was lost during cleanup".into());
        }
        code.validate()?;
        Ok(code)
    }

    pub(super) fn strip(self, code: Vec<Stmt>) -> Result<Stripped, String> {
        self.complete()?;
        if self.owned.is_empty() {
            return Ok(Stripped {
                code,
                sites: vec![],
                root_offsets: vec![],
            });
        }
        struct Strip {
            owned: HashMap<String, ProofEvent>,
            seen: FastSet<String>,
            sites: Vec<Site>,
        }
        impl Strip {
            fn block(
                &mut self,
                code: Vec<Stmt>,
                path: &mut Vec<usize>,
            ) -> Result<(Vec<Stmt>, Vec<usize>), String> {
                let mut stripped = Vec::with_capacity(code.len());
                let mut offsets = Vec::with_capacity(code.len() + 1);
                for stmt in code {
                    offsets.push(stripped.len());
                    path.push(stripped.len());
                    if let Stmt::Var(name, ty) = &stmt
                        && let Some(event) = self.owned.get(name)
                    {
                        if *ty != CTy::Unit || !self.seen.insert(name.clone()) {
                            return Err("a private proof marker was changed or duplicated".into());
                        }
                        self.sites.push(Site {
                            path: path.clone(),
                            event: event.clone(),
                        });
                    } else {
                        stripped.push(self.statement(stmt, path)?);
                    }
                    path.pop();
                }
                offsets.push(stripped.len());
                Ok((stripped, offsets))
            }
            fn statement(&mut self, stmt: Stmt, path: &mut Vec<usize>) -> Result<Stmt, String> {
                let child = |this: &mut Self, index, stmt, path: &mut Vec<usize>| {
                    path.push(index);
                    let result = this.statement(stmt, path);
                    path.pop();
                    result
                };
                let case_arms = |this: &mut Self, arms: Vec<Arm>, path: &mut Vec<usize>| {
                    arms.into_iter()
                        .enumerate()
                        .map(|(i, mut arm)| {
                            arm.body = child(this, i, arm.body, path)?;
                            Ok(arm)
                        })
                        .collect::<Result<Vec<_>, String>>()
                };
                Ok(match stmt {
                    Stmt::Block(code) => Stmt::Block(self.block(code, path)?.0),
                    Stmt::Ite(test, yes, no) => Stmt::Ite(
                        test,
                        Box::new(child(self, 0, *yes, path)?),
                        Box::new(child(self, 1, *no, path)?),
                    ),
                    Stmt::CaseE(test, arms) => Stmt::CaseE(test, case_arms(self, arms, path)?),
                    Stmt::CasePlace(m, p, arms) => {
                        Stmt::CasePlace(m, p, case_arms(self, arms, path)?)
                    }
                    Stmt::Loop(label, body) => {
                        Stmt::Loop(label, Box::new(child(self, 0, *body, path)?))
                    }
                    Stmt::ExistOpen(t, names, x, src, body) => {
                        Stmt::ExistOpen(t, names, x, src, Box::new(child(self, 0, *body, path)?))
                    }
                    Stmt::ExistOpenAt(t, names, x, m, p, body) => Stmt::ExistOpenAt(
                        t,
                        names,
                        x,
                        m,
                        p,
                        Box::new(child(self, 0, *body, path)?),
                    ),
                    Stmt::Var(ref name, _) if self.owned.contains_key(name) => {
                        return Err("a private proof marker escaped its containing block".into());
                    }
                    other => other,
                })
            }
        }
        let mut strip = Strip {
            owned: self.owned,
            seen: FastSet::default(),
            sites: vec![],
        };
        let (code, root_offsets) = strip.block(code, &mut vec![])?;
        if strip.seen.len() != strip.owned.len() || strip.sites.len() != strip.owned.len() {
            return Err("a private proof marker disappeared before checking".into());
        }
        Ok(Stripped {
            code,
            sites: strip.sites,
            root_offsets,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn marker(event: ProofEvent) -> (Markers, Stmt) {
        let mut markers = Markers::default();
        let stmt = markers.insert(event, &mut FastSet::default()).unwrap();
        (markers, stmt)
    }

    #[test]
    fn erased_proof_markers_must_occur_once_with_the_original_shape() {
        for change in 0..4 {
            let (markers, stmt) = marker(ProofEvent::Statement(17));
            let code = match change {
                0 => vec![],
                1 => vec![stmt.clone(), stmt],
                2 => {
                    let Stmt::Var(name, _) = stmt else {
                        unreachable!()
                    };
                    vec![Stmt::Var(name, CTy::Bool)]
                }
                _ => vec![Stmt::Ite(
                    Operand::Bool(true),
                    Box::new(stmt),
                    Box::new(Stmt::Skip),
                )],
            };
            assert!(markers.strip(code).is_err());
        }
        let (markers, stmt) = marker(ProofEvent::Statement(17));
        let result = markers
            .strip(vec![stmt, Stmt::Ret(Operand::Unit, vec![])])
            .unwrap();
        assert_eq!(result.sites.len(), 1);
        assert_eq!(result.sites[0].path, vec![0]);
        assert!(matches!(result.code.as_slice(), [Stmt::Ret(..)]));
    }

    #[test]
    fn proof_exports_cover_every_declared_value_once() {
        let export = |value, target| ProofEvent::Export {
            statement: 17,
            value,
            target,
        };
        let mut markers = Markers::default();
        let mut taken = FastSet::default();
        assert!(markers.insert(export(23, 0), &mut taken).is_err());
        markers.begin_exports(17, 0, vec![23, 24]).unwrap();
        assert!(!markers.has_source(17));
        let first = markers.insert(export(23, 0), &mut taken).unwrap();
        assert!(!markers.has_source(17));
        assert!(markers.insert(export(23, 0), &mut taken).is_err());
        assert!(markers.insert(export(24, 1), &mut taken).is_err());
        assert!(markers.insert(export(25, 0), &mut taken).is_err());
        assert!(
            markers
                .insert(ProofEvent::Statement(17), &mut taken)
                .is_err()
        );
        let second = markers.insert(export(24, 0), &mut taken).unwrap();
        assert!(markers.has_source(17));
        assert!(markers.strip(vec![first, second]).is_ok());
        let mut incomplete = Markers::default();
        incomplete.begin_exports(17, 0, vec![23, 24]).unwrap();
        let one = incomplete.insert(export(23, 0), &mut taken).unwrap();
        assert!(incomplete.strip(vec![one]).is_err());
    }

    #[test]
    fn lexical_regions_and_diagnostic_regions_close_in_order() {
        for change in 0..5 {
            let mut markers = Markers::default();
            let mut taken = FastSet::default();
            let mut code = vec![];
            for event in [
                ProofEvent::Enter {
                    parent: if change == 1 { 99 } else { 0 },
                    scope: 1,
                },
                ProofEvent::Locate(23),
                ProofEvent::EndLocation(if change == 2 { 24 } else { 23 }),
                ProofEvent::Leave(1),
            ] {
                code.push(markers.insert(event, &mut taken).unwrap());
            }
            if change == 3 {
                code.swap(2, 3);
            }
            if change == 4 {
                code.pop();
            }
            let checked = markers.strip_scoped(Stmt::Block(code));
            assert_eq!(
                checked.is_ok(),
                change == 0,
                "mutation {change}: {checked:?}"
            );
        }
    }

    #[test]
    fn boundary_indices_follow_raw_case_arm_order_and_block_ends() {
        use proverb_core::typed_postcondition::control::Phase;
        let body = Stmt::CaseE(
            Operand::Bool(true),
            vec![
                Arm {
                    variant: "false".into(),
                    binds: vec![],
                    body: Stmt::Block(vec![Stmt::Skip]),
                },
                Arm {
                    variant: "true".into(),
                    binds: vec![],
                    body: Stmt::Block(vec![]),
                },
            ],
        );
        let first_end = boundary(&body, vec![0, 1], None).unwrap();
        assert_eq!(first_end.path, vec![0]);
        assert_eq!(first_end.phase, Phase::After);
        assert!(boundary(&body, vec![1, 1], None).is_err());
        assert!(boundary(&body, vec![2], None).is_err());
    }
}
