//! Optional frontend scope overlay for the legacy arithmetic checker. This is
//! not serialized core syntax or evidence. The ordinary checker remains the
//! admission boundary; source scopes only remove ambient proof availability.
use crate::store::TermId;
use crate::{Arm, CaseAccess, Operand, Place, Stmt};

/// Source declaration identity survives generic preparation and member aliases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Declaration {
    Ordinary(usize),
    Function(usize),
    TraitMember { declaration: usize, member: usize },
    ImplMember { declaration: usize, member: usize },
}
impl Declaration {
    pub fn definition(self, p: &crate::Program) -> Result<&crate::FnDecl, String> {
        let (f, logical) = match self {
            Self::Ordinary(i) => (p.fns.get(i), false),
            Self::Function(i) => {
                let g = p.generics.functions.get(i);
                (g.map(|g| &g.definition), g.is_some_and(|g| g.logical))
            }
            Self::TraitMember {
                declaration,
                member,
            } => {
                let g = p
                    .generics
                    .traits
                    .get(declaration)
                    .and_then(|t| t.members.get(member));
                (g.map(|g| &g.definition), g.is_some_and(|g| g.logical))
            }
            Self::ImplMember {
                declaration,
                member,
            } => {
                let g = p
                    .generics
                    .impls
                    .get(declaration)
                    .and_then(|t| t.members.get(member));
                (g.map(|g| &g.definition), g.is_some_and(|g| g.logical))
            }
        };
        if logical {
            return Err(
                "source fact scope: logical definitions use their own proof checker".into(),
            );
        }
        f.ok_or_else(|| "source fact scope: missing source declaration".into())
    }
    pub(crate) fn validate(self, p: &crate::Program, code: &Code) -> Result<(), String> {
        let f = self.definition(p)?;
        if f.typed_postcondition.is_some() {
            return Err(
                "source fact scope: typed certificates require the typed source-control checker"
                    .into(),
            );
        }
        code.validate()?;
        if !f.body.as_ref().is_some_and(|b| code.agrees(b)) {
            return Err("source fact scope: metadata does not erase to the exact body".into());
        }
        Ok(())
    }
}
#[derive(Clone, Debug)]
pub struct ScopedFunction {
    pub declaration: Declaration,
    /// Frontend diagnostic key only; selection uses `declaration`, never this name.
    pub diagnostic_name: String,
    pub code: Code,
}
/// Ordinary core admission and optional source-scope checking share declaration
/// preparation. The metadata can only remove source proof availability.
pub fn check_program(program: &crate::Program, sources: &[ScopedFunction]) -> Result<(), String> {
    crate::check::check_program_with_sources(program, 0, sources, None)
}

pub fn check_program_with_memo(
    program: &crate::Program,
    sources: &[ScopedFunction],
    threads: usize,
    memo: &mut crate::check_memo::CheckMemo,
) -> Result<(), String> {
    crate::check::check_program_with_sources(program, threads, sources, Some(memo))
}
pub fn check(program: &crate::Program, name: &str, code: &Code) -> Result<(), String> {
    let matches = program
        .fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == name)
        .collect::<Vec<_>>();
    let [(index, _)] = matches.as_slice() else {
        return Err("source fact scope: a unique function is required".into());
    };
    crate::check::check_program_with_sources(
        program,
        1,
        &[ScopedFunction {
            declaration: Declaration::Ordinary(*index),
            diagnostic_name: name.into(),
            code: code.clone(),
        }],
        None,
    )
}

#[derive(Clone, Debug, serde::Serialize)]
pub enum Code {
    Leaf(Stmt),
    Block(Vec<Code>),
    Ite(Operand, Box<Code>, Box<Code>),
    Case(Operand, Vec<Case>),
    CasePlace(CaseAccess, Place, Vec<Case>),
    Loop(String, Box<Code>),
    /// A destructure of a trait value (`ExistOpen` or, prepared,
    /// `ExistOpened`) with an empty body, and its body.
    Open(Stmt, Box<Code>),
    Scope(u32, Box<Code>),
    Located(u32, Box<Code>),
}
#[derive(Clone, Debug, serde::Serialize)]
pub struct Case {
    pub variant: String,
    pub binds: Vec<String>,
    pub body: Code,
}
impl Case {
    fn agree(source: &[Self], core: &[Arm]) -> bool {
        source.len() == core.len()
            && source.iter().zip(core).all(|(a, b)| {
                a.variant == b.variant && a.binds == b.binds && a.body.agrees(&b.body)
            })
    }

    fn prepare(source: &[Self], core: &[Arm]) -> Result<Vec<Self>, String> {
        let mismatch = "source fact scope: generic preparation changed control structure";
        if source.len() != core.len() {
            return Err(mismatch.into());
        }
        source
            .iter()
            .zip(core)
            .map(|(a, b)| {
                if a.variant != b.variant || a.binds != b.binds {
                    return Err(mismatch.into());
                }
                Ok(Self {
                    variant: b.variant.clone(),
                    binds: b.binds.clone(),
                    body: a.body.prepared(&b.body)?,
                })
            })
            .collect()
    }

    fn erase(arms: &[Self]) -> Vec<Arm> {
        arms.iter()
            .map(|a| Arm {
                variant: a.variant.clone(),
                binds: a.binds.clone(),
                body: a.body.erase(),
            })
            .collect()
    }
}

impl Code {
    /// A validated root-only scope never retires facts before an obligation.
    /// Keep proof/location overlays even here: unlike ordinary core admission,
    /// they also reject proof statements in an unreachable suffix.
    pub fn root_scope_is_redundant(&self) -> bool {
        fn plain(code: &Code) -> bool {
            match code {
                Code::Scope(..) | Code::Located(..) | Code::Leaf(Stmt::Prove(_)) => false,
                Code::Block(ss) => ss.iter().all(plain),
                Code::Ite(_, a, b) => plain(a) && plain(b),
                Code::Case(_, arms) | Code::CasePlace(_, _, arms) => {
                    arms.iter().all(|a| plain(&a.body))
                }
                Code::Loop(_, body) | Code::Open(_, body) => plain(body),
                Code::Leaf(_) => true,
            }
        }
        let mut code = self;
        while let Self::Block(ss) = code {
            let [body] = ss.as_slice() else {
                return false;
            };
            code = body;
        }
        matches!(code, Self::Scope(_, body) if plain(body))
    }
    pub fn has_scopes(&self) -> bool {
        match self {
            Self::Scope(..) => true,
            Self::Located(_, b) | Self::Loop(_, b) | Self::Open(_, b) => b.has_scopes(),
            Self::Block(ss) => ss.iter().any(Self::has_scopes),
            Self::Ite(_, a, b) => a.has_scopes() || b.has_scopes(),
            Self::Case(_, arms) | Self::CasePlace(_, _, arms) => {
                arms.iter().any(|a| a.body.has_scopes())
            }
            Self::Leaf(_) => false,
        }
    }
    pub fn agrees(&self, stmt: &Stmt) -> bool {
        match (self, stmt) {
            (Self::Scope(_, body) | Self::Located(_, body), stmt) => body.agrees(stmt),
            (Self::Leaf(a), b) => !nested(a) && a == b,
            (Self::Open(h, a), b) => {
                open_parts(b).is_some_and(|(header, body)| *h == header && a.agrees(body))
            }
            (Self::Block(a), Stmt::Block(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.agrees(b))
            }
            (Self::Ite(o, a, b), Stmt::Ite(p, c, d)) => o == p && a.agrees(c) && b.agrees(d),
            (Self::Case(o, a), Stmt::CaseE(p, b)) => o == p && Case::agree(a, b),
            (Self::CasePlace(m, p, a), Stmt::CasePlace(n, q, b)) => {
                m == n && p == q && Case::agree(a, b)
            }
            (Self::Loop(l, a), Stmt::Loop(m, b)) => l == m && a.agrees(b),
            _ => false,
        }
    }
    pub fn validate(&self) -> Result<(), String> {
        fn go(code: &Code, active: &mut Vec<u32>) -> Result<(), String> {
            match code {
                Code::Leaf(stmt) if nested(stmt) => {
                    return Err("source fact scope: a leaf hides nested control".into());
                }
                Code::Leaf(_) => {}
                Code::Block(code) => {
                    for child in code {
                        go(child, active)?;
                    }
                }
                Code::Ite(_, a, b) => {
                    go(a, active)?;
                    go(b, active)?;
                }
                Code::Case(_, arms) | Code::CasePlace(_, _, arms) => {
                    for arm in arms {
                        go(&arm.body, active)?;
                    }
                }
                Code::Loop(_, body) | Code::Located(_, body) | Code::Open(_, body) => {
                    go(body, active)?
                }
                Code::Scope(id, body) => {
                    if active.contains(id) {
                        return Err("source fact scope: duplicate active scope".into());
                    }
                    active.push(*id);
                    go(body, active)?;
                    active.pop();
                }
            }
            Ok(())
        }
        go(self, &mut vec![0])
    }
    /// Generic preparation changes leaf declarations/types but preserves the
    /// complete control tree. Transport only along that exact structure.
    pub(crate) fn prepared(&self, body: &Stmt) -> Result<Self, String> {
        let fail =
            || "source fact scope: generic preparation changed control structure".to_string();
        Ok(match (self, body) {
            (Self::Scope(id, inner), body) => Self::Scope(*id, Box::new(inner.prepared(body)?)),
            (Self::Located(id, inner), body) => Self::Located(*id, Box::new(inner.prepared(body)?)),
            (Self::Leaf(_), body) if !nested(body) => Self::Leaf(body.clone()),
            (Self::Open(_, inner), body) if open_parts(body).is_some() => {
                let (header, body) = open_parts(body).unwrap();
                Self::Open(header, Box::new(inner.prepared(body)?))
            }
            (Self::Block(a), Stmt::Block(b)) if a.len() == b.len() => Self::Block(
                a.iter()
                    .zip(b)
                    .map(|(a, b)| a.prepared(b))
                    .collect::<Result<_, _>>()?,
            ),
            (Self::Ite(_, a, b), Stmt::Ite(o, c, d)) => Self::Ite(
                o.clone(),
                Box::new(a.prepared(c)?),
                Box::new(b.prepared(d)?),
            ),
            (Self::Case(_, a), Stmt::CaseE(o, b)) => Self::Case(o.clone(), Case::prepare(a, b)?),
            (Self::CasePlace(m, p, a), Stmt::CasePlace(n, q, b)) if m == n && p == q => {
                Self::CasePlace(*n, q.clone(), Case::prepare(a, b)?)
            }
            (Self::Loop(a, b), Stmt::Loop(c, d)) if a == c => {
                Self::Loop(c.clone(), Box::new(b.prepared(d)?))
            }
            _ => return Err(fail()),
        })
    }
    pub fn erase(&self) -> Stmt {
        match self {
            Self::Leaf(s) => s.clone(),
            Self::Block(code) => Stmt::Block(code.iter().map(Self::erase).collect()),
            Self::Ite(o, a, b) => Stmt::Ite(o.clone(), Box::new(a.erase()), Box::new(b.erase())),
            Self::Case(o, arms) => Stmt::CaseE(o.clone(), Case::erase(arms)),
            Self::CasePlace(m, p, arms) => Stmt::CasePlace(*m, p.clone(), Case::erase(arms)),
            Self::Loop(l, b) => Stmt::Loop(l.clone(), Box::new(b.erase())),
            Self::Open(h, b) => open_with(h, b.erase()),
            Self::Scope(_, b) | Self::Located(_, b) => b.erase(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Origin {
    Ambient,
    Flow,
    Anonymous(u32),
}
#[derive(Clone, Debug)]
pub(crate) struct State {
    pub scopes: Vec<u32>,
    origins: Vec<Origin>,
}
impl State {
    pub fn new(facts: usize) -> Self {
        Self {
            scopes: vec![0],
            origins: vec![Origin::Ambient; facts],
        }
    }
    pub fn owner(&self) -> u32 {
        *self.scopes.last().expect("permanent source scope")
    }
    pub fn added(&mut self, before: usize, after: usize, origin: Origin) -> Result<(), String> {
        if before != self.origins.len() || after < before {
            return Err("source fact scope: inconsistent fact journal".into());
        }
        self.origins.resize(after, origin);
        Ok(())
    }
    pub fn flow(&mut self) {
        self.origins.push(Origin::Flow);
    }
    pub fn enter(&mut self, id: u32) -> Result<(), String> {
        if self.scopes.contains(&id) {
            return Err("source fact scope: duplicate active scope".into());
        }
        self.scopes.push(id);
        Ok(())
    }
    pub fn leave(&mut self, id: u32, facts: &mut Vec<TermId>) -> Result<(), String> {
        if id == 0 || self.scopes.last() != Some(&id) || facts.len() != self.origins.len() {
            return Err("source fact scope: invalid lexical exit".into());
        }
        self.scopes.pop();
        let mut keep = 0;
        for i in 0..facts.len() {
            if matches!(self.origins[i],Origin::Anonymous(owner) if owner==id) {
                continue;
            }
            facts[keep] = facts[i];
            self.origins[keep] = self.origins[i];
            keep += 1;
        }
        facts.truncate(keep);
        self.origins.truncate(keep);
        Ok(())
    }
    fn lifetime(&self, origin: Origin) -> usize {
        match origin {
            Origin::Ambient | Origin::Flow => 0,
            Origin::Anonymous(owner) => self
                .scopes
                .iter()
                .position(|id| *id == owner)
                .map_or(usize::MAX, |i| i + 1),
        }
    }
    fn best(&self, facts: &[TermId], term: TermId) -> Result<Origin, String> {
        if facts.len() != self.origins.len() {
            return Err("source fact scope: inconsistent fact journal at join".into());
        }
        facts
            .iter()
            .zip(&self.origins)
            .filter(|(t, _)| **t == term)
            .map(|(_, o)| *o)
            .min_by_key(|o| self.lifetime(*o))
            .ok_or_else(|| "source fact scope: join lost fact provenance".into())
    }
    pub fn joined(
        &self,
        left: &[TermId],
        other: &Self,
        right: &[TermId],
        out: &[TermId],
    ) -> Result<Self, String> {
        if self.scopes != other.scopes {
            return Err("source fact scope: branches have different lexical scopes".into());
        }
        let origins = out
            .iter()
            .map(|term| {
                let a = self.best(left, *term)?;
                let b = other.best(right, *term)?;
                Ok(if self.lifetime(a) < self.lifetime(b) {
                    b
                } else {
                    a
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(Self {
            scopes: self.scopes.clone(),
            origins,
        })
    }
}

/// A destructure with its body taken out, and the body.
pub fn open_parts(stmt: &Stmt) -> Option<(Stmt, &Stmt)> {
    let empty = || Box::new(Stmt::Block(vec![]));
    match stmt {
        Stmt::ExistOpen(t, names, x, src, body) => Some((
            Stmt::ExistOpen(t.clone(), names.clone(), x.clone(), src.clone(), empty()),
            body,
        )),
        Stmt::ExistOpenAt(t, names, x, m, p, body) => Some((
            Stmt::ExistOpenAt(t.clone(), names.clone(), x.clone(), *m, p.clone(), empty()),
            body,
        )),
        Stmt::ExistOpened(t, c, names, x, src, body) => Some((
            Stmt::ExistOpened(t.clone(), c.clone(), names.clone(), x.clone(), src.clone(), empty()),
            body,
        )),
        _ => None,
    }
}

/// A destructure's header with this body put back.
pub fn open_with(header: &Stmt, body: Stmt) -> Stmt {
    let mut out = header.clone();
    if let Stmt::ExistOpen(.., b) | Stmt::ExistOpenAt(.., b) | Stmt::ExistOpened(.., b) = &mut out {
        **b = body;
    }
    out
}

fn nested(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::Block(_)
            | Stmt::Ite(..)
            | Stmt::CaseE(..)
            | Stmt::CasePlace(..)
            | Stmt::Loop(..)
            | Stmt::ExistOpen(..)
            | Stmt::ExistOpenAt(..)
            | Stmt::ExistOpened(..)
    )
}
