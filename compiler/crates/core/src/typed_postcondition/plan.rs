//! Optional statement-boundary view of the typed obligation. This is compiler
//! assistance, never serialized evidence or a different admission rule.
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Capture {
    pub ty: Ty,
    pub value: Option<Term>,
    pub readable: bool,
    /// The statement that consumed/ended the current value, when there was one.
    pub unavailable_at: Option<usize>,
    /// The whole place restored when this exclusive alias is released.
    pub exclusive_parent: Option<std::sync::Arc<str>>,
}

#[derive(Clone, Debug)]
pub enum Step {
    Point {
        boundary: usize,
        locals: BTreeMap<String, Capture>,
        models: BTreeMap<String, Term>,
        evidence: Vec<(crate::TraitApplication, Term)>,
        entry_inputs: Vec<(String, Term)>,
    },
    Intro(Term),
    ResourceRequirement(Term),
    Goal(Term),
}

pub struct Plan {
    /// Telescope already established by the function's declared inputs.
    pub entry_domains: Vec<Term>,
    pub steps: Vec<Step>,
    pub goal: Term,
    pub condition_type: Term,
}

impl Plan {
    pub fn erased(&self) -> Result<Term> {
        let Some(Step::Goal(goal)) = self.steps.last() else {
            return Err("typed proof plan has no terminal obligation".into());
        };
        let mut result = goal.clone();
        for step in self.steps[..self.steps.len() - 1].iter().rev() {
            match step {
                Step::Intro(domain) => result = pi(domain.clone(), result),
                Step::Point { .. } => {}
                Step::ResourceRequirement(goal) => result = conjunction(goal.clone(), result),
                Step::Goal(_) => {
                    return Err("typed proof plan has multiple terminal obligations".into());
                }
            }
        }
        Ok(self
            .entry_domains
            .iter()
            .rev()
            .fold(result, |body, domain| pi(domain.clone(), body)))
    }
}

#[derive(Clone)]
pub(super) struct Trace {
    pub(super) control: Option<control::Trace>,
    requested: BTreeSet<usize>,
    visited: BTreeSet<usize>,
    next: usize,
    readable: HashSet<String>,
    unavailable: HashMap<String, usize>,
    input_names: Vec<String>,
    pub(super) entry_domains: Vec<Term>,
    pub(super) steps: Vec<Step>,
}

impl Trace {
    fn new(function: &FnDecl, points: &[usize]) -> Self {
        Self {
            control: None,
            requested: points.iter().copied().collect(),
            visited: BTreeSet::new(),
            next: 0,
            readable: function.params.iter().map(|p| p.name.clone()).collect(),
            unavailable: HashMap::new(),
            entry_domains: vec![],
            steps: vec![],
            input_names: function.params.iter().map(|p| p.name.clone()).collect(),
        }
    }
    pub(super) fn for_control(function: &FnDecl, points: &[control::Boundary]) -> Result<Self> {
        let mut trace = Self::new(function, &[]);
        trace.control = Some(control::Trace::new(
            function
                .body
                .as_ref()
                .ok_or("a control plan needs a body")?,
            points,
            function.params.iter().map(|p| p.name.clone()).collect(),
        ));
        Ok(trace)
    }
    pub(super) fn start(&mut self, domains: Vec<Term>) {
        if let Some(control) = &mut self.control {
            control.start(&domains);
        }
        self.entry_domains = domains;
    }
    pub(super) fn block(&mut self, count: usize) -> Result<()> {
        self.control
            .as_mut()
            .ok_or("typed proof plan: nested blocks require a source scope map")?
            .block(count);
        Ok(())
    }
    pub(super) fn fork(&self, arm: usize) -> Result<Self> {
        Ok(Self {
            control: Some(
                self.control
                    .as_ref()
                    .ok_or("typed proof plan: branches require a source join context")?
                    .fork(arm),
            ),
            requested: self.requested.clone(),
            visited: BTreeSet::new(),
            next: self.next,
            readable: self.readable.clone(),
            unavailable: self.unavailable.clone(),
            input_names: self.input_names.clone(),
            entry_domains: self.entry_domains.clone(),
            steps: vec![],
        })
    }
    pub(super) fn split(&mut self, mut yes: Self, mut no: Self) {
        self.control
            .as_mut()
            .expect("control trace")
            .split(yes.control.take().unwrap(), no.control.take().unwrap());
    }
    pub(super) fn choices(&mut self, choices: Vec<Self>) {
        self.control.as_mut().expect("control trace").choices(
            choices
                .into_iter()
                .map(|mut choice| choice.control.take().expect("control trace"))
                .collect(),
        );
    }
    pub(super) fn bind(&mut self, name: &str) {
        self.readable.insert(name.to_owned());
        self.unavailable.remove(name);
    }
    pub(super) fn goal(&mut self, goal: Term) {
        if let Some(control) = &mut self.control {
            control.goal(goal);
        } else {
            self.steps.push(Step::Goal(goal));
        }
    }
    pub(super) fn point(
        &mut self,
        locals: &Locals,
        statement: &Stmt,
        models: &Models,
        evidence: &Evidence,
        inputs: &[Term],
        open: Option<&str>,
    ) -> Result<()> {
        if let Some(control) = &mut self.control {
            control.point(control::View {
                locals,
                models,
                evidence,
                inputs,
                names: &self.input_names,
                readable: &self.readable,
                unavailable: &self.unavailable,
            })?;
        }
        let boundary = self.next;
        if self.requested.contains(&boundary) {
            self.visited.insert(boundary);
            let locals = locals
                .iter()
                .map(|(name, local)| {
                    (
                        name.clone(),
                        Capture {
                            ty: local.ty.clone(),
                            value: local.value.clone(),
                            readable: self.readable.contains(name),
                            exclusive_parent: local.origin.exclusive_parent(),
                            unavailable_at: self.unavailable.get(name).copied(),
                        },
                    )
                })
                .collect();
            self.steps.push(Step::Point {
                boundary,
                locals,
                models: models.iter().map(|(n, t)| (n.clone(), t.clone())).collect(),
                evidence: evidence.clone(),
                entry_inputs: self
                    .input_names
                    .iter()
                    .cloned()
                    .zip(inputs.iter().cloned())
                    .collect(),
            });
        }
        self.consume(statement, open, locals)?;
        self.next += 1;
        Ok(())
    }
    pub(super) fn remove(&mut self, name: &str) {
        self.readable.remove(name);
        self.unavailable.insert(name.to_owned(), self.next);
    }
    fn read(&self, name: &str) -> Result<()> {
        if self.readable.contains(name) {
            Ok(())
        } else {
            Err(format!(
                "typed proof plan: {name} has no readable current value"
            ))
        }
    }
    fn call_arguments(&mut self, args: &[crate::Arg]) -> Result<()> {
        for arg in args {
            match arg {
                crate::Arg::Val(o) => self.operand(o)?,
                crate::Arg::Shr(Place::Loc(name)) | crate::Arg::Mut(Place::Loc(name)) => {
                    self.read(name)?
                }
                _ => {}
            }
        }
        Ok(())
    }
    pub(super) fn operand(&mut self, operand: &Operand) -> Result<()> {
        match operand {
            Operand::Move(Place::Loc(name) | Place::Field(name, _)) => {
                self.read(name)?;
                self.remove(name);
            }
            Operand::Copy(Place::Loc(name) | Place::Field(name, _)) => self.read(name)?,
            _ => {}
        }
        Ok(())
    }
    fn observed_operand(&mut self, operand: &Operand, open: Option<&str>) -> Result<()> {
        match operand {
            // The open record owns individual slot liveness.
            Operand::Move(Place::Field(parent, _)) | Operand::Copy(Place::Field(parent, _))
                if open == Some(parent.as_str()) =>
            {
                Ok(())
            }
            other => self.operand(other),
        }
    }
    fn consume(&mut self, statement: &Stmt, open: Option<&str>, locals: &Locals) -> Result<()> {
        match statement {
            Stmt::Unpack(name) => {
                if !locals.contains_key(name) {
                    return Err("typed proof plan: unpack of an undeclared record".into());
                }
                self.remove(name);
            }
            Stmt::Destruct(name) => {
                self.read(name)?;
                self.remove(name);
            }
            Stmt::Pack(name) if open == Some(name.as_str()) => {
                self.readable.insert(name.clone());
                self.unavailable.remove(name);
            }
            Stmt::Assign(place, crate::RVal::Use(operand)) if open.is_some() => {
                self.observed_operand(operand, open)?;
                if let Place::Loc(name) = place {
                    self.readable.insert(name.clone());
                    self.unavailable.remove(name);
                }
            }
            Stmt::Hold(alias, crate::Mode::Mut | crate::Mode::Shr, Place::Field(parent, _))
                if open == Some(parent.as_str()) =>
            {
                // The edit checks the field slot; the whole parent stays unavailable.
                self.bind(alias);
            }
            Stmt::Hold(alias, mode @ crate::Mode::Shr, Place::Field(parent, _))
            | Stmt::Hold(alias, mode @ (crate::Mode::Mut | crate::Mode::Shr), Place::Loc(parent)) =>
            {
                self.read(parent)?;
                if *mode == crate::Mode::Mut {
                    self.remove(parent);
                }
                self.readable.insert(alias.clone());
                self.unavailable.remove(alias);
            }
            Stmt::HoldCall(alias, _, args, _, _) | Stmt::HoldCallInstance(alias, _, args, _, _) => {
                self.call_arguments(args)?;
                self.bind(alias);
            }
            Stmt::Release(name) => {
                if let Some(Local {
                    origin: LocalOrigin::Exclusive(parent) | LocalOrigin::EnumPayload { parent, .. },
                    ..
                }) = locals.get(name)
                {
                    self.read(name)?;
                    self.readable.insert(parent.to_string());
                    self.unavailable.remove(parent.as_ref());
                }
                self.remove(name);
            }
            Stmt::Var(name, _)
            | Stmt::End(name)
            | Stmt::Drop(Place::Loc(name) | Place::Field(name, _)) => self.remove(name),
            Stmt::Assign(Place::Loc(name), value) => {
                match value {
                    crate::RVal::Use(o) => self.operand(o)?,
                    crate::RVal::Struct(_, fields) | crate::RVal::Construct(_, fields) => {
                        for (_, o) in fields {
                            self.operand(o)?;
                        }
                    }
                    crate::RVal::Enum(_, _, arguments) | crate::RVal::Variant(_, _, arguments) => {
                        for argument in arguments {
                            self.operand(argument)?;
                        }
                    }
                    crate::RVal::Prim(_, a, b) => {
                        self.observed_operand(a, open)?;
                        self.observed_operand(b, open)?;
                    }
                    crate::RVal::Call(_, args, ..) | crate::RVal::Instance(_, args, ..) => {
                        self.call_arguments(args)?;
                    }
                    _ => {}
                }
                self.readable.insert(name.clone());
                self.unavailable.remove(name);
            }
            Stmt::Ite(o, ..) | Stmt::CaseE(o, _) => self.observed_operand(o, open)?,
            Stmt::Ret(o, _) => self.operand(o)?,
            Stmt::CasePlace(_, place, _) => self.operand(&Operand::Copy(place.clone()))?,
            _ => {}
        }
        Ok(())
    }
    pub(super) fn resource_requirement(&mut self, site: &str, goal: Term) {
        if let Some(control) = &mut self.control {
            control
                .steps
                .push(control::Step::ResourceRequirement(site.to_owned(), goal));
        } else {
            self.steps.push(Step::ResourceRequirement(goal));
        }
    }

    pub(super) fn intro(&mut self, domain: Term, origin: control::Origin) {
        if let Some(control) = &mut self.control {
            control.intro(domain, origin);
        } else {
            self.steps.push(Step::Intro(domain));
        }
    }
}

/// Straight-line source assistance. Joins require an explicit source-visible
/// merge context; this API deliberately refuses to expose raw branch premises.
pub fn straight_line(
    program: &crate::Program,
    function: &FnDecl,
    post: &TypedPostcondition,
    parameters: &[TypeParameter],
    bounds: &[crate::TraitApplication],
    points: &[usize],
) -> Result<Plan> {
    let mut trace = Trace::new(function, points);
    let (condition_type, goal) = obligation_scoped(
        &program.fns,
        function,
        post,
        &program.generics.functions,
        Declarations {
            parameters,
            bounds,
            ..program.into()
        },
        Some(&mut trace),
    )?;
    if trace.requested != trace.visited {
        return Err("typed proof plan omitted a requested source boundary".into());
    }
    let plan = Plan {
        entry_domains: trace.entry_domains,
        steps: trace.steps,
        goal,
        condition_type,
    };
    if plan.erased()? != plan.goal {
        return Err("typed proof plan does not erase to the derived core obligation".into());
    }
    Ok(plan)
}
