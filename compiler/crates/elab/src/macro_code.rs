//! Compile a macro closure once, then place the selected expression
//! in its caller. Declaration builders can consume the same checked
//! evaluation result without manufacturing an expression signature.
mod guest;
mod initializers;
mod views;
pub use guest::{
    Guest, Operations, checked_guest_image, checked_prelude_image, install_toolchain_prelude,
};
pub use initializers::SelectedMember;
pub use proverb_types::typed_out::macro_code::Projection;

use proverb_eval::{Budget, expressions::Scalar as Value};
use proverb_target::Target;
use proverb_typed::{
    DeclKind,
    place::{Application, Scalar, compose_expression},
};
use proverb_types::typed_out::macro_code::{
    ArgumentRequirement, Constructor, DeclarationOp, Expand, Expanded, Program, Rejection,
};
use std::collections::HashMap;

/// The result category determines which consumer interprets the selected
/// graph. All consumers use the same checked and erased private program.
pub struct Compiled {
    guest: Guest,
    templates: Vec<Constructor>,
    sequences: std::ops::Range<usize>,
    declarations: HashMap<String, proverb_typed::TypedDecl>,
    primitives: Vec<DeclarationOp>,
    views: HashMap<String, Vec<(u32, u32)>>,
    member_views: HashMap<String, Option<u32>>,
    parameter_views: HashMap<String, u32>,
}

pub static BACKEND: proverb_types::MacroBackend = proverb_types::MacroBackend(prepare);

/// Check the whole private program before handing anything to the
/// workers. Defer interpretation and composition until a use needs them.
pub fn prepare(
    resolved: &proverb_resolve::Resolved,
    target: Target,
    input: &mut Program,
) -> Result<Expand, Rejection> {
    let program = std::sync::Arc::new(Compiled::new(resolved, target, input)?);
    if !input.producers.is_empty() {
        let shared = program.clone();
        input.projector = Some(std::sync::Arc::new(move |name, fields| {
            shared.implementation(name, fields, Budget::default(), 1 << 20)
        }));
    }
    Ok(program.shared_expressions())
}
impl Compiled {
    pub fn new(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        input: &mut Program,
    ) -> Result<Self, Rejection> {
        let mut templates = std::mem::take(&mut input.templates);
        let mut constructors = Vec::with_capacity(templates.len() + input.statements.len());
        for spec in &templates {
            let name = &spec.name;
            let DeclKind::Fn(f) = &spec.template.kind else {
                return Err("expected a template".to_string().into());
            };
            // Pattern and body nodes use this constructor's typed tables.
            // Unlike an expression, an arm list has no runnable function
            // body and cannot be read as a type index.
            let arms = !spec.arms.is_empty();
            if (spec.captures != 0 && spec.captures != f.type_params.len())
                || (spec.index || arms) != f.body.is_none()
                || (arms && spec.method.is_some())
                || ((arms || !spec.arm_holes.is_empty())
                    && (spec.index || spec.fragment || spec.branch.is_some()))
                || (!spec.index && !spec.evidence.is_empty())
                || (spec.index && !f.params.is_empty())
            {
                return Err(format!("invalid type arguments for constructor `{name}`").into());
            }
            constructors.push((name.as_str(), spec.captures + f.params.len()));
        }
        let first_sequence = constructors.len();
        constructors.extend(
            input
                .statements
                .iter()
                .map(|(name, holes)| (name.as_str(), *holes)),
        );
        let sequences = first_sequence..constructors.len();
        constructors.extend(input.declarations.iter().map(|op| op.signature()));
        let guest = Guest::compile_with_image(
            resolved,
            target,
            &input.runs,
            Operations {
                constructors,
                arrays: &input.arrays,
                views: input
                    .names
                    .iter()
                    .any(|(_, op)| {
                        use proverb_types::typed_out::macro_code::NameOp;
                        matches!(op, NameOp::RecordFields(_) | NameOp::RecordName)
                    })
                    .then(|| {
                        std::sync::Arc::new(views::Layouts::new(
                            sequences.clone(),
                            &input.declarations,
                        )) as _
                    }),
                names: std::mem::take(&mut input.names),
                outcomes: std::mem::take(&mut input.outcomes),
            },
            input.toolchain_image(),
            input.local_image(),
        )?;
        // The checked constructor consumes its full signature. Placement
        // only needs type arguments for a template mentioning a parameter.
        // In particular a producer's hidden subject is a private input,
        // not a type constructor that an expression can inspect.
        for spec in &mut templates {
            if !spec.index
                && spec.captures != 0
                && let DeclKind::Fn(f) = &mut spec.template.kind
                && f.type_params
                    .iter()
                    .all(|p| !p.r#const && p.default.is_none() && p.bounds.is_empty())
                && !spec
                    .template
                    .tys
                    .iter()
                    .any(|ty| matches!(ty, proverb_typed::Ty::Param(_)))
            {
                f.type_params.clear();
            }
        }
        // Keep checked data layouts once per private program. A quote with
        // only scalar or code operands needs no declaration lookup.
        let declarations = std::mem::take(&mut input.runs)
            .into_iter()
            .filter(|d| matches!(d.kind, DeclKind::Struct(_) | DeclKind::Enum(_)))
            .map(|d| (d.path_of(d.path).to_owned(), d))
            .collect::<std::collections::HashMap<_, _>>();
        Ok(Self {
            guest,
            templates,
            sequences,
            declarations,
            primitives: std::mem::take(&mut input.declarations),
            views: std::mem::take(&mut input.initializer_inputs),
            member_views: std::mem::take(&mut input.member_inputs),
            parameter_views: std::mem::take(&mut input.parameter_inputs),
        })
    }

    pub fn expressions(self) -> Expand {
        std::sync::Arc::new(self).shared_expressions()
    }

    /// Both expression macros and declaration expressions use the same
    /// checked templates, handle graph, and interpretation of splices.
    fn applications<'a>(
        &'a self,
        expansion: &'a proverb_eval::expressions::Expansion,
    ) -> Result<Vec<Application<'a>>, String> {
        let Self {
            templates,
            sequences,
            declarations,
            ..
        } = self;
        expansion
            .applications
            .iter()
            .map(|a| {
                Ok::<_, String>(match a {
                    proverb_eval::expressions::Application::Binding { variant,arity } => Application::Binding {variant:*variant,arity:*arity},
                    proverb_eval::expressions::Application::Payload {binding,field} => Application::Payload {binding:*binding,field:*field},
                    proverb_eval::expressions::Application::Variable(name) => {
                        Application::Variable(name.as_str())
                    }
                    proverb_eval::expressions::Application::Range{..}
                    | proverb_eval::expressions::Application::RecordView{..}
                    | proverb_eval::expressions::Application::RecordField{..} => Application::Declaration,
                    proverb_eval::expressions::Application::Text(name) => {
                        Application::Text(name.as_str())
                    }
                    proverb_eval::expressions::Application::Literal(value) => {
                        Application::Literal(match *value {
                            Value::Bool(b) => Scalar::Bool(b),
                            Value::Int(n) => Scalar::Int(n),
                            Value::Char(c) => Scalar::Char(c),
                        })
                    }
                    proverb_eval::expressions::Application::Aggregate { tag, fields } => {
                        Application::Aggregate {
                            tag: *tag,
                            fields,
                            declarations,
                        }
                    }
                    proverb_eval::expressions::Application::Quote { template, splices } => {
                        if sequences.contains(&(*template as usize)) {
                            return Ok(Application::Statements(splices));
                        }
                        if (*template as usize)
                            .checked_sub(sequences.end)
                            .and_then(|op| self.primitives.get(op))
                            .is_some()
                        {
                            return Ok(Application::Declaration);
                        }
                        let spec = templates
                            .get(*template as usize)
                            .ok_or("unknown macro constructor")?;
                        let template = &spec.template;
                        let (arguments, splices) = splices
                            .split_at_checked(spec.captures)
                            .ok_or("missing helper type argument")?;
                        let arguments = if matches!(&template.kind, DeclKind::Fn(f) if f.type_params.is_empty()) {
                            &[][..]
                        } else {
                            arguments
                        };
                        if spec.index {
                            if !splices.is_empty() {
                                return Err("expression operand on a type constructor".into());
                            }
                            Application::Index {
                                evidence: &spec.evidence,
                                shape: template,
                                arguments,
                            }
                        } else if !spec.arms.is_empty() {
                            Application::Arms { template, arguments, splices, entries: &spec.arms, patterns:&spec.patterns, holes: &spec.arm_holes }
                        } else if !spec.arm_holes.is_empty() {
                            Application::WithArmHoles { template, arguments, splices, holes: &spec.arm_holes }
                        } else if spec.fragment {
                            Application::Fragment {
                                template,
                                arguments,
                                splices,
                            }
                        } else if let Some(branch) = &spec.branch {
                            Application::Branch {
                                template,
                                arguments,
                                splices,
                                outer: branch.outer,
                                bindings: &branch.bindings,
                            }
                        } else if arguments.is_empty() {
                            Application::Quote { template, splices }
                        } else {
                            Application::Instantiated {
                                template,
                                arguments,
                                splices,
                            }
                        }
                    }
                })
            })
            .collect::<Result<Vec<_>, _>>()
    }

    // Group by actual argument, not by quotation site. Two helpers may
    // impose different requirements on a single expression. A discarded
    // witness still contributes its bounds, an untaken branch never does.
    fn expression_requirements(
        &self,
        out: &proverb_eval::expressions::Expansion,
        signature: &mut proverb_typed::TypedDecl,
        requirements: &mut Vec<ArgumentRequirement>,
        parameters: &mut Vec<proverb_typed::TyParam>,
        slots: &mut Vec<(usize, usize)>,
    ) -> Result<(), proverb_typed::place::ExpansionFailure> {
        use proverb_eval::expressions::Application as Op;
        use proverb_typed::{PathId, TraitRef, Ty, TyId, TyParam};
        let DeclKind::Fn(f) = &mut signature.kind else {
            return Err("expected an expression signature".into());
        };
        let mut by_argument = HashMap::new();
        let mut visits = (1usize << 20)
            .checked_sub(out.applications.len())
            .ok_or("too many requirement operations")?;
        for (slot, op) in out.applications.iter().enumerate() {
            let Op::Quote { template, splices } = op else {
                continue;
            };
            let Some(DeclarationOp::Require(site)) = (*template as usize)
                .checked_sub(self.sequences.end)
                .and_then(|i| self.primitives.get(i))
            else {
                continue;
            };
            let paths = site
                .expression
                .as_ref()
                .ok_or("a field cannot witness an expression argument")?;
            let (argument, message) =
                initializers::requirement_operands(out, site.message, splices, &mut visits)?;
            if argument >= out.inputs || paths.len() != site.traits.len() {
                return Err("expected a caller expression and resolved bounds".into());
            }
            let i = if let Some(&i) = by_argument.get(&argument) {
                i
            } else {
                let input = f
                    .params
                    .get_mut(argument as usize)
                    .ok_or("missing expression argument")?;
                let local = f
                    .locals
                    .get_mut(input.local.0 as usize)
                    .ok_or("missing expression local")?;
                let name = format!("$witness{argument}");
                input.ty = TyId(signature.tys.len() as u32);
                local.ty = input.ty;
                signature.tys.push(Ty::Param(name.clone()));
                parameters.push(TyParam {
                    maybe_local: true,
                    maybe_foreign: false,
                    closed: false,
                    name,
                    bounds: vec![],
                    maybe_linear: true,
                    copy: false,
                    logical: false,
                    r#const: false,
                    default: None,
                });
                let i = requirements.len();
                requirements.push(ArgumentRequirement {
                    argument,
                    ..Default::default()
                });
                by_argument.insert(argument, i);
                i
            };
            slots.push((slot, i));
            let req = &mut requirements[i];
            let param = &mut parameters[i];
            if site.copy && !param.copy {
                param.copy = true;
                req.copy = Some(message.clone());
            }
            if site.discard && param.maybe_linear {
                param.maybe_linear = false;
                req.discard = Some(message.clone());
            }
            for (&id, path) in site.traits.iter().zip(paths) {
                visits = visits
                    .checked_sub(
                        1 + req.bounds.len()
                            + signature.paths.len()
                            + message.as_ref().map_or(0, String::len),
                    )
                    .ok_or("too many expression requirements")?;
                if req.bounds.iter().any(|(key, _)| *key == id) {
                    continue;
                }
                let index = signature
                    .paths
                    .iter()
                    .position(|p| p == path)
                    .unwrap_or_else(|| {
                        signature.paths.push(path.clone().into());
                        signature.paths.len() - 1
                    });
                param.bounds.push(TraitRef {
                    r#trait: PathId(index as u32),
                    args: vec![],
                    indices: vec![],
                    bindings: vec![],
                });
                req.bounds.push((id, message.clone()));
            }
        }
        Ok(())
    }

    fn shared_expressions(self: std::sync::Arc<Self>) -> Expand {
        std::sync::Arc::new(move |signature, inputs| {
            let name = signature.path_of(signature.path);
            let expansion = self.guest.evaluate(name, inputs, Budget::default())?;
            let mut applications = self.applications(&expansion)?;
            // The run consumes a single array. Placement sees individual
            // parameters in source order, with no array at runtime. Only
            // allocate these locals after evaluation has charged the pack.
            let mut signature = signature.clone();
            if let Some(count) = inputs.rest {
                spread(&mut signature, count, inputs.options.is_some())?;
            }
            let mut parameters = Vec::new();
            let mut requirements = Vec::new();
            let mut slots = Vec::new();
            if self
                .primitives
                .iter()
                .any(|op| matches!(op, DeclarationOp::Require(site) if site.expression.is_some()))
            {
                self.expression_requirements(
                    &expansion,
                    &mut signature,
                    &mut requirements,
                    &mut parameters,
                    &mut slots,
                )?;
            }
            for (slot, i) in slots {
                applications[slot] = Application::Witness {
                    argument: requirements[i].argument,
                    parameter: &parameters[i],
                };
            }
            let mut template =
                compose_expression(signature, &applications, expansion.result, 1 << 20)
                    .map_err(|e| e.what)?;
            let DeclKind::Fn(f) = &mut template.kind else {
                return Err("expected an expression signature".into());
            };
            f.type_params.extend(parameters);
            Ok(Expanded {
                template: std::sync::Arc::new(template),
                requirements,
            })
        })
    }
}

fn spread(
    signature: &mut proverb_typed::TypedDecl,
    count: u32,
    options: bool,
) -> Result<(), String> {
    let DeclKind::Fn(f) = &mut signature.kind else {
        return Err("missing variadic signature".into());
    };
    // Options are a single final parameter. Move it past the expanded
    // sequence and retain its declared type, including for an empty pack.
    let named = if options {
        let p = f.params.pop().ok_or("missing options parameter")?;
        let l = f.locals.pop().ok_or("missing options local")?;
        if p.local.0 as usize != f.locals.len() {
            return Err("expected final options local".into());
        }
        Some((p, l))
    } else {
        None
    };
    let param = f.params.pop().ok_or("missing variadic parameter")?;
    let local = f.locals.pop().ok_or("missing variadic local")?;
    if f.body.is_some()
        || param.local.0 as usize != f.locals.len()
        || f.params.len() != f.locals.len()
    {
        return Err("expected a final variadic parameter on a synthetic signature".into());
    }
    for _ in 0..count {
        let index = u32::try_from(f.locals.len()).map_err(|_| "too many parameters")?;
        f.params.push(proverb_typed::Param {
            local: proverb_typed::LocalId(index),
            ..param.clone()
        });
        f.locals.push(proverb_typed::LocalDecl {
            name: format!("$arg{index}"),
            ..local.clone()
        });
    }
    if let Some((mut p, l)) = named {
        p.local = proverb_typed::LocalId(
            u32::try_from(f.locals.len()).map_err(|_| "too many parameters")?,
        );
        f.params.push(p);
        f.locals.push(l);
    }
    Ok(())
}

/// A private program bound to one immutable written index. Every
/// invocation gets its own budget and a fresh graph of guest values.
pub struct RecordEvaluator<'a> {
    resolved: &'a proverb_resolve::Resolved,
    sigs: &'a proverb_types::items::Sigs,
    compiled: Compiled,
}

impl<'a> RecordEvaluator<'a> {
    pub fn new(
        resolved: &'a proverb_resolve::Resolved,
        sigs: &'a proverb_types::items::Sigs,
        target: proverb_target::Target,
    ) -> Result<Self, Rejection> {
        let mut program = sigs.record_program(resolved)?;
        let compiled = Compiled::new(resolved, target, &mut program)?;
        Ok(Self {
            resolved,
            sigs,
            compiled,
        })
    }
}
impl proverb_resolve::records::Evaluator for RecordEvaluator<'_> {
    fn evaluate(
        &mut self,
        request: proverb_resolve::records::Invocation,
    ) -> Result<Vec<proverb_resolve::records::NamedDeclaration>, proverb_resolve::records::Failure>
    {
        use proverb_resolve::records::Failure;
        let failure = |e: proverb_typed::place::ExpansionFailure| Failure {
            reason: e.reason,
            argument: e.argument,
        };
        let sigs = self.sigs;
        let (path, input) = sigs
            .record_inputs(self.resolved, request)
            .map_err(failure)?;
        use proverb_resolve::records::{Demand, NamedDeclaration};
        let (selected, effects) = self
            .compiled
            .publication(&path, &input, Budget::default(), 1 << 20)
            .map_err(failure)?;
        let mut outputs = sigs
            .record_outputs(self.resolved, &selected)
            .ok_or_else(|| failure("expected checked declarations from the macro body".into()))?;
        outputs.extend(effects.into_iter().map(|(record, requirement)| {
            NamedDeclaration::Require(Demand {
                request,
                record,
                requirement,
            })
        }));
        Ok(outputs)
    }
}

/// Pending references in written callers are not producer diagnostics.
/// Check only the reachable computation bodies, then resolve all callers.
pub fn resolve_records(
    std: &proverb_resolve::StdPrefix,
    types: &proverb_types::TypesPrefix,
    inputs: &proverb_resolve::Inputs,
    threads: usize,
) -> Option<proverb_resolve::Resolved> {
    let stage = proverb_resolve::records::Stage::organized(std, inputs, threads)?;
    if let Some(error) = stage.function_diagnostic() {
        return Some(stage.reject(String::new(), Some(error)));
    }
    let signature = proverb_types::check_selected(
        Some(types),
        stage.written(),
        threads,
        std.target(),
        &|_| vec![],
    );
    let result = RecordEvaluator::new(stage.written(), &signature.sigs, std.target());
    Some(match result {
        Ok(mut evaluator) => stage.publish(&mut evaluator),
        Err(e) => stage.reject(e.reason, e.source),
    })
}
