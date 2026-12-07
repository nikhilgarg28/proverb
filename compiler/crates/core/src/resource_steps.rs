//! Admission of erased resource steps. A runtime call cannot be made
//! invisible to execution by placing it in a Step statement.
use crate::{CallTarget, Linkage, Mode, Operand, Program, Stmt, Ty, intern::FxMap};

pub(crate) fn check(program: &Program) -> Result<(), String> {
    if program
        .generics
        .traits
        .iter()
        .flat_map(|t| &t.members)
        .chain(program.generics.impls.iter().flat_map(|i| &i.members))
        .any(|f| f.definition.token_contract.is_some())
    {
        return Err("typed token signatures currently require free functions".into());
    }
    let functions = program.fns.iter().chain(
        program
            .generics
            .functions
            .iter()
            .map(|function| &function.definition),
    );
    let mut graph = FxMap::default();
    for f in functions {
        if let Some(signature) = &f.token_contract
            && (f.body.is_none()
                || f.trusted.is_some()
                || !program.generics.traits.iter().any(|t| t.resource)
                || !f.needs.is_empty()
                || !f.gives.is_empty()
                || !f.needs_p.is_empty()
                || !f.gives_p.is_empty()
                || !f.lparams.is_empty()
                || !f.lresults.is_empty()
                || (!f.resource_step && signature.needs.iter().any(|n| n.mode == Mode::Mut))
                || (signature.needs.is_empty()
                    && signature.results.is_empty()
                    && signature.gives.is_empty()))
        {
            return Err(format!("{}: invalid typed token signature", f.name));
        }
        if !f.resource_step {
            if f.token_contract.is_some()
                && (f.name == "main"
                    || f.linkage != Linkage::Internal
                    || f.ret_mode != Mode::Val
                    || f.intrinsic.is_some()
                    || program.is_enter(&f.name)
                    || program.is_exit(&f.name))
            {
                return Err(format!("{}: unsupported runtime token signature", f.name));
            }
            continue;
        }
        if !f.params.is_empty()
            || f.ret != Ty::Unit
            || f.ret_mode != Mode::Val
            || f.linkage != Linkage::Internal
            || f.intrinsic.is_some()
            || f.typed_postcondition.is_some()
            || (f.token_contract.is_none() && f.needs.is_empty() && f.gives.is_empty())
            || program
                .scopes
                .iter()
                .any(|(enter, exit)| f.name == *enter || f.name == *exit)
        {
            return Err(format!(
                "{}: invalid erased resource-step signature",
                f.name
            ));
        }
        let mut dependencies = Vec::new();
        if let Some(body) = &f.body {
            callees(body, &mut dependencies).map_err(|()| {
                format!("{}: runtime operation in an erased resource step", f.name)
            })?;
        }
        graph.insert(f.name.as_str(), dependencies);
    }
    let mut marks = FxMap::default();
    for name in graph.keys().copied() {
        visit(name, &graph, &mut marks)?;
    }
    Ok(())
}

fn callees<'a>(body: &'a Stmt, dependencies: &mut Vec<&'a str>) -> Result<(), ()> {
    match body {
        Stmt::TokenStep(step) => match step.as_ref() {
            crate::TokenStep::Call(name, ..) => dependencies.push(name),
            crate::TokenStep::CallInstance(CallTarget::Function(name, _, indices), ..)
                if indices.is_empty() =>
            {
                dependencies.push(name);
            }
            crate::TokenStep::CallInstance(..)
            | crate::TokenStep::RuntimeCall(..)
            | crate::TokenStep::RuntimeCallInstance(..)
            | crate::TokenStep::RuntimeReturn(..)
            | crate::TokenStep::Snapshot(..)
            | crate::TokenStep::CaptureSnapshot(..) => return Err(()),
            _ => {}
        },
        Stmt::Skip | Stmt::Prove(_) | Stmt::Let(..) | Stmt::Ret(Operand::Unit, _) => {}
        Stmt::Step(name, ..) | Stmt::StepInstance(CallTarget::Function(name, ..), ..) => {
            dependencies.push(name)
        }
        Stmt::Block(statements) => {
            for statement in statements {
                callees(statement, dependencies)?;
            }
        }
        Stmt::LogicalIf(_, yes, no) => {
            callees(yes, dependencies)?;
            callees(no, dependencies)?;
        }
        _ => return Err(()),
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Mark {
    Active,
    Checked,
}

fn visit<'a>(
    root: &'a str,
    graph: &FxMap<&'a str, Vec<&'a str>>,
    marks: &mut FxMap<&'a str, Mark>,
) -> Result<(), String> {
    match marks.get(root) {
        Some(Mark::Active) => return Err("cyclic erased resource steps".into()),
        Some(Mark::Checked) => return Ok(()),
        None => {}
    }
    let callees = graph
        .get(root)
        .ok_or_else(|| format!("{root}: no resource-step declaration"))?;
    marks.insert(root, Mark::Active);
    for callee in callees {
        visit(callee, graph, marks)?;
    }
    marks.insert(root, Mark::Checked);
    Ok(())
}
