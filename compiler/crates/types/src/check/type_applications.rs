//! Check the type applications in a signature before taking models or
//! reducing snapshots. Those transformations may erase the nominal head
//! and its prerequisites entirely.
use super::*;
use crate::queries::{CallEvidence, RequirementFailure as Failure};

/// The type applications that were looked at, and those that were refused:
/// a type that holds a refused one is refused for the same reason.
#[derive(Default)]
pub(super) struct Applications {
    seen: crate::FastSet<Ty>,
    refused: Vec<Ty>,
}

impl Fcx<'_, '_> {
    /// Only demand evidence at the declaration for fully determined
    /// applications. A type parameter anywhere in the receiver or trait
    /// arguments can make this a real obligation of the caller.
    fn ground(&self, ty: Ty) -> bool {
        let list = match self.tys.kind(ty) {
            Kind::Int(_)
            | Kind::Float(_)
            | Kind::Bool
            | Kind::Char
            | Kind::Str
            | Kind::Never
            | Kind::Nat
            | Kind::LogicInt
            | Kind::Numeral(_)
            | Kind::Prop => return true,
            Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => l,
            Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => return self.ground(t),
            Kind::Array(a, b) | Kind::Arrow(a, b) => return self.ground(a) && self.ground(b),
            Kind::FnPtr(l, result, _) if self.ground(result) => l,
            _ => return false,
        };
        (0..self.tys.len(list)).all(|i| self.ground(self.tys.at(list, i)))
    }

    pub(super) fn where_requirements(&mut self, clause: Node<'_>, bounds: &[TraitApplication]) {
        for bound in bounds {
            if self.ground(bound.receiver)
                && bound.arguments.iter().all(|&t| self.ground(t))
                && let Ok(false) = crate::queries::ground_requirement(
                    &self.cx.reader,
                    self.cx.sigs,
                    &self.tys,
                    bound,
                )
            {
                let receiver = self.show(bound.receiver);
                let name = &self.cx.reader.item(bound.interface).name;
                self.report(Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("`{receiver}` does not satisfy `{name}`"),
                    clause.span(),
                    "this requirement must hold independently of the caller",
                ));
            }
        }
    }

    pub(super) fn signature_arguments(&mut self) {
        let mut visited = Applications::default();
        for i in 0..self.f.params.len() {
            let p = &self.f.params[i];
            self.type_application(p.ty, p.span, &mut visited);
        }
        if let Some(span) = self.f.ret_span {
            self.type_application(self.f.ret, span, &mut visited);
        }
    }

    /// The type of every value in running code, and every type that it gives
    /// to a parameter of a call, is an application its declarations admit
    /// (`types.param.discard`, `types.param.copy`). However a value comes about, by a literal, a
    /// constructor or a call whose types were inferred, its type is looked
    /// at here.
    pub(super) fn running_types(&mut self, calls: &[(u32, FnId, Vec<Ty>)]) {
        let running = std::mem::take(&mut self.running);
        if self.diags.iter().any(|(_, d)| !d.is_warning()) {
            return;
        }
        let mut found: Vec<(Ty, Span)> = running.into_iter().collect();
        for (node, callee, arguments) in calls {
            if self.cx.sigs.fns[callee.0 as usize].logic {
                continue;
            }
            let span = self.cx.reader.node(self.file, *node).span();
            found.extend(arguments.iter().map(|&ty| (ty, span)));
        }
        // the first and smallest expression of each type is the one to show
        let mut first: FastMap<Ty, Span> = FastMap::default();
        for (ty, span) in found {
            let ty = self.final_type(ty);
            let kept = first.entry(ty).or_insert(span);
            if (span.start, span.end) < (kept.start, kept.end) {
                *kept = span;
            }
        }
        let mut types: Vec<(Span, Ty)> = first.into_iter().map(|(ty, span)| (span, ty)).collect();
        types.sort_by_key(|(span, ty)| (span.start, span.end, *ty));
        let mut visited = Applications::default();
        for (span, ty) in types {
            self.type_application(ty, span, &mut visited);
        }
    }

    pub(super) fn type_application(&mut self, ty: Ty, span: Span, visited: &mut Applications) {
        let kind = self.tys.kind(ty);
        let list = match kind {
            Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => l,
            Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
                return self.type_application(t, span, visited);
            }
            Kind::Arrow(a, b) => {
                self.type_application(a, span, visited);
                return self.type_application(b, span, visited);
            }
            Kind::FnPtr(l, result, _) => {
                self.type_application(result, span, visited);
                l
            }
            _ => return,
        };
        if self.tys.len(list) == 0 || !visited.seen.insert(ty) {
            return;
        }
        if visited.refused.iter().any(|&t| self.contains_ty(ty, t)) {
            return;
        }
        let before = self.diags.len();
        for i in 0..self.tys.len(list) {
            self.type_application(self.tys.at(list, i), span, visited);
        }
        if self.diags.len() != before {
            return;
        }
        match kind {
            Kind::Adt(id, _) => self.nominal_application(ty, id, list, span),
            Kind::Std(Std::Static, _) => self.static_target(ty, self.tys.at(list, 0), span),
            _ => {}
        }
        if self.diags.len() != before {
            visited.refused.push(ty);
        }
    }

    /// The arguments of a struct, enum or union meet what its declaration
    /// asks of them.
    fn nominal_application(&mut self, ty: Ty, id: ItemId, list: crate::ty::List, span: Span) {
        crate::record::record(crate::record::Dep::Item(id));
        let Some(data) = self.cx.sigs.adts.get(&id) else {
            return;
        };
        if !data.merged {
            for i in 0..self.tys.len(list) {
                self.sized(self.tys.at(list, i), span, "a type argument");
            }
        }
        if data.generics.len() == self.tys.len(list) {
            self.logical_arguments(data, list, span);
        }
        if data.generics.len() != self.tys.len(list) {
            return;
        }
        let actual = self.tys.list(list).to_vec();
        let before = self.diags.len();
        for (g, &a) in data.generics.iter().zip(&actual) {
            if g.closed {
                let requirer = format!("`{}`", self.cx.reader.item(id).name);
                self.closed_argument(span, &requirer, (data.file, g), a);
            }
        }
        if self.diags.len() != before {
            return;
        }
        let goals = data
            .bounds
            .iter()
            .map(|bound| TraitApplication {
                interface: bound.interface,
                receiver: self.tys.subst(bound.receiver, &actual),
                arguments: bound
                    .arguments
                    .iter()
                    .map(|&t| self.tys.subst(t, &actual))
                    .collect(),
            })
            .collect::<Vec<_>>();
        // The selection query distinguishes a missing prerequisite from
        // an application outside its fragment. Only the former establishes
        // a source error. Keep unrepresented applications for later checks.
        let Ok(CallEvidence::Missing(failure)) = crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            (data.file, &data.generics),
            &actual,
            &goals,
        ) else {
            return;
        };
        let (argument, requirement) = match failure {
            Failure::Class(i, class) => (actual[i], class.name().to_owned()),
            Failure::Bound(i) => (
                goals[i].receiver,
                self.cx.reader.item(goals[i].interface).name.clone(),
            ),
            Failure::Endless(i) => {
                self.endless_requirement(&goals[i], span);
                return;
            }
            Failure::TypeArgument(i) => {
                let shown = self.show(actual[i]);
                self.report(Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("invalid type argument `{shown}` for `{}`", data.name),
                    span,
                    "the argument's own type requirements are not satisfied",
                ));
                return;
            }
        };
        let lacks = match failure {
            Failure::Class(_, crate::queries::Class::Send) => self.why_local(argument),
            _ => None,
        };
        let shown = self.show(argument);
        let applied = self.show(ty);
        let d = Diagnostic::new(
            codes::GENERIC_REQUIREMENT,
            format!(
                "`{shown}` does not satisfy `{requirement}` required by `{}`",
                data.name
            ),
            span,
            format!("`{applied}` requires `{shown}: {requirement}`"),
        );
        self.report(d.noted(lacks));
    }

    /// The value that a `Static<T>` leads to is written out when the program
    /// is compiled: `T` is `Literal` (`types.static`).
    fn static_target(&mut self, ty: Ty, target: Ty, span: Span) {
        let Ok(Some(_)) = crate::queries::associated_value_classes(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            (self.f.file, &self.f.generics, &self.f.bounds),
            target,
            crate::queries::Asked {
                literal: true,
                ..Default::default()
            },
        ) else {
            return;
        };
        let (shown, applied) = (self.show(target), self.show(ty));
        let mut d = Diagnostic::new(
            codes::GENERIC_REQUIREMENT,
            format!("`{shown}` is not `Literal`"),
            span,
            format!("`{applied}` requires `{shown}: Literal`"),
        )
        .note("a `Static` leads to a value that is written out when the program is compiled");
        match self.tys.kind(target) {
            Kind::Param(_) => d = d.help(format!("write the bound `{shown}: Literal`")),
            Kind::Adt(id, _) if self.cx.sigs.adts.get(&id).is_some_and(|a| !a.literal) => {
                d = d.help(format!(
                    "write `#[derive(Literal)]` on the declaration of `{shown}`, if each of its parts can be written out"
                ));
            }
            _ => {}
        }
        self.report(d);
    }

    /// Each logical argument of a struct or enum type has the type its
    /// parameter declares, at the type's other arguments
    /// (`types.param.index`): a parameter or local named, or a numeral.
    fn logical_arguments(
        &mut self,
        data: &crate::items::AdtSig,
        list: crate::ty::List,
        span: Span,
    ) {
        let actual = self.tys.list(list).to_vec();
        for (i, g) in data.generics.iter().enumerate() {
            if g.kind != GenericKind::Logical {
                continue;
            }
            let Some(Some(declared)) = data.logical_tys.get(i) else {
                continue;
            };
            let expected = self.tys.subst(*declared, &actual);
            let found = match self.tys.kind(actual[i]) {
                // a const parameter in a proof is its value's model
                // (`types.param.const.value`)
                Kind::Param(j) if self.f.generics.get(j as usize).is_some_and(|g| g.counts) => {
                    if matches!(self.tys.kind(expected), Kind::Nat | Kind::Int(IntTy::Usize)) {
                        continue;
                    }
                    self.mk(Kind::Nat)
                }
                Kind::Param(j) => match self.f.logical_tys.get(j as usize) {
                    Some(Some(t)) => *t,
                    _ => continue,
                },
                Kind::ValueParam(j) => match self.f.params.get(j as usize) {
                    Some(p) => p.ty,
                    None => continue,
                },
                Kind::FieldParam(j) => match self.field_tys.get(j as usize) {
                    Some(t) => *t,
                    None => continue,
                },
                Kind::Numeral(_) => {
                    if matches!(
                        self.tys.kind(expected),
                        Kind::Nat | Kind::Int(_) | Kind::LogicInt
                    ) {
                        continue;
                    }
                    self.mk(Kind::Nat)
                }
                _ => continue,
            };
            if found == expected || matches!(self.tys.kind(expected), Kind::Unknown | Kind::Error) {
                continue;
            }
            let (want, got) = (self.show(expected), self.show(found));
            self.report(Diagnostic::new(
                codes::MISMATCH,
                format!("expected `{want}`, found `{got}`"),
                span,
                format!("`{}` declares this argument of type `{want}`", data.name),
            ));
        }
    }
}
