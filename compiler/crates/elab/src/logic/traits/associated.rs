//! Logical associated types occupy the leading type slots of the same
//! dependent witness that carries the methods declared over them.
use super::*;
use proverb_types::{AssociatedSig, ImplSig};

pub(super) fn logical_member(associated: &AssociatedSig, node: Node<'_>) -> Result<Member> {
    let bounds = node.child(K::Bounds).map(children).unwrap_or_default();
    let plain = if let [bound] = bounds.as_slice() {
        bound.child(K::Question).is_none()
            && bound.child(K::Bang).is_none()
            && bound.child(K::PathType).is_some_and(|path| {
                path.child(K::ValueArgs).is_none()
                    && path.children().filter(|n| n.kind() == K::PathSeg).all(|s| {
                        s.child(K::GenericArgs).is_none() && s.child(K::ValueArgs).is_none()
                    })
            })
    } else {
        false
    };
    if !plain
        || associated.indexed
        || associated.value.is_some()
        || node.child(K::WhereClause).is_some()
    {
        return Err(unsupported(
            node,
            "a logical associated type with further requirements, indices or a default",
        ));
    }

    Ok(Member {
        function: None,
        name: associated.name.clone(),
        ty: Term::Sort { level: 1 },
        level: 2,
    })
}

pub(super) fn logical_value(cx: &mut Context<'_>, imp: &ImplSig, name: &str) -> Result<Term> {
    let file = cx.resolved.world.file(imp.file);
    let mut definitions = imp.associated.iter().filter(|a| a.name == name);
    let Some(associated) = definitions.next().filter(|_| definitions.next().is_none()) else {
        return Err(Box::new(
            Diagnostic::new(
                proverb_types::codes::MISMATCH,
                format!(
                    "the implementation must define logical associated type `{name}` exactly once"
                ),
                file.parsed.tree.node(imp.node).span(),
                "a logical associated type needs one definition",
            )
            .help("supply one logical type in the implementation"),
        ));
    };
    let node = file.parsed.tree.node(associated.node);
    let annotation = node
        .children()
        .find(|n| n.kind().is_type_node())
        .filter(|_| {
            !associated.indexed
                && node.child(K::Bounds).is_none()
                && node.child(K::WhereClause).is_none()
        })
        .ok_or_else(|| unsupported(node, "this logical associated type definition"))?;
    let ty = cx.ty(annotation)?;
    if cx.check(ty.clone(), Term::Sort { level: 1 }) {
        Ok(ty)
    } else {
        Err(unsupported(
            annotation,
            "this logical associated type's universe",
        ))
    }
}

impl Traits {
    pub(in crate::logic) fn associated_type(
        &self,
        cx: &Context<'_>,
        path: Node<'_>,
    ) -> Result<Option<Term>> {
        let owner = || {
            cx.scope().and_then(|f| f.trait_owner).or_else(|| {
                let i = cx
                    .self_impl
                    .or(cx.scope().and_then(|f| f.owner).map(|id| id.0 as usize))?;
                match cx.checked.sigs.impls[i].interface.as_ref()?.0 {
                    Def::Item(id) => Some(id),
                    _ => None,
                }
            })
        };
        let (receiver, name, qualified) = if path.kind() == K::QualifiedType {
            let Some(parts) = self.member_path(cx, path)? else {
                return Ok(None);
            };
            parts
        } else {
            let mut segments = path.children().filter(|s| s.kind() == K::PathSeg);
            let Some(root) = segments.next() else {
                return Ok(None);
            };
            if let Some(last) = segments.next() {
                let Some(name) = last.child(K::Ident) else {
                    return Ok(None);
                };
                if segments.next().is_some()
                    || resolved_at(cx.resolved, cx.file, name.index()) != Some(Def::Member)
                {
                    return Ok(None);
                }
                let Some((receiver, name, _)) = self.member_path(cx, path)? else {
                    return Ok(None);
                };
                (
                    receiver,
                    name,
                    root.child(K::SelfUpper).and_then(|_| owner()),
                )
            } else {
                let Some(name) = root.child(K::Ident) else {
                    return Ok(None);
                };
                if !matches!(
                    resolved_at(cx.resolved, cx.file, name.index()),
                    Some(Def::Local(proverb_resolve::Local {
                        kind: proverb_resolve::LocalKind::Associated,
                        type_namespace: true,
                        ..
                    }))
                ) {
                    return Ok(None);
                }
                let Some(tr) = owner() else { return Ok(None) };
                if root.child(K::GenericArgs).is_some()
                    || root.child(K::ValueArgs).is_some()
                    || path.child(K::ValueArgs).is_some()
                {
                    return Err(unsupported(
                        path,
                        "arguments on this logical associated type",
                    ));
                }
                let implementation = cx
                    .self_impl
                    .or(cx.scope().and_then(|f| f.owner).map(|id| id.0 as usize));
                let receiver = if let Some(i) = implementation {
                    let imp = &cx.checked.sigs.impls[i];
                    Receiver::from_type(cx.checked, imp.self_ty, &imp.generics).ok_or_else(
                        || unsupported(path, "this logical associated type's receiver"),
                    )?
                } else {
                    Receiver::SelfType
                };
                (receiver, name, Some(tr))
            }
        };
        let world = &cx.resolved.world;
        let mut candidates = self.bound_traits(cx, &receiver);
        candidates.extend(
            cx.witness_parameters
                .iter()
                .filter(|(r, _, _)| r == &receiver)
                .map(|(_, tr, _)| *tr),
        );
        candidates.sort_by_key(|id| id.0);
        candidates.dedup();
        candidates.retain(|tr| {
            qualified.is_none_or(|q| q == *tr)
                && world.visible(world.item(*tr), cx.file)
                && cx
                    .checked
                    .sigs
                    .traits
                    .get(tr)
                    .is_some_and(|t| t.associated.iter().any(|a| a.name == name.text(cx.text)))
        });
        let [tr] = candidates.as_slice() else {
            if candidates.is_empty() {
                return Ok(None);
            }
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::METHOD_CLASH,
                    format!(
                        "more than one trait supplies associated type `{}`",
                        name.text(cx.text)
                    ),
                    name.span(),
                    "the receiver and declared bounds do not select one associated type",
                )
                .help("write a qualified type naming the intended trait application"),
            ));
        };
        let interface = self
            .interfaces
            .get(tr)
            .ok_or_else(|| unsupported(path, "this associated type in logical code"))?;
        let slot = interface
            .members
            .iter()
            .position(|m| m.function.is_none() && m.name == name.text(cx.text))
            .ok_or_else(|| unsupported(path, "a runtime associated type in logical code"))?;
        if receiver == Receiver::SelfType
            && let Some((_, _, position)) = cx
                .member_parameters
                .iter()
                .find(|(t, m, _)| t == tr && *m == slot)
        {
            return Ok(Some(Term::Bound {
                index: (cx.parameters.len() - 1 - position) as u32,
            }));
        }
        if !cx
            .witness_parameters
            .iter()
            .any(|(r, t, _)| r == &receiver && t == tr)
            && let Some(imp) = self.implementation(cx, &receiver, *tr)
        {
            let args = self.implementation_arguments(cx, imp, &receiver, path)?;
            return Ok(Some(self.member_value(&imp.members[slot], &args)));
        }
        let model = if interface.self_model {
            Some(
                cx.model(&receiver)
                    .ok_or_else(|| unsupported(path, "this associated type's receiver model"))?,
            )
        } else {
            None
        };
        let witness = self.witness(cx, &receiver, *tr, path)?;
        Ok(Some(projection(
            &interface.members_at(model),
            slot,
            witness,
        )))
    }
}
